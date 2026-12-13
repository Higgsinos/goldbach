import SpectralChen.CubatureMatrix

/-!
# Checking affinity of the eight entries by vertex comparisons

The hypotheses compare values at the four vertices only. Equality on a
face may be assigned to either branch of a minimum or maximum.
-/

noncomputable section
namespace SpectralChen.Endpoint
open Shape Wave Cubature

def Uncut (v : Vert → Triple) (f g : Triple → ℝ) :=
  (∀ i, f (v i) ≤ g (v i)) ∨ (∀ i, g (v i) ≤ f (v i))

variable {v : Vert → Triple} {f g : Triple → ℝ}

theorem linearOn.const (c : ℝ) : linearOn v (fun _ => c) :=
  fun _ hl => (blend_const hl c).symm

theorem linearOn.sum {ι : Type} [Fintype ι] {F : ι → Triple → ℝ}
    (h : ∀ i, linearOn v (F i)) : linearOn v (fun p => ∑ i, F i p) := by
  intro l hl
  simp only [fun i => h i l hl, blend, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem linearOn.mono (hf : linearOn v f) (hg : linearOn v g)
    (h : ∀ i, f (v i) ≤ g (v i)) {l : Vert → ℝ} (hl : Barycentric l) :
    f (point v l) ≤ g (point v l) := by
  rw [hf l hl,hg l hl]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hl.nonneg i)

theorem linearOn.minimum (hf : linearOn v f) (hg : linearOn v g)
    (h : Uncut v f g) : linearOn v (fun p => min (f p) (g p)) := by
  intro l hl
  rcases h with h|h
  · simp only [min_eq_left (hf.mono hg h hl),fun i => min_eq_left (h i)]
    exact hf l hl
  · simp only [min_eq_right (hg.mono hf h hl),fun i => min_eq_right (h i)]
    exact hg l hl

theorem linearOn.maximum (hf : linearOn v f) (hg : linearOn v g)
    (h : Uncut v f g) : linearOn v (fun p => max (f p) (g p)) := by
  intro l hl
  rcases h with h|h
  · simp only [max_eq_right (hf.mono hg h hl),fun i => max_eq_right (h i)]
    exact hg l hl
  · simp only [max_eq_left (hg.mono hf h hl),fun i => max_eq_left (h i)]
    exact hf l hl

def threshold (t : ℝ) (i : Mask) (p : Triple) :=
  shifted p.1 p.2.1 p.2.2 t i

def clipped (t : ℝ) (i : Mask) (p : Triple) :=
  cut (len p) p.1 p.2.1 p.2.2 t i

theorem linearOn.optional (hf : linearOn v f) (b : Bool) :
    linearOn v (fun p => if b then f p else 0) := by
  cases b
  · exact linearOn.const 0
  · exact hf

theorem linear_threshold (t : ℝ) (i : Mask) : linearOn v (threshold t i) := by
  have h₁ : linearOn v (fun p => p.1) := fun _ _ => rfl
  have h₂ : linearOn v (fun p => p.2.1) := fun _ _ => rfl
  have h₃ : linearOn v (fun p => p.2.2) := fun _ _ => rfl
  exact (((linearOn.const t).sub (h₁.optional i.1)).sub
    (h₂.optional i.2.1)).sub (h₃.optional i.2.2)

def cutsChecked (v : Vert → Triple) (t : ℝ) :=
  ∀ i, Uncut v (threshold t i) (fun _ => 0) ∧
    Uncut v len (fun p => max (threshold t i p) 0)

def pairChecked (v : Vert → Triple) (t u : ℝ) :=
  ∀ i j, Uncut v (clipped t i) (clipped u j) ∧
    Uncut v (fun p => clipped t i p + clipped u j p - len p) (fun _ => 0)

theorem linear_length : linearOn v len := fun _ hl => point_residual v hl

theorem cutsChecked.linear {t : ℝ} (h : cutsChecked v t) (i : Mask) :
    linearOn v (clipped t i) :=
  linear_length.minimum ((linear_threshold t i).maximum (linearOn.const 0) (h i).1) (h i).2

theorem cutsChecked.mass {t : ℝ} (h : cutsChecked v t) : linearOn v (m t) :=
  linearOn.sum fun i => (h.linear i).scale (weight i)

theorem pairChecked.data {t u : ℝ} (h : pairChecked v t u)
    (ht : cutsChecked v t) (hu : cutsChecked v u) :
    linearOn v (G t u) ∧ linearOn v (R t u) := by
  constructor
  · exact linearOn.sum fun i => linearOn.sum fun j =>
      ((ht.linear i).minimum (hu.linear j) (h i j).1).scale (weight i * weight j)
  · exact linearOn.sum fun i => linearOn.sum fun j =>
      ((((ht.linear i).add (hu.linear j)).sub linear_length).maximum
        (linearOn.const 0) (h i j).2).scale (weight i * weight j)

structure VertexChecks (v : Vert → Triple) : Prop where
  aCuts : cutsChecked v a
  bCuts : cutsChecked v b₀
  aa : pairChecked v a a
  ab : pairChecked v a b₀
  bb : pairChecked v b₀ b₀

theorem VertexChecks.affine (h : VertexChecks v) : AffineData v := by
  obtain ⟨haa,raa⟩ := h.aa.data h.aCuts h.aCuts
  obtain ⟨hab,rab⟩ := h.ab.data h.aCuts h.bCuts
  obtain ⟨hbb,rbb⟩ := h.bb.data h.bCuts h.bCuts
  exact ⟨h.aCuts.mass,h.bCuts.mass,haa,hab,hbb,raa,rab,rbb⟩

end SpectralChen.Endpoint
