import Second.Flow.ClockBlock

/-! A finite array implementation of the singleton clock. The array is
read with a clamped height, using monotonicity beyond the last paid entry. -/
noncomputable section
namespace Second.Early

open Second.Flow

structure Grid (H : ℕ) where
  up : Vector AffineNat (H+1)
  down : Vector AffineNat (H+1)

namespace Grid

def ofFn (H : ℕ) (f : Bool → ℕ → AffineNat) : Grid H :=
  ⟨Vector.ofFn (fun i => f false i),Vector.ofFn (fun i => f true i)⟩

def read {H : ℕ} (g : Grid H) (b : Bool) (i : ℕ) : AffineNat :=
  if b then g.down[ min i H ]'(by omega) else g.up[ min i H ]'(by omega)

theorem read_ofFn (H : ℕ) (f : Bool → ℕ → AffineNat) (b : Bool) (i : ℕ) :
    (ofFn H f).read b i = f b (min i H) := by
  cases b <;> simp [read,ofFn]

def advance {H : ℕ} (g : Grid H) (j m1 b1 : ℕ) (cap : AffineNat) : Grid H :=
  ofFn H (singletonPrice g.read j m1 b1 cap)

def offer {H : ℕ} (g : Grid H) (price : Bool → ℕ → Option AffineNat) : Grid H :=
  ofFn H (fun b i => match price b i with
    | none => g.read b i
    | some q => (g.read b i).choose q)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Valid {H : ℕ} (g : Grid H) (r : ι → ℝ) (L η c D : ℝ)
    (C : Finset ι → ℝ) (a : ι → ℝ) (k : ℕ) : Prop :=
  ∀ b i, i ≤ H → AffineValid r L η c D C a k b i (g.read b i)

theorem valid_all {H : ℕ} {g : Grid H} {r : ι → ℝ} {L η c D : ℝ}
    {C : Finset ι → ℝ} {a : ι → ℝ} {k : ℕ} (hk : 0 < k) (hη : 0 ≤ η)
    (h : g.Valid r L η c D C a k) (b : Bool) (i : ℕ) :
    AffineValid r L η c D C a k b i (g.read b i) := by
  have he : g.read b i = g.read b (min i H) := by
    unfold read
    simp [min_assoc]
  rw [he]
  exact affine_height_mono r L η c D C a hk (min_le_left _ _) hη b _
    (h b (min i H) (min_le_right _ _))

theorem valid_ofFn {H : ℕ} {f : Bool → ℕ → AffineNat}
    {r : ι → ℝ} {L η c D : ℝ} {C : Finset ι → ℝ} {a : ι → ℝ} {k : ℕ}
    (h : ∀ b i, i ≤ H → AffineValid r L η c D C a k b i (f b i)) :
    (ofFn H f).Valid r L η c D C a k := by
  intro b i hi
  rw [read_ofFn,min_eq_left hi]
  exact h b i hi

theorem advance_valid {H : ℕ} {g : Grid H} {r : ι → ℝ} {L η c D : ℝ}
    {C : Finset ι → ℝ} {a : ι → ℝ} (p : ι) {k j m1 b1 : ℕ} (cap : AffineNat) {u δ : ℝ}
    (hk : 0 < k) (hj : 0 < j) (hr : 0 < r p) (hu : 0 < u) (hu' : u < 1)
    (hη : 0 ≤ η) (ha : ∀ q,0 ≤ a q) (hδ : 0 ≤ δ)
    (hshift : Real.log (r p+2) ≤ (j:ℝ)/k)
    (hα : δ*((r p)⁻¹/u) ≤ m1/(priceScale:ℝ))
    (hatt : attenuation r p u ((j:ℝ)/k) ≤ b1/(priceScale:ℝ)) (hb1 : b1 ≤ priceScale)
    (hold : g.Valid r L η c D C a k)
    (hcapOld : ∀ x β, 0 < β → β ≤ 1 → SupportBound r L η c D x β (-1) C a (cap.eval β))
    (hcapNew : ∀ x β, 0 < β → β ≤ 1 →
      SupportBound r L η c D x β (-1) C (Function.update a p (a p+δ)) (cap.eval β)) :
    (g.advance j m1 b1 cap).Valid r L η c D C (Function.update a p (a p+δ)) k := by
  apply valid_ofFn
  intro b i hi
  exact singleton_valid r L η c D C a p k j m1 b1 cap _ hk hj hr hu hu' hη ha hδ
    hshift hα hatt hb1 (valid_all hk hη hold) hcapOld hcapNew b i

theorem offer_valid {H : ℕ} {g : Grid H} {r : ι → ℝ} {L η c D : ℝ}
    {C : Finset ι → ℝ} {a : ι → ℝ} {k : ℕ} (price : Bool → ℕ → Option AffineNat)
    (hold : g.Valid r L η c D C a k)
    (hprice : ∀ b i q, i ≤ H → price b i = some q → AffineValid r L η c D C a k b i q) :
    (g.offer price).Valid r L η c D C a k := by
  apply valid_ofFn
  intro b i hi
  split
  · exact hold b i hi
  · rename_i q hq
    exact affine_choose_valid r L η c D C a k b i _ _ (hold b i hi) (hprice b i q hi hq)

end Grid
end Second.Early
