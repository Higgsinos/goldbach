import SpectralChen.CubatureDensity

/-!
# A tetrahedral bound for the actual endpoint fiber

All nine entries are the alternating subset-sum functions used by the
two parity projections. A cell certificate asserts affinity of these
entries on the closed tetrahedron. The two supporting lines may differ.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint
open Shape Wave Cubature

def linearOn (v : Vert → Triple) (f : Triple → ℝ) :=
  ∀ l, Barycentric l → f (point v l) = blend l (fun i => f (v i))

variable {v : Vert → Triple} {f g : Triple → ℝ}

theorem linearOn.add (hf : linearOn v f) (hg : linearOn v g) :
    linearOn v (fun p => f p + g p) := by
  intro l hl
  simp only [hf l hl, hg l hl, blend, mul_add, Finset.sum_add_distrib]

theorem linearOn.sub (hf : linearOn v f) (hg : linearOn v g) :
    linearOn v (fun p => f p - g p) := by
  intro l hl
  dsimp only
  rw [hf l hl,hg l hl,blend_sub]

theorem linearOn.scale (hf : linearOn v f) (c : ℝ) :
    linearOn v (fun p => c * f p) := by
  intro l hl
  dsimp only
  rw [hf l hl, blend, blend, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem linearOn.divide (hf : linearOn v f) (c : ℝ) :
    linearOn v (fun p => f p / c) := by
  simpa only [div_eq_inv_mul] using hf.scale c⁻¹

def len (p : Triple) := Cubature.residual p

def m (t : ℝ) (p : Triple) := massTable (len p) p.1 p.2.1 p.2.2 t
def G (t u : ℝ) (p : Triple) := gramTable (len p) p.1 p.2.1 p.2.2 t u
def R (t u : ℝ) (p : Triple) := reverseTable (len p) p.1 p.2.1 p.2.2 t u

structure AffineData (v : Vert → Triple) : Prop where
  ma : linearOn v (m a)
  mb : linearOn v (m b₀)
  Gaa : linearOn v (G a a)
  Gab : linearOn v (G a b₀)
  Gbb : linearOn v (G b₀ b₀)
  Raa : linearOn v (R a a)
  Rab : linearOn v (R a b₀)
  Rbb : linearOn v (R b₀ b₀)

def U (t : ℝ) := tangentU limitRatio t
def H (t : ℝ) := tangentH limitRatio t

def line (t u : ℝ) (p : Triple) :=
  H t * (U t ^ 2 * ((G a a p - R a a p) / (2*a)) +
    2 * U t * ((G a b₀ p - R a b₀ p) / (2*a)) + ((G b₀ b₀ p - R b₀ b₀ p) / (2*a))) +
  H u * (U u ^ 2 * ((G a a p + R a a p) / (2*a)) +
    2 * U u * ((G a b₀ p + R a b₀ p) / (2*a)) + ((G b₀ b₀ p + R b₀ b₀ p) / (2*a)))

def moment (u : ℝ) (p : Triple) := if u = 0 then 0 else U u * m a p + m b₀ p
def lengthScale (u : ℝ) (p : Triple) := a * len p / H u

theorem AffineData.line_eq (h : AffineData v) (t u : ℝ) : linearOn v (line t u) :=
  ((((((h.Gaa.sub h.Raa).divide _).scale _).add
    (((h.Gab.sub h.Rab).divide _).scale _)).add ((h.Gbb.sub h.Rbb).divide _)).scale _).add
  ((((((h.Gaa.add h.Raa).divide _).scale _).add
    (((h.Gab.add h.Rab).divide _).scale _)).add ((h.Gbb.add h.Rbb).divide _)).scale _)

theorem AffineData.moment_eq (h : AffineData v) (u : ℝ) : linearOn v (moment u) := by
  by_cases hu : u = 0
  · intro l hl
    simp only [moment,hu,ite_true,blend_const hl]
  intro l hl
  simp only [moment,hu,ite_false]
  exact ((h.ma.scale (U u)).add h.mb) l hl

theorem scale_eq (v : Vert → Triple) (u : ℝ) : linearOn v (lengthScale u) :=
  ((show linearOn v len from fun _ hl => point_residual v hl).scale a).divide (H u)

def cap (t u : ℝ) (p : Triple) :=
  supportAt limitRatio b₀ t (evenTable (len p) p.1 p.2.1 p.2.2) +
  supportAt limitRatio b₀ u (oddTable (len p) p.1 p.2.1 p.2.2)

theorem cap_eq (t u : ℝ) (p : Triple) :
    cap t u p = Cubature.gram (line t u p) (moment u p) (lengthScale u p) := by
  by_cases hu : u = 0
  · simp [hu,cap,supportAt,evenTable,Cubature.gram,line,moment,U,H,G,R,tangentH]
  unfold cap supportAt evenTable oddTable Cubature.gram line moment lengthScale U H G R m
  simp only [hu,ite_false]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

def onVertices (v : Vert → Triple) (F : Triple → ℝ) := fun i => F (v i)

theorem AffineData.cap_eq (h : AffineData v) (t u : ℝ)
    {l : Vert → ℝ} (hl : Barycentric l) :
    cap t u (point v l) = value l (onVertices v (line t u))
      (onVertices v (moment u)) (onVertices v (lengthScale u)) := by
  rw [Endpoint.cap_eq,h.line_eq t u l hl,h.moment_eq u l hl,scale_eq v u l hl]
  rfl

structure Active (v : Vert → Triple) (w : Vert → ℝ) : Prop extends AffineData v where
  denominators : ∀ i, safe (v i)
  rounding : ∀ i, W (v i) ≤ w i
  lengths : ∀ i, 0 ≤ len (v i)
  interior : ∃ i, 0 < len (v i)

variable {w : Vert → ℝ}

theorem Active.w_pos (h : Active v w) (i : Vert) : 0 < w i :=
  (W_pos (h.denominators i)).trans_le (h.rounding i)

theorem Active.positive (h : Active v w) {l : Vert → ℝ}
    (hl : Barycentric l) (hp : ∀ i, 0 < l i) : 0 < len (point v l) := by
  obtain ⟨i,hi⟩ := h.interior
  rw [len, point_residual v hl]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hl.nonneg j) (h.lengths j))
    ⟨i,Finset.mem_univ _,mul_pos (hp i) hi⟩

def tangentPlane (v : Vert → Triple) (w : Vert → ℝ) (t u : ℝ) (l : Vert → ℝ) :=
  Cubature.support w (onVertices v (line t u)) (onVertices v (moment u))
    (onVertices v (lengthScale u)) l

theorem Active.dominates (h : Active v w) {t u : ℝ} (hu : 0 ≤ u)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i)
    (hc : meanAt (point v l) ≤ cap t u (point v l)) :
    0 ≤ tangentPlane v w t u l ∧
    orderedCharge (point v l) ≤ ENNReal.ofReal (tangentPlane v w t u l) := by
  have hs := h.positive hl hp
  have hw := safe_point h.denominators hl
  have hw' := (W_pos hw).le
  rw [h.toAffineData.cap_eq t u hl] at hc
  have hm : 0 ≤ meanAt (point v l) := mean_nonneg _ _ _
  have hz : 0 ≤ blend l (onVertices v (lengthScale u)) ∧
      (blend l (onVertices v (lengthScale u)) = 0 → blend l (onVertices v (moment u)) = 0) := by
    unfold onVertices
    rw [← scale_eq v u l hl, ← h.toAffineData.moment_eq u l hl]
    rcases hu.eq_or_lt with he|he
    · simp [← he,lengthScale,H,tangentH,moment]
    have hh : 0 < lengthScale u (point v l) :=
      div_pos (mul_pos a_pos hs) (tangentH_pos limitRatio_ge he)
    exact ⟨hh.le,fun e => (hh.ne' e).elim⟩
  have hb : W (point v l) * meanAt (point v l) ≤ tangentPlane v w t u l :=
    (mul_le_mul_of_nonneg_left hc hw').trans
      (density_support _ _ _ _ _ _ hw' (W_upper h.denominators hl w h.rounding) hz.1 hz.2 (hm.trans hc))
  rw [ordered_eq hw]
  exact ⟨(mul_nonneg hw' hm).trans hb, ENNReal.ofReal_le_ofReal hb⟩

def bound (v : Vert → Triple) (w : Vert → ℝ) (t u : ℝ) :=
  ((∑ i, weights w i) / 20) * cap t u (point v (centroid w))

theorem Active.plane_integral (h : Active v w) (t u : ℝ) :
    Integrable (fun r => tangentPlane v w t u (coord 3 r)) (uniform 3) ∧
    (∫ r, tangentPlane v w t u (coord 3 r) ∂uniform 3) = bound v w t u := by
  have hp (i) : 0 < weights w i :=
    add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  have hq := Finset.sum_pos (s := Finset.univ) (fun i _ => hp i) Finset.univ_nonempty
  rw [bound, h.toAffineData.cap_eq t u (centroid_barycentric h.w_pos), ← centroid_formula _ _ _ _ _ hq.ne']
  exact tetrahedron_moments.support_mean _ _ _ _

def sampleCell (v : Vert → Triple) (r : Shape.Stream) := point v (coord 3 r)

theorem sampleCell_measurable (v : Vert → Triple) : Measurable (sampleCell v) := by
  unfold sampleCell point blend coord
  fun_prop

theorem Active.cell_bound_of_cap (h : Active v w) {t u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ l, Barycentric l → (∀ i, 0 < l i) → meanAt (point v l) ≤ cap t u (point v l)) :
    0 ≤ bound v w t u ∧
    (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal (bound v w t u) := by
  obtain ⟨hi,he⟩ := h.plane_integral t u
  have hd : ∀ᵐ r ∂uniform 3, 0 ≤ tangentPlane v w t u (coord 3 r) ∧
      orderedCharge (sampleCell v r) ≤ ENNReal.ofReal (tangentPlane v w t u (coord 3 r)) := by
    filter_upwards [coord_barycentric 3,uniform_inside 3] with r hr hr'
    exact h.dominates hu hr hr'.1 (hc _ hr hr'.1)
  have hn : 0 ≤ᵐ[uniform 3] (fun r => tangentPlane v w t u (coord 3 r)) := hd.mono fun _ hey => hey.1
  rw [← he, lintegral_map measurable_ordered (sampleCell_measurable v),
    ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ⟨integral_nonneg_of_ae hn, lintegral_mono_ae (hd.mono fun _ hey => hey.2)⟩

theorem Active.cell_bound (h : Active v w) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    0 ≤ bound v w t u ∧
    (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal (bound v w t u) :=
  h.cell_bound_of_cap hu.le fun _ hl hp => mean_bound (h.positive hl hp) ht hu

end SpectralChen.Endpoint
