import SpectralChen.CubatureMatrix

/-!
# Vanishing diagonals on a cell

The affine supporting plane is nonnegative on the vertices. A zero value at
a positive barycentric combination makes the plane identically zero. This
also handles vertices on the zero-residual face.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature

theorem gram_vanish {L M s c : Vert → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hm : ∀ i, s i = 0 → M i = 0)
    (hn : ∀ i, 0 ≤ gram (L i) (M i) (s i))
    (hc : ∀ i, 0 < c i) (hz : value c L M s = 0)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : 0 < blend l s) :
    value l L M s = 0 := by
  let k := blend c M / blend c s
  let P := fun i => plane k (L i) (M i) (s i)
  have hP (i) : 0 ≤ P i := (hn i).trans (gram_le_plane _ _ _ _ (hs i) (hm i))
  have he : blend c P = 0 := by
    unfold P k
    rw [blend_plane, plane_exact]
    exact hz
  have he' (i) : P i = 0 := by
    by_contra h
    have hpos : 0 < blend c P := Finset.sum_pos'
      (fun j _ => mul_nonneg (hc j).le (hP j))
      ⟨i,Finset.mem_univ _,mul_pos (hc i) ((hP i).lt_of_ne (Ne.symm h))⟩
    exact hpos.ne' he
  have hu : plane k (blend l L) (blend l M) (blend l s) = 0 := by
    rw [← blend_plane]
    change blend l P = 0
    simp [blend,he']
  exact le_antisymm ((gram_le_plane _ _ _ _ hp.le (fun e => (hp.ne' e).elim)).trans_eq hu)
    ((Finset.sum_nonneg (fun i _ => mul_nonneg (hl.nonneg i) (hn i))).trans
      (concave_gram hl.nonneg L M s hs hm))

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Shape Wave Cubature

inductive Part
  | full
  | even
  | odd

def Part.region : Part → Set Sample
  | .full => {w : Sample | 1 ≤ w.1}
  | .even => negativeParity
  | .odd => positiveTail

def Part.localMean (j : Part) (p : Triple) :=
  ∫ w in j.region, fiberCharge limitRatio b₀ (len p) p.1 p.2.1 p.2.2 w ∂law

def Part.quad (t : ℝ) : Part → Triple → ℝ
  | .full => G t t
  | .even => fun p => (G t t p - R t t p)/2
  | .odd => fun p => (G t t p + R t t p)/2

def Part.avg (t : ℝ) : Part → Triple → ℝ
  | .full => m t
  | .even => fun _ => 0
  | .odd => m t

def Part.diag (j : Part) (t : ℝ) (p : Triple) :=
  Cubature.gram (j.quad t p) (j.avg t p) (len p)

theorem Part.diag_integral (j : Part) (t : ℝ) {p : Triple} (hs : 0 < len p) :
    (∫ w in j.region, conditioned (len p) p.1 p.2.1 p.2.2 t w ^ 2 ∂law) = j.diag t p / a := by
  have he (w : Sample) : conditioned (len p) p.1 p.2.1 p.2.2 t w ^ 2 =
      markedProduct (len p) p.1 p.2.1 p.2.2 a t t w := by
    rw [conditioned,div_pow,Real.sq_sqrt a_pos.le, sq,markedProduct]
  simp_rw [he]
  cases j with
  | full =>
    rw [region, show {w : Sample | 1 ≤ w.1} = {w : Sample | w.1 ≠ 0}
      by ext w; exact Nat.one_le_iff_ne_zero, three_covariance hs]
    simp only [diag,quad,avg,G,m,Cubature.gram,sq]
  | even =>
    rw [region,three_even hs]
    simp only [diag,quad,avg,G,R,Cubature.gram,div_eq_mul_inv,mul_inv_rev]
    ring
  | odd =>
    rw [region,three_odd hs]
    simp only [diag,quad,avg,G,R,m,Cubature.gram,div_eq_mul_inv,mul_inv_rev]
    ring

theorem Part.boundary (j : Part) (t : ℝ) {p : Triple} (hs : len p = 0) :
    j.avg t p = 0 ∧ j.diag t p = 0 := by
  have hz (k : Mask) : cut 0 p.1 p.2.1 p.2.2 t k = 0 :=
    min_eq_left (le_max_right _ _)
  cases j <;> simp [diag,quad,avg,Cubature.gram,G,R,m,hs,massTable,gramTable,reverseTable,hz]

theorem Part.nonneg (j : Part) (t : ℝ) {p : Triple} (hs : 0 ≤ len p) :
    0 ≤ j.diag t p := by
  rcases hs.eq_or_lt with h|h
  · exact (j.boundary t h.symm).2.ge
  have he := j.diag_integral t h
  have hp : 0 ≤ j.diag t p / a := he ▸ integral_nonneg (fun _ => sq_nonneg _)
  simpa only [zero_mul] using (le_div_iff₀ a_pos).mp hp

theorem Part.mean_zero (j : Part) {p : Triple} (hs : 0 < len p) {t : ℝ}
    (ht : t = a ∨ t = b₀) (hz : j.diag t p = 0) : j.localMean p = 0 := by
  have he := j.diag_integral t hs
  rw [hz, zero_div] at he
  have hm := conditioned_mem hs p.1 p.2.1 p.2.2 t
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hn : (fun w => conditioned (len p) p.1 p.2.1 p.2.2 t w ^ 2) =ᵐ[law.restrict j.region] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi.integrableOn).mp he
  apply integral_eq_zero_of_ae
  filter_upwards [hn] with w hw
  have hx : conditioned (len p) p.1 p.2.1 p.2.2 t w = 0 := sq_eq_zero_iff.mp hw
  rcases ht with rfl|rfl <;> simp [fiberCharge,hx,charge,penalty,response]

variable {v : Vert → Triple}

theorem Part.affine (j : Part) {t : ℝ} (ht : t = a ∨ t = b₀) (h : AffineData v) :
    linearOn v (j.quad t) ∧ linearOn v (j.avg t) := by
  have hg : linearOn v (G t t) := by rcases ht with rfl|rfl; exact h.Gaa; exact h.Gbb
  have hr : linearOn v (R t t) := by rcases ht with rfl|rfl; exact h.Raa; exact h.Rbb
  have hm : linearOn v (m t) := by rcases ht with rfl|rfl; exact h.ma; exact h.mb
  cases j with
  | full => exact ⟨hg,hm⟩
  | even => exact ⟨(hg.sub hr).divide 2,fun _ hl => (blend_const hl 0).symm⟩
  | odd => exact ⟨(hg.add hr).divide 2,hm⟩

def Part.Vanish (j : Part) (v : Vert → Triple) (c : Vert → ℝ) :=
  ∃ t, (t = a ∨ t = b₀) ∧ j.diag t (point v c) = 0

theorem Part.Vanish.propagate {j : Part} {c : Vert → ℝ} (hz : j.Vanish v c)
    (hc : Barycentric c) (hp : ∀ i, 0 < c i) (h : AffineData v)
    (hv : ∀ i, 0 ≤ len (v i)) {l : Vert → ℝ} (hl : Barycentric l)
    (hs : 0 < len (point v l)) : j.localMean (point v l) = 0 := by
  obtain ⟨t,ht,he⟩ := hz
  obtain ⟨hg,hm⟩ := j.affine ht h
  have hr : linearOn v len := fun _ hh => point_residual v hh
  apply j.mean_zero hs ht
  rw [diag,hg l hl,hm l hl,hr l hl]
  rw [diag,hg c hc,hm c hc,hr c hc] at he
  rw [hr l hl] at hs
  exact gram_vanish hv (fun _ hy => (j.boundary t hy).1)
    (fun i => j.nonneg t (hv i)) hp he hl hs

theorem ordered_zero {p : Triple} (h : Part.localMean .full p = 0) :
    orderedCharge p = 0 := by
  change meanAt p = 0 at h
  rw [orderedCharge, ← sum_order]
  apply Finset.sum_eq_zero
  intro k _
  change ENNReal.ofReal (density (order k p) * meanAt (order k p)) = 0
  rw [mean_order,h,mul_zero,ENNReal.ofReal_zero]

def center : Vert → ℝ := fun _ => 1 / 4

theorem center_coords : Barycentric center := by
  exact ⟨fun i => by norm_num [center],by norm_num [center,Vert]⟩

/-- This case never requires evaluating an infinite density at a vertex. -/
theorem skip_cell (hz : Part.Vanish .full v center) (h : AffineData v)
    (hv : ∀ i, 0 ≤ len (v i)) (hp : ∃ i, 0 < len (v i)) :
    (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) = 0 := by
  rw [lintegral_map measurable_ordered (sampleCell_measurable v)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [coord_barycentric 3,uniform_inside 3] with r hr hr'
  apply ordered_zero
  apply hz.propagate center_coords (fun _ => by norm_num [center]) h hv hr
  obtain ⟨i,hi⟩ := hp
  rw [len, point_residual v hr]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr.nonneg j) (hv j))
    ⟨i,Finset.mem_univ _,mul_pos (hr'.1 i) hi⟩


/-- In a parity discarded by the zero-diagonal test we use zero as a
sentinel. Its support value is definitionally evaluated by total division,
and the contribution is independently proved to vanish. -/
def Selected (j : Part) (v : Vert → Triple) (w : Vert → ℝ) (t : ℝ) :=
  0 < t ∨ (t = 0 ∧ j.Vanish v (centroid w))

variable {w : Vert → ℝ}

theorem Selected.nonneg {j : Part} {t : ℝ} (h : Selected j v w t) : 0 ≤ t :=
  h.elim (fun ht => ht.le) (fun ht => ht.1.ge)

theorem Active.center_pos (h : Active v w) (i : Vert) :
    0 < centroid w i := by
  have hp (i) : 0 < weights w i :=
    add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  exact div_pos (hp i) (Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty)

theorem Active.selected_bound (h : Active v w) {t u : ℝ}
    (ht : Selected .even v w t) (hu : Selected .odd v w u) :
    0 ≤ bound v w t u ∧
    (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal (bound v w t u) := by
  apply h.cell_bound_of_cap hu.nonneg
  intro l hl hp
  let p := point v l
  have hs : 0 < len p := h.positive hl hp
  have hz {j : Part} (he : j.Vanish v (centroid w)) : j.localMean p = 0 :=
    he.propagate (centroid_barycentric h.w_pos) h.center_pos h.toAffineData h.lengths hl hs
  have he : meanAt p = Part.localMean .even p + Part.localMean .odd p :=
    fiber_split (fiberCharge_integrable b₀ limitRatio_ge hs p.1 p.2.1 p.2.2)
  change meanAt p ≤ cap t u p
  rw [he,cap]
  apply add_le_add
  · rcases ht with ht|⟨rfl,ht⟩
    · exact tangent_average_at b₀ limitRatio_ge hs ht _ _ (three_even hs _ _ _ a)
    · simp [hz ht,supportAt,tangentH]
  · rcases hu with hu|⟨rfl,hu⟩
    · exact tangent_average_at b₀ limitRatio_ge hs hu _ _ (three_odd hs _ _ _ a)
    · simp [hz hu,supportAt,tangentH]

end SpectralChen.Endpoint
