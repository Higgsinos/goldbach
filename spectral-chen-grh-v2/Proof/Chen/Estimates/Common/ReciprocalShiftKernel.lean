import Chen.Estimates.Common.ReciprocalFinite

/-! A tangent of the logarithmic kernel, and a polynomial minorant
of the truncated log displacement in (T16). -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1200000
variable {A x y t v : ℝ}

def slope (A t : ℝ) := (2/(A+t)-K A t)/(2*A+t)
def k (v : ℝ) := max (v-0.7) (8*v/15)
def coeff (v : ℝ) := min 1 (2*v/3)
def minor (y : ℝ) := Cell.correction y - 0.675*y^8

lemma K_zero (A : ℝ) : K A 0 = 0 := by simp [K]

lemma K_pos (hA : 0 < A) (v : ℝ) : 0 ≤ K A v := by
  unfold K
  split
  · rename_i hv
    have := log_nonneg (show 1 ≤ 1+v/A from le_add_of_nonneg_right (by positivity))
    positivity
  exact le_rfl

lemma slope_pos (hA : 0 < A) (ht : 0 ≤ t) (ht' : t ≤ A) : 0 ≤ slope A t := by
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 1+t/A)
  have hl' : log (1+t/A) ≤ 1 := by linarith only [hl,(div_le_one hA).mpr ht']
  unfold slope
  apply div_nonneg _ (by positivity)
  rw [sub_nonneg,K,ite_eq_left ht]
  exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)

lemma tangent (hA : 0 < A) (ht : 0 ≤ t) (ht' : t ≤ A) (hy : 0 ≤ y) :
    K A y ≤ K A t + slope A t * (y-t) := by
  have hs := slope_pos hA ht ht'
  have hd : slope A t * (2*A+t) = 2/(A+t)-K A t := by
    rw [slope,div_mul_cancel₀ _ (by positivity)]
  have he : K A t * (2*A+t) = 2 * log (1+t/A) := by
    rw [K,ite_eq_left ht,div_mul_cancel₀ _ (by positivity)]
  have hl := log_le_sub_one_of_pos (show 0 < (1+y/A)/(1+t/A) by positivity)
  rw [log_div (by positivity) (by positivity),
    show (1+y/A)/(1+t/A)-1 = (2/(A+t))*(y-t)/2 by field_simp; ring] at hl
  rw [K,ite_eq_left hy,div_le_iff₀ (by positivity : 0 < 2*A+y)]
  linarith only [hl,he,congrArg (fun z => z*(y-t)) hd,mul_nonneg hs (sq_nonneg (y-t))]

lemma K_mono (hA : 0 < A) (hy : 0 ≤ y) (hyt : y ≤ t) (ht : t ≤ A) :
    K A y ≤ K A t := by
  have ht' := hy.trans hyt
  apply (tangent hA ht' ht hy).trans
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (slope_pos hA ht' ht)
    (sub_nonpos.mpr hyt))

lemma k_bounds (hv : 0 ≤ v) : 0 ≤ k v ∧ k v ≤ v := by
  refine ⟨le_trans (by positivity) (le_max_right _ _),max_le ?_ ?_⟩ <;> linarith

lemma k_mono (h : y ≤ t) : k y ≤ k t := by unfold k; gcongr

lemma coeff_bounds (hv : 0 ≤ v) : 0 ≤ coeff v ∧ coeff v ≤ 1 ∧ coeff v * (3/2) ≤ v := by
  refine ⟨le_min zero_le_one (by positivity),min_le_left _ _,?_⟩
  linarith only [show coeff v ≤ 2*v/3 from min_le_right _ _]

lemma k_eq (v : ℝ) : k v = v - 0.7 * coeff v := by
  unfold k coeff
  rcases le_total 1 (2*v/3) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith)]; ring
  · rw [min_eq_right h,max_eq_right (by linarith)]; ring

lemma minor_range (hy : 0 ≤ y) (hy' : y ≤ 1) : 0 ≤ minor y ∧ minor y ≤ 3/2 := by
  have h₂ := pow_le_pow_of_le_one hy hy' (show 2 ≤ 3 by decide)
  have h₃ := pow_le_pow_of_le_one hy hy' (show 2 ≤ 4 by decide)
  unfold minor Cell.correction
  constructor
  · linarith only [hy,pow_le_pow_of_le_one hy hy' (show 1 ≤ 8 by decide),
      sq_nonneg y,pow_nonneg hy 3,pow_nonneg hy 4]
  · have h : 0 ≤ (y^2-0.92^2)^2*(y^4+2*0.92^2*y^2+3*0.92^4) := by positivity
    linarith only [h₂,h₃,sq_nonneg (y-0.92),h,pow_nonneg hy 8]

lemma argument_bound (hv : 0 ≤ v) (hx : 0 < x) (hx' : x ≤ 1) :
    max 0 (v+log x) ≤ v - coeff v * minor (1-x) := by
  obtain ⟨hc,hc',hc₁⟩ := coeff_bounds hv
  obtain ⟨hp,hp'⟩ := minor_range (sub_nonneg.mpr hx') (sub_le_self _ hx.le)
  apply max_le
  · rw [sub_nonneg]
    exact (mul_le_mul_of_nonneg_left hp' hc).trans hc₁
  · have hh := Cell.log_four (sub_nonneg.mpr hx') (by linarith : 1-x < 1)
    rw [sub_sub_cancel] at hh
    have hf : minor (1-x) ≤ Cell.correction (1-x) :=
      sub_le_self _ (by positivity)
    linarith only [hh,hf,mul_le_of_le_one_left hp hc']

end SignedReflection.Reciprocal.Window
