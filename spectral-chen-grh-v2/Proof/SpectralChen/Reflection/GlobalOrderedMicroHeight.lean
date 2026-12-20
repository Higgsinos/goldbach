import SpectralChen.Reflection.GlobalOrderedHeight
/-! Poisson mass with the real part of the translated line down to 1.83. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real Finset Filter DirichletPoisson SmoothingLimit
open scoped Topology Classical
open Shift
variable {a t s A : ℝ} {q : ℕ}
theorem radial_step {x t : ℝ} (hx : 1.83 ≤ x) (ht : 0 ≤ t) :
    radial (x+2) t - radial x t ≤ x/(x^2+t^2) + localLoss x t := by
  have hx0 : 0 < x := by linarith
  let D := x^2+t^2
  let r := ((x+2)^2+t^2)/D
  have hD : 0 < D := by unfold D; positivity
  have hr : 1 ≤ r := (one_le_div hD).mpr (by unfold D; linarith)
  have he : radial (x+2) t - radial x t = log r / 4 := by
    unfold radial r D
    rw [log_div (by positivity) (by positivity)]
    ring
  have er : r-1 = 4*(x+1)/D := by unfold r D; field_simp; ring
  rw [he,localLoss]
  split
  · rename_i h
    have h₁ := log_le_sub_one_of_pos (by linarith : 0 < r)
    rw [er] at h₁
    have ht' := hx0.trans h
    have h₂ : 1/D ≤ 1/t^2 := one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))
    change log r / 4 ≤ x / D + _
    linarith [show 4*(x+1)/D = 4*(x/D + 1/D) by ring]
  rename_i h
  have htx : t^2 ≤ x^2 := pow_le_pow_left₀ ht (not_lt.mp h) _
  have h₁ : x+1 ≤ √r*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ r)]
    unfold r D
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left htx (by positivity : 0 ≤ 2*x+1),sq_nonneg x]
  have h₂ := log_sinh hr
  rw [er] at h₂
  rw [add_zero]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √r)
  change log r / 4 * √r ≤ x/D * √r
  have h₃ := div_le_div_of_nonneg_right h₁ hD.le
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem loss_bound {a t : ℝ} (ha : 1.83 ≤ a) (ht : a < t) :
    radial a t + 1/(1.83*t) ≤ log (a+1.5+t)/2 := by
  let r := (a+1.5+t)^2/(a^2+t^2)
  have ha0 : 0 < a := by linarith
  have ht0 := ha0.trans ht
  have hr : 1 ≤ r := (one_le_div (by positivity : 0 < a^2+t^2)).mpr (by nlinarith)
  have hl : 4/(1.83*t) ≤ 2*(r-1)/(r+1) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 1.83*t) (by linarith : 0 < r+1)]
    unfold r
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg t),show 0 ≤ a*t by positivity,
      show a^2 ≤ t^2 by nlinarith,show 6*a + 1.8825*t + 4.5 ≤ 4.1878*t^2 + 1.49*a*t by nlinarith [mul_le_mul_of_nonneg_right ha ht0.le],ht0]
  have h := hl.trans (log_lower hr)
  unfold r at h
  rw [log_div (by positivity) (by positivity),log_pow] at h
  norm_num at h
  unfold radial
  rw [show 1/(1.83*t) = (4/(1.83*t))/4 by ring]
  linarith

theorem loss_total (ha : 1.83 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    radial a t + ∑ j ∈ range n, localLoss (a+2*j) t ≤ log (a+1.5+t)/2 := by
  by_cases h : a < t
  · have hp := show 0 < t by linarith
    refine le_trans (add_le_add le_rfl ?_) (loss_bound ha h)
    unfold localLoss
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hs : ((range n).filter fun j : ℕ => a+2*j < t) ⊆ range ⌊t/1.83⌋₊ := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      apply mem_range.mpr
      exact Nat.le_floor (by push_cast; rw [le_div_iff₀ (by norm_num)]; linarith [Nat.cast_nonneg (α:=ℝ) j] : (↑(j+1:ℕ):ℝ) ≤ t/1.83)
    have hc := card_le_card hs
    rw [card_range] at hc
    have h' := (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity : 0 ≤ t/1.83))
    refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 1/t^2)).trans_eq ?_
    field_simp
  have he (j : ℕ) : ¬ a + 2*j < t := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  simp only [localLoss,ite_eq_right (he _),sum_const_zero,add_zero,radial]
  have ha0 : 0 < a := by linarith
  have hh := log_le_log (by positivity : 0 < a^2+t^2)
    (by nlinarith : a^2+t^2 ≤ (a+1.5+t)^2)
  rw [log_pow] at hh
  norm_num at hh
  linarith

theorem smooth_lower (ha : 1.83 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    log (a+2*n)/2 - log (a+1.5+t)/2 ≤
      ∑ j ∈ range n, (a+2*j)/((a+2*j)^2+t^2) := by
  have h := sum_le_sum (s:=range n) (fun j _ => radial_step
    (by linarith [Nat.cast_nonneg (α:=ℝ) j] : 1.83 ≤ a+2*j) ht)
  have h' : ∀ j : ℕ, a+2*j+2 = a+2*(↑(j+1:ℕ):ℝ) := by intro j; push_cast; ring
  simp_rw [h'] at h
  rw [sum_range_sub (fun j : ℕ => radial (a+2*j) t),Nat.cast_zero,mul_zero,
    add_zero,sum_add_distrib] at h
  have ha0 : 0 < a := by linarith
  have hh := log_le_log (show 0 < (a+2*n)^2 by positivity)
    (le_add_of_nonneg_right (sq_nonneg t))
  rw [log_pow] at hh
  norm_num at hh
  have he := loss_total ha ht n
  unfold radial at h he
  linarith only [h,he,hh]

theorem correction (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (hs : 1.83 ≤ s)
    (hA : s ≤ A) (t : ℝ) :
    log A / 2 - log (s+2.5+|t|)/2 ≤ ∑' j, (trivialTerm χ s (A+2) t j).re := by
  have hs0 : 0 < s := by linarith
  have hA0 : 0 < A := by linarith
  have hκ : 0 ≤ parity χ ∧ parity χ ≤ 1 := by unfold parity; split <;> norm_num
  let a := s+parity χ
  have ha : 1.83 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  have ht' : Summable (fun j => (trivialTerm χ s (A+2) t j).re) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      (trivial_sum χ (by linarith : 1 < s) (by linarith : s ≤ A+2) t)
  have ht := ht'.hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun n : ℕ => (A-a)/(a+2*n)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => a+2*n) atTop atTop :=
      tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop htop
  have bound (n : ℕ) : log A/2 - log (s+2.5+|t|)/2 ≤
      (∑ j ∈ range n, (trivialTerm χ s (A+2) t j).re) + (A-a)/(a+2*n)/2 := by
    have h₀ := smooth_lower ha (abs_nonneg t) n
    have h₁ := harmonic_upper hA0 n
    have h₂ := sum_le_sum (s:=range n) (fun j _ => trivial_lower (s:=s) hq χ hA0 t j)
    rw [sum_sub_distrib] at h₂
    have h₃ := log_le_log (by positivity : 0 < a+1.5+|t|)
      (show a+1.5+|t| ≤ s+2.5+|t| by unfold a; linarith)
    have h₄ := log_le_sub_one_of_pos (by positivity : 0 < (A+2*n)/(a+2*n))
    rw [log_div (by positivity) (by positivity),show (A+2*n)/(a+2*n)-1 = (A-a)/(a+2*n)
      by field_simp; ring] at h₄
    change (∑ j ∈ range n, (a+2*j)/((a+2*j)^2+|t|^2)) - _ ≤ _ at h₂
    linarith only [h₀,h₁,h₂,h₃,h₄]
  simpa using ge_of_tendsto (ht.add (hlim.div_const 2)) (Eventually.of_forall bound)

variable [NeZero q] {χ : DirichletCharacter ℂ q}
theorem mass_bound (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh)
    {s : ℝ} (hs : 1.83 ≤ s) (t : ℝ) :
    mass χ (s-1/2) t ≤ (log q-log (2*π))/2 + log (s+2.5+|t|)/2 + ‖euler χ s t‖ := by
  have he := Complex.continuous_re.continuousAt.tendsto.comp (euler_limit χ t)
  have hm := (center_limit hp t).add he
  change Tendsto _ _ (𝓝 ((log q-log (2*π))/2 + (0:ℂ).re)) at hm
  rw [Complex.zero_re,add_zero] at hm
  apply ge_of_tendsto ((hm.add_const (log (s+2.5+|t|)/2)).add_const ‖euler χ s t‖)
  filter_upwards [eventually_ge_atTop s] with A hA
  have h := mass_difference hq hp grh (by linarith : 1<s) (by linarith : s ≤ A+2) t
  simp only [Function.comp_apply]
  linarith only [h,correction hq χ hs hA t,mass_compare hp (by linarith : 1≤A) t,
    (neg_le_abs _).trans (Complex.abs_re_le_norm (euler χ s t))]


end SpectralChen.Intervals.Rows.Ordered.Micro
