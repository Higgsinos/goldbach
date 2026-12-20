import SpectralChen.Reflection.GlobalOrderedTrivial

/-! Sum over a parity progression of trivial zeros. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Finset Filter DirichletPoisson
open scoped Topology Classical

variable {a t s A : ℝ} {q : ℕ}

theorem loss_total (ha : 2 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    radial a t + ∑ j ∈ range n, localLoss (a+2*j) t ≤ log (a+1+t)/2 := by
  by_cases h : a < t
  · have hp := show 0 < t by linarith
    refine le_trans (add_le_add le_rfl ?_) (loss_bound ha h)
    unfold localLoss
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hs : ((range n).filter fun j : ℕ => a+2*j < t) ⊆ range ⌊t/2⌋₊ := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      apply mem_range.mpr
      exact Nat.le_floor (by push_cast; linarith : (↑(j+1:ℕ):ℝ) ≤ t/2)
    have hc := card_le_card hs
    rw [card_range] at hc
    have h' := (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity : 0 ≤ t/2))
    refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 1/t^2)).trans_eq ?_
    field_simp
  have he (j : ℕ) : ¬ a + 2*j < t := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  simp only [localLoss,ite_eq_right (he _),sum_const_zero,add_zero,radial]
  have ha0 : 0 < a := by linarith
  have hh := log_le_log (by positivity : 0 < a^2+t^2)
    (by nlinarith : a^2+t^2 ≤ (a+1+t)^2)
  rw [log_pow] at hh
  norm_num at hh
  linarith

theorem smooth_lower (ha : 2 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    log (a+2*n)/2 - log (a+1+t)/2 ≤
      ∑ j ∈ range n, (a+2*j)/((a+2*j)^2+t^2) := by
  have h := sum_le_sum (s:=range n) (fun j _ => radial_step
    (by linarith [Nat.cast_nonneg (α:=ℝ) j] : 2 ≤ a+2*j) ht)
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

theorem harmonic_upper (hA : 0 < A) (n : ℕ) :
    (∑ j ∈ range n, 1/(A+2*j+2)) ≤ (log (A+2*n)-log A)/2 := by
  have hh (j : ℕ) : 1/(A+2*j+2) ≤ (log (A+2*↑(j+1:ℕ))-log (A+2*j))/2 := by
    let x := A+2*j
    have h0 : 0 < x := by unfold x; positivity
    rw [show A+2*↑(j+1:ℕ) = x+2 by unfold x; push_cast; ring]
    have h := log_le_sub_one_of_pos (by positivity : 0 < x/(x+2))
    rw [log_div (by positivity) (by positivity)] at h
    have he : x/(x+2) - 1 = -2/(x+2) := by field_simp; ring
    rw [he] at h
    change 1/(x+2) ≤ (log (x+2)-log x)/2
    rw [show -2/(x+2) = -2*(1/(x+2)) by ring] at h
    linarith
  refine (sum_le_sum (fun j _ => hh j)).trans_eq ?_
  rw [← sum_div,sum_range_sub (fun j : ℕ => log (A+2*j))]
  simp

end SpectralChen.Intervals.Rows.Ordered.Shift
