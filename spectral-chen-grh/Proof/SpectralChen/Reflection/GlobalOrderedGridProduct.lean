import SpectralChen.Reflection.GlobalOrderedGridTail
import SpectralChen.Reflection.GlobalOrderedGridProductData


/-! Lower product bound in the full S09 range. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
  SignedReflection.Reciprocal.Clock SpectralChen.Intervals.Rows

theorem small_lower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ 18999) :
    0.0752 ≤ W s := by
  obtain ⟨ds,h⟩ := small_certificate
  have he := Product.sound ds (Nat.odd_iff.mpr (by decide : 18999%2=1))
    (by decide : 0 < 752000000) h s hs
  push_cast at he
  linarith only [he]

theorem large_lower (g : GRH) {v : ℝ} (hv : 9.875 ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 18999 < p ∧ (p:ℝ) ≤ exp v) :
    0.9978*base ≤ v*W s := by
  have hb := base_pos
  have hv' : 0 < v := by linarith
  have h₁ := cap g le_rfl (show base ≤ v by linarith [base_bounds.2]) s (by
    rw [base,exp_log (by norm_num)]
    exact fun p hp => ⟨(hs p hp).1,by exact_mod_cast (hs p hp).2.1,(hs p hp).2.2⟩)
  have h₂ : (18999:ℝ) ≤ exp v := (log_le_iff_le_exp (by norm_num)).mp
    (by change base ≤ v; linarith [base_bounds.2])
  have ht := double_tail (by norm_num : (2:ℝ)<18999) h₂ s (fun p hp =>
    ⟨by exact_mod_cast (hs p hp).2.1.le,(hs p hp).2.2⟩)
  rw [sum_sub_distrib] at ht
  have h₃ : ∀ p ∈ s, 3 ≤ p := fun p hp => by have := (hs p hp).2.1; omega
  have h₄ : exp (-0.0022)*base ≤ v*W s := by
    apply (log_le_log_iff (by positivity) (mul_pos hv' (W_pos h₃))).mp
    rw [log_mul (exp_pos _).ne' hb.ne',log_exp,log_mul hv'.ne' (W_pos h₃).ne']
    linarith only [ht,h₁,log_W s h₃,show 0 ≤ 1/exp v by positivity,
      show 0 ≤ 1/(exp v-1) by apply div_nonneg zero_le_one; linarith]
  exact (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp (-0.0022)] : 0.9978 ≤ exp (-0.0022)) hb.le).trans h₄

theorem W_lower (g : GRH) {v : ℝ} (hv : 9.875 ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp v) :
    0.738 ≤ v * W s := by
  let a := s.filter (fun p => p ≤ 18999)
  let b := s.filter (fun p => ¬p ≤ 18999)
  have h₁ := small_lower a (fun p hp => by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,(hs p h).2.1,h'⟩)
  have h₂ := large_lower g hv b (fun p hp => by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,by omega,(hs p h).2.2⟩)
  have he : W a * W b = W s := prod_filter_mul_prod_filter_not _ _ _
  rw [← he]
  have h₃ := mul_le_mul h₁ h₂ (by linarith only [base_bounds.1]) (by linarith only [h₁])
  linarith only [h₃,base_bounds.1]

theorem V_lower (g : GRH) {v : ℝ} (hv : 9.875 ≤ v) (N : ℕ) :
    0.738 / v ≤ V N (exp v) := by
  rw [div_le_iff₀ (by linarith : 0 < v),mul_comm]
  unfold V
  apply W_lower g hv
  intro p hp
  obtain ⟨h,h₁,h₂,-⟩ := mem_filter.mp hp
  exact ⟨h₁,h₂,(Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h))).trans
    (Nat.floor_le (exp_pos _).le)⟩

end SpectralChen.Intervals.Rows.Ordered.Grid
