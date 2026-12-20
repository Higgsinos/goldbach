import Chen.Estimates.Common.ReciprocalClockTail
import Chen.Estimates.Common.ReciprocalClockSmall

/-! A relative prime clock. The scale is normalized by the final product,
so the only absolute computation needed is the small finite prefix. -/
noncomputable section
namespace SignedReflection.Reciprocal.Clock
open Targets Finset Real

variable {u v : ℝ}

lemma log_factor (p : ℕ) (hp : 3 ≤ p) :
    -1/((p:ℝ)-2) ≤ log (1-1/((p:ℝ)-1)) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : (0:ℝ) < p-2 := by linarith
  have h₁ : (0:ℝ) < p-1 := by linarith
  have he : 1-1/((p:ℝ)-1) = (p-2)/((p:ℝ)-1) := by field_simp; ring
  rw [he,log_div h₀.ne' h₁.ne']
  have hl := log_le_sub_one_of_pos (div_pos h₁ h₀)
  rw [log_div h₁.ne' h₀.ne',show ((p:ℝ)-1)/(p-2) = 1 + 1/(p-2) by field_simp; ring] at hl
  rw [neg_div]
  linarith only [hl]

lemma log_W (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p) :
    -(∑ p ∈ s, 1/((p:ℝ)-2)) ≤ log (W s) := by
  have he : ∀ p ∈ s, 1-1/((p:ℝ)-1) ≠ 0 := by
    intro p hp
    have h : (3:ℝ) ≤ p := by exact_mod_cast hs p hp
    exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))).ne'
  rw [W,log_prod he,← sum_neg_distrib]
  exact sum_le_sum fun p hp => by rw [← neg_div]; exact log_factor p (hs p hp)

theorem ratio (g : GRH) (hu : start ≤ u) (huv : u ≤ v) (hv : 200 ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    0.99583 * u ≤ v * W s := by
  have h₁ := clock_sum g hu huv hv s hs
  have h₃ : ∀ p ∈ s, 3 ≤ p := fun p hp => by
    exact_mod_cast (show (3:ℝ) ≤ p by linarith only [(hs p hp).2.1,lo_exp hu])
  have h₂ := log_W s h₃
  have hu₀ : 0 < u := by linarith only [start_bounds.1,hu]
  have hv₀ : 0 < v := by linarith only [hv]
  rw [log_div hv₀.ne' hu₀.ne'] at h₁
  have he : exp (-0.00417) * u ≤ v * W s := by
    apply (log_le_log_iff (by positivity) (mul_pos hv₀ (W_pos h₃))).mp
    rw [log_mul (exp_pos _).ne' hu₀.ne',log_exp,log_mul hv₀.ne' (W_pos h₃).ne']
    linarith only [h₁,h₂]
  exact (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp (-0.00417)] : 0.99583 ≤ exp (-0.00417)) hu₀.le).trans he

theorem bound (g : GRH) (hv : 200 ≤ v)
    {t : ℕ} (ht : t = 19 ∨ t.Prime ∧ 21 ≤ t) (htv : log t ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ (p:ℝ) ≤ exp v) :
    weight t < 1.005 * v * W s := by
  by_cases e : t ≤ 16383
  · let a := s.filter (fun p => p ≤ 16383)
    let b := s.filter (fun p => ¬ p ≤ 16383)
    have hsmall : ∀ p ∈ a, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ p ≤ 16383 := by
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
      exact ⟨(hs p hp₁).1,(hs p hp₁).2.1,(hs p hp₁).2.2.1,hp₂⟩
    have hlarge : ∀ p ∈ b, Nat.Prime p ∧ exp start ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v := by
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
      rw [start,exp_log (by norm_num)]
      exact ⟨(hs p hp₁).1,by exact_mod_cast (show 16384 ≤ p by omega),(hs p hp₁).2.2.2⟩
    have hratio := ratio g le_rfl (by linarith only [start_bounds.2,hv]) hv b hlarge
    have hpos : 0 < W a := W_pos fun p hp => by have := (hsmall p hp).2.1; omega
    have hscale : 9.7115 < 1.005 * v * W b := by linarith only [hratio,start_bounds.1]
    have he : W a * W b = W s := prod_filter_mul_prod_filter_not _ _ _
    rw [← he]
    linarith only [small_clock ht e a hsmall,mul_lt_mul_of_pos_right hscale hpos]
  have h₀ : (16384:ℝ) ≤ t := by exact_mod_cast (show 16384 ≤ t by omega)
  have h₁ : start ≤ log t := log_le_log (by norm_num) h₀
  have h₂ := ratio g h₁ htv hv s (by
    intro p hp
    rw [exp_log (by linarith : 0 < (t:ℝ))]
    exact ⟨(hs p hp).1,Nat.cast_le.mpr (hs p hp).2.2.1,(hs p hp).2.2.2⟩)
  rw [weight,ite_eq_right (by omega : t ≠ 19)]
  linarith only [h₂,h₁,start_bounds.1]

#print axioms bound
end SignedReflection.Reciprocal.Clock
