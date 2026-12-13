import SpectralChen.MellinHigh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform control of the regularized pole and its reciprocal -/
noncomputable section
namespace SpectralChen.Mellin
open Filter Real

lemma eventually_log_power (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ m ≤ x ^ d := by
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) hd).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [h,eventually_gt_atTop 1] with x hx hx'
  simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_pos hx').le m),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) d),one_mul] using hx

lemma pole_eq {u : ℂ} (hu : 0 < u.re) : riemannZeta₁ (1+u) = pole u := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  rw [pole,riemannZeta_eq_inv_sub_mul (by simpa using hn : 1+u ≠ 1),
    add_sub_cancel_left,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

lemma regular_ne {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h : s = 1
  · simp [h]
  have hn := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_eq_inv_sub_mul h] at hn
  exact right_ne_zero_of_mul hn

theorem compact_strip (T : ℝ) : ∃ C : ℝ, ∀ u : ℂ, 0 < u.re → u.re ≤ 1 → |u.im| ≤ T →
    ‖pole u‖ ≤ C ∧ (1+‖u‖)*‖(pole u)⁻¹‖ ≤ C := by
  let S := {u : ℂ | 0 ≤ u.re} ∩ Metric.closedBall (0:ℂ) (1+T)
  have hs : IsCompact S :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_re)
  have hf : Continuous (fun u : ℂ => riemannZeta₁ (1+u)) :=
    differentiable_riemannZeta₁.continuous.comp (continuous_const.add continuous_id)
  have hg : ContinuousOn (fun u : ℂ => (riemannZeta₁ (1+u))⁻¹) S :=
    hf.continuousOn.inv₀ (fun u hu => regular_ne (by simpa using hu.1))
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hg
  refine ⟨max A ((1+(1+T))*B),fun u hu hu' ht => ?_⟩
  have hb : ‖u‖ ≤ 1+T := (Complex.norm_le_abs_re_add_abs_im _).trans
    (by rw [abs_of_pos hu]; exact add_le_add hu' ht)
  have hm : u ∈ S := ⟨hu.le,by simpa [Metric.mem_closedBall] using hb⟩
  rw [← pole_eq hu]
  exact ⟨(hA u hm).trans (le_max_left _ _),
    (mul_le_mul (add_le_add le_rfl hb) (hB u hm) (norm_nonneg _) (by linarith [norm_nonneg u])).trans
      (le_max_right _ _)⟩

theorem regular_strip {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (u : ℂ) (X : ℝ), 0 < u.re → u.re ≤ 1 → 1 ≤ X → |u.im| ≤ X →
      ‖pole u‖ ≤ C * X^d * (1+‖u‖) ∧ (1+‖u‖) * ‖(pole u)⁻¹‖ ≤ C * X^d := by
  have h₁ : ∀ᶠ x : ℝ in atTop, Real.log x^32 ≤ x := by
    simpa using eventually_log_power 32 (by norm_num : (0:ℝ) < 1)
  have h₂ : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x^d := by
    simpa using eventually_log_power 1 hd
  obtain ⟨T,hT⟩ := eventually_atTop.1 (((eventually_ge_atTop (2:ℝ)).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100))).and
      (h₁.and (h₂.and (eventually_log_power 26 hd))))
  obtain ⟨A,hA⟩ := compact_strip T
  let C := max 10 A
  have hC : 10 ≤ C := le_max_left _ _
  refine ⟨C,by linarith,fun u X hu hu' hX hi => ?_⟩
  have hx := Real.one_le_rpow hX hd.le
  have hc : C ≤ C * X^d := le_mul_of_one_le_right (by linarith) hx
  have hcx : 0 ≤ C * X^d := by linarith
  rcases le_total |u.im| T with ht|ht
  · obtain ⟨h₁',h₂'⟩ := hA u hu hu' ht
    have ha := (show A ≤ C from le_max_right _ _).trans hc
    exact ⟨h₁'.trans (ha.trans (le_mul_of_one_le_right hcx (by simp))),h₂'.trans ha⟩
  obtain ⟨⟨hy,hq⟩,hy',hlog,hl⟩ := hT _ ht
  have hxi := Real.rpow_le_rpow (abs_nonneg _) hi hd.le
  have hs : 1 < (1+u).re := by simpa using hu
  have hr : (1+u).re ≤ 2 := by rw [Complex.add_re,Complex.one_re]; linarith
  have hm : (1+u).im = u.im := by simp
  have hub := high_upper hs (by linarith) (by rwa [hm]) (by rw [hm]; linarith)
  have hlb := high_lower hs hr (by rwa [hm]) (by rwa [hm]) (by rwa [hm])
  rw [hm] at hub hlb
  constructor
  · rw [pole,norm_mul,mul_comm]
    apply mul_le_mul _ (by linarith) (norm_nonneg _) hcx
    exact hub.trans (mul_le_mul hC (hlog.trans hxi) (by linarith) (by linarith))
  · have hz : ‖riemannZeta (1+u)‖⁻¹ ≤ X^d := by
      have hn : 0 < Real.log |u.im| := by linarith
      apply le_trans _ (hl.trans hxi)
      rw [one_div] at hlb
      exact inv_le_of_inv_le₀ (by positivity) hlb
    have hu₁ : 1 ≤ ‖u‖ := by linarith [Complex.abs_im_le_norm u]
    have hu₂ : 0 < ‖u‖ := by linarith
    rw [pole,norm_inv,norm_mul,mul_inv,← mul_assoc]
    apply mul_le_mul _ hz (by positivity) (by linarith)
    rw [← div_eq_mul_inv,div_le_iff₀ hu₂]
    nlinarith

end SpectralChen.Mellin
