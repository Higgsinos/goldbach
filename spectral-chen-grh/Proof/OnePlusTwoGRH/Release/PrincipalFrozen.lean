import Mathlib
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import OnePlusTwoGRH.Release.IndependentAnalytic
import OnePlusTwoGRH.Release.PrincipalQuadratic

/-!
Principal quadratic estimate and its release interface.

`rh_of_zeta_half_plane` adapts
`lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean` from
`CGandGameEngineLearner/goldbach-proofs`, revision
`e06d8c0c836700282de992d9e02bc9a7bd2a370a`. Its reflection argument
comes from `RHPrimeError/Converse.lean`, revision `c55887da`.
This file renames the private lemma `schoenfeldRH_of_halfPlane` to
`rh_of_zeta_half_plane` in `OnePlusTwoGRH.Release.Independent`
and applies it to the principal quadratic estimate.

Copyright 2026 Andrew V. Sutherland.
Copyright (c) 2024 James Sundstrom. All rights reserved.
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Licensed under the Apache License, Version 2.0. See LICENSE in this repository.
-/

namespace PrimitiveQuadratic
open MeasureTheory
open scoped BigOperators

noncomputable def primitive_quad_weight (x : ℝ) (n : ℕ) : ℝ :=
  (n / x) * (1 - n / x)

noncomputable def primitive_quad_zeta (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * primitive_quad_weight x n

noncomputable def primitive_psi_integrated (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (t - n) * ArithmeticFunction.vonMangoldt n

private theorem primitive_psi_reindex {t x : ℝ} (ht : 0 ≤ t) (htx : t ≤ x) :
    primitive_psi_integrated t = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      max (t - n) 0 * ArithmeticFunction.vonMangoldt n := by
  unfold primitive_psi_integrated
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, max (t - n) 0 * ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [max_eq_left (sub_nonneg.mpr ((Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp hn).2))]
    _ = _ := by
      refine Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono htx)⟩) ?_
      intro n hn hnt
      have hfloor : ⌊t⌋₊ < n := lt_of_not_ge fun h =>
        hnt (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
      rw [max_eq_right (sub_nonpos.mpr ((Nat.floor_lt ht).mp hfloor).le), zero_mul]

private theorem primitive_integral_pospart {x c : ℝ} (hc : 2 ≤ c) (hcx : c ≤ x) :
    (∫ t in (2 : ℝ)..x, max (t - c) 0) = (x - c) ^ 2 / 2 := by
  have hi : Continuous (fun t : ℝ => max (t - c) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 2 c)
    (hi.intervalIntegrable c x)]
  have hz : (∫ t in (2 : ℝ)..c, max (t - c) 0) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..c, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hc] at ht
        exact max_eq_right (sub_nonpos.mpr ht.2)
      _ = _ := by simp
  have hlin : (∫ t in c..x, max (t - c) 0) = ∫ t in c..x, (t - c) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hcx] at ht
    exact max_eq_left (sub_nonneg.mpr ht.1)
  rw [hz, zero_add, hlin]
  have hi' : Continuous (fun t : ℝ => t - c) := by fun_prop
  apply Eq.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (t - c) ^ 2 / 2) ?_ (hi'.intervalIntegrable c x))
  · ring
  · intro t _
    convert (((hasDerivAt_id t).sub_const c).pow 2).div_const 2 using 1 <;>
      norm_num [id_eq, Pi.pow_apply]

theorem primitive_quad_zeta_eq_integral {x : ℝ} (hx : 2 ≤ x) :
    primitive_quad_zeta x = primitive_psi_integrated x / x -
      2 / x ^ 2 * (∫ t in (2 : ℝ)..x, primitive_psi_integrated t) := by
  have hx₀ : 0 < x := by linarith
  let S := Finset.Icc 1 ⌊x⌋₊
  have hi : (∫ t in (2 : ℝ)..x, primitive_psi_integrated t) =
      ∑ n ∈ S, (x - n) ^ 2 / 2 * ArithmeticFunction.vonMangoldt n := by
    calc
      _ = ∫ t in (2 : ℝ)..x, ∑ n ∈ S, max (t - n) 0 * ArithmeticFunction.vonMangoldt n := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hx] at ht
        exact primitive_psi_reindex (by linarith [ht.1]) ht.2
      _ = ∑ n ∈ S, ∫ t in (2 : ℝ)..x, max (t - n) 0 * ArithmeticFunction.vonMangoldt n := by
        apply intervalIntegral.integral_finsetSum
        intro n hn
        exact (show Continuous (fun t : ℝ => max (t - n) 0 * ArithmeticFunction.vonMangoldt n) by
          fun_prop).intervalIntegrable _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn₁ := (Finset.mem_Icc.mp hn).1
        have hnx := (Nat.le_floor_iff hx₀.le).mp (Finset.mem_Icc.mp hn).2
        by_cases h : n = 1
        · subst n
          simp
        · rw [intervalIntegral.integral_mul_const, primitive_integral_pospart (by exact_mod_cast (show 2 ≤ n by omega)) hnx]
  rw [hi, primitive_quad_zeta, primitive_psi_integrated, Finset.sum_div,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold primitive_quad_weight
  field_simp [hx₀.ne']
  ring

private theorem primitive_psi_continuousOn {x : ℝ} :
    ContinuousOn primitive_psi_integrated (Set.Icc 2 x) := by
  have hc : Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      max (t - n) 0 * ArithmeticFunction.vonMangoldt n) := by
    fun_prop
  refine hc.continuousOn.congr ?_
  intro t ht
  exact primitive_psi_reindex (by linarith [ht.1]) ht.2

theorem primitive_quad_zeta_of_first_psi
    (hpsi : ∀ t : ℝ, 2 ≤ t →
      |primitive_psi_integrated t - t ^ 2 / 2| ≤ t * (Real.sqrt t / 20 + 4))
    {x : ℝ} (hx : 2 ≤ x) :
    |primitive_quad_zeta x - x / 6| ≤ Real.sqrt x / 10 + 9 := by
  let E (t : ℝ) := primitive_psi_integrated t - t ^ 2 / 2
  let A := Real.sqrt x / 20 + 4
  have hx₀ : 0 < x := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : ∀ t ∈ Set.Icc (2 : ℝ) x, |E t| ≤ A * t := by
    intro t ht
    refine (hpsi t ht.1).trans ?_
    rw [mul_comm A t]
    apply mul_le_mul_of_nonneg_left _ (by linarith [ht.1])
    dsimp [A]
    have hs : Real.sqrt t / 20 ≤ Real.sqrt x / 20 :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (by norm_num : (0 : ℝ) ≤ 20)
    linarith only [hs]
  have hiS : IntervalIntegrable primitive_psi_integrated volume 2 x :=
    primitive_psi_continuousOn.intervalIntegrable_of_Icc hx
  have hiQ : IntervalIntegrable (fun t : ℝ => t ^ 2 / 2) volume 2 x :=
    (show Continuous (fun t : ℝ => t ^ 2 / 2) by fun_prop).intervalIntegrable _ _
  have hiE : IntervalIntegrable E volume 2 x := hiS.sub hiQ
  have hI : |∫ t in (2 : ℝ)..x, E t| ≤ A * x ^ 2 / 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
    have hiA : IntervalIntegrable (fun t : ℝ => A * t) volume 2 x :=
      (show Continuous (fun t : ℝ => A * t) by fun_prop).intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on hx hiE.abs hiA hE).trans ?_
    have hpow : (∫ t in (2 : ℝ)..x, t) = (x ^ 2 - 4) / 2 := by
      simpa only [pow_one] using (show (∫ t in (2 : ℝ)..x, t ^ (1 : ℕ)) = (x ^ 2 - 4) / 2 by
        rw [integral_pow]
        ring)
    rw [intervalIntegral.integral_const_mul, hpow]
    nlinarith only [hA]
  have heq : primitive_quad_zeta x - x / 6 =
      E x / x - 2 / x ^ 2 * (∫ t in (2 : ℝ)..x, E t) + 8 / (3 * x ^ 2) := by
    have hpoly : (∫ t in (2 : ℝ)..x, t ^ 2 / 2) = (x ^ 3 - 8) / 6 := by
      rw [intervalIntegral.integral_div, integral_pow]
      ring
    have hsplit : (∫ t in (2 : ℝ)..x, E t) =
        (∫ t in (2 : ℝ)..x, primitive_psi_integrated t) - (x ^ 3 - 8) / 6 := by
      rw [show E = fun t => primitive_psi_integrated t - t ^ 2 / 2 from rfl,
        intervalIntegral.integral_sub hiS hiQ, hpoly]
    rw [primitive_quad_zeta_eq_integral hx, hsplit]
    dsimp [E]
    field_simp [hx₀.ne']
    ring
  have h₁ : |E x / x| ≤ A := by
    rw [abs_div, abs_of_pos hx₀]
    exact (div_le_iff₀ hx₀).mpr (hE x ⟨hx, le_rfl⟩)
  have h₂ : |2 / x ^ 2 * (∫ t in (2 : ℝ)..x, E t)| ≤ A := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) / x ^ 2)]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
    field_simp [hx₀.ne']
  have h₃ : |8 / (3 * x ^ 2)| ≤ (1 : ℝ) := by
    rw [abs_of_pos (by positivity : 0 < (8 : ℝ) / (3 * x ^ 2))]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hx, sq_nonneg (x - 2)]
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  have h := (abs_sub _ _).trans (add_le_add h₁ h₂)
  dsimp [A] at h
  linarith only [h, h₃]

end PrimitiveQuadratic

namespace PrimitiveQuadratic

open MeasureTheory Complex

private theorem primitive_first_psi_multiplier (t : ℝ) (ht : 0 < t) (z : ℂ)
    (hz : z.re = 1 / 2) (m : ℕ) :
    ‖(m : ℂ) * (t : ℂ) ^ (z + 1) / (z * (z + 1))‖ ≤
      (t * Real.sqrt t) * ((m : ℝ) / ‖z‖ ^ 2) := by
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hz
    norm_num at hz
  have hnorm : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, add_zero, hz]
    linarith
  have hden : ‖z‖ ^ 2 ≤ ‖z * (z + 1)‖ := by
    rw [pow_two, norm_mul]
    exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  have hexp : ‖(t : ℂ) ^ (z + 1)‖ = t * Real.sqrt t := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.add_re, Complex.one_re, hz,
      Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  rw [norm_div, norm_mul, Complex.norm_natCast, hexp, ← mul_div_assoc, mul_comm (t * Real.sqrt t)]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (norm_pos_iff.mpr hz₀) _) hden

set_option maxHeartbeats 1000000 in
/-- RH controls the first integral of the Mangoldt sum through the reciprocal-square zero mass. -/
theorem primitive_zeta_first_psi_bound (hRH : RiemannHypothesis) (t : ℝ) (ht : 2 ≤ t) :
    |primitive_psi_integrated t - t ^ 2 / 2| ≤ t * (Real.sqrt t / 20 + 4) := by
  let I := {z : ℂ // riemannXi z = 0}
  let J := {z : ℂ // 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0}
  let F (z : J) : ℂ := (analyticOrderNatAt riemannZeta z.val : ℂ) *
    (t : ℂ) ^ (z.val + 1) / (z.val * (z.val + 1))
  let A (z : I) : ℝ := (analyticOrderNatAt riemannXi z.val : ℝ) / ‖z.val‖ ^ 2
  let e : I ≃ J := XiZetaOrder.zeroEquiv riemannXi
    (fun _ h₀ h₁ => riemannXi_eq_mul_completedRiemannZeta h₀ h₁)
    SchoenfeldRH.riemannXi_zero_re_mem
  have ht₀ : 0 < t := by linarith
  have hmajor (z : I) : ‖F (e z)‖ ≤ (t * Real.sqrt t) * A z := by
    have hz := SchoenfeldRH.riemannXi_zero_re_of_RH hRH z.property
    change ‖(analyticOrderNatAt riemannZeta z.val : ℂ) *
      (t : ℂ) ^ (z.val + 1) / (z.val * (z.val + 1))‖ ≤ _
    rw [XiZetaOrder.order_eq riemannXi
      (fun _ h₀ h₁ => riemannXi_eq_mul_completedRiemannZeta h₀ h₁)
      differentiable_riemannXi z.val (SchoenfeldRH.riemannXi_zero_re_mem z.property)]
    exact primitive_first_psi_multiplier t ht₀ z.val hz _
  have hA : Summable A := SchoenfeldRH.summable_zero_inv_norm_sq hRH
  have hN : Summable (fun z : I => ‖F (e z)‖) :=
    (hA.mul_left (t * Real.sqrt t)).of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
  have hsum : ‖∑' z : J, F z‖ ≤ t * Real.sqrt t * (1 / 20) := by
    rw [← e.tsum_eq F]
    calc
      _ ≤ ∑' z : I, ‖F (e z)‖ := norm_tsum_le_tsum_norm hN
      _ ≤ ∑' z : I, (t * Real.sqrt t) * A z :=
        hN.tsum_le_tsum hmajor (hA.mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (SchoenfeldRH.tsum_zero_inv_norm_sq_le hRH) (by positivity)
  obtain ⟨_, hP⟩ := GoldbachRealPsi.first_premise t ht
  change ‖(primitive_psi_integrated t : ℂ) - (((t ^ 2 / 2 : ℝ) : ℂ) - ∑' z : J, F z)‖ ≤ 4 * t at hP
  let U : ℂ := (primitive_psi_integrated t : ℂ) - (((t ^ 2 / 2 : ℝ) : ℂ) - ∑' z : J, F z)
  have heq : (((primitive_psi_integrated t - t ^ 2 / 2 : ℝ)) : ℂ) = U - ∑' z : J, F z := by
    rw [Complex.ofReal_sub]
    dsimp [U]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
  exact (norm_sub_le _ _).trans (by
    change ‖U‖ + ‖∑' z : J, F z‖ ≤ _
    exact (add_le_add hP hsum).trans_eq (by ring))

private theorem primitive_zeta_small {x : ℝ} (hx : 0 < x) (hx₂ : x < 2) :
    |primitive_quad_zeta x - x / 6| ≤ Real.sqrt x / 4 := by
  have hN : ⌊x⌋₊ < 2 := (Nat.floor_lt hx.le).mpr (by exact_mod_cast hx₂)
  have hQ : primitive_quad_zeta x = 0 := by
    unfold primitive_quad_zeta
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    have he : n = 1 := by omega
    simp [he]
  have hs : Real.sqrt x ≤ 3 / 2 := by
    have h := Real.sqrt_le_sqrt (show x ≤ (3 / 2 : ℝ) ^ 2 by linarith)
    rwa [Real.sqrt_sq (by norm_num : 0 ≤ (3 / 2 : ℝ))] at h
  rw [hQ, zero_sub, abs_neg, abs_of_pos (by positivity : 0 < x / 6)]
  have hm := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x)
  rw [← pow_two, Real.sq_sqrt hx.le] at hm
  linarith only [hm]

/-- The quadratic zeta bound for the ordinary weight at every positive scale. -/
theorem primitive_zeta_quad_bound (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    |primitive_quad_zeta x - x / 6| ≤
      (3 / 5 - 115 / 386 : ℝ) * Real.sqrt x + 70 * x ^ (-(1 / 4 : ℝ)) := by
  have hs := Real.sqrt_nonneg x
  have hr := Real.rpow_nonneg hx.le (-(1 / 4 : ℝ))
  by_cases hx₂ : 2 ≤ x
  · have hQ := primitive_quad_zeta_of_first_psi (primitive_zeta_first_psi_bound hRH) hx₂
    refine hQ.trans ?_
    by_cases hsmall : x ≤ 2401
    · have hp := Real.rpow_le_rpow hx.le hsmall (by norm_num : 0 ≤ (1 / 4 : ℝ))
      have he : (2401 : ℝ) ^ (1 / 4 : ℝ) = 7 := by
        rw [show (2401 : ℝ) = (7 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7)]
        norm_num
      rw [he] at hp
      rw [Real.rpow_neg hx.le, ← div_eq_mul_inv]
      have hfee : (10 : ℝ) ≤ 70 / x ^ (1 / 4 : ℝ) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr (by linarith only [hp])
      linarith only [hfee, hs]
    · have h := Real.sqrt_le_sqrt (show (49 : ℝ) ^ 2 ≤ x by linarith [le_of_not_ge hsmall])
      rw [Real.sqrt_sq (by norm_num : 0 ≤ (49 : ℝ))] at h
      linarith only [h, hr]
  · exact (primitive_zeta_small hx (lt_of_not_ge hx₂)).trans (by linarith only [hs, hr])

end PrimitiveQuadratic

namespace OnePlusTwoGRH.Release.Independent

open Complex Real

private theorem rh_of_zeta_half_plane
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hzero htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  swap
  · exact h s hgt hs1 hzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hw : 1 / 2 < (1 - s).re := by
    rw [sub_re, one_re]
    linarith
  have hw1 : 1 - s ≠ 1 := fun h0 => hs0 (by linear_combination -h0)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h0
    have := congrArg re h0
    rw [neg_re, natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hzero] at hfe
  have hζ : riemannZeta (1 - s) ≠ 0 := h _ hw hw1
  have hΓ : Gamma (1 - s) ≠ 0 := Gamma_ne_zero hwn
  have hpow : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h0 => mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) h0.1
  have hcos : cos (π * (1 - s) / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hc) hζ hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsk : s = -2 * (k : ℂ) := by
    have h3 : (π : ℂ) * (s + 2 * k) = 0 := by linear_combination -2 * hk
    have h4 := (mul_eq_zero.1 h3).resolve_left hπ
    linear_combination h4
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have hk0 : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk0 with hk0 | hk0
    · exact hs0 (by simp [hsk, hk0])
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : s.re = -2 * (k : ℝ) := by simp [hsk]
      linarith
  refine htriv ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at hcast
  rw [hcast, hsk]
  push_cast
  ring

theorem principal_zeta_from_grh (hGRH : DirichletGRH) {x : ℝ} (hx : 0 < x) :
    |PrimitiveQuadratic.primitive_quad_zeta x - x/6| ≤
      (3/5-115/386 : ℝ)*Real.sqrt x + 70*x^(-(1/4 : ℝ)) :=
  PrimitiveQuadratic.primitive_zeta_quad_bound (rh_of_zeta_half_plane (zeta_half_plane hGRH)) hx

end OnePlusTwoGRH.Release.Independent

namespace OnePlusTwoGRH.Release.Independent

theorem principal_quad_preserves_frozen_budget (hGRH : DirichletGRH) {N : ℕ} (hN : 0 < N) :
    |(∑ i ∈ Finset.range N, quadraticWeight N (i+1) * ArithmeticFunction.vonMangoldt (i+1)) -
      (N : ℝ)/6| ≤ (3/5-115/386 : ℝ)*Real.sqrt (N : ℝ) + 70*(N : ℝ)^(-(1/4 : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have domain : (Finset.range N).image (fun i => i+1) = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨lo, hi⟩
      exact ⟨n-1, by omega, by omega⟩
  have source := principal_zeta_from_grh hGRH (x := (N : ℝ))
    (by exact_mod_cast hN)
  unfold PrimitiveQuadratic.primitive_quad_zeta at source
  rw [Nat.floor_natCast, ← domain, Finset.sum_image (fun a _ b _ e => by omega)] at source
  convert source using 2
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold quadraticWeight PrimitiveQuadratic.primitive_quad_weight
  field_simp [hn]
  <;> ring

end OnePlusTwoGRH.Release.Independent
