import BetaSharp

/-! Shifted zero charge from the smoothed explicit formula for a finite
logarithmic interval with short shoulders. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real MeasureTheory SmoothingLimit

theorem trivial {u A B v : ℝ} (hu : 35.8 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v/u ≤ 2) (τ : ℝ) {z : ℂ} {j : ℕ} (hz : z.re ≤ -(2*(j:ℝ))) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) z‖ ≤ (1/2000:ℝ)*(1/2:ℝ)^j := by
  have hu0 : 0 < u := by linarith
  have huv : u < v := by linarith
  let c := (1/2000:ℝ)*(1/2:ℝ)^j / u
  let g := (Set.Icc u v).indicator fun _ => c
  have hi : Integrable g := (integrableOn_const (s := Set.Icc u v)
    (by simp : volume (Set.Icc u v) ≠ ⊤)).integrable_indicator measurableSet_Icc
  have h (x : ℝ) :
      ‖smoothlimit_window u A B v τ x * Complex.exp (z*x)‖ ≤ g x := by
    by_cases hx : x ∈ Set.Icc u v
    · rw [show g x = c from Set.indicator_of_mem hx _, smoothlimit_window,
        norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
      have hub : 0 ≤ smoothlimit_ramp u A B v x ∧ smoothlimit_ramp u A B v x ≤ 1/u := by
        unfold smoothlimit_ramp
        rw [max_eq_right hx.1]
        have hx0 := hu0.trans_le hx.1
        refine ⟨div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) hx0.le,
          div_le_div₀ (by norm_num) ?_ hu0 hx.1⟩
        exact (mul_le_of_le_one_left (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))).trans
          (max_le zero_le_one (min_le_left _ _))
      rw [abs_of_nonneg hub.1]
      have he : exp ((-((1/2:ℂ)+(τ:ℂ)*Complex.I) * (x:ℂ)).re) ≤ 1/2000 := by
        refine (exp_le_exp.mpr (show _ ≤ -(11:ℝ) by norm_num; linarith [hx.1])).trans ?_
        rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
        have h₁ : (2000:ℝ) ≤ exp 11 := by
          rw [show (11:ℝ)=(↑(11:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
          exact (show (2000:ℝ) ≤ 2^11 by norm_num).trans
            (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 11)
        linarith
      have he' : exp ((z * (x:ℂ)).re) ≤ (1/2:ℝ)^j := by
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
        have hj : z.re*x ≤ (j:ℝ)*(-1) :=
          (mul_le_mul_of_nonneg_right hz (hu0.trans_le hx.1).le).trans
            (by nlinarith [hx.1,show 0 ≤ (j:ℝ) by positivity])
        refine (exp_le_exp.mpr hj).trans ?_
        rw [exp_nat_mul,exp_neg]
        exact pow_le_pow_left₀ (by positivity)
          (by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [exp_one_gt_d9]) _
      exact (mul_le_mul (mul_le_mul hub.2 he (exp_pos _).le (by positivity)) he'
        (exp_pos _).le (by positivity)).trans_eq (by unfold c; ring)
    have he : smoothlimit_window u A B v τ x = 0 := by
      by_contra hn
      exact hx (smoothlimit_window_support huA hBv (subset_closure hn))
    simp [g,hx,he]
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall h)).trans ?_
  unfold g
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc_of_le huv.le,
    smul_eq_mul]
  unfold c
  rw [← mul_div_assoc,div_le_iff₀ hu0,mul_comm _ u]
  exact mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hu0).mp hv]) (by positivity)



theorem trivial_bound {u A B v : ℝ} (hu : 35.8 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v ≤ 1.81*u) (τ : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖∑' j, smoothlimit_laplace (smoothlimit_window u A B v τ)
      (GoldbachR581.dirichletTrivialZero χ j)‖ ≤ 0.001 := by
  have hv' : v/u ≤ 2 := (div_le_iff₀ (by linarith : 0 < u)).mpr (by linarith)
  have hm (j : ℕ) := trivial hu huA hAB hBv hv' τ
    (show (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2*(j:ℝ)) by
      unfold GoldbachR581.dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re])
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1/2000)
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hm hg.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm hg.summable).trans_eq
    (hg.tsum_eq.trans (by norm_num)))

end SpectralChen.Intervals.Rows.Ordered.Shift
