import SpectralChen.Reflection.GlobalOrderedPrime

/-! Shifted zero charge from the smoothed explicit formula for a long
logarithmic interval with unit shoulders. -/
noncomputable section
namespace Second.Frames.WideLong
open Real MeasureTheory SmoothingLimit

theorem critical {u v : ℝ} (hu : 765 ≤ u) (hv : 3/2 ≤ v/u) (hv' : v/u ≤ 2.01)
    {q : ℕ} (hq : 0 < q) (τ : ℝ) :
    spectrum_bound q τ (log (v/u)) (2/u) (4/u+5/u^2) ≤
      log ((q:ℝ)*(4+|τ|)) + 11 := by
  let H := log (v/u)
  let a := 2/u
  let b := 4/u+5/u^2
  let x := a/H
  let y := max x (b/a)
  let J := H*x + a*log (y/x) + b/y
  have hu0 : 0 < u := by linarith
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/382 := (div_le_iff₀ hu0).mpr (by linarith)
  have hb : 0 < b := by unfold b; positivity
  have hH : 1/4 ≤ H := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/2:ℝ)⁻¹)
    rw [log_inv] at h
    exact le_trans (by norm_num at h; linarith) (log_le_log (by norm_num) hv)
  have hH' : H ≤ 3/4 :=
    (log_le_log (by linarith : 0 < v/u) hv').trans (by
      rw [show (2.01:ℝ) = 2*1.005 by norm_num, log_mul (by norm_num) (by norm_num)]
      linarith [log_two_lt_d9, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.005)])
  have h0 : 0 < H := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := hx.trans_le (le_max_left _ _)
  have hy' : y ≤ 3 := by
    refine max_le ((div_le_iff₀ h0).mpr (by linarith)) ((div_le_iff₀ ha).mpr ?_)
    unfold b a
    field_simp
    linarith
  have ht : b / y ≤ a := (div_le_iff₀ hy).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (le_max_right _ _))
  have hm : a*log (y/x) ≤ 0.085 := by
    have hl := log_le_sub_one_of_pos (by positivity : 0 < y/x/2^5)
    rw [log_div (by positivity) (by norm_num),log_pow] at hl
    norm_num at hl
    have he : a * (y/x/32) = y*H/32 := by unfold x; field_simp
    have h := mul_le_mul_of_nonneg_left
      (show log (y/x) ≤ y/x/32+4 by linarith [log_two_lt_d9]) ha.le
    rw [mul_add,he] at h
    linarith [mul_le_mul hy' hH' h0.le (by norm_num)]
  have hj : J ≤ 0.1 := by
    have he : H*x = a := by unfold x; field_simp
    unfold J
    linarith
  have hl : log (1+y/4) ≤ 1 := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+y/4)]
  have hl0 := log_nonneg (by linarith : 1 ≤ 1+y/4)
  have hjl := mul_le_mul hj hl hl0 (by norm_num)
  have hp := add_nonneg (log_natCast_nonneg q) (log_nonneg (by linarith [abs_nonneg τ] :
    1 ≤ 4+|τ|))
  rw [log_mul hq0.ne' (by positivity)]
  change (0.637 * J + H)*(log q + log (4+|τ|)) + 13*H + 0.887*J +
    0.637*(J*log (1+y/4)+b/y) ≤ _
  linarith only [mul_le_mul_of_nonneg_right
    (show 0.637 * J + H ≤ 1 by linarith) hp,hH',hj,hjl,ht,ha']


theorem trivial {u A B v : ℝ} (hu : 765 ≤ u) (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) (hv : v/u ≤ 2.01) (τ : ℝ) {z : ℂ} {j : ℕ} (hz : z.re ≤ -(2*(j:ℝ))) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) z‖ ≤ 2*(1/2:ℝ)^j := by
  have hu0 : 0 < u := by linarith
  have huv : u < v := by linarith
  let c := (1/2:ℝ)^j / u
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
      have he : exp ((-((1/2:ℂ)+(τ:ℂ)*Complex.I) * (x:ℂ)).re) ≤ 1 := by
        rw [exp_le_one_iff]
        norm_num
        linarith [hx.1]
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
  rw [← mul_div_assoc,div_le_iff₀ hu0]
  have hh : v-u ≤ 2*u := by linarith [(div_le_iff₀ hu0).mp hv]
  nlinarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg (by norm_num : (0:ℝ)≤1/2) j)]


theorem window {u A B v : ℝ} (hu : 765 ≤ u) (hA : A-u = 1) (hAB : A ≤ B)
    (hB : v-B = 1) (hv : 3/2 ≤ v/u) (hv' : v/u ≤ 2.01) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      log ((q:ℝ)*(4+|τ|)) + 15 := by
  classical
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  let w := smoothlimit_window u A B v τ
  have he := smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ
  have hc := smoothlimit_gm_window_charge grh hp hu0 huA hAB hBv τ
  have ht : ‖∑' j, smoothlimit_laplace w (GoldbachR581.dirichletTrivialZero χ j)‖ ≤ 4 := by
    have hm (j : ℕ) := trivial hu huA hAB hBv hv' τ
      (show (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2*(j:ℝ)) by
        unfold GoldbachR581.dirichletTrivialZero
        split_ifs <;> simp [Complex.mul_re])
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hg' := hg.summable.mul_left (2:ℝ)
    have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hm hg'
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm hg').trans_eq
      (by rw [tsum_mul_left,hg.tsum_eq]; norm_num))
  have hz := (norm_tsum_le_tsum_norm hc.1).trans hc.2
  rw [hA,hB,show (2:ℝ)/1+2/1=4 by norm_num] at hz
  have hx := hz.trans (critical hu hv hv' (NeZero.pos q) τ)
  rw [he,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add ht hx).trans_eq (by ring)

end Second.Frames.WideLong


