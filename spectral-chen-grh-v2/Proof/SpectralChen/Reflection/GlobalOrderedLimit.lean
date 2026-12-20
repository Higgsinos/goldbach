import SpectralChen.Reflection.GlobalOrderedPoisson

/-! Removing the upper cutoff after a vertical translation. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Filter
open scoped Topology

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {A : ℝ}

def slack (t : ℝ) := 2+3*(|t|+t^2)

theorem K_compare (hA : 1 ≤ A) (t : ℝ) (z : ℂ) :
    K (A+2-1/2) t z ≤ (1+slack t/A)*K A 0 z := by
  let r := z.im - t
  let C := |t| + t^2
  have ha : 0 < A := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have h₁ : A^2+z.im^2 ≤ (1+C/A)*(A^2+r^2) := by
    have hrt : 2*A*r*t ≤ |t| *(A^2+r^2) := by
      rcases le_total 0 t with ht|ht
      · rw [abs_of_nonneg ht]
        nlinarith only [mul_nonneg ht (sq_nonneg (A-r))]
      rw [abs_of_nonpos ht]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg (A+r))]
    have hsq : A ≤ A^2+r^2 := by nlinarith [sq_nonneg r]
    have he : z.im = r+t := by unfold r; ring
    rw [he]
    unfold C
    field_simp
    nlinarith only [hrt,mul_le_mul_of_nonneg_right hsq (sq_nonneg t)]
  have h₂ : (A+2-1/2)*(1+C/A) ≤ A+slack t := by
    change _ ≤ A+(2+3*C)
    field_simp
    nlinarith
  unfold K
  rw [sub_zero,← mul_div_assoc,show (1+slack t/A)*A = A+slack t by field_simp]
  have hs : 0 < slack t := by unfold slack; positivity
  have hB : 0 < A+2-1/2 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₁ hB.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul h₂ (by unfold r; nlinarith) (by positivity) (by positivity))

theorem mass_compare (hp : χ.IsPrimitive) (hA : 1 ≤ A) (t : ℝ) :
    mass χ (A+2-1/2) t ≤ (1+slack t/A)*mass χ A 0 := by
  unfold mass
  rw [← tsum_mul_left]
  refine (density_sum hp (by linarith) t).tsum_le_tsum (fun z => ?_)
    ((density_sum hp (by linarith) 0).mul_left _)
  unfold density
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (K_compare hA t z) (norm_nonneg _)

theorem center_limit (hp : χ.IsPrimitive) (t : ℝ) :
    Tendsto (fun A => (1+slack t/A)*mass χ A 0 - log A/2) atTop
      (𝓝 ((log q-log (2*π))/2)) := by
  have h0 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have h : Tendsto (fun A => mass χ A 0 - log A/2) atTop (𝓝 ((log q-log (2*π))/2)) := by
    have ht := (poissonlimit_tendsto χ hp).add_const ((log q-log (2*π))/2)
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
    rw [mass_center,log_div (by positivity) (by positivity),log_mul h0.ne' hA.ne']
    ring
  have h' := (h.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).add
    ((Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero.div_const 2)
  have hu : Tendsto (fun A => mass χ A 0 / A) atTop (𝓝 0) := by
    simp only [id_eq,zero_div,add_zero] at h'
    refine h'.congr fun A => ?_
    ring
  have hr := h.add (hu.const_mul (slack t))
  rw [mul_zero,add_zero] at hr
  refine hr.congr fun A => ?_
  ring

omit [NeZero q] in
theorem euler_limit (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Tendsto (fun A : ℝ => euler χ (A+2) t) atTop (𝓝 0) := by
  have he (n : ℕ) : Tendsto (fun A : ℝ => term χ (A+2) t n) atTop (𝓝 0) := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    have hlog := log_pos (by exact_mod_cast (show 1 < n+2 by omega) : 1 < (↑(n+2:ℕ):ℝ))
    have h0 : Tendsto (fun A : ℝ => -(A+2)*log (↑(n+2:ℕ):ℝ)) atTop atBot := by
      simpa only [neg_mul, Function.comp_def,id_eq] using (tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_id).atTop_mul_const
        hlog))
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp h0)).const_mul (weighted χ t (n+2))
    simpa only [Complex.ofReal_zero,mul_zero,term,Function.comp_apply] using h
  have h := tendsto_tsum_of_dominated_convergence (f:=fun A : ℝ => term χ (A+2) t)
    (g:=fun _ : ℕ => (0:ℂ)) (term_sum χ (by norm_num : (1:ℝ)<2) t) he (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with A hA n
      rw [euler_norm,euler_norm]
      exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hA) n)
  simpa [euler] using h

end SpectralChen.Intervals.Rows.Ordered.Shift
