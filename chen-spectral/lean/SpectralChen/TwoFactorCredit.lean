import SpectralChen.TwoFactorCreditLimits

/-!
# What changes when the second factor is disallowed?

This comparison changes the admissibility threshold alone. It retains
the centre, all four waves, the nonlinear calibration, and the same
high-column square. The prime-only lower estimate is negative for every
sufficiently large even integer. This is a statement about a specific
estimate and gives no upper bound on prime-pair counts.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace SpectralChen.TwoFactor
open Shape Wave ShapeBox


def primeEnergy (w : WaveData) (m y : ℕ) :=
  if 2 ≤ m.primeFactorsList.length then
    firstMass w.s (w.A m) (w.B m) * (w.U y * w.V y) +
    secondMass w.s (w.A m) (w.B m) * w.U y ^ 2
  else 0

def primeOnly (N : ℕ) :=
  let w := reflectedWaves N
  (3/20) * w.crossPrime N (H N) - pairMean N (H N) (primeEnergy w) -
    (3/10) * w.longMoment N (H N)

def admissible (N : ℕ) := (reflectedWaves N).net N (H N)

theorem split_energy (w : WaveData) (m y : ℕ) :
    primeEnergy w m y = w.energy m y + extraPaid w m y + extraDefect w m y := by
  unfold primeEnergy extraPaid extraCharge extraDefect extraG
  have h : m.primeFactorsList.length < 2 ∨ m.primeFactorsList.length = 2 ∨
      3 ≤ m.primeFactorsList.length := by omega
  rcases h with h|h|h
  · simp [h.not_ge,show m.primeFactorsList.length ≠ 2 by omega,
      show ¬3 ≤ m.primeFactorsList.length by omega,WaveData.energy,WaveData.G,
      WaveData.G₂,WaveData.h,WaveData.ratio,response]
  · simp [h,WaveData.energy,WaveData.G,WaveData.G₂,WaveData.h,WaveData.ratio,
      charge_eq,show response w.s 0 = 0 by simp [response]]
    ring
  simp [show 2 ≤ m.primeFactorsList.length by omega,
    show m.primeFactorsList.length ≠ 2 by omega,WaveData.energy,WaveData.G,
    WaveData.G₂,WaveData.h,WaveData.ratio,h,firstMass,secondMass]

theorem credit_identity (N : ℕ) :
    admissible N - primeOnly N = total extraPaid N + total extraDefect N := by
  have he : primeEnergy (reflectedWaves N) = fun m y =>
      (reflectedWaves N).energy m y + extraPaid (reflectedWaves N) m y +
        extraDefect (reflectedWaves N) m y := funext fun m => funext fun y => split_energy _ _ _
  unfold primeOnly admissible WaveData.net total
  dsimp only
  rw [he,mean_add,mean_add,WaveData.total_energy]
  ring

private theorem square {x y u v s : ℝ} :
    0 ≤ firstMass s x y * (u*v) + secondMass s x y * u^2 + 3/10 * (x^2*v^2) := by
  have he : firstMass s x y * (u*v) + secondMass s x y * u^2 + 3/10 * (x^2*v^2) =
      (x*response s (max (y/x) 0)*u + (3/5)*(x*v))^2 * (5/6) := by
    unfold firstMass secondMass
    ring
  rw [he]; positivity

theorem prime_pointwise {N m y : ℕ} {w : WaveData} (hw : LocalBounds N w) (hN : 5 ≤ N)
    (hm : m ∈ center N) (hy : y ∈ center N) :
    3/20 * (w.F m * primeWeight y) - primeEnergy w m y - 3/10 * w.highCost m y ≤
      w.b * (3/20) * (primeWeight m * primeWeight y) := by
  have hm' := center_gt_one hN hm
  have hl := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr hm')
  have hcost : 0 ≤ w.highCost m y := by unfold WaveData.highCost; split <;> positivity
  have hp : 0 ≤ primeWeight y := by unfold primeWeight; split <;> norm_num
  unfold primeEnergy
  split
  next h =>
    have hn : ¬m.Prime := fun e => by have := prime_iff_length.mp e; omega
    rw [show primeWeight m = 0 by simp [primeWeight,hn],zero_mul,mul_zero]
    by_cases he : y.Prime
    · rw [show primeWeight y = 1 by simp [primeWeight,he],mul_one,
        hw.primeV y hy he,hw.primeU y hy he,secondMass_eq hw.s_ge]
      unfold WaveData.F
      linarith only [le_max_left (w.A m*w.B m) 0,hcost]
    rw [show primeWeight y = 0 by simp [primeWeight,he],mul_zero,mul_zero]
    by_cases hk : 4 ≤ y.primeFactorsList.length
    · rw [WaveData.highCost,ite_eq_left hk]
      linarith only [square (x:=w.A m) (y:=w.B m) (u:=w.U y) (v:=w.V y) (s:=w.s)]
    obtain ⟨h₁,h₂,_⟩ := masses_bound hw.s_ge (w.A m) (w.B m)
    linarith only [hcost,mul_nonneg h₁ (hw.low y hy (by omega)),
      mul_nonneg h₂ (sq_nonneg (w.U y))]
  next h =>
    have hm₁ := prime_iff_length.mpr (show m.primeFactorsList.length = 1 by omega)
    rw [show primeWeight m = 1 by simp [primeWeight,hm₁],one_mul]
    have hf : w.F m ≤ w.b := hw.left m hm (Or.inl hm₁)
    linarith only [mul_le_mul_of_nonneg_right hf hp,hcost]

/-- The counterfactual expression is genuinely a prime-pair lower estimate. -/
theorem prime_bound {N : ℕ} (hN : 1024 ≤ N) :
    primeOnly N ≤ b*(3/20) * pairMean N (H N) (fun m y => primeWeight m * primeWeight y) := by
  unfold primeOnly WaveData.crossPrime WaveData.longMoment
  dsimp only
  rw [← mean_mul,← mean_mul,← mean_mul,← mean_sub,← mean_sub]
  apply div_le_div_of_nonneg_right _ (H_pos (by omega)).le
  exact Finset.sum_le_sum fun m hm =>
    prime_pointwise (reflected_bounds hN) (by omega) hm (reflect_center hm)

theorem credit_limit :
    Tendsto (fun N => admissible N - primeOnly N) evenInfinity
      (𝓝 (∫ w, liftShape 1 cost w ∂law)) := by
  simp only [credit_identity]
  simpa only [add_zero] using paid_limit.add defect_limit

theorem net_limit : Tendsto admissible evenInfinity
    (𝓝 (3/20 - rowIntegral - 3/10 * columnIntegral)) := by
  have ht := ((((matrix_limits.cross.const_mul (3/20:ℝ)).sub matrix_limits.short).sub
    matrix_limits.defect).sub (matrix_limits.long.const_mul (3/10:ℝ)))
  rw [mul_one,sub_zero] at ht
  exact ht

theorem net_interval :
    ∀ᶠ N in evenInfinity, 0.001602 < admissible N ∧ admissible N < 0.151 := by
  have hr : 0 ≤ rowIntegral := by
    rw [rowIntegral,row_shape_integral]
    exact integral_nonneg rowCost_nonneg
  have hc : 0 ≤ columnIntegral := by
    rw [columnIntegral,long_shape_integral]
    exact integral_nonneg longCost_nonneg
  have h₁ : 0.001602 < 3/20 - rowIntegral - 3/10 * columnIntegral := by
    linarith only [Endpoint.row_bound,Endpoint.column_bound]
  have h₂ : 3/20 - rowIntegral - 3/10 * columnIntegral < 0.151 := by linarith
  exact net_limit.eventually (Ioo_mem_nhds h₁ h₂)

/-- The two-factor layer is essential to positivity of this particular net.
All the inequalities hold on the very same integer and its reflected graph. -/
theorem comparison :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      0.001602 < admissible N ∧ 0.309 < admissible N - primeOnly N ∧ primeOnly N < -0.15 := by
  apply eventually_even_iff.mp
  filter_upwards [net_interval,energy_lower] with N hN h
  rw [← credit_identity] at h
  exact ⟨hN.1,h,by linarith [hN.2]⟩

end SpectralChen.TwoFactor

