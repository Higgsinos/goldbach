import Chen.Estimates.Common.ReciprocalTheta

/-! A polynomial majorant for one of the two long prime variables.
It vanishes at X, and is applied only above exp(A). -/
noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset MeasureTheory
set_option maxHeartbeats 800000

variable {a X : ℝ}

def polyWin (X t : ℝ) := (t + X/6000)*(X-t)
def slope (X t : ℝ) := X*5999/6000 - 2*t
def upper (X t : ℝ) := -slope X t * t + 0.000002 * X^2
def area (X t : ℝ) := 2/3*t^3 - 5999/12000*X*t^2 + 0.000002*X^2*t

lemma deriv_polyWin (X t : ℝ) : HasDerivAt (polyWin X) (slope X t) t := by
  convert ((hasDerivAt_id' t).add_const (X/6000)).fun_mul
    ((hasDerivAt_id' t).const_sub X) using 1
  · rfl
  · unfold slope; ring

lemma deriv_area (X t : ℝ) : HasDerivAt (area X) (upper X t) t := by
  convert ((((hasDerivAt_id' t).pow 3).const_mul (2/3)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (5999/12000*X))).add
    ((hasDerivAt_id' t).const_mul (0.000002*X^2)) using 1
  · rfl
  · unfold upper slope; norm_num; ring

private lemma major {t y : ℝ} (ht : 0 ≤ t) (htX : t ≤ X)
    (hy : 0.999999*t ≤ y ∧ y ≤ 1.000001*t) : -(slope X t*y) ≤ upper X t := by
  have hx := ht.trans htX
  have h₁ : -(2*X) ≤ slope X t := by unfold slope; linarith
  have h₂ : slope X t ≤ 2*X := by unfold slope; linarith
  have h₃ : |y-t| ≤ 0.000001 * X := abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])
  have h₄ := mul_le_mul (abs_le.mpr ⟨h₁,h₂⟩ : |slope X t| ≤ 2*X) h₃
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₄
  unfold upper
  linarith only [(abs_le.mp h₄).1]

lemma polynomial_bound (g : GRH) (ha : 400 ≤ a) (hx : exp a ≤ X) :
    (∑ p ∈ Ioc ⌊exp a⌋₊ ⌊X⌋₊, polyWin X p * thetaWeight 1 p) ≤
      1.00052/6 * X^3 := by
  let y := exp a
  have hy : 0 < y := exp_pos _
  have hX := hy.trans_le hx
  have hc : ContinuousOn (slope X) (Set.Icc y X) := by unfold slope; fun_prop
  have hd : deriv (polyWin X) = slope X := funext fun t => (deriv_polyWin X t).deriv
  have he := sum_mul_eq_sub_sub_integral_mul (thetaWeight 1) hy.le hx
    (f := polyWin X) (fun t _ => (deriv_polyWin X t).differentiableAt)
    (by rw [hd]; exact hc.integrableOn_Icc)
  rw [hd] at he
  have hi : IntegrableOn (fun t => slope X t * thetaN 1 t) (Set.Icc y X) :=
    integrableOn_mul_sum_Icc (thetaWeight 1) hy.le hc.integrableOn_Icc
  have hθ {t : ℝ} (ht : y ≤ t) := theta_bounds g 1 (by decide) ha (by norm_num;linarith) ht
  have hj : (∫ t in Set.Ioc y X, -(slope X t * thetaN 1 t)) ≤ area X X - area X y := by
    refine integral_le_diff (V := upper X) hx hi.neg (by unfold upper slope; fun_prop)
      (fun t _ => deriv_area X t) ?_
    intro t ht
    exact major (hy.le.trans ht.1) ht.2 (hθ ht.1)
  rw [integral_neg] at hj
  have hz : polyWin X X = 0 := by simp [polyWin]
  have hlow : 0 ≤ polyWin X y * thetaN 1 y + area X y := by
    have hp : 0 ≤ polyWin X y := mul_nonneg (by positivity) (sub_nonneg.mpr hx)
    have h₁ := mul_le_mul_of_nonneg_left (hθ le_rfl).1 hp
    unfold polyWin at h₁ ⊢
    unfold area
    linarith only [h₁,mul_le_mul_of_nonneg_right hx (sq_nonneg y),
      mul_nonneg (sq_nonneg X) hy.le,mul_nonneg hX.le (sq_nonneg y)]
  have hend : area X X ≤ 1.00052/6 * X^3 := by
    unfold area
    linarith only [show 0 ≤ X^3 by positivity]
  rw [he,hz,zero_mul]
  unfold thetaN at hlow hj
  linarith only [hlow,hj,hend]

def test (X : ℝ) (p : ℕ) :=
  if (p:ℝ) ≤ X then polyWin X p * thetaWeight 1 p / X^2 else 0

lemma test_nonneg (X : ℝ) (p : ℕ) : 0 ≤ test X p := by
  unfold test
  split
  · rename_i h
    have h₀ := (Nat.cast_nonneg (α := ℝ) p).trans h
    have h₁ : 0 ≤ thetaWeight 1 p := by
      unfold thetaWeight
      split
      · exact log_natCast_nonneg _
      · exact le_rfl
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) h₁) (sq_nonneg _)
  · exact le_rfl

lemma test_sum (g : GRH) (ha : 400 ≤ a) (hX : 0 < X) (s : Finset ℕ)
    (hs : ∀ p ∈ s, exp a < (p:ℝ)) :
    (∑ p ∈ s, test X p) ≤ 1.00052/6 * X := by
  unfold test
  rw [← sum_filter]
  by_cases hx : exp a ≤ X
  · have hsub : s.filter (fun p : ℕ => (p:ℝ) ≤ X) ⊆ Ioc ⌊exp a⌋₊ ⌊X⌋₊ := by
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr (hs p hp₁),Nat.le_floor hp₂⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · rw [← Finset.sum_div,div_le_iff₀ (by positivity)]
      linarith only [polynomial_bound g ha hx]
    · intro p hp _
      have h := (Nat.cast_le.mpr (mem_Ioc.mp hp).2).trans (Nat.floor_le hX.le)
      simpa only [test,ite_eq_left h] using test_nonneg X p
  · have he : s.filter (fun p : ℕ => (p:ℝ) ≤ X) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun p hp =>
        hx ((hs p (mem_filter.mp hp).1).le.trans (mem_filter.mp hp).2))
    rw [he,sum_empty]
    positivity

end SignedReflection.Reciprocal.Main
