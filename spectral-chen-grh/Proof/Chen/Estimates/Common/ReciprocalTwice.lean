import Chen.Estimates.Common.ReciprocalAbel

/-! The finite-interval formula for a twice differentiable test.
It follows by applying Abel to f, and to f' with the two coefficient
sequences Λ(n) and n Λ(n). -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Targets Real Finset MeasureTheory
open scoped ArithmeticFunction
set_option maxHeartbeats 800000
variable {a b : ℝ} {f d h : ℝ → ℝ}

private lemma abel (c : ℕ → ℝ) (w d : ℝ → ℝ) (ha : 1 < a) (hab : a ≤ b)
    (hc : ContinuousOn d (Set.Icc a b)) (hd : ∀ x ∈ Set.Icc a b, HasDerivAt w (d x) x) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w k * c k =
      w b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - w a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k) -
      ∫ t in Set.Ioc a b, d t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
  have he : Set.EqOn (deriv w) d (Set.Icc a b) := fun x hx => (hd x hx).deriv
  rw [sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ a) hab
    (fun x hx => (hd x hx).differentiableAt) (hc.congr he).integrableOn_Icc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [he (Set.Ioc_subset_Icc_self hx)]

private def weighted (t : ℝ) := ∑ n ∈ Icc 0 ⌊t⌋₊, (n:ℝ) * Λ n

private lemma first_eq (x : ℝ) : first x = x * psi x - weighted x := by
  simp only [first, sub_mul, sum_sub_distrib, psi, weighted, mul_sum]

lemma intFirst (ha : 1 < a) (hh : ContinuousOn h (Set.Icc a b)) :
    IntegrableOn (fun t => h t * first t) (Set.Ioc a b) := by
  have h₁ : IntegrableOn (fun t => h t * t * psi t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith)
      (hh.mul (continuousOn_id' _)).integrableOn_Icc
  have h₂ : IntegrableOn (fun t => h t * weighted t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (fun n => (n:ℝ) * Λ n) (by linarith) hh.integrableOn_Icc
  simp only [first_eq, mul_sub, ← mul_assoc]
  exact (h₁.sub h₂).mono_set Set.Ioc_subset_Icc_self

structure Smooth (a b : ℝ) (f d h : ℝ → ℝ) : Prop where
  d1 : ∀ t ∈ Set.Icc a b, HasDerivAt f (d t) t
  d2 : ∀ t ∈ Set.Icc a b, HasDerivAt d (h t) t
  cont : ContinuousOn h (Set.Icc a b)

lemma Smooth.base (h₀ : Smooth a b f d h) : ContinuousOn f (Set.Icc a b) :=
  fun _ ht => (h₀.d1 _ ht).continuousAt.continuousWithinAt

lemma Smooth.mid (h₀ : Smooth a b f d h) : ContinuousOn d (Set.Icc a b) :=
  fun _ ht => (h₀.d2 _ ht).continuousAt.continuousWithinAt

lemma summation (ha : 1 < a) (hab : a ≤ b) (hw : Smooth a b f d h) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * Λ n) =
      f b * psi b - f a * psi a - d b * first b + d a * first a +
      ∫ t in Set.Ioc a b, h t * first t := by
  have hf := abel (fun n => Λ n) f d ha hab hw.mid hw.d1
  have hc := (hw.cont.mul (continuousOn_id' _)).add hw.mid
  have h₁ := abel (fun n => Λ n) (fun t => d t * t) (fun t => h t * t + d t) ha hab hc
    (fun t ht => by simpa using (hw.d2 t ht).fun_mul (hasDerivAt_id' t))
  have h₂ := abel (fun n => (n:ℝ) * Λ n) d h ha hab hw.cont hw.d2
  have hi : IntegrableOn (fun t => (h t * t + d t) * psi t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith : 0 ≤ a)
      hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => h t * weighted t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => (n:ℝ) * Λ n) (by linarith : 0 ≤ a)
      hw.cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hk : IntegrableOn (fun t => d t * psi t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith : 0 ≤ a)
      hw.mid.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have he : (∫ t in Set.Ioc a b, (h t * t + d t) * psi t) -
      (∫ t in Set.Ioc a b, h t * weighted t) =
      (∫ t in Set.Ioc a b, d t * psi t) + ∫ t in Set.Ioc a b, h t * first t := by
    rw [← integral_sub hi hj, ← integral_add hk (intFirst ha hw.cont)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by rw [first_eq]; ring
  rw [first_eq b, first_eq a]
  simp only [mul_assoc] at h₁
  unfold psi weighted at he ⊢
  linarith only [hf,h₁,h₂,he]

lemma continuous_identity (hab : a ≤ b) (hw : Smooth a b f d h) :
    (∫ t in Set.Ioc a b, f t) = f b*b - f a*a - d b*(b^2/2) + d a*(a^2/2) +
      ∫ t in Set.Ioc a b, h t * (t^2/2) := by
  let F := fun t : ℝ => f t*t - d t*(t^2/2)
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt F (f t - h t*(t^2/2)) t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    convert ((hw.d1 t ht).fun_mul (hasDerivAt_id' t)).sub
      ((hw.d2 t ht).fun_mul (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
    norm_num; ring
  have hc : ContinuousOn (fun t => h t * (t^2/2)) (Set.Icc a b) := hw.cont.mul (show ContinuousOn (fun t : ℝ => t^2/2) (Set.Icc a b) by fun_prop)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => f t - h t*(t^2/2)) hd ((hw.base.sub hc).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_of_le hab,integral_sub
    (hw.base.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)] at hi
  unfold F at hi
  linarith only [hi]

def edge (f d : ℝ → ℝ) (t : ℝ) :=
  f t * (psi t-t) - d t * (first t - t^2/2)

lemma first_sharp (g : GRH) {t : ℝ} (ha : 0 < a) (hl : 15.16 ≤ log a) (ht : a ≤ t) :
    |first t - t^2/2| ≤ 0.0521*t^2/√a := by
  have hx := ha.trans_le ht
  have hs : 1950 ≤ √a := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 1950/2048 by norm_num)
    rw [log_div (by norm_num) (by norm_num),show (2048:ℝ) = 2^11 by norm_num,log_pow] at hh
    apply (log_le_log_iff (by norm_num) (sqrt_pos.mpr ha)).mp
    rw [log_sqrt ha.le]
    push_cast at hh
    linarith only [hh,hl,log_two_lt_d9]
  have h₂ : 2 ≤ t := by nlinarith only [hs,ht,sq_sqrt ha.le]
  have he := PrimitiveQuadratic.primitive_zeta_first_psi_bound (zeta_rh g) t h₂
  rw [first, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ArithmeticFunction.map_zero,
    mul_zero, zero_add, ← Icc_add_one_left_eq_Ioc]
  apply he.trans
  rw [le_div_iff₀ (sqrt_pos.mpr ha)]
  have hs' := sqrt_le_sqrt ht
  have h₁ : (√t/20 + 4)*√a ≤ 0.0521*t := by
    linarith only [mul_le_mul_of_nonneg_left hs' (sqrt_nonneg t),sq_sqrt hx.le,
      mul_le_mul_of_nonneg_left (hs.trans hs') (sqrt_nonneg t),hs',hs]
  linarith only [mul_le_mul_of_nonneg_left h₁ hx.le]

lemma estimate (g : GRH) {C : ℝ} (_hC : 0 ≤ C) (ha : 1 < a) (hl : 15.16 ≤ log a)
    (hab : a ≤ b) (hw : Smooth a b f d h)
    (hp : ∀ t ∈ Set.Icc a b, |h t| * t^2 ≤ C) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * Λ n) ≤
      (∫ t in Set.Ioc a b, f t) + edge f d b - edge f d a + (b-a)*(0.0521*C/√a) := by
  have hc : ContinuousOn (fun t => h t * (t^2/2)) (Set.Icc a b) := hw.cont.mul (show ContinuousOn (fun t : ℝ => t^2/2) (Set.Icc a b) by fun_prop)
  have hi := (intFirst ha hw.cont).sub (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have ha₀ : 0 < a := by linarith
  have hs := sqrt_pos.mpr ha₀
  have hir : IntegrableOn (fun _ : ℝ => 0.0521*C/√a) (Set.Ioc a b) :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hdiff := setIntegral_mono_on hi hir measurableSet_Ioc
  have hpt : ∀ t ∈ Set.Ioc a b, h t * first t - h t * (t^2/2) ≤ 0.0521*C/√a := by
    intro t ht
    have he : |first t - t^2/2| ≤ 0.0521 * t^2 / √a := first_sharp g ha₀ hl ht.1.le
    rw [← mul_sub]
    calc
      _ ≤ |h t * (first t - t^2/2)| := le_abs_self _
      _ ≤ |h t| * (0.0521 * t^2 / √a) := by rw [abs_mul]; gcongr
      _ ≤ _ := by
        rw [← mul_div_assoc,div_le_div_iff_of_pos_right hs]
        linarith only [hp t (Set.Ioc_subset_Icc_self ht)]
  specialize hdiff hpt
  simp only [Pi.sub_apply] at hdiff
  rw [integral_sub (intFirst ha hw.cont)
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),setIntegral_const,
    Real.volume_real_Ioc_of_le hab,smul_eq_mul] at hdiff
  rw [summation ha hab hw,continuous_identity hab hw,edge,edge]
  linarith only [hdiff]

end SignedReflection.Reciprocal.Window
