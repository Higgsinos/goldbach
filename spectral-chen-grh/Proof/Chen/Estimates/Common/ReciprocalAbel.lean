import Chen.Estimates.Common.ReciprocalPsi
import Chen.Estimates.Common.ReciprocalKernel

/-! Two Abel identities. Applying the ordinary formula to x G(x) with
coefficients Λ(n), then subtracting its application to G(x) with
coefficients n Λ(n), introduces the integrated summatory function. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset MeasureTheory
open scoped ArithmeticFunction

variable {a b u v : ℝ}
set_option maxHeartbeats 600000

private lemma abel (c : ℕ → ℝ) (w d : ℝ → ℝ) (ha : 1 < a) (hab : a ≤ b)
    (hc : ContinuousOn d (Set.Icc a b)) (hd : ∀ x ∈ Set.Icc a b, HasDerivAt w (d x) x) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w k * c k =
      w b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - w a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k) -
      ∫ t in Set.Ioc a b, d t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
  have he : Set.EqOn (deriv w) d (Set.Icc a b) := fun x hx => (hd x hx).deriv
  rw [sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ a) hab
    (fun x hx => (hd x hx).differentiableAt) (hc.congr he).integrableOn_Icc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    rw [he (Set.Ioc_subset_Icc_self hx)]

def J (a b : ℝ) := ∫ t in Set.Ioc a b, G t * psi t

lemma abel_one (ha : 1 < a) (hab : a ≤ b) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n * Λ n) =
      F b * psi b - F a * psi a + J a b := by
  rw [abel (fun n => Λ n) F (fun t => -G t) ha hab (contG ha).neg
    (fun _ hx => derivF (ha.trans_le hx.1))]
  simp only [neg_mul, integral_neg, sub_neg_eq_add, psi, J]

private def moment (t : ℝ) := ∑ n ∈ Icc 0 ⌊t⌋₊, (n:ℝ) * Λ n

private lemma first_eq (x : ℝ) : first x = x * psi x - moment x := by
  simp only [first, sub_mul, sum_sub_distrib, psi, moment, mul_sum]

lemma intG (ha : 1 < a) :
    IntegrableOn (fun t => G t * psi t) (Set.Icc a b) :=
  integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith) (contG ha).integrableOn_Icc

lemma intH (ha : 1 < a) :
    IntegrableOn (fun t => H t * first t) (Set.Icc a b) := by
  have h₁ : IntegrableOn (fun t => H t * t * psi t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith)
      ((contH ha).mul (continuousOn_id' _)).integrableOn_Icc
  have h₂ : IntegrableOn (fun t => H t * moment t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (fun n => (n:ℝ) * Λ n) (by linarith)
      (contH ha).integrableOn_Icc
  simp only [first_eq, mul_sub, ← mul_assoc]
  exact h₁.sub h₂

lemma abel_two (ha : 1 < a) (hab : a ≤ b) :
    J a b = G b * first b - G a * first a +
      ∫ t in Set.Ioc a b, H t * first t := by
  have h₁ := abel (fun n => Λ n) (fun t => G t * t) (fun t => -H t * t + G t) ha hab
    (((contH ha).neg.mul (continuousOn_id' _)).add (contG ha))
    (fun t ht => by simpa using (derivG (ha.trans_le ht.1)).fun_mul (hasDerivAt_id' t))
  have h₂ := abel (fun n => (n:ℝ) * Λ n) G (fun t => -H t) ha hab (contH ha).neg
    (fun _ hx => derivG (ha.trans_le hx.1))
  have hi : IntegrableOn (fun t => (-H t * t + G t) * psi t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith : 0 ≤ a)
      (((contH ha).neg.mul (continuousOn_id' _)).add (contG ha)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => -H t * moment t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => (n:ℝ) * Λ n) (by linarith : 0 ≤ a)
      (contH ha).neg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have he : (∫ t in Set.Ioc a b, (-H t * t + G t) * psi t) -
      (∫ t in Set.Ioc a b, -H t * moment t) =
      J a b - ∫ t in Set.Ioc a b, H t * first t := by
    rw [← integral_sub hi hj, J, ← integral_sub ((intG ha).mono_set Set.Ioc_subset_Icc_self)
      ((intH ha).mono_set Set.Ioc_subset_Icc_self)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by
      rw [first_eq]
      ring
  rw [first_eq b, first_eq a]
  simp only [mul_assoc] at h₁
  unfold psi moment at he ⊢
  linarith only [h₁,h₂,he]

end SignedReflection.Reciprocal
