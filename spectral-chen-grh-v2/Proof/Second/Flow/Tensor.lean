import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi

namespace Second.Flow

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev State (ι : Type*) := ι → Bool

/-- The local eigenvalues correspond to the unoccupied and occupied eigenspaces. -/
def eig (r : ι → ℝ) (p : ι) (b : Bool) : ℝ := if b then -1 else (r p)⁻¹

def weight (r : ι → ℝ) (p : ι) (b : Bool) : ℝ :=
  if b then 1 / (1 + r p) else r p / (1 + r p)

def trace (r : ι → ℝ) (F : State ι → ℝ) : ℝ :=
  ∑ s : State ι, (∏ p, weight r p (s p)) * F s

def mode (r : ι → ℝ) (A : Finset ι) (s : State ι) : ℝ :=
  ∏ p ∈ A, eig r p (s p)

def coeff (r : ι → ℝ) (S : State ι → ℝ) (A : Finset ι) : ℝ :=
  trace r (fun s => (S s - 1) * mode r A s)

def centered (r : ι → ℝ) (S U : State ι → ℝ) : ℝ :=
  trace r (fun s => (S s - 1) * U s)

def tilt (r : ι → ℝ) (p : ι) (u : ℝ) (b : Bool) : ℝ :=
  1 - u * r p * eig r p b

def channel (r : ι → ℝ) (p : ι) (u : ℝ) (S : State ι → ℝ) (s : State ι) : ℝ :=
  ∑ b : Bool, weight r p b * tilt r p u b * S (Function.update s p b)

lemma local_weight_pos (r : ι → ℝ) (p : ι) (hr : 0 < r p) (b : Bool) :
    0 < weight r p b := by
  cases b <;> simp [weight] <;> positivity

lemma local_trace_one (r : ι → ℝ) (p : ι) (hr : 0 < r p) :
    (∑ b : Bool, weight r p b) = 1 := by
  simp [weight]
  field_simp

lemma local_trace_eig (r : ι → ℝ) (p : ι) (hr : 0 < r p) :
    (∑ b : Bool, weight r p b * eig r p b) = 0 := by
  simp [weight, eig]
  field_simp
  ring

lemma local_trace_eig_sq (r : ι → ℝ) (p : ι) (hr : 0 < r p) :
    (∑ b : Bool, weight r p b * eig r p b ^ 2) = (r p)⁻¹ := by
  simp [weight, eig]
  field_simp
  ring

lemma tilt_pos (r : ι → ℝ) (p : ι) (hr : 0 < r p) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) (b : Bool) : 0 < tilt r p u b := by
  cases b
  · simp [tilt, eig, ne_of_gt hr]
    linarith
  · simp [tilt, eig]
    positivity

lemma local_trace_tilt (r : ι → ℝ) (p : ι) (hr : 0 < r p) (u : ℝ) :
    (∑ b : Bool, weight r p b * tilt r p u b) = 1 := by
  simp only [tilt, mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_assoc]
  rw [local_trace_one r p hr]
  have h : (∑ b : Bool, weight r p b * u * r p * eig r p b) = 0 := by
    calc
      _ = ∑ b : Bool, (u * r p) * (weight r p b * eig r p b) := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = 0 := by rw [← Finset.mul_sum, local_trace_eig r p hr, mul_zero]
  rw [h, sub_zero]

lemma channel_one (r : ι → ℝ) (p : ι) (hr : 0 < r p) (u : ℝ) :
    channel r p u (fun _ => 1) = fun _ => 1 := by
  funext s
  simp only [channel, mul_one]
  exact local_trace_tilt r p hr u

lemma channel_interval (r : ι → ℝ) (p : ι) (hr : 0 < r p) {u D : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) (S : State ι → ℝ)
    (hS : ∀ s, 0 ≤ S s ∧ S s ≤ D) (s : State ι) :
    0 ≤ channel r p u S s ∧ channel r p u S s ≤ D := by
  have hp : ∀ b, 0 ≤ weight r p b * tilt r p u b := fun b =>
    mul_nonneg (local_weight_pos r p hr b).le (tilt_pos r p hr hu hu' b).le
  constructor
  · apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (hp b) (hS _).1
  · calc
      channel r p u S s ≤ ∑ b : Bool, weight r p b * tilt r p u b * D := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (hS _).2 (hp b)
      _ = D := by rw [← Finset.sum_mul, local_trace_tilt r p hr, one_mul]

lemma channel_update (r : ι → ℝ) (p : ι) (u : ℝ) (S : State ι → ℝ)
    (s : State ι) (b : Bool) : channel r p u S (Function.update s p b) = channel r p u S s := by
  simp [channel, Function.update_idem]

/-- Splitting the normalized product trace at a single coordinate. -/
lemma trace_split (r : ι → ℝ) (p : ι) (F : State ι → ℝ) :
    trace r F = ∑ x : ({q : ι // q ≠ p} → Bool),
      (∏ q : {q : ι // q ≠ p}, weight r q (x q)) * ∑ b : Bool, weight r p b *
        F ((Equiv.funSplitAt p Bool).symm (b,x)) := by
  classical
  let e := Equiv.funSplitAt p Bool
  unfold trace
  rw [← e.symm.sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hp : ∏ q : ι, weight r q (e.symm (b,x) q) =
      weight r p b * ∏ q : {q : ι // q ≠ p}, weight r q (x q) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun q => weight r q (e.symm (b,x) q)) (Finset.mem_univ p)]
    have hsp : e.symm (b,x) p = b := by simp [e]
    rw [hsp]
    congr 1
    rw [Finset.prod_subtype (p := fun q : ι => q ≠ p) (Finset.univ.erase p) (fun q => by simp) (fun q => weight r q (e.symm (b,x) q))]
    apply Finset.prod_congr rfl
    intro q _
    simp [e, q.property]
  rw [hp]
  ring

/-- Changing the indicated coordinate has no effect on this observable. -/
def Independent (p : ι) (U : State ι → ℝ) : Prop :=
  ∀ s b, U (Function.update s p b) = U s

lemma mode_independent (r : ι → ℝ) {p : ι} {A : Finset ι} (hp : p ∉ A) :
    Independent p (mode r A) := by
  intro s b
  apply Finset.prod_congr rfl
  intro q hq
  have hne : q ≠ p := by
    intro e
    subst q
    exact hp hq
  rw [Function.update_of_ne hne]

lemma split_update (p : ι) (x : {q : ι // q ≠ p} → Bool) (a b : Bool) :
    Function.update ((Equiv.funSplitAt p Bool).symm (a,x)) p b =
      (Equiv.funSplitAt p Bool).symm (b,x) := by
  funext q
  by_cases h : q = p
  · subst q
    simp
  · simp [Function.update_of_ne h, h]

lemma independent_split {p : ι} {U : State ι → ℝ} (hU : Independent p U)
    (x : {q : ι // q ≠ p} → Bool) (a b : Bool) :
    U ((Equiv.funSplitAt p Bool).symm (a,x)) = U ((Equiv.funSplitAt p Bool).symm (b,x)) := by
  rw [← split_update p x b a, hU]

lemma channel_independent (r : ι → ℝ) (p : ι) (u : ℝ) (S : State ι → ℝ) :
    Independent p (channel r p u S) := channel_update r p u S

/-- The centered adjoint of the channel on observables without its coordinate. -/
lemma centered_channel (r : ι → ℝ) (p : ι) (hr : 0 < r p) (u : ℝ)
    (S U : State ι → ℝ) (hU : Independent p U) :
    centered r (channel r p u S) U =
      trace r (fun s => (S s - 1) * tilt r p u (s p) * U s) := by
  unfold centered
  rw [trace_split r p, trace_split r p]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  let v : Bool → State ι := fun b => (Equiv.funSplitAt p Bool).symm (b,x)
  change (∑ b : Bool, weight r p b * ((channel r p u S (v b) - 1) * U (v b))) =
    ∑ b : Bool, weight r p b * ((S (v b) - 1) * tilt r p u (v b p) * U (v b))
  have hc : ∀ b, channel r p u S (v b) = ∑ a : Bool, weight r p a * tilt r p u a * S (v a) := by
    intro b
    simp only [channel, v, split_update]
  have hUv : ∀ b, U (v b) = U (v false) := fun b => independent_split hU x b false
  have hv : ∀ b, v b p = b := by intro b; simp [v]
  simp only [hc, hUv, hv]
  have h0 := local_trace_one r p hr
  have h1 := local_trace_tilt r p hr u
  simp only [Fintype.sum_bool] at h0 h1 ⊢
  linear_combination ((weight r p true * tilt r p u true * S (v true) +
      weight r p false * tilt r p u false * S (v false) - 1) * U (v false)) * h0 +
      U (v false) * h1

lemma centered_eig_independent (r : ι → ℝ) (p : ι) (hr : 0 < r p)
    (S U : State ι → ℝ) (hS : Independent p S) (hU : Independent p U) :
    centered r S (fun s => eig r p (s p) * U s) = 0 := by
  unfold centered
  rw [trace_split r p]
  apply Finset.sum_eq_zero
  intro x _
  let v : Bool → State ι := fun b => (Equiv.funSplitAt p Bool).symm (b,x)
  have hSv : ∀ b, S (v b) = S (v false) := fun b => independent_split hS x b false
  have hUv : ∀ b, U (v b) = U (v false) := fun b => independent_split hU x b false
  have hv : ∀ b, v b p = b := by intro b; simp [v]
  change (∏ q : {q : ι // q ≠ p}, weight r q (x q)) *
    (∑ b : Bool, weight r p b * ((S (v b) - 1) * (eig r p (v b p) * U (v b)))) = 0
  simp only [hSv, hUv, hv]
  have h0 := local_trace_eig r p hr
  simp only [Fintype.sum_bool] at h0 ⊢
  linear_combination ((∏ q : {q : ι // q ≠ p}, weight r q (x q)) *
    (S (v false) - 1) * U (v false)) * h0

lemma trace_sub (r : ι → ℝ) (F G : State ι → ℝ) :
    trace r (fun s => F s - G s) = trace r F - trace r G := by
  simp only [trace, mul_sub, Finset.sum_sub_distrib]

lemma trace_mul_const (r : ι → ℝ) (F : State ι → ℝ) (c : ℝ) :
    trace r (fun s => c * F s) = c * trace r F := by
  unfold trace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma centered_channel_formula (r : ι → ℝ) (p : ι) (hr : 0 < r p) (u : ℝ)
    (S U : State ι → ℝ) (hU : Independent p U) :
    centered r (channel r p u S) U = centered r S U -
      u * r p * centered r S (fun s => eig r p (s p) * U s) := by
  rw [centered_channel r p hr u S U hU]
  unfold centered
  rw [← trace_mul_const, ← trace_sub]
  apply congrArg (trace r)
  funext s
  simp only [tilt]
  ring

/-- The difference of the two strictly positive channels gives the degree derivative. -/
lemma channel_difference (r : ι → ℝ) (p : ι) (hr : 0 < r p) {u : ℝ} (hu : 0 < u)
    (S U : State ι → ℝ) (hU : Independent p U) :
    centered r S (fun s => eig r p (s p) * U s) =
      ((r p)⁻¹ / u) * (centered r (channel r p 0 S) U - centered r (channel r p u S) U) := by
  rw [centered_channel_formula r p hr 0 S U hU, centered_channel_formula r p hr u S U hU]
  field_simp
  ring

lemma coeff_channel_outside (r : ι → ℝ) {p : ι} (hr : 0 < r p) (u : ℝ)
    (S : State ι → ℝ) {A : Finset ι} (hp : p ∉ A) :
    coeff r (channel r p u S) A = coeff r S A - u * r p * coeff r S (insert p A) := by
  change centered r (channel r p u S) (mode r A) = _
  rw [centered_channel_formula r p hr u S (mode r A) (mode_independent r hp)]
  congr 1
  congr 1
  unfold coeff centered
  simp only [mode, Finset.prod_insert hp]

lemma coeff_channel_inside (r : ι → ℝ) {p : ι} (hr : 0 < r p) (u : ℝ)
    (S : State ι → ℝ) {A : Finset ι} (hp : p ∈ A) :
    coeff r (channel r p u S) A = 0 := by
  have hA : A = insert p (A.erase p) := (Finset.insert_erase hp).symm
  conv_lhs => rw [hA]
  change centered r (channel r p u S) (mode r (insert p (A.erase p))) = 0
  have hm : mode r (insert p (A.erase p)) = fun s => eig r p (s p) * mode r (A.erase p) s := by
    funext s
    simp only [mode, Finset.prod_insert (Finset.notMem_erase p A)]
  rw [hm]
  exact centered_eig_independent r p hr _ _ (channel_independent r p u S)
    (mode_independent r (Finset.notMem_erase p A))

end
end Second.Flow


