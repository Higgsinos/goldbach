import Second.Flow.Bounds
import Second.Rows.Restoration

/-! The joint physical sample with virtual coordinates for inactive primes.
Each actual coordinate is a point mass, while an inactive coordinate has
its unperturbed Bernoulli distribution. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical
namespace Density

open Second.Flow
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def localDensity (r : ι → ℝ) (active : ι → Prop) [DecidablePred active]
    (hit : State ι) (p : ι) (b : Bool) : ℝ :=
  if active p then if b = hit p then (Second.Flow.weight r p b)⁻¹ else 0 else 1

def row (r : ι → ℝ) (active : ι → Prop) [DecidablePred active]
    (hit s : State ι) : ℝ := ∏ p, localDensity r active hit p (s p)

theorem local_nonneg (r : ι → ℝ) (hr : ∀ p, 0 < r p)
    (active : ι → Prop) [DecidablePred active] (hit : State ι) (p : ι) (b : Bool) :
    0 ≤ localDensity r active hit p b := by
  unfold localDensity
  split_ifs
  · exact inv_nonneg.mpr (local_weight_pos r p (hr p) b).le
  · exact le_rfl
  · norm_num

theorem row_nonneg (r : ι → ℝ) (hr : ∀ p, 0 < r p)
    (active : ι → Prop) [DecidablePred active] (hit s : State ι) :
    0 ≤ row r active hit s := prod_nonneg fun p _ => local_nonneg r hr active hit p (s p)

theorem local_trace (r : ι → ℝ) (hr : ∀ p, 0 < r p)
    (active : ι → Prop) [DecidablePred active] (hit : State ι) (p : ι) :
    ∑ b : Bool, Second.Flow.weight r p b * localDensity r active hit p b = 1 := by
  by_cases ha : active p
  · simp only [localDensity,ha,ite_true]
    have hh : ∀ b : Bool, Second.Flow.weight r p b *
        (if b = hit p then (Second.Flow.weight r p b)⁻¹ else 0) =
        if b = hit p then 1 else 0 := by
      intro b
      split <;> simp [ne_of_gt (local_weight_pos r p (hr p) b)]
    simp [hh]
  · simpa only [localDensity,ha,ite_false,mul_one] using local_trace_one r p (hr p)

theorem local_trace_mode (r : ι → ℝ) (hr : ∀ p, 0 < r p)
    (active : ι → Prop) [DecidablePred active] (hit : State ι) (p : ι) :
    ∑ b : Bool, Second.Flow.weight r p b * (localDensity r active hit p b * eig r p b) =
      if active p then eig r p (hit p) else 0 := by
  by_cases ha : active p
  · simp only [localDensity,ha,ite_true]
    have hh : ∀ b : Bool, Second.Flow.weight r p b *
        ((if b = hit p then (Second.Flow.weight r p b)⁻¹ else 0)*eig r p b) =
        if b = hit p then eig r p (hit p) else 0 := by
      intro b
      split
      · rename_i he
        rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt (local_weight_pos r p (hr p) b)),he,one_mul]
      · ring
    rw [sum_congr rfl (fun b _ => hh b)]
    simp
  · simpa only [localDensity,ha,ite_false,one_mul] using local_trace_eig r p (hr p)

theorem trace_row (r : ι → ℝ) (hr : ∀ p, 0 < r p) (active : ι → Prop)
    [DecidablePred active] (hit : State ι) : trace r (row r active hit) = 1 := by
  unfold row
  rw [trace_factorized]
  exact prod_eq_one fun p _ => local_trace r hr active hit p

def expectedMode (r : ι → ℝ) (active : ι → Prop) [DecidablePred active]
    (hit : State ι) (A : Finset ι) : ℝ :=
  if ∀ p ∈ A, active p then mode r A hit else 0

theorem trace_row_mode (r : ι → ℝ) (hr : ∀ p, 0 < r p) (active : ι → Prop)
    [DecidablePred active] (hit : State ι) (A : Finset ι) :
    trace r (fun s => row r active hit s * mode r A s) =
      expectedMode r active hit A := by
  have he : (fun s => row r active hit s * mode r A s) =
      fun s => ∏ p, localDensity r active hit p (s p) *
        (if p ∈ A then eig r p (s p) else 1) := by
    funext s
    unfold row mode
    rw [prod_mul_distrib,prod_ite,prod_const_one,mul_one]
    simp [filter_mem_eq_inter]
  rw [he,trace_factorized r (fun p b => localDensity r active hit p b * (if p ∈ A then eig r p b else 1))]
  have hh (p : ι) :
      (∑ b : Bool, Second.Flow.weight r p b *
        (localDensity r active hit p b * if p ∈ A then eig r p b else 1)) =
        if p ∈ A then (if active p then eig r p (hit p) else 0) else 1 := by
    by_cases h : p ∈ A
    · simpa only [h,ite_true] using local_trace_mode r hr active hit p
    · simpa only [h,ite_false,mul_one] using local_trace r hr active hit p
  simp only [hh]
  rw [prod_ite,prod_const_one,mul_one]
  simp only [filter_mem_eq_inter,univ_inter]
  unfold expectedMode mode
  split_ifs with h
  · apply prod_congr rfl
    intro p hp
    simp [h p hp]
  · push Not at h
    obtain ⟨p,hp,hna⟩ := h
    exact prod_eq_zero hp (by simp [hna])

/-- A function depending only on actual coordinates is reproduced by the
joint row density, after averaging every virtual coordinate. -/
theorem trace_row_observable (r : ι → ℝ) (hr : ∀ p, 0 < r p)
    (active : ι → Prop) [DecidablePred active] (hit : State ι) (U : State ι → ℝ)
    (hU : ∀ s, (∀ p, active p → s p = hit p) → U s = U hit) :
    trace r (fun s => row r active hit s * U s) = U hit := by
  have he : (fun s => row r active hit s * U s) =
      fun s => U hit * row r active hit s := by
    funext s
    by_cases h : ∀ p, active p → s p = hit p
    · rw [hU s h,mul_comm]
    · push Not at h
      obtain ⟨p,hp,hn⟩ := h
      have hz : row r active hit s = 0 := by
        unfold row
        exact prod_eq_zero (mem_univ p) (by simp [localDensity,hp,hn])
      simp [hz]
  rw [he,trace_mul_const,trace_row r hr active hit,mul_one]

/-- A finite physical measure assembled from the exact conditional row
laws. The weight function includes a chosen progression, normalization
and the actual deleted Mangoldt weight. -/
def measure (r : ι → ℝ) (active : ι → Prop) [DecidablePred active]
    (S : Finset ℕ) (f : ℕ → ℝ) (hit : ℕ → State ι) (s : State ι) : ℝ :=
  ∑ n ∈ S, f n * row r active (hit n) s

theorem measure_nonneg (r : ι → ℝ) (hr : ∀ p, 0 < r p)
    (active : ι → Prop) [DecidablePred active]
    (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ S, 0 ≤ f n)
    (hit : ℕ → State ι) (s : State ι) :
    0 ≤ measure r active S f hit s :=
  sum_nonneg fun n hn => mul_nonneg (hf n hn) (row_nonneg r hr active (hit n) s)

theorem trace_measure (r : ι → ℝ) (active : ι → Prop) [DecidablePred active]
    (S : Finset ℕ) (f : ℕ → ℝ) (hit : ℕ → State ι) (U : State ι → ℝ) :
    trace r (fun s => measure r active S f hit s * U s) =
      ∑ n ∈ S, f n * trace r (fun s => row r active (hit n) s * U s) := by
  unfold trace measure
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro s hs
  ring

theorem coeff_measure (r : ι → ℝ) (hr : ∀ p, 0 < r p)
    (active : ι → Prop) [DecidablePred active]
    (S : Finset ℕ) (f : ℕ → ℝ) (hit : ℕ → State ι) (A : Finset ι) :
    coeff r (measure r active S f hit) A =
      (∑ n ∈ S, f n * expectedMode r active (hit n) A) - trace r (mode r A) := by
  unfold coeff
  have he : (fun s => (measure r active S f hit s-1)*mode r A s) =
      fun s => measure r active S f hit s * mode r A s - mode r A s := by
    funext s
    ring
  rw [he,trace_sub,trace_measure]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [trace_row_mode r hr]

theorem trace_measure_observable (r : ι → ℝ) (hr : ∀ p, 0 < r p)
    (active : ι → Prop) [DecidablePred active]
    (S : Finset ℕ) (f : ℕ → ℝ) (hit : ℕ → State ι) (U : State ι → ℝ)
    (hU : ∀ a s, (∀ p, active p → s p = a p) → U s = U a) :
    trace r (fun s => measure r active S f hit s * U s) = ∑ n ∈ S, f n * U (hit n) := by
  rw [trace_measure]
  apply sum_congr rfl
  intro n hn
  rw [trace_row_observable r hr active _ U (hU _)]

end Density
end Second.Rows


