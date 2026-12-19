import SpectralChen.Transfer.GlobalResolventPrices
import SpectralChen.Prime.GlobalStarCosts
import Chen.Estimates.Common.ReciprocalShift

/-! The 64 marked strips, with the actual local masses. Each prime lies
in the strip ending at its upper endpoint. No assumption of uniform
distribution within a strip is made. -/
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent SpectralChen.Resolvent.Prices
open High Real Finset
open scoped Classical

variable {N q i j : ℕ}

def marks (N : ℕ) := activeBand N (halfZ N) (halfY N)
def cut (N j : ℕ) := exp (edge j * log N)
def strip (N j : ℕ) := (marks N).filter fun q : ℕ =>
  cut N j < q ∧ (q:ℝ) ≤ cut N (j+1)

theorem cut_left (N : ℕ) : cut N 0 = halfZ N := by rw [cut,edge_left,halfZ]
theorem cut_right (N : ℕ) : cut N 64 = halfY N := by
  rw [cut,edge_right,halfY]
  congr 1
  ring

theorem cut_mono (N : ℕ) : Monotone (cut N) :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (edge_mono.monotone h) (log_natCast_nonneg _))

theorem mark_mem (hq : q ∈ marks N) :
    q.Prime ∧ halfZ N < q ∧ (q:ℝ) ≤ halfY N ∧ ¬ q ∣ N := by
  simp only [marks,activeBand,band,outer,mem_filter,mem_range] at hq
  exact ⟨hq.1.1.2.1,hq.1.1.2.2,hq.1.2,hq.2⟩

theorem sum_strips (N : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ marks N, f q = ∑ j ∈ range 64, ∑ q ∈ strip N j, f q := by
  have aux (k : ℕ) :
      ∑ j ∈ range k, ∑ q ∈ strip N j, f q =
        ∑ q ∈ marks N, if (q:ℝ) ≤ cut N k then f q else 0 := by
    induction k with
    | zero =>
      rw [sum_range_zero,cut_left]
      symm
      exact sum_eq_zero fun q hq => ite_eq_right (mark_mem hq).2.1.not_ge
    | succ k ih =>
      rw [sum_range_succ,ih,strip,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      by_cases hh : (q:ℝ) ≤ cut N k
      · have hh' := hh.trans (cut_mono N (Nat.le_succ k))
        simp [hh,hh',hh.not_gt]
      · simp [hh,lt_of_not_ge hh]
  rw [aux,cut_right]
  exact sum_congr rfl fun q hq => (ite_eq_left (mark_mem hq).2.2.1).symm

theorem T2_strip (g : Targets.GRH) (hL : 4600 ≤ log N) (j : ℕ) :
    ∑ q ∈ strip N j, 1/((q:ℝ)-1) ≤ 733/(num j:ℝ)+1/1000000000000 := by
  have h0 : 0 < log N := by linarith only [hL]
  have he := edge_mono.monotone (Nat.zero_le j)
  rw [edge_left] at he
  have hb : 400 ≤ edge j * log N := by
    linarith only [mul_le_mul_of_nonneg_right he h0.le,hL]
  have hc := mul_le_mul_of_nonneg_right (edge_mono.monotone (Nat.le_succ j)) h0.le
  have h := Reciprocal.t2_minus_one g hb hc (strip N j) fun q hq =>
    ⟨(mark_mem (mem_filter.mp hq).1).1,(mem_filter.mp hq).2.1.le,(mem_filter.mp hq).2.2⟩
  rw [mul_div_mul_right _ _ h0.ne'] at h
  exact h.trans (add_le_add (log_ratio j) le_rfl)

def PositiveReadings (N : ℕ) : Prop :=
  ∀ q ∈ marks N, ∀ i : ℕ, 32 ≤ i → i ≤ 180 → x i ≤ root (log q / log N) →
    starred N (halfZ N) q ≤ B .first N (halfZ N) *
      (1+1.005*((points false i:ℝ)/1000000000)) * (1/((q:ℝ)-1))

def NegativeReading (N : ℕ) : Prop :=
  (1-1.005*((points true 177:ℝ)/1000000000)) * B .first N (halfZ N) ≤
    starred N (halfZ N) 1

theorem marked_strip (g : Targets.GRH) (hN : 4 ≤ N) (hL : 4600 ≤ log N)
    (h : PositiveReadings N) (hj : j < 64) :
    (∑ q ∈ strip N j, starred N (halfZ N) q) / 2 ≤
      B .first N (halfZ N) * ((cost j:ℝ)/1000000000) := by
  have h0 : 0 < log N := by linarith only [hL]
  obtain ⟨ha,hb,hc,hd⟩ := test_result j hj
  let A : ℝ := 1 + 1.005*((points false (idx j):ℝ)/1000000000)
  have hB := B_pos hN .first (halfZ N)
  have hA : 0 ≤ A := by unfold A; positivity
  have ht (q : ℕ) (hq : q ∈ strip N j) :
      starred N (halfZ N) q ≤ B .first N (halfZ N) * A * (1/((q:ℝ)-1)) := by
    obtain ⟨hm,_,hu⟩ := mem_filter.mp hq
    have hp := (mark_mem hm).1.pos
    have hl := log_le_log (by exact_mod_cast hp : (0:ℝ) < q) hu
    rw [cut,log_exp] at hl
    apply h q hm _ ha hb
    apply hc.trans
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left ((div_le_iff₀ h0).mpr hl) _) (by norm_num)
  apply (div_le_div_of_nonneg_right (sum_le_sum ht) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_sum,mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (T2_strip g hL j) hA)
      (by norm_num : (0:ℝ) ≤ 2)).trans hd) hB.le

theorem marked_half (g : Targets.GRH) (hN : 4 ≤ N) (hL : 4600 ≤ log N)
    (h : PositiveReadings N) :
    (∑ q ∈ marks N, starred N (halfZ N) q) / 2 ≤ 0.797726086 * B .first N (halfZ N) := by
  rw [sum_strips,sum_div,← sum_cost,mul_comm, mul_sum]
  exact sum_le_sum fun j hj => marked_strip g hN hL h (mem_range.mp hj)

#print axioms marked_half
end SignedReflection.Packets.HalfLine
