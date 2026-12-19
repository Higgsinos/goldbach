import Chen.Intervals.S09.S09Budget
import SpectralChen.Reflection.GlobalOrderedMarked

/-! The upper price of every ordinary mark is read from one common root.
The terminal inequalities apply to the actual active moduli. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open SpectralChen.Lanes
open SignedReflection.Targets
open Finset Real
variable {r : Row} {z : OpeningGroup} {N : ℕ}

def ordinaryReading (r : Row) (z : OpeningGroup) :=
  result z false (depth z) (r.lower z)

theorem level (h : Fact r z) (i : ℕ) :
    (ordinaryReading r z (r.k z-i)).1 = val (lane (r.one z).u (r.k z-i)) :=
  congrArg Prod.fst (view_at _ _ ((Nat.sub_le _ i).trans_lt h.fits))

theorem amount (G : GRH) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (h : Fact r z)
    (ho : Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z (ordinaryReading r z)) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), starred N (exp (r.iz/128)) q)
      ≤ B .first N (exp (r.iz/128))*units (r.debit z) := by
  let s := activeBand N (exp (r.iz/128)) (exp (r.iy/128))
  let W := fun i => 1 + (ordinaryReading r z (r.k z-i)).1
  have hB : 0 ≤ B .first N (exp (r.iz/128)) := (B_pos hn _ _).le
  have hs : ∀ p ∈ s, Nat.Prime p ∧ exp ((r.lower z:ℝ)/z.K) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((r.upper z:ℝ)/z.K) := by
    intro p hp
    obtain ⟨hp,-⟩ := mem_filter.mp hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨-,hpr,hl⟩ := mem_filter.mp hp
    rw [Row.lower,Row.upper,hr.z_eq,hr.j_eq]
    exact ⟨hpr,hl,hu⟩
  have hW : ∀ i, 0 ≤ W i := by
    intro i
    exact add_nonneg zero_le_one (view_valid _ (limit_nonneg false) (r.one z) _).1
  have hm : Monotone W := by
    intro i j hij
    have ht := anti_spec (limit_nonneg false) h.anti (Nat.sub_le_sub_left hij (r.k z))
    exact add_le_add le_rfl ht.1
  have hL : 9.875 ≤ (r.lower z:ℝ)/z.K := by rw [Row.lower,hr.z_eq]; exact hr.zmin
  have hpay := marked_bound G hk hr.hk hL h.band s hs W hW hm
  have hsum : (∑ q ∈ s, starred N (exp (r.iz/128)) q) ≤
      B .first N (exp (r.iz/128)) * (∑ p ∈ s, W (shift z.K p) / ((p:ℝ)-1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [←mul_div_assoc]
    exact ho.marked q hq
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply hpay.trans
  unfold W
  simp_rw [level h]
  exact (charge_cost _ _ _ _ _ h.band.le).le

theorem ordinary_book (G : GRH) (he : Even N) (hn : 4 ≤ N)
    (hm : r ∈ rows) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (h : Fact r (s09Group (groupIndex r))) :
    let z := s09Group (groupIndex r)
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (r.minus z) - 0.0000001) ≤
        SpectralChen.Intervals.Rows.S .first N (exp (r.iz/128)) 1 ∧
    SpectralChen.Intervals.Rows.debit .first N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (r.debit z)/2 + 0.0006401) := by
  intro z b
  obtain ⟨hi,hr⟩ := row_entry hm
  have hh : Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z (ordinaryReading r z) :=
    ordinary_result hm hn he G ha hb h.prime h.low h.late
  have hsum := amount G hn (group_dvd hi) hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (ordinaryReading r z (r.k z)).2 ≤ val (r.minus z) := by
    rw [Row.minus,fetch_lane,ordinaryReading,result,view_at _ _ h.fits]
    exact min_le_right _ _
  have hsq := small_square hr.zmin h
  have hl : 0 ≤ (ordinaryReading r z (r.k z-r.upper z)).1 :=
    (view_valid _ (limit_nonneg false) (r.one z) _).1
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · apply (hh.ordinary hl hsum).trans
    apply mul_le_mul_of_nonneg_left _ h₀
    rw [level h]
    rw [Row.plus,fetch_lane] at hsq
    linarith only [hsq]

#print axioms ordinary_book
end SignedReflection.Reciprocal.S09
