import SpectralChen.Prime.GlobalMiddleReading
import SpectralChen.Reflection.GlobalOrderedMarked

/-! Keep the missing prime marks on the same row as the reflected price.
A prime dividing N cannot occur as an active mark. Its whole constant
coordinate is available for this comparison. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open SignedReflection.Targets Finset Real
variable {N i j u K : ℕ} {Z Y t : ℝ} {W : SignedStep.Bounds}

theorem paid_marks (h : Reading N Z Y t i j K W) (F : ℕ → ℝ)
    (he : ∀ l, F l = 1 + (W (i-l)).1) (hl : ∀ l, 1 ≤ F l) :
    (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) +
      B .first N (exp Z) * rebate N Z Y ≤
      B .first N (exp Z) * (∑ q ∈ band N (exp Z) (exp Y), F (Lanes.shift K q) / ((q:ℝ)-1)) := by
  have hp := (B_pos h.geo.hn .first (exp Z)).le
  rw [mul_sum,←sum_filter_add_sum_filter_not (band N (exp Z) (exp Y)) (fun p => p ∣ N)]
  rw [add_comm,rebate,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro q hq
    have hpr := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.1
    have hq' : (1:ℝ) < q := by exact_mod_cast hpr.one_lt
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hl _) (sub_nonneg.mpr hq'.le)) hp
  apply sum_le_sum
  intro q hq
  rw [he,←mul_div_assoc]
  exact h.marked q hq

theorem all_marks (g : GRH) (hK : K ∣ 32) (h : Reading N Z Y t i j K W)
    (hz : Z = (u:ℝ)/K) (hb : u < j) (ha : Antitone W)
    (hw : ∀ k, 0 ≤ (W k).1) :
    (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) +
      B .first N (exp Z) * rebate N Z Y ≤
      B .first N (exp Z) *
        ((∑ l ∈ Ioc u j, Lanes.val (tick K l)*(1+(W (i-l)).1)) +
          Lanes.val (extra K j)*(1+(W (i-j)).1)) := by
  let F := fun l => 1+(W (i-l)).1
  have hs : ∀ p ∈ band N (exp Z) (exp Y), Nat.Prime p ∧ exp ((u:ℝ)/K) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((j:ℝ)/K) := by
    intro p hp
    obtain ⟨hq,hle⟩ := mem_filter.mp hp
    obtain ⟨-,hpr,hl⟩ := mem_filter.mp hq
    rw [←hz,h.cutoff]
    exact ⟨hpr,hl,hle⟩
  have hF : ∀ l, 1 ≤ F l := fun l => le_add_of_nonneg_right (hw _)
  have hm : Monotone F := by
    intro a b hab
    exact add_le_add le_rfl (ha (Nat.sub_le_sub_left hab i)).1
  have hu := h.geo.zmin
  rw [hz] at hu
  apply (paid_marks h F (fun _ => rfl) hF).trans
  exact mul_le_mul_of_nonneg_left
    (Lanes.marked_bound_base g hK h.grid_pos hu hb _ hs F
      (fun l => zero_le_one.trans (hF l)) hm) (B_pos h.geo.hn .first (exp Z)).le

end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.all_marks
