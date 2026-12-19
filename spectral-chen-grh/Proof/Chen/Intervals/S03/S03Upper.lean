import Chen.Intervals.S03.S03Match
import Chen.Intervals.S03.S03Close
import SpectralChen.Transfer.GlobalResolventMicroFinal

/-! Read the reflected resolvent on the same cell as the two prime
readings. The integer comparison pays for the full additive error. -/
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows (B B_pos tripleWeight)
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Micro (Matches current)
open SpectralChen.Resolvent.Finite.Micro (triple_bound)
open SignedReflection.Targets Real
local notation "Upper" => SpectralChen.Intervals.Rows.Ordered.Lower.Row
set_option maxHeartbeats 1500000

theorem upper_price {r : Row} {p : Upper} {N : ℕ} (g : GRH)
    (h : r.Scene N) (hp : p ∈ current) (hacc : accepts r p = true)
    (mass : ∀ c : Cell, Matches c p → c.L N (fun _ => 1) ≤ (N:ℝ)/6*((highM p:ℝ)/S)) :
    tripleWeight .first N (exp r.Z) (exp r.Y) ≤ B .first N (exp r.Z)*r.refund := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hacc
  obtain ⟨⟨⟨⟨⟨⟨hlo,hhi⟩,hiz⟩,hiy⟩,hcoef⟩,hcheck⟩,hm,hfit,hfee⟩ := hacc
  let c : Cell := ⟨r.Z,r.Y,(r.hi:ℝ)/400,1/16,by norm_num,
    by linarith only [h.hb,h.log_bounds.1],h.lengths.1.trans r.T_le⟩
  have hc : Matches c p := ⟨rfl,by dsimp [c]; rw [hhi],
      by dsimp [c,Row.Y]; rw [hiy],by dsimp [c,Row.Z]; rw [hiz]⟩
  have hk : (r.k:ℝ)*(1/(64:ℝ)) ≤ (p.lo:ℝ)/800 := by
    have ht : (r.k:ℝ)*25 ≤ r.lo*2 := by exact_mod_cast Nat.div_mul_le_self (r.lo*2) 25
    rw [←hlo]
    linarith only [ht]
  have H := triple_bound g hp hc h.hn (by rw [←hlo]; exact h.ha)
    (by rw [←hhi]; exact h.hb) hm (mass _ hc) hcoef hcheck hk
  change tripleWeight .first N (exp r.Z) (exp r.Y) / B .first N (exp r.Z) ≤
    1/10^8 + ((highM p:ℝ)/S)*(1+(view (packet p).n 1.015 (packet p).initial r.k).1) at H
  rw [view_at _ _ hfit] at H
  rw [mul_comm,←div_le_iff₀ (B_pos h.hn _ _)]
  apply H.trans
  unfold alignedPrice at hfee
  have hf' : (100:ℝ)*(S:ℝ)^2 + 10^10*(highM p*(S+(fetch (packet p).initial.u r.k:ℝ))) ≤
      r.m*(S:ℝ)^2 := by exact_mod_cast hfee
  rw [fetch_lane] at hf'
  have hs := SpectralChen.Lanes.positive
  dsimp only [val,Row.refund]
  field_simp
  linarith only [hf']

#print axioms upper_price
end SignedReflection.Reciprocal.Micro
