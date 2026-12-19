import SpectralChen.Reflection.GlobalOrderedEarlyTable
import SpectralChen.Reflection.GlobalOrderedEarlyEstimate
import Chen.Estimates.Early.ReciprocalMicroFact
import Chen.Count.Quantitative
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

def reflectedRow (w : Row) : SignedReflection.Reciprocal.Micro.Row :=
  ⟨25*w.a,25*w.b,38,w.iy,w.t⟩

theorem match_rows : table.map reflectedRow =
    (SignedReflection.Reciprocal.Micro.rows.drop 32).take 112 := by decide +kernel

theorem in_table (he : Even N) (hl : 14 ≤ log N) (hu : log N ≤ 21) :
    ∃ w ∈ table, InRow N w := by
  let i := min 335 ⌊16*log N⌋₊
  have hx : 224 ≤ ⌊16*log N⌋₊ := Nat.le_floor (by push_cast; linarith only [hl])
  have hi : i ∈ table.map Row.a := by
    rw [present,List.mem_range'_1]
    unfold i
    omega
  obtain ⟨w,hw,ha⟩ := List.mem_map.mp hi
  refine ⟨w,hw,verified hw,he,?_,?_⟩
  · rw [ha]
    have hh : (i:ℝ) ≤ 16*log N := (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by linarith only [hl]))
    linarith only [hh]
  rw [Row.b,ha,Nat.cast_add,Nat.cast_one]
  unfold i
  rcases min_choice 335 ⌊16*log N⌋₊ with hx|hx
  · rw [hx]; push_cast; linarith only [hu]
  rw [hx]
  linarith only [Nat.lt_floor_add_one (16*log N)]

theorem weight (G : GRH) (he : Even N) (hl : 14 ≤ log N) (hu : log N ≤ 21) :
    B .first N Z * 0.004 ≤ representationWeight .first N Z := by
  obtain ⟨w,hw,h⟩ := in_table he hl hu
  have hm := List.mem_map_of_mem (f:=reflectedRow) hw
  rw [match_rows] at hm
  have hr := List.mem_of_mem_drop (List.mem_of_mem_take hm)
  apply h.success G
  have hl' : ((reflectedRow w).lo:ℝ)/400 ≤ log N := by
    dsimp only [reflectedRow]; push_cast; linarith only [h.low]
  have hu' : log N ≤ ((reflectedRow w).hi:ℝ)/400 := by
    dsimp only [reflectedRow]; push_cast; linarith only [h.top]
  simpa only [reflectedRow,Z,scale,U,Nat.cast_ofNat] using
    SignedReflection.Reciprocal.Micro.reflected G hr N h.premise.pos hl' hu'

theorem positive (G : GRH) (he : Even N) (hl : 14 ≤ log N) (hu : log N ≤ 21) :
    ∃ t ∈ rows .first N Z, good (N-t) := by
  have h := weight G he hl hu
  obtain ⟨w,_,hh⟩ := in_table he hl hu
  exact exists_good ((mul_pos (B_pos hh.premise.hn .first Z) (by norm_num)).trans_le h)

open SignedReflection.Packets.Quantitative (Rstar numerical weight_card)

theorem quantitative (G : GRH) (he : Even N) (hl : 14 ≤ log N) (hu : log N ≤ 21) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have h₁ := (weight G he hl hu).trans (weight_card N Z)
  obtain ⟨w,_,h⟩ := in_table he hl hu
  have hs := B_pos h.premise.hn .first Z
  apply numerical (density:=V N Z)
    (Nat.cast_pos.mpr h.premise.pos) (by linarith only [hl])
  · linarith only [mul_le_mul (density N) hl (by norm_num) (V_pos N Z).le]
  change 0.000970388 * B .first N Z ≤ _
  linarith only [h₁,hs]

end SpectralChen.Resolvent.Finite.Early


#print axioms SpectralChen.Resolvent.Finite.Early.quantitative
