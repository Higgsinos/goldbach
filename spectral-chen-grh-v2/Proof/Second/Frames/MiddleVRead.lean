import Second.Flow.CompactBudget
import Second.Flow.CompactCreditBudget
import Second.Early.InactiveCredit

/-! The independent small-prime product read at precisely the middle grid
endpoint. The lower bound concerns V with target one, before omissions. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows
open SignedReflection.Targets
open SignedReflection.Reciprocal.Small (points Item)

def middleVGood (iz v : ℕ) : Bool :=
  if iz<1264 then points.any (fun t=>decide (4*t.i=iz ∧ v≤ t.r)) else decide (v*iz≤738*10^7*128)

theorem middleV_read (G : GRH) {iz v : ℕ} (h : middleVGood iz v=true) : (v:ℝ)/10^10≤ V 1 (exp ((iz:ℝ)/128)) := by
  unfold middleVGood at h
  split at h
  · obtain ⟨t,ht,hfit⟩:=List.any_eq_true.mp h
    obtain ⟨hi,hv⟩:=of_decide_eq_true hfit
    have hi' : (4:ℝ)*t.i=iz := by exact_mod_cast hi
    have hh := Second.Flow.Compact.compact_mid_dimension (N:=1) ht (Z:=(iz:ℝ)/128) (by linarith [hi'])
    rw [Second.Flow.activeSurvival_eq_V] at hh
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hv) (by norm_num : (0:ℝ)≤10^10)).trans hh
  · rename_i hZ
    have hZ' : (1264:ℝ)≤ iz := by exact_mod_cast le_of_not_gt hZ
    have hz : 9.875≤(iz:ℝ)/128 := by linarith
    have hh :=Second.Flow.Compact.compact_high_dimension (N:=1) G hz
    rw [Second.Flow.activeSurvival_eq_V] at hh
    have he : (v:ℝ)*iz≤738*10^7*128 := by exact_mod_cast of_decide_eq_true h
    refine (show (v:ℝ)/10^10≤(738/1000:ℝ)/((iz:ℝ)/128) from ?_).trans hh
    apply (le_div_iff₀ (by linarith : 0<(iz:ℝ)/128)).mpr
    nlinarith only [he]

theorem inactiveCredit_eq_mark {N : ℕ} (hN : 0< N) (Z Y : ℝ) :
    Second.Flow.Compact.inactiveCredit N Z Y=Second.Early.inactiveMark N Z Y := by
  unfold Second.Flow.Compact.inactiveCredit Second.Early.inactiveMark
  congr 1
  ext q
  unfold Second.Flow.Compact.inactiveBand Second.Early.inactiveBand
  simp only [mem_filter,mem_range,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpr,hd,hn⟩,hz,hy⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN hd),hpr,hd,hz,hy⟩
  · rintro ⟨_,hpr,hd,hz,hy⟩
    exact ⟨⟨hpr,hd,hN.ne'⟩,hz,hy⟩

end
end Second.Frames





