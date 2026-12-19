import SpectralChen.Transfer.GlobalResolventOpeningCheck
import Chen.Estimates.Upper.ReciprocalFastRows

/-! Direct membership checks for all 724 cells in the ten groups.
The three grid coordinates are exact, with no rounding at either end. -/
namespace SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09
open Lanes (val positive val_mono)

def groupIndex (r : Row) : ℕ :=
  if r.lo < 112*128 then 0 else if r.lo < 122*128 then 1 else
  if r.lo < 132*128 then 2 else if r.lo < 160*128 then 3 else
  if r.lo < 228*128 then 4 else if r.lo < 350*128 then 5 else
  if r.lo < 502*128 then 6 else if r.lo < 900*128 then 7 else
  if r.lo < 1600*128 then 8 else 9

def chkAux (r : Row) (z : OpeningGroup) :=
  decide (r.hi ≤ 128*z.H ∧ z.d = 256 ∧
    z.G + 2*r.hi ≤ r.lo+4*r.iy ∧ z.m ≤ r.m ∧ r.s ≤ z.W ∧
    106*128 ≤ r.lo ∧ r.hi ≤ 4600*128 ∧ 1264 ≤ r.iz ∧ 10*r.iz ≤ r.lo ∧
    32*r.hi ≤ 100*r.iy ∧ 2*(r.iy+r.iz) ≤ r.lo ∧ 0 < z.m ∧ 0 < z.K ∧
    (r.lo*z.K/256)*256 = r.lo*z.K ∧
    (r.iy*z.K/128)*128 = r.iy*z.K ∧
    (r.iz*z.K/128)*128 = r.iz*z.K)

def chk (r : Row) := (decide (groupIndex r < 10)) && chkAux r (s09Group (groupIndex r))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 65536 in
theorem checked_rows : rows.all chk = true := by decide +kernel

structure Entry (r : Row) (z : OpeningGroup) : Prop where
  hi : (r.hi:ℝ)/128 ≤ z.H
  gap : (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256 - (r.hi:ℝ)/128 + 2*((r.iy:ℝ)/128)
  lower : val z.m ≤ val r.m
  upper : val r.s ≤ val z.W
  low : 106 ≤ (r.lo:ℝ)/128
  max : (r.hi:ℝ)/128 ≤ 4600
  zmin : 9.875 ≤ (r.iz:ℝ)/128
  zmax : (r.iz:ℝ)/128 ≤ ((r.lo:ℝ)/128)/10
  ymin : 0.32*((r.hi:ℝ)/128) ≤ (r.iy:ℝ)/128
  sum : (r.iy:ℝ)/128+(r.iz:ℝ)/128 ≤ (r.lo:ℝ)/256
  hm : 0 < val z.m
  hk : 0 < z.K
  i_eq : (↑(r.lo*z.K/256:ℕ):ℝ)/z.K = (r.lo:ℝ)/256
  j_eq : (↑(r.iy*z.K/128:ℕ):ℝ)/z.K = (r.iy:ℝ)/128
  z_eq : (↑(r.iz*z.K/128:ℕ):ℝ)/z.K = (r.iz:ℝ)/128

theorem entry_of {r : Row} {z : OpeningGroup} (h : chkAux r z = true) : Entry r z := by
  unfold chkAux at h
  obtain ⟨hH,hd,hg,hm,hs,hl,hu,hz,hZ,hy,hY,h₀,hk,h₁,h₂,h₃⟩ := of_decide_eq_true h
  refine ⟨?_,?_,val_mono hm,val_mono hs,?_,?_,?_,?_,?_,?_,?_,hk,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hH
  · rw [hd,Nat.cast_ofNat]
    have ht : (z.G:ℝ) + 2*r.hi ≤ r.lo + 4*(r.iy:ℝ) := by exact_mod_cast hg
    change (z.G:ℝ)/256 ≤ _
    linarith only [ht]
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast hl
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hu
  · have ht : (1264:ℝ) ≤ r.iz := by exact_mod_cast hz
    linarith only [ht]
  · have ht : 10*(r.iz:ℝ) ≤ r.lo := by exact_mod_cast hZ
    linarith only [ht]
  · have ht : 32*(r.hi:ℝ) ≤ 100*r.iy := by exact_mod_cast hy
    linarith only [ht]
  · have ht : 2*((r.iy:ℝ)+r.iz) ≤ r.lo := by exact_mod_cast hY
    linarith only [ht]
  · exact div_pos (Nat.cast_pos.mpr h₀) positive
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₁
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₂
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₃

theorem row_entry {r : Row} (hr : r ∈ rows) :
    groupIndex r < 10 ∧ Entry r (s09Group (groupIndex r)) := by
  have h := List.all_eq_true.mp checked_rows r hr
  unfold chk at h
  obtain ⟨hi,he⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨of_decide_eq_true hi,entry_of he⟩

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.row_entry
