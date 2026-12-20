import Second.Early.LowUnitBlocks
import Chen.Estimates.Early.ReciprocalMicroGeometry

/-! Exact integer readings of the eight signed aggregate character
blocks for the unit phase 67. These definitions are used for the
absolute-value comparison in a single early cell. -/
namespace Second.Early.LowAblation
open Finset SignedReflection.Reciprocal.Micro

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def localCoeff (p u : ℕ) (active : Bool) : ℤ :=
  if active then 1-((p:ℤ)-1)*(if 67%p=u%p then 1 else 0)
  else (p:ℤ)-2

theorem localCoeff_read (p u : ℕ) [Fact p.Prime] (ht : 67%p≠0)
    (hu : u%p≠0) (active : Bool) :
    (localCoeff p u active:ℂ)=
      if active then lowCross p (67:ZMod p) (u:ZMod p)
      else lowPrincipal p (67:ZMod p) := by
  have ht' := lowUnit_cast (p:=p) ht
  have hu' := lowUnit_cast (p:=p) hu
  have hs := lowLocalSpectrum p (67:ZMod p) (u:ZMod p) hu'
  have hp : lowPrincipal p (67:ZMod p)=(p:ℂ)-2 := by
    unfold lowPrincipal
    exact if_pos ht'
  rw [hp] at hs
  cases active
  · simp [localCoeff,hp]
  · simp only [localCoeff,Bool.true_eq,if_true,Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_natCast]
    change (p:ℂ)-2+lowCross p (67:ZMod p) (u:ZMod p)=
      ((p:ℂ)-1)*(if ((67:ℕ):ZMod p)=(u:ZMod p) then 0 else 1) at hs
    have hz : ((67:ℕ):ZMod p)=(u:ZMod p) ↔ 67%p=u%p := by
      rw [ZMod.natCast_eq_natCast_iff]
      rfl
    by_cases he : 67%p=u%p
    · rw [if_pos (hz.mpr he)] at hs
      simp only [he,if_true,Int.cast_one]
      linear_combination -hs
    · rw [if_neg (fun h=>he (hz.mp h))] at hs
      simp only [he,if_false,Int.cast_zero]
      linear_combination -hs

def blockCoeff (A u : ℕ) : ℤ :=
  if unit105 u then localCoeff 3 u (A.testBit 0)*localCoeff 5 u (A.testBit 1)*
    localCoeff 7 u (A.testBit 2) else 0

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Each integer coefficient is exactly the product of its principal
or nonprincipal complete character blocks at the true residue. -/
theorem blockCoeff_read {A u : ℕ} (hu : unit105 u) :
    (blockCoeff A u:ℂ)=
      (if A.testBit 0 then lowCross 3 (67:ZMod 3) (u:ZMod 3)
       else lowPrincipal 3 (67:ZMod 3))*
      (if A.testBit 1 then lowCross 5 (67:ZMod 5) (u:ZMod 5)
       else lowPrincipal 5 (67:ZMod 5))*
      (if A.testBit 2 then lowCross 7 (67:ZMod 7) (u:ZMod 7)
       else lowPrincipal 7 (67:ZMod 7)) := by
  rw [blockCoeff,if_pos hu,Int.cast_mul,Int.cast_mul,
    localCoeff_read 3 u (by decide) hu.1,
    localCoeff_read 5 u (by decide) hu.2.1,
    localCoeff_read 7 u (by decide) hu.2.2]

def blockMoment (word A : ℕ) : ℤ :=
  ((List.range 105).map (fun u=>(lane word u:ℤ)*blockCoeff A u)).sum

def absoluteNumerator (word : ℕ) : ℕ :=
  ((List.range 8).map (fun A=>(blockMoment word A).natAbs)).sum

def absoluteBin (i : ℕ) : ℕ := (absoluteNumerator (box i)+47)/48

end Second.Early.LowAblation
