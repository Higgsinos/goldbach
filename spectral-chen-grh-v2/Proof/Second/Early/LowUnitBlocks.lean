import Second.Frames.BaseSpectrum
import Chen.Estimates.Early.ReciprocalMicroResidue

/-! Signed local Fourier blocks on the complete unit groups for
3, 5, and 7. The principal block and all seven nonprincipal tensor
blocks are contracted before a reciprocal mass is priced. -/
namespace Second.Early
noncomputable section
open Finset Real DirichletCharacter
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

def lowPrincipal (a : ZMod p) : ℂ := if IsUnit a then (p:ℂ)-2 else (p:ℂ)-1

def lowCross (a x : ZMod p) : ℂ :=
  if IsUnit a then -(∑ χ∈univ.erase (1:DirichletCharacter ℂ p),χ a⁻¹*χ x) else 0

theorem lowLocalSpectrum (a x : ZMod p) (hx : IsUnit x) :
    lowPrincipal p a+lowCross p a x=((p:ℂ)-1)*(if a=x then 0 else 1) := by
  by_cases ha : IsUnit a
  · have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha x
    rw [←sum_erase_add _ _ (mem_univ (1:DirichletCharacter ℂ p)),MulChar.one_apply ha.inv,MulChar.one_apply hx,mul_one] at hs
    have htot : (p.totient:ℂ)=(p:ℂ)-1 := by
      rw [Nat.totient_prime Fact.out]
      exact_mod_cast Nat.cast_sub (show 1≤p from (show p.Prime from Fact.out).one_lt.le)
    rw [htot] at hs
    simp only [lowPrincipal,lowCross,ha,if_true]
    by_cases he : a=x
    · rw [if_pos he] at hs ⊢
      linear_combination -hs
    · rw [if_neg he] at hs ⊢
      linear_combination -hs
  · have he : a≠x := fun h=>ha (h.symm ▸ hx)
    rw [lowPrincipal,lowCross,ite_eq_right ha,ite_eq_right ha,ite_eq_right he,add_zero,mul_one]

/-- Any occupied nonprincipal matching class supplies a strictly
negative cross block. It cancels the positive principal component. -/
theorem lowCross_same (hp : 3≤p) (a : ZMod p) (ha : IsUnit a) : (lowCross p a a).re=-(p:ℝ)+2 ∧ (lowCross p a a).re<0 := by
  have h := congrArg Complex.re (lowLocalSpectrum p a a ha)
  rw [lowPrincipal,ite_eq_left ha] at h
  norm_num at h
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  exact ⟨by linarith only [h],by linarith only [h,hp']⟩

variable {p}
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem lowUnit_cast {p : ℕ} [Fact p.Prime] {u : ℕ} (h : u%p≠0) : IsUnit (u:ZMod p) := by
  apply (ZMod.isUnit_iff_coprime u p).2
  exact Nat.Coprime.symm ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by intro hd; exact h (Nat.mod_eq_zero_of_dvd hd)))

def unit105 (u : ℕ) : Prop := u%3≠0 ∧ u%5≠0 ∧ u%7≠0
instance (u : ℕ) : Decidable (unit105 u) := by unfold unit105;infer_instance

def tensorPrincipal105 (t : ℕ) : ℝ :=
  (lowPrincipal 3 (t:ZMod 3)*lowPrincipal 5 (t:ZMod 5)*lowPrincipal 7 (t:ZMod 7)).re/48

def tensorResponse105 (t u : ℕ) : ℝ :=
  ((lowPrincipal 3 (t:ZMod 3)+lowCross 3 (t:ZMod 3) (u:ZMod 3))*
    (lowPrincipal 5 (t:ZMod 5)+lowCross 5 (t:ZMod 5) (u:ZMod 5))*
    (lowPrincipal 7 (t:ZMod 7)+lowCross 7 (t:ZMod 7) (u:ZMod 7))).re/48

def unitResponse105 (t u : ℕ) : ℝ := if unit105 u then tensorResponse105 t u else 0

theorem tensorResponse105_read {t u : ℕ} (hu : unit105 u) :
    tensorResponse105 t u=SignedReflection.Reciprocal.Micro.test t u := by
  obtain ⟨h3,h5,h7⟩ := hu
  unfold tensorResponse105 SignedReflection.Reciprocal.Micro.test SignedReflection.Reciprocal.Micro.pass
  rw [lowLocalSpectrum 3 _ _ (lowUnit_cast h3),lowLocalSpectrum 5 _ _ (lowUnit_cast h5),lowLocalSpectrum 7 _ _ (lowUnit_cast h7)]
  simp only [ZMod.natCast_eq_natCast_iff,decide_eq_true_eq]
  split_ifs <;> norm_num <;> tauto

theorem unitResponse105_read {t u : ℕ} (hu : unit105 u) :
    unitResponse105 t u=SignedReflection.Reciprocal.Micro.test t u := by
  unfold unitResponse105
  rw [if_pos hu,tensorResponse105_read hu]

theorem unitResponse105_bounds (t u : ℕ) : 0≤unitResponse105 t u ∧ unitResponse105 t u≤1 := by
  unfold unitResponse105
  split
  · rename_i hu
    rw [tensorResponse105_read hu]
    unfold SignedReflection.Reciprocal.Micro.test
    split <;> norm_num
  · norm_num

theorem tensorPrincipal105_pos (t : ℕ) : 0<tensorPrincipal105 t := by
  unfold tensorPrincipal105 lowPrincipal
  split_ifs <;> norm_num

/-- The joint nonprincipal response has strictly negative total on a
forbidden unit residue. The equality retains every signed cross block in the tensor contraction. -/
theorem tensorCancellation105 {t u : ℕ} (hu : unit105 u)
    (hforbidden : SignedReflection.Reciprocal.Micro.pass t u=false) :
    tensorResponse105 t u-tensorPrincipal105 t= -tensorPrincipal105 t ∧
      tensorResponse105 t u-tensorPrincipal105 t<0 := by
  rw [tensorResponse105_read hu]
  unfold SignedReflection.Reciprocal.Micro.test
  rw [hforbidden]
  norm_num
  exact tensorPrincipal105_pos t

end
end Second.Early




