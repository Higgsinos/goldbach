import Chen.Estimates.Middle.ReciprocalSmallLowRows
import Second.Frames.MiddleInputs
import Second.Frames.MiddlePrincipalFee
import Second.Frames.MiddleCoeffRead

/-! Geometry and prime-window input for the finite middle cells. The old
reciprocal tables are used solely for their positive principal mass and
short-prime reciprocal sum. The grouped reflected matrix is independent. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Targets
open SignedReflection.Reciprocal.Window.Fast
open SpectralChen.Resolvent.Finite (lower)

structure MiddleSourceRow where
  lo : ℕ
  hi : ℕ
  iz : ℕ
  iy : ℕ
  oldmass : ℕ
  sigma : ℕ
  mass : ℕ
  deriving DecidableEq

namespace MiddleSourceRow

def oldFits (r : MiddleSourceRow) (p : SignedReflection.Reciprocal.S09.Row) : Prop :=
    r.lo=p.lo ∧ r.hi=p.hi ∧ r.iz=p.iz ∧ r.iy=p.iy ∧ r.oldmass=p.m ∧ r.sigma=p.s
instance (r : MiddleSourceRow) (p : SignedReflection.Reciprocal.S09.Row) : Decidable (r.oldFits p) := by unfold oldFits;infer_instance

def shellFits (r : MiddleSourceRow) (p : Lower.Row) : Prop :=
  25*r.hi=8*p.hi ∧ r.iy=8*p.iy ∧ r.iz=8*p.iz
instance (r : MiddleSourceRow) (p : Lower.Row) : Decidable (r.shellFits p) := by unfold shellFits;infer_instance

def tinyGeom (r : MiddleSourceRow) : Prop :=
  5376≤ r.hi ∧ 512≤ r.iz ∧ 1943≤ r.iy ∧ 2*r.iz+2*r.iy≤ r.hi ∧ r.hi+6≤ r.iz+3*r.iy ∧
    4∣r.iz ∧ r.iz≤1264 ∧ 1264+189+2*r.iy≤ r.hi ∧ 0< lower (r.iy-2) 256
instance (r : MiddleSourceRow) : Decidable r.tinyGeom := by unfold tinyGeom;infer_instance

def longShape (r : MiddleSourceRow) : Prop :=
  2≤ r.iy ∧ 2*r.iy+r.iz≤ r.hi ∧ 3072≤ r.hi-r.iz-r.iy+2 ∧
  (r.lo<67*128→ 624≤ r.iz ∧ 2096+2*r.iy≤ r.hi ∧
    ((1979*128≤100*(r.iy-2) ∧ 1000*(r.hi-r.iz-r.iy+2)≤1599*(r.iy-2))∨
     (2192*128≤100*(r.iy-2) ∧ 1000*(r.hi-r.iz-r.iy+2)≤1597*(r.iy-2)))) ∧
  (67*128≤ r.lo→ 800≤ r.iz ∧ 2608+2*r.iy≤ r.hi ∧ 234*128≤10*(r.iy-2) ∧
      1000*(r.hi-r.iz-r.iy+2)≤1605*(r.iy-2))
instance (r : MiddleSourceRow) : Decidable r.longShape := by unfold longShape;infer_instance

/-- The 56–62, 62–67 and 67–106 bands have the same arithmetic
predicate, but are stored in three different certified tables. -/
def longRows := SignedReflection.Reciprocal.S08.rows ++
  (SignedReflection.Reciprocal.S06.rows ++ SignedReflection.Reciprocal.S07.rows)

theorem longRows_valid {p : SignedReflection.Reciprocal.S09.Row} (hp : p ∈ longRows) :
    SignedReflection.Reciprocal.S08.valid p = true := by
  rcases List.mem_append.mp hp with h | h
  · exact List.all_eq_true.mp SignedReflection.Reciprocal.S08.rows_valid _ h
  rcases List.mem_append.mp h with h | h
  · exact List.all_eq_true.mp SignedReflection.Reciprocal.S06.checked _ h
  · exact List.all_eq_true.mp SignedReflection.Reciprocal.S07.checked _ h

def good (r : MiddleSourceRow) : Prop :=
  (if r.lo<56*128 then SignedReflection.Reciprocal.S45.rows.any (fun p=>decide (r.oldFits p))=true ∧
     Shell.current.any (fun p=>decide (r.shellFits p))=true
   else longRows.any (fun p=>decide (r.oldFits p))=true ∧r.longShape) ∧
  (r.oldmass≤ r.mass ∨ r.tinyGeom ∧ principalFeeInt r.hi r.iz r.iy r.sigma≤ r.mass)
instance (r : MiddleSourceRow) : Decidable r.good := by unfold good;infer_instance

lemma principal_and_short (r : MiddleSourceRow) (hr : r.good) (G : GRH) {N : ℕ} (hN : 0< N) (d : Cell)
    (f : Fits d r.hi r.iz r.iy) (hL : log N≤ d.b) :
    d.L N (fun _=>1)≤(N:ℝ)/6*((r.mass:ℝ)/D) ∧
      (∑ q∈d.short N,1/(q:ℝ))≤(r.sigma:ℝ)/D := by
  have hOld : d.L N (fun _=>1)≤(N:ℝ)/6*((r.oldmass:ℝ)/D) ∧
      (∑ q∈d.short N,1/(q:ℝ))≤(r.sigma:ℝ)/D := by
    have h:=hr.1
    split at h
    · obtain ⟨p,hp,hfit⟩:=List.any_eq_true.mp h.1
      obtain ⟨_,hh,hz,hy,hm,hs⟩:=of_decide_eq_true hfit
      rw [hh,hz,hy] at f
      have hbound:=SignedReflection.Reciprocal.S45.row_bound G hp f hN hL
      rw [hm,hs]
      norm_num [D] at hbound ⊢
      exact hbound
    · obtain ⟨p,hp,hfit⟩:=List.any_eq_true.mp h.1
      obtain ⟨_,hh,hz,hy,hm,hs⟩:=of_decide_eq_true hfit
      rw [hh,hz,hy] at f
      have hbound:=SignedReflection.Reciprocal.S08.valid_bound G (longRows_valid hp) f hN hL
      rw [hm,hs]
      norm_num [D] at hbound ⊢
      exact hbound
  refine ⟨?_,hOld.2⟩
  rcases hr.2 with hm|⟨hg,hm⟩
  · have hh : (r.oldmass:ℝ)≤ r.mass := by exact_mod_cast hm
    exact hOld.1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by positivity)) (by positivity))
  · obtain ⟨a,b,c,h1,h2,h3,h4,h5,hl⟩:=hg
    have g : Tiny r.hi r.iz r.iy := ⟨⟨a,b,c,h1,h2⟩,h3,h4,h5⟩
    have hh : (principalFeeInt r.hi r.iz r.iy r.sigma:ℝ)≤ r.mass := by exact_mod_cast hm
    exact (principalFeeInt_read f g G hN hL hl hOld.2).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by positivity)) (by positivity))


theorem primitive_inputs (r : MiddleSourceRow) (hr : r.good) (G : GRH) (d : Cell) (f : Fits d r.hi r.iz r.iy) :
    (∀ m,d.T5 m (middleConstantsAt (if r.lo<56*128 then 0 else if r.lo<67*128 then 1 else 2)).J
      (middleConstantsAt (if r.lo<56*128 then 0 else if r.lo<67*128 then 1 else 2)).B) ∧
    (∀ N,SpectralChen.Intervals.Fourier.spacing (d.short N) d.Q≤
       (middleConstantsAt (if r.lo<56*128 then 0 else if r.lo<67*128 then 1 else 2)).beta*exp (d.b-2*d.Y)) := by
  have hs:=hr.1
  by_cases ha : r.lo<56*128
  · simp only [ha,ite_true] at hs ⊢
    obtain ⟨p,hp,hfit⟩:=List.any_eq_true.mp hs.2
    obtain ⟨hh,hy,hz⟩:=of_decide_eq_true hfit
    have hm : Lower.Matches d p := by
      unfold Lower.Matches
      have hh' : (25:ℝ)*r.hi=8*p.hi := by exact_mod_cast hh
      have hy' : (r.iy:ℝ)=8*p.iy := by exact_mod_cast hy
      have hz' : (r.iz:ℝ)=8*p.iz := by exact_mod_cast hz
      rw [f.hh,f.hb,f.hy,f.hz]
      exact ⟨rfl,by linarith,by linarith,by linarith⟩
    exact middle_low_input d G hp hm
  · simp only [ha,ite_false] at hs ⊢
    obtain ⟨hy,hU,hh,h67,h68⟩:=hs.2
    have hsum : r.iz+r.iy≤ r.hi := by omega
    have hd : ((r.hi-r.iz-r.iy+2:ℕ):ℝ) /128=d.hi := by
      unfold Cell.hi Cell.U
      rw [f.hb,f.hy,f.hz,f.hh,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast;ring
    have hlo : ((r.iy-2:ℕ):ℝ)/128=d.lo := by
      unfold Cell.lo
      rw [f.hy,f.hh,Nat.cast_sub hy]
      ring
    have hU' : d.Y≤ d.U := by
      unfold Cell.U
      rw [f.hb,f.hy,f.hz]
      have h : (2:ℝ)*r.iy+r.iz≤ r.hi := by exact_mod_cast hU
      linarith
    have hh' : 24≤ d.hi := by
      rw [←hd]
      have h : (3072:ℝ)≤((r.hi-r.iz-r.iy+2:ℕ):ℝ) := by exact_mod_cast hh
      linarith
    by_cases hmid : r.lo<67*128
    · simp only [hmid,ite_true]
      obtain ⟨hz,hw,hshape⟩:=h67 hmid
      have hz' : 4.875≤ d.Z := by
        rw [f.hz]
        have h:(624:ℝ)≤ r.iz:=by exact_mod_cast hz
        linarith
      have hw' : 16.375≤ d.b-2*d.Y := by
        rw [f.hb,f.hy]
        have h:(2096:ℝ)+2*r.iy≤ r.hi:=by exact_mod_cast hw
        linarith
      have hshape' : (19.79≤ d.lo ∧ d.hi≤1.599*d.lo)∨(21.92≤ d.lo ∧ d.hi≤1.597*d.lo) := by
        rw [←hd,←hlo]
        rcases hshape with ⟨h1,h2⟩|⟨h1,h2⟩
        · have h1' : (1979:ℝ)*128≤100*(r.iy-2:ℕ) := by exact_mod_cast h1
          have h2' : (1000:ℝ)*(r.hi-r.iz-r.iy+2:ℕ)≤1599*(r.iy-2:ℕ) := by exact_mod_cast h2
          exact Or.inl ⟨by linarith,by linarith⟩
        · have h1' : (2192:ℝ)*128≤100*(r.iy-2:ℕ) := by exact_mod_cast h1
          have h2' : (1000:ℝ)*(r.hi-r.iz-r.iy+2:ℕ)≤1597*(r.iy-2:ℕ) := by exact_mod_cast h2
          exact Or.inr ⟨by linarith,by linarith⟩
      exact middle_second_input d G f.hh hU' hh' hz' hw' hshape'
    · simp only [hmid,ite_false]
      obtain ⟨hz,hw,h1,h2⟩:=h68 (le_of_not_gt hmid)
      have hz' : 6.25≤ d.Z := by
        rw [f.hz]
        have h:(800:ℝ)≤ r.iz:=by exact_mod_cast hz
        linarith
      have hw' : 20.375≤ d.b-2*d.Y := by
        rw [f.hb,f.hy]
        have h:(2608:ℝ)+2*r.iy≤ r.hi:=by exact_mod_cast hw
        linarith
      have h1' : 23.4≤ d.lo := by
        rw [←hlo]
        have h:(234:ℝ)*128≤10*(r.iy-2:ℕ):=by exact_mod_cast h1
        linarith
      have h2' : d.hi≤1.605*d.lo := by
        rw [←hd,←hlo]
        have h:(1000:ℝ)*(r.hi-r.iz-r.iy+2:ℕ)≤1605*(r.iy-2:ℕ):=by exact_mod_cast h2
        linarith
      exact middle_high_input d G f.hh hU' hh' hz' hw' h1' h2'
end MiddleSourceRow
end
end Second.Frames





