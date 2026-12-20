import Second.Frames.MiddleExactTicket
import Second.Frames.MiddleTailCore
import Second.Frames.MiddleExactRead
import Second.Frames.MiddleRowPrice
import Second.Frames.MiddleExactNormalize
import Second.Frames.MiddleSource
import Second.Frames.MiddleVRead

/-! Rational price certificates above the prefix cutoff. The two directed
logarithmic cutoff readings avoid evaluating a huge prefix sum. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Resolvent.Finite (prec lower)
open ExactMiddleRow (E rootUp divisorRat)
open SignedReflection.Reciprocal.Window.Fast (D)

structure TailMiddleRow where
  lo : ℕ
  hi : ℕ
  iz : ℕ
  iy : ℕ
  oldmass : ℕ
  sigma : ℕ
  v : ℕ
  U : ℕ
  uLo : ℕ
  uHi : ℕ
  cut : ℕ
  next : ℕ
  mass : ℕ
  fee : ℕ
  deriving DecidableEq

namespace TailMiddleRow

def a (r : TailMiddleRow) : ℚ := (r.lo:ℚ)/128
def b (r : TailMiddleRow) : ℚ := (r.hi:ℚ)/128
def Z (r : TailMiddleRow) : ℚ := (r.iz:ℚ)/128
def Y (r : TailMiddleRow) : ℚ := (r.iy:ℚ)/128
def M (r : TailMiddleRow) : ℚ := (r.mass:ℚ)/D
def S (r : TailMiddleRow) : ℚ := (r.sigma:ℚ)/D
def V0 (r : TailMiddleRow) : ℚ := (r.v:ℚ)/10^10
def uLower (r : TailMiddleRow) : ℚ := (r.uLo:ℚ)/10^9
def uUpper (r : TailMiddleRow) : ℚ := (r.uHi:ℚ)/10^9
def invRoot (r : TailMiddleRow) : ℚ := E r.uLo (2*10^9)
def G0 (r : TailMiddleRow) : ℚ := (4/15)*(1.0645*(r.uLower+2.05)-32*1.36*r.invRoot)

def tailCoeff (half : Bool) (u : ℚ) : ℚ := ∑ i∈range 3,coeffBlockRat half ⟨2,by decide⟩ i*(2*u)^i

def moment0 (r : TailMiddleRow) : ℚ :=
  0.285^2*1.06+2*0.285*1.632*1.336*r.invRoot+1.632^2*0.285*(r.uUpper+2.3)*r.invRoot^2

def moment1 (r : TailMiddleRow) : ℚ :=
  4*0.285^2*1.336+4*0.285*1.632*0.285*(r.uUpper+2.3)*r.invRoot+
      1.632^2*(2*0.285*r.invRoot+1.632*r.invRoot^2)

def decay0 (r : TailMiddleRow) : ℚ := E (r.lo*10^9-512*r.uHi) (256*10^9)
def decay1 (r : TailMiddleRow) : ℚ := E ((r.lo+2*r.iy-r.hi)*10^9-256*r.uHi) (256*10^9)

def deltaLoss (r : TailMiddleRow) : ℚ :=
  3*r.b/2*(rootUp r.S*r.decay0*tailCoeff false r.uUpper*r.moment0+
    rootUp (0.12:ℚ)*r.decay1*tailCoeff true r.uUpper*r.moment1)*2.472

def gramFee (r : TailMiddleRow) : ℚ := r.deltaLoss/r.G0
def cutFactor (r : TailMiddleRow) : ℚ := E r.iz 128/(1-E r.iz 128)
def T (r : TailMiddleRow) : ℚ := 3*(r.M+r.gramFee)/(8*r.V0*r.G0*(1-2*r.cutFactor*(1+r.gramFee/r.M)))
def endpoint (r : TailMiddleRow) : ℚ := 6*r.b*r.U*E r.lo 128/r.V0
def dBound (r : TailMiddleRow) : ℚ := r.b/r.Z*r.cutFactor
def finalFee (r : TailMiddleRow) : ℚ := r.endpoint+r.T/(1-r.dBound)

def good (r : TailMiddleRow) : Prop :=
  76*128≤ r.lo ∧ r.lo< r.hi ∧ 1000≤ r.U ∧ 0< r.iz ∧ r.iz+2≤ r.iy ∧ 0< r.mass ∧ 0< r.v ∧
  r.uLo≤ r.uHi ∧ 0< r.G0 ∧ r.U*prec≤ lower r.uHi (10^9) ∧ prec< r.U*negLower r.uLo (10^9) ∧
  r.U*prec≤ lower (r.iy-2) 128 ∧ 5*prec≤ lower r.iz 128 ∧
  0< lower r.lo 128 ∧ 0< lower r.uLo (2*10^9) ∧
  512*r.uHi≤ r.lo*10^9 ∧ r.hi≤ r.lo+2*r.iy ∧ 256*r.uHi≤(r.lo+2*r.iy-r.hi)*10^9 ∧
  0< lower (r.lo*10^9-512*r.uHi) (256*10^9) ∧ 0< lower ((r.lo+2*r.iy-r.hi)*10^9-256*r.uHi) (256*10^9) ∧
  0< lower r.iz 128 ∧ 3≤ r.cut ∧ r.next<300 ∧ r.cut≤ r.next ∧
  (divisorCut false r.next).card=(divisorCut false r.cut).card+1 ∧
  prec<(2*∏ p∈divisorCut false r.next,p)*negLower r.hi 128 ∧ divisorRat false r.cut≤2.472 ∧
  (r.oldmass≤ r.mass ∨ principalFeeInt r.hi r.iz r.iy r.sigma≤ r.mass) ∧
  E r.iz 128<1 ∧ 0≤ r.gramFee ∧ 0<1-2*r.cutFactor*(1+r.gramFee/r.M) ∧
  0≤ r.T ∧ r.dBound≤0.30 ∧ r.finalFee≤(r.fee:ℚ)/middleScale
instance (r : TailMiddleRow) : Decidable r.good := by unfold good; infer_instance

end TailMiddleRow
end
end Second.Frames

/-! The explicit analytic tail estimate is read against a directed pair
of logarithmic bounds on the integer cutoff. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.TailMiddleRow
noncomputable section
open SpectralChen.Resolvent.Finite (prec prec_pos lower lower_le)
open SpectralChen.Intervals.Rows.Ordered
open ExactMiddleRow (E E_read rootUp_read divisorRat divisorRat_cast)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma cutoff_logs (r : TailMiddleRow) (hr : r.good) : (r.uLower:ℝ)≤ log r.U ∧ log r.U≤(r.uUpper:ℝ) := by
  obtain ⟨_,_,hU,_,_,_,_,_,_,hu,hl,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hr
  have hu' : ((r.U:ℝ)*(prec:ℝ))≤ lower r.uHi (10^9) := by exact_mod_cast hu
  have hupper :=mul_le_mul_of_nonneg_left (show (0:ℝ)≤ r.U by positivity) (by positivity : (0:ℝ)≤ prec)
  have h :=hu'.trans (lower_le r.uHi (b:=10^9) (by decide))
  norm_num only [Nat.cast_ofNat] at h
  have h0 : (prec:ℝ)*r.U≤(prec:ℝ)*exp ((r.uHi:ℝ)/1000000000) := by
    simpa only [mul_comm (r.U:ℝ) (prec:ℝ)] using h
  have hh :=le_of_mul_le_mul_left h0 prec_pos
  have hU0 : (0:ℝ)<r.U := by exact_mod_cast (show 0<r.U by omega)
  constructor
  · have hlow :=exp_lt_integer (b:=10^9) (by decide) hl
    apply (le_log_iff_exp_le hU0).mpr
    unfold uLower
    push_cast
    norm_num at hlow ⊢
    exact hlow.le
  · apply (log_le_iff_le_exp hU0).mpr
    unfold uUpper
    push_cast
    norm_num at hh ⊢
    exact hh

lemma trace_read (r : TailMiddleRow) (hr : r.good) : (r.G0:ℝ)≤ columnMass (labels 15 1 r.U) colH := by
  have hlogs:=cutoff_logs r hr
  obtain ⟨_,_,hU,_,_,_,_,_,_,_,_,_,_,_,hroot,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hr
  have hU0 : 0<(r.U:ℝ) := by exact_mod_cast (show 0< r.U by omega)
  have hsqrt : √(r.U:ℝ)=exp (log r.U/2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
    rw [sq_sqrt hU0.le,pow_two,←exp_add,show log (r.U:ℝ)/2+log (r.U:ℝ)/2=log (r.U:ℝ) by ring,exp_log hU0]
  have hx : 1/√(r.U:ℝ)≤(r.invRoot:ℝ) := by
    rw [hsqrt,one_div,←exp_neg]
    have hh:=exp_le_exp.mpr (show -(log (r.U:ℝ)/2)≤ -((r.uLower:ℝ)/2) by linarith [hlogs.1])
    have he:=E_read (a:=r.uLo) (b:=2*10^9) (by decide) hroot
    exact hh.trans (by unfold invRoot uLower;push_cast at he ⊢;convert he using 1 <;> ring)
  unfold G0
  push_cast
  refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans (middleTrace_lower (show 300≤ r.U by omega))
  have hL:=mul_le_mul_of_nonneg_left (add_le_add_right hlogs.1 (2.05:ℝ)) (by norm_num : (0:ℝ)≤1.0645)
  have hR:=mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤32*1.36)
  simpa only [add_comm,div_eq_mul_inv,mul_assoc,one_mul] using sub_le_sub hL hR

lemma tailCoeff_read (half : Bool) {u : ℚ} (hu : 0≤(u:ℝ)) :
    tailMode MiddleConstants.high half (2*(u:ℝ))≤(tailCoeff half u:ℝ) := by
  unfold tailMode tailCoeff
  rw [blockP_expand]
  push_cast
  apply sum_le_sum
  intro i hi
  have hi' : i≤2 := by have h:=mem_range.mp hi;omega
  exact mul_le_mul_of_nonneg_right (coeffBlockRat_read half ⟨2,by decide⟩ hi') (pow_nonneg (by positivity) _)

lemma invRoot_upper (r : TailMiddleRow) (hr : r.good) : exp (-((r.uUpper:ℝ)/2))≤(r.invRoot:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,hlu,_,_,_,_,_,_,hroot,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hr
  have hu : (r.uLower:ℝ)≤(r.uUpper:ℝ) := by unfold uLower uUpper;push_cast;gcongr <;> exact_mod_cast hlu
  have h:=exp_le_exp.mpr (show -((r.uUpper:ℝ)/2)≤-((r.uLower:ℝ)/2) by linarith)
  have he:=E_read (a:=r.uLo) (b:=2*10^9) (by decide) hroot
  exact h.trans (by unfold invRoot uLower;push_cast at he ⊢;convert he using 1 <;> ring)

lemma moment0_read (r : TailMiddleRow) (hr : r.good) (N : ℕ) :
    exp (-2*(r.uUpper:ℝ))*tailMoment false 15 N r.U≤(r.moment0:ℝ) := by
  let u:=(r.uUpper:ℝ)
  have hu :=(cutoff_logs r hr).2
  have hx : (r.U:ℝ)≤ exp u := (log_le_iff_le_exp (by have h : 0< r.U :=lt_of_lt_of_le (by decide : 0<1000) hr.2.2.1; exact_mod_cast h)).mp hu
  have h:=tailMoment_full (K:=15) (N:=N) (by decide) (by decide) hr.2.2.1 hx
  have hl : log (r.U:ℝ)+2.3≤ u+2.3 := by linarith
  have hs : √(exp u)=exp (u/2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
    rw [sq_sqrt (exp_pos _).le,pow_two,←exp_add,show u/2+u/2=u by ring]
  rw [hs,←exp_nat_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  have hu0 : 0≤ u := by unfold u uUpper;push_cast;positivity
  have h' :=mul_le_mul_of_nonneg_left h (exp_pos (-2*u)).le
  have hscaled : exp (-2*u)*(0.285^2*1.06*exp (2*u)+2*0.285*1.632*1.336*exp u*exp (u/2)+1.632^2*0.285*(log r.U+2.3)*exp u)=
      0.285^2*1.06+2*0.285*1.632*1.336*exp (-u/2)+1.632^2*0.285*(log r.U+2.3)*(exp (-u/2))^2 := by
    have h0 : exp (-2*u)*exp (2*u)=1 := by rw [←exp_add,show -2*u+2*u=0 by ring,exp_zero]
    have h1 : exp (-2*u)*exp u*exp (u/2)=exp (-u/2) := by rw [←exp_add,←exp_add]; congr 1 <;> ring
    have h2 : exp (-2*u)*exp u=exp (-u/2)*exp (-u/2) := by rw [←exp_add,←exp_add]; congr 1 <;> ring
    calc
      _ = (0.285^2*1.06)*(exp (-2*u)*exp (2*u))+(2*0.285*1.632*1.336)*(exp (-2*u)*exp u*exp (u/2))+
        (1.632^2*0.285*(log r.U+2.3))*(exp (-2*u)*exp u) := by ring
      _ = _ := by rw [h0,h1,h2,←pow_two];ring
  have h0 : exp (-u/2)≤(r.invRoot:ℝ) := by simpa [u,neg_div] using invRoot_upper r hr
  have hR : 0≤(r.invRoot:ℝ) := (exp_pos _).le.trans h0
  have h1 :=pow_le_pow_left₀ (exp_pos (-u/2)).le h0 2
  unfold moment0
  push_cast
  change _≤0.285^2*1.06+2*0.285*1.632*1.336*(r.invRoot:ℝ)+1.632^2*0.285*(u+2.3)*(r.invRoot:ℝ)^2
  refine h'.trans ?_
  norm_num at hscaled ⊢
  rw [hscaled]
  gcongr <;> first | exact h0 | exact hl | exact h1


lemma moment1_read (r : TailMiddleRow) (hr : r.good) (N : ℕ) :
    exp (-(r.uUpper:ℝ))*tailMoment true 15 N r.U≤(r.moment1:ℝ) := by
  let u:=(r.uUpper:ℝ)
  have hu :=(cutoff_logs r hr).2
  have hx : (r.U:ℝ)≤ exp u := (log_le_iff_le_exp (by have h : 0< r.U :=lt_of_lt_of_le (by decide : 0<1000) hr.2.2.1; exact_mod_cast h)).mp hu
  have h:=tailMoment_half (K:=15) (N:=N) (by decide) (by decide) hr.2.2.1 hx
  have hl : log (r.U:ℝ)+2.3≤ u+2.3 := by linarith
  have hs : √(exp u)=exp (u/2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
    rw [sq_sqrt (exp_pos _).le,pow_two,←exp_add,show u/2+u/2=u by ring]
  rw [hs] at h
  have hu0 : 0≤ u := by unfold u uUpper;push_cast;positivity
  have h' :=mul_le_mul_of_nonneg_left h (exp_pos (-u)).le
  have hscaled : exp (-u)*(4*0.285^2*1.336*exp u+4*0.285*1.632*0.285*(log r.U+2.3)*exp (u/2)+
      1.632^2*(2*0.285*exp (u/2)+1.632))=
      4*0.285^2*1.336+4*0.285*1.632*0.285*(log r.U+2.3)*exp (-u/2)+
      1.632^2*(2*0.285*exp (-u/2)+1.632*(exp (-u/2))^2) := by
    have h0 : exp (-u)*exp u=1 := by rw [exp_neg,inv_mul_cancel₀ (exp_pos _).ne']
    have h1 : exp (-u)*exp (u/2)=exp (-u/2) := by rw [←exp_add]; congr 1 <;> ring
    have h2 : exp (-u)=(exp (-u/2))^2 := by rw [pow_two,←exp_add]; congr 1 <;> ring
    calc
      _ = (4*0.285^2*1.336)*(exp (-u)*exp u)+(4*0.285*1.632*0.285*(log r.U+2.3))*(exp (-u)*exp (u/2))+
        1.632^2*(2*0.285*(exp (-u)*exp (u/2))+1.632*exp (-u)) := by ring
      _ = _ := by rw [h0,h1,h2];ring
  have h0 : exp (-u/2)≤(r.invRoot:ℝ) := by simpa [u,neg_div] using invRoot_upper r hr
  have hR : 0≤(r.invRoot:ℝ) := (exp_pos _).le.trans h0
  have h1 :=pow_le_pow_left₀ (exp_pos (-u/2)).le h0 2
  unfold moment1
  push_cast
  change _≤4*0.285^2*1.336+4*0.285*1.632*0.285*(u+2.3)*(r.invRoot:ℝ)+1.632^2*(2*0.285*(r.invRoot:ℝ)+1.632*(r.invRoot:ℝ)^2)
  refine h'.trans ?_
  rw [hscaled]
  gcongr <;> first | exact hl | exact h0 | exact h1

lemma tail_D_read (r : TailMiddleRow) (hr : r.good) {N : ℕ} (hN : 0< N) (heven : 2∣N)
    (c : Cell) (hb : c.b=(r.b:ℝ)) (hY : c.Y=(r.Y:ℝ)) (hL : log N≤(r.b:ℝ)) :
    middleDeltaBound c (r.a:ℝ) MiddleConstants.high (r.S:ℝ) N r.U/columnMass (labels 15 N r.U) colH≤(r.gramFee:ℝ) := by
  let u:=(r.uUpper:ℝ)
  let a:=(r.a:ℝ)
  let G:=(r.G0:ℝ)
  let D:=(r.gramFee:ℝ)
  have hgood:=hr
  obtain ⟨_,_,hU,_,_,_,_,_,hG0,_,_,_,_,_,_,hE0,hE1,hE2,hx0,hx1,_,hc,hn,hcn,hcard,hprod,hcost,_,_,hD0,_,_,_,_⟩:=hgood
  have hG : 0<G := by unfold G;exact_mod_cast hG0
  have hD : 0≤ D := by unfold D;exact_mod_cast hD0
  apply middle_D_of_loss hN hG hD (trace_read r hr)
  have hσ : 0≤(r.S:ℝ) := by unfold S;push_cast;positivity
  have hu : 0≤ u := by unfold u uUpper;push_cast;positivity
  have hδ:=middleDelta_tail c hσ MiddleConstants.high constants_high_checked (U:=r.U) (N:=N) (by omega) (cutoff_logs r hr).2 (a:=a)
  have hm0:=moment0_read r hr N
  have hm1:=moment1_read r hr N
  have hp0:=tailCoeff_read false hu
  have hp1:=tailCoeff_read true hu
  have hr0:=rootUp_read hσ
  have hr1:=rootUp_read (x:=0.12) (by norm_num)
  have he0 :=E_read (a:=r.lo*10^9-512*r.uHi) (b:=256*10^9) (by decide) hx0
  have he1 :=E_read (a:=(r.lo+2*r.iy-r.hi)*10^9-256*r.uHi) (b:=256*10^9) (by decide) hx1
  have he0' : exp (2*u-a/2)≤(r.decay0:ℝ) := by
    unfold decay0
    convert he0 using 1
    congr 1
    unfold u a uUpper TailMiddleRow.a
    rw [Nat.cast_sub hE0]
    push_cast
    ring
  have he1' : exp (u+(c.b-2*c.Y-a)/2)≤(r.decay1:ℝ) := by
    unfold decay1
    convert he1 using 1
    congr 1
    rw [hb,hY]
    unfold u a uUpper TailMiddleRow.a b Y
    rw [Nat.cast_sub hE2,Nat.cast_mul,Nat.cast_sub hE1]
    push_cast
    ring
  have hL' : log (N:ℝ)≤(r.hi:ℝ)/128 := by unfold b at hL; push_cast at hL; exact hL
  have hC:=divisorLoss_budget hN heven (a:=r.hi) (b:=128) (omit7:=false) (fun h=>by cases h) (by decide : 0<128) hL' hc hn hcn hcard hprod
  rw [←divisorRat_cast] at hC
  have hC' : divisorLoss N≤2.472 := by
    have h : (divisorRat false r.cut:ℝ)≤((2.472:ℚ):ℝ) := Rat.cast_le.mpr hcost
    refine hC.trans ?_
    norm_num at h ⊢
    exact h
  have hCnon : 0≤ divisorLoss N := by
    unfold divisorLoss
    apply prod_nonneg
    intro p hp
    have hp' : (5:ℝ)< p := by exact_mod_cast (middleDivisors_prime hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hmode0 : 0≤ tailMode MiddleConstants.high false (2*u) := tailMode_nonneg _ constants_high_checked _ (by positivity)
  have hmode1 : 0≤ tailMode MiddleConstants.high true (2*u) := tailMode_nonneg _ constants_high_checked _ (by positivity)
  have htm (half : Bool) : 0≤ tailMoment half 15 N r.U := by
    unfold tailMoment
    exact sum_nonneg fun g hg=>mul_nonneg (div_nonneg (phiWeight_nonneg _) (by split_ifs <;> positivity)) (sq_nonneg _)
  have he : exp (-a/2)=exp (2*u-a/2)*exp (-2*u) := by rw [←exp_add];congr 1 <;> ring
  have he' : exp ((c.b-2*c.Y-a)/2)=exp (u+(c.b-2*c.Y-a)/2)*exp (-u) := by rw [←exp_add];congr 1 <;> ring
  have hr0pos := (sqrt_nonneg _).trans hr0
  have hr1pos := (sqrt_nonneg _).trans hr1
  have he0pos := (exp_pos _).le.trans he0'
  have he1pos := (exp_pos _).le.trans he1'
  have hp0pos := hmode0.trans hp0
  have hp1pos := hmode1.trans hp1
  have hmain0 :=mul_le_mul (mul_le_mul (mul_le_mul hr0 he0' (exp_pos _).le hr0pos) hp0 hmode0 (mul_nonneg hr0pos he0pos)) hm0 (mul_nonneg (exp_pos _).le (htm false)) (mul_nonneg (mul_nonneg hr0pos he0pos) hp0pos)
  have hmain1 :=mul_le_mul (mul_le_mul (mul_le_mul hr1 he1' (exp_pos _).le hr1pos) hp1 hmode1 (mul_nonneg hr1pos he1pos)) hm1 (mul_nonneg (exp_pos _).le (htm true)) (mul_nonneg (mul_nonneg hr1pos he1pos) hp1pos)
  rw [he,he'] at hδ
  have hδ' : middleDeltaBound c a MiddleConstants.high (r.S:ℝ) N r.U≤(r.deltaLoss:ℝ)/2.472 := by
    unfold deltaLoss
    push_cast
    rw [←hb]
    have hh:=mul_le_mul_of_nonneg_left (add_le_add hmain0 hmain1) (show 0≤3*c.b/2 by have:=c.bpos;positivity)
    have hbeta : MiddleConstants.high.beta=(0.12:ℝ) := rfl
    rw [hbeta] at hδ
    refine hδ.trans ?_
    convert hh using 1 <;> (try simp only [u,a]) <;> ring
  have hδpos : 0≤(r.deltaLoss:ℝ)/2.472 := by
    have he : (r.deltaLoss:ℝ)=G*D := by
      unfold G D gramFee
      push_cast
      field_simp [show (r.G0:ℝ)≠0 from hG.ne']
    rw [he]
    exact div_nonneg (mul_nonneg hG.le hD) (by norm_num)
  have h :=mul_le_mul hδ' hC' hCnon hδpos
  have heq : ((r.deltaLoss:ℝ)/2.472)*2.472=G*D := by unfold G D gramFee;push_cast;field_simp [show (r.G0:ℝ)≠0 from hG.ne']
  exact h.trans_eq heq
end
end Second.Frames.TailMiddleRow

/-! The analytic upper-middle price on the physical reflected row. Its
remaining factor records the full divisor budget without a mark credit. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.TailMiddleRow
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows
open SpectralChen.Resolvent.Finite (prec lower lower_le prec_pos)
open ExactMiddleRow (E E_read V_one_le)

lemma cutFactor_read (r : TailMiddleRow) (hr : r.good) : 1/(exp (r.Z:ℝ)-1)≤(r.cutFactor:ℝ) := by
  obtain ⟨_,_,_,hZ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hEz,_,_,_,_,_,_,_,hE1,_,_,_,_,_⟩:=hr
  have hx:=E_read (a:=r.iz) (b:=128) (by decide) hEz
  have hX : exp (-(r.Z:ℝ))≤(E r.iz 128:ℝ) := by simpa [Z] using hx
  have h1 : (E r.iz 128:ℝ)<1 := by exact_mod_cast hE1
  have hz : 0<(r.Z:ℝ) := by unfold Z;push_cast;positivity
  have h3 : 0< exp (r.Z:ℝ)-1 := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  unfold cutFactor
  push_cast
  rw [div_le_div_iff₀ h3 (sub_pos.mpr h1)]
  have h:=mul_le_mul_of_nonneg_right hX (exp_pos (r.Z:ℝ)).le
  rw [exp_neg,inv_mul_cancel₀ (exp_pos _).ne'] at h
  nlinarith only [h]

set_option maxHeartbeats 3000000 in
theorem tail_reflected_row (r : TailMiddleRow) (hr : r.good) {N : ℕ} (hN : 0< N) (heven : 2∣N)
    (c : Second.Rows.Cell N) (d : Cell) (hZ : d.Z=c.Z) (hY : d.Y=c.Y) (hb : d.b=c.b) (hh : d.h=1/64)
    (hZr : d.Z=(r.Z:ℝ)) (hYr : d.Y=(r.Y:ℝ)) (hbr : d.b=(r.b:ℝ))
    (ha : (r.a:ℝ)≤ log N) (hL : log N≤(r.b:ℝ)) (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z))
    (hv₀ : (r.V0:ℝ)≤ V 1 d.z) (hT : ∀ m,d.T5 m MiddleConstants.high.J MiddleConstants.high.B)
    (hprincipal : d.L N (fun _=>1)≤(N:ℝ)/6*(r.M:ℝ))
    (hshort : SpectralChen.Intervals.Fourier.mass (d.short N)≤(r.S:ℝ))
    (hspace : SpectralChen.Intervals.Fourier.spacing (d.short N) d.Q≤ MiddleConstants.high.beta*exp (d.b-2*d.Y)) :
    c.F₃≤(r.fee:ℝ)/middleScale := by
  let A:=(r.Z:ℝ)
  let B:=(r.b:ℝ)
  let M:=(r.M:ℝ)
  let Δ:=(r.gramFee:ℝ)
  let v:=(r.V0:ℝ)
  let G:=(r.G0:ℝ)
  let T:=(r.T:ℝ)
  let C:=(r.cutFactor:ℝ)
  let E0:=(r.endpoint:ℝ)
  let R:=(r.dBound:ℝ)
  have hgood:=hr
  obtain ⟨_,_,hU,hA,hY2,hM0,hv0,_,hG0,_,_,hUlo,hz,ha0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hΔ0,hden0,hT0,hR,hfee⟩:=hgood
  have hA0 : 0< A := by unfold A Z;push_cast;positivity
  have hB0 : 0<B := by change 0<(r.b:ℝ);rw [←hbr];exact d.bpos
  have hM : 0<M := by
    unfold M TailMiddleRow.M
    push_cast
    apply div_pos (by exact_mod_cast hM0)
    exact SignedReflection.Reciprocal.Window.Fast.D_pos
  have hv : 0< v := by unfold v V0;push_cast;positivity
  have hG : 0<G := by unfold G;exact_mod_cast hG0
  have hΔ : 0≤Δ := by unfold Δ;exact_mod_cast hΔ0
  have hσ : 0≤(r.S:ℝ) := by unfold S;push_cast;positivity
  have hZlo : d.Z≤ d.lo := by
    unfold Cell.lo
    rw [hZr,hYr,hh]
    unfold Z Y
    push_cast
    have ht: (r.iz:ℝ)+2≤ r.iy := by exact_mod_cast hY2
    linarith
  have hUl : (r.U:ℝ)≤ exp d.lo := by
    have h :=lower_le (r.iy-2) (b:=128) (by decide)
    have h' : ((r.U:ℝ)*(prec:ℝ))≤ lower (r.iy-2) 128 := by exact_mod_cast hUlo
    have hy : 2≤ r.iy := by omega
    have he : ((r.iy-2:ℕ):ℝ)/128=d.lo := by
      unfold Cell.lo; rw [hYr,hh,Nat.cast_sub hy]
      unfold Y;push_cast;ring
    norm_num only [Nat.cast_ofNat] at h
    rw [he] at h
    exact (mul_le_mul_iff_right₀ prec_pos).mp (by simpa [mul_comm] using h'.trans h)
  have hz' : 5≤ d.z := by
    unfold Cell.z
    rw [hZr]
    have h:=lower_le r.iz (b:=128) (by decide)
    have h' : (5:ℝ)*prec≤ lower r.iz 128 := by exact_mod_cast hz
    norm_num only [Nat.cast_ofNat] at h
    unfold Z;push_cast;exact (mul_le_mul_iff_right₀ prec_pos).mp (by simpa [mul_comm] using h'.trans h)
  have hGtrue :=trace_read r hr
  have hΔreal :=tail_D_read r hr hN heven d hbr hYr hL
  have hC :=cutFactor_read r hr
  rw [←hZr] at hC
  change 1/(d.z-1)≤ C at hC
  have hden : (0:ℝ)<1-2*C*(1+Δ/M) := by
    have h : 0<((1-2*r.cutFactor*(1+r.gramFee/r.M):ℚ):ℝ) := by exact_mod_cast hden0
    push_cast at h; exact h
  have hden' : 1-2*C*(1+Δ/M)≤1-2*(1/(d.z-1))*(1+Δ/M) := by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤2)) (by positivity : 0≤1+Δ/M)
    linarith only [hh]
  have hprice:=middle_row_price c d hN (show 15≤ r.U by omega) hZ hY hb hh ha hz' hZlo hUl hB hM hΔ hσ hG hv hGtrue hv₀ _ constants_high_checked hT hprincipal hshort hspace hΔreal (hden.trans_le hden')
  have hTreal : 3*(M+Δ)/(8*v*G*(1-2*(1/(d.z-1))*(1+Δ/M)))≤ T := by
    unfold T TailMiddleRow.T
    push_cast
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hden' (by positivity)
  have hEreal : c.b*(r.U:ℝ)/c.Bstar≤ E0 := by
    have hV:=hv₀.trans (V_one_le N d.z)
    have hVpos:=hv.trans_le hV
    have hN0 : (0:ℝ)< N := by exact_mod_cast hN
    have hN' :=(le_log_iff_exp_le hN0).mp ha
    have hNrecip : 1/(N:ℝ)≤ exp (-(r.a:ℝ)) := by rw [exp_neg,←one_div]; exact div_le_div_of_nonneg_left zero_le_one (exp_pos _) hN'
    have hdec:=E_read (a:=r.lo) (b:=128) (by decide) ha0
    have hdec' : exp (-(r.a:ℝ))≤(E r.lo 128:ℝ) := by simpa [a] using hdec
    have hrecip:=hNrecip.trans hdec'
    rw [hB,←hZ,←hb]
    change d.b*(r.U:ℝ)/((N:ℝ)/6*V N d.z)≤ E0
    unfold E0 endpoint
    push_cast
    rw [←hbr]
    calc
      _ = 6*d.b*r.U*(1/(N:ℝ))/V N d.z := by field_simp [hN0.ne',hVpos.ne'] <;> ring
      _ ≤ 6*d.b*r.U*(E r.lo 128:ℝ)/v := by
        have hcoeff : 0≤6*d.b*(r.U:ℝ) := mul_nonneg (mul_nonneg (by norm_num) d.bpos.le) (Nat.cast_nonneg _)
        exact div_le_div₀ (mul_nonneg hcoeff (ExactMiddleRow.E_nonneg r.lo 128)) (mul_le_mul_of_nonneg_left hrecip hcoeff) hv hV
      _ = _ := rfl
  have hTnon : 0≤T := by unfold T;exact_mod_cast hT0
  have hRmax : R≤0.30 := by
    have h : (r.dBound:ℝ)≤((0.30:ℚ):ℝ) := Rat.cast_le.mpr hR
    norm_num at h ⊢
    exact h
  have htail : 0≤ tailLoss N d.z r.U := by
    unfold tailLoss
    apply prod_nonneg
    intro p hp
    have hh:(5:ℝ)< p:=by exact_mod_cast (middleDivisors_prime (mem_filter.mp hp).1).2
    exact div_nonneg (by linarith) (by linarith)
  have hfbound :=hprice.trans (add_le_add hEreal (mul_le_mul_of_nonneg_left hTreal htail))
  have hd : B/(A*(exp A-1))≤ R := by
    unfold R dBound
    push_cast
    rw [←hZr,←hbr]
    have hx :=mul_le_mul_of_nonneg_left hC (show 0≤ d.b/d.Z by rw [hZr,hbr];positivity)
    have he : B/(A*(exp A-1))=(d.b/d.Z)*(1/(d.z-1)) := by simp only [A,B,Cell.z,hZr,hbr,div_eq_mul_inv,mul_inv_rev];ring
    rwa [←he] at hx
  have htail' :=tailLoss_bound (U:=r.U) hN hA0 hL (show B/(A*(exp A-1))<1 from hd.trans_lt (by linarith))
  have htail'' : tailLoss N d.z r.U≤1/(1-R) := by
    unfold Cell.z; rw [hZr]
    exact htail'.trans (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [hd]))
  have hm:=mul_le_mul_of_nonneg_right htail'' hTnon
  have hm' : tailLoss N d.z r.U*T≤T/(1-R) := by simpa [div_eq_mul_inv,mul_comm] using hm
  have hfee' : (r.finalFee:ℝ)≤(r.fee:ℝ)/middleScale := by
    have h : (r.finalFee:ℝ)≤((r.fee:ℚ)/middleScale:ℚ) := Rat.cast_le.mpr hfee
    push_cast at h
    exact h
  unfold finalFee at hfee'
  push_cast at hfee'
  change E0+T/(1-R)≤(r.fee:ℝ)/middleScale at hfee'
  linarith only [hfbound,hm',hfee']

end
end Second.Frames.TailMiddleRow

/-! Upper-middle arithmetic source certificate and physical row adapter. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.TailMiddleRow
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows
open SignedReflection.Targets
open SignedReflection.Reciprocal.Window.Fast

def source (r : TailMiddleRow) : MiddleSourceRow := ⟨r.lo,r.hi,r.iz,r.iy,r.oldmass,r.sigma,r.mass⟩

def sourceGood (r : TailMiddleRow) : Prop := 5376≤ r.hi ∧ r.source.good ∧ middleVGood r.iz r.v=true
instance (r : TailMiddleRow) : Decidable r.sourceGood := by unfold sourceGood; infer_instance

set_option maxHeartbeats 3000000 in
theorem reflected_row (G : GRH) (r : TailMiddleRow) (hr : r.good) (hs : r.sourceGood)
    {N : ℕ} (hN : 0< N) (heven : 2∣N) (c : Second.Rows.Cell N)
    (ha : (r.lo:ℝ)/128≤ log N) (hb : log N≤(r.hi:ℝ)/128)
    (hZ : c.Z=(r.iz:ℝ)/128) (hY : c.Y=(r.iy:ℝ)/128) (hc : c.b=(r.hi:ℝ)/128)
    (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z)) : c.F₃≤(r.fee:ℝ)/middleScale := by
  have hhi : (5376:ℝ)≤ r.hi := by exact_mod_cast hs.1
  have hb0 : 25/12< c.b := by rw [hc];linarith
  let d : Cell := ⟨c.Z,c.Y,c.b,1/64,by norm_num,hb0,c.Z_le_M.trans c.M_le_Y⟩
  have hfit : Fits d r.hi r.iz r.iy := ⟨rfl,hc,hZ,hY⟩
  have hfit' : Fits d r.source.hi r.source.iz r.source.iy := hfit
  have hmass :=r.source.principal_and_short hs.2.1 G hN d hfit' (by simpa [d,hc] using hb)
  have hprim :=r.source.primitive_inputs hs.2.1 G d hfit'
  have hv :=middleV_read G hs.2.2
  have hV : (r.V0:ℝ)≤ V 1 d.z := by simpa [V0,d,Cell.z,hZ] using hv
  have h56 : ¬r.lo<56*128 := by have h:=hr.1;omega
  have h67 : ¬r.lo<67*128 := by have h:=hr.1;omega
  simp only [source,h56,h67,ite_false,middleConstantsAt] at hprim
  have hT : ∀ m,d.T5 m MiddleConstants.high.J MiddleConstants.high.B := hprim.1
  have hshort : SpectralChen.Intervals.Fourier.mass (d.short N)≤(r.S:ℝ) := by simpa [SpectralChen.Intervals.Fourier.mass,S,source] using hmass.2
  have hprincipal : d.L N (fun _=>1)≤(N:ℝ)/6*(r.M:ℝ) := by simpa [M,source] using hmass.1
  exact tail_reflected_row r hr hN heven c d rfl rfl rfl rfl
    (by simpa [d,Z] using hZ) (by simpa [d,Y] using hY) (by simpa [d,b] using hc)
    (by simpa [a] using ha) (by simpa [b] using hb) hB hV hT hprincipal hshort (hprim.2 N)

end
end Second.Frames.TailMiddleRow














