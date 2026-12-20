import Second.Frames.CompactCells
import SpectralChen.Transfer.GlobalResolventExpTable

/-! Pure integer and rational witnesses for the compact F3 prices. The
positive exponential is bounded by repeated squaring. Every negative
exponential and square root has a directed rational upper enclosure. -/
namespace Second.Frames.CompactPrincipal
open SpectralChen.Resolvent.Finite (lower prec prec_pos inverse_bound)
open Real

structure NumericRow where
  lo : ℕ
  hi : ℕ
  iz : ℕ
  iy : ℕ
  hnum : ℕ
  zexp : ℕ
  wexp : ℕ
  root : ℕ
  fee : ℕ
  m : ℕ
  s : ℕ
  deriving DecidableEq

abbrev hScale : ℕ := 1000000
abbrev rScale : ℕ := 1000000000000
abbrev feeScale : ℕ := 1000000000

namespace NumericRow

def a (r : NumericRow) : ℚ := (r.lo:ℚ)/256
def b (r : NumericRow) : ℚ := (r.hi:ℚ)/256
def Z (r : NumericRow) : ℚ := (r.iz:ℚ)/256
def Y (r : NumericRow) : ℚ := (r.iy:ℚ)/256
def H (r : NumericRow) : ℚ := (r.hnum:ℚ)/hScale
def principal (r : NumericRow) : ℚ := (r.m:ℚ)/D
def sigma (r : NumericRow) : ℚ := (r.s:ℚ)/D
def zDecay (r : NumericRow) : ℚ := (r.zexp:ℚ)/rScale
def wDecay (r : NumericRow) : ℚ := (r.wexp:ℚ)/rScale
def rootBound (r : NumericRow) : ℚ := (r.root:ℚ)/rScale
def feeBound (r : NumericRow) : ℚ := (r.fee:ℚ)/feeScale

def gapNumer (r : NumericRow) : ℕ := r.lo*hScale-512*r.hnum
def gapDen : ℕ := 512*hScale
def wGapNumer (r : NumericRow) : ℕ := 256*r.hnum-(r.hi-2*r.iy)*hScale
def wGapDen : ℕ := 256*hScale

def c (r : NumericRow) : ℚ := 0.60+(r.H+3.402)/2
def P (r : NumericRow) : ℚ := 0.259*r.c^2+0.648*r.c+0.471
def hs (r : NumericRow) : ℚ := (4/15)*(0.36^2*(r.H/2+2.3)+8.01*1.14^2)
def deltaFactor (r : NumericRow) : ℚ := 6*0.368*r.P/r.b^2
def eta (r : NumericRow) : ℚ := 1-3*r.zDecay/(1-r.zDecay)
def formula (r : NumericRow) : ℚ := 1/100000000+(1.322/0.738)*r.Z/(r.H/2+2.0299999)*
    (r.principal+r.deltaFactor*r.rootBound)/r.eta^2

def shape (r : NumericRow) : Prop :=
  36≤r.H ∧ r.Z+1≤r.H/2 ∧ r.H+3.402≤r.a/2 ∧ r.H+3.402<3*(r.Y-1/64) ∧
  20.375≤r.b-2*r.Y ∧ 35.8≤r.Y-1/64 ∧ r.b-r.Z-r.Y+1/64≤1.81*(r.Y-1/64) ∧ r.Y≤r.b-r.Z-r.Y ∧
  r.lo≥106*256 ∧ r.hi>r.lo ∧ r.iz≥2528 ∧ 20*r.hi≤21*r.lo ∧ 10*r.iz≤r.lo ∧ r.hi≤12*r.iz

def decayChecks (r : NumericRow) : Prop :=
  512*r.hnum≤r.lo*hScale ∧ (r.hi-2*r.iy)*hScale≤256*r.hnum ∧ 2*r.iy≤r.hi ∧
  1000*r.hi^3*prec≤368*256^3*lower r.gapNumer gapDen ∧
  rScale*prec≤r.zexp*lower (min r.iz (64*256)) 256 ∧
  rScale*prec≤r.wexp*lower (min r.wGapNumer (64*wGapDen)) wGapDen

def numericalChecks (r : NumericRow) : Prop :=
  r.m=M r.hi r.iz r.iy ∧ r.s=S r.hi r.iz r.iy ∧ 0<r.m ∧
  0<r.eta ∧ r.zDecay<1 ∧
  0.17^2*r.sigma+0.12*r.wDecay*r.hs≤r.rootBound^2 ∧
  r.formula≤r.feeBound

def good (r : NumericRow) : Prop := r.shape ∧ r.decayChecks ∧ r.numericalChecks
instance (r : NumericRow) : Decidable r.good := by unfold good shape decayChecks numericalChecks; infer_instance

def key (r : NumericRow) : ℕ×ℕ×ℕ×ℕ := (r.lo,r.hi,r.iz,r.iy)

theorem decay_upper {a b x : ℕ} (hb : 0<b) (h : rScale*prec≤x*lower a b) :
    exp (-((a:ℝ)/b))≤(x:ℝ)/rScale := by
  have hscale : (0:ℝ)<rScale := by norm_num [rScale]
  apply (le_div_iff₀ hscale).mpr
  simpa [mul_comm] using (inverse_bound hb h)

theorem zDecay_real (r : NumericRow) (hr : r.good) : exp (-(r.iz:ℝ)/256)≤(r.zexp:ℝ)/rScale := by
  have hh:=decay_upper (a:=min r.iz (64*256)) (b:=256) (by decide) hr.2.1.2.2.2.2.1
  have hle : ((min r.iz (64*256):ℕ):ℝ)≤r.iz := by exact_mod_cast min_le_left r.iz (64*256)
  refine (exp_le_exp.mpr ?_).trans hh
  linarith

theorem wDecay_real (r : NumericRow) (hr : r.good) :
    exp ((r.hi:ℝ)/256-2*(r.iy:ℝ)/256-(r.hnum:ℝ)/hScale)≤(r.wexp:ℝ)/rScale := by
  have h1:=hr.2.1.2.1
  have h2:=hr.2.1.2.2.1
  have hh:=decay_upper (a:=min r.wGapNumer (64*wGapDen)) (b:=wGapDen) (by decide) hr.2.1.2.2.2.2.2
  have hle : ((min r.wGapNumer (64*wGapDen):ℕ):ℝ)≤r.wGapNumer := by exact_mod_cast min_le_left _ _
  have he : (r.wGapNumer:ℝ)=(256:ℝ)*r.hnum-((r.hi:ℝ)-2*r.iy)*hScale := by
    unfold wGapNumer
    rw [Nat.cast_sub h1,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h2]
    push_cast
    ring
  rw [he] at hle
  refine (exp_le_exp.mpr ?_).trans hh
  have he' : -((256*(r.hnum:ℝ)-((r.hi:ℝ)-2*r.iy)*hScale)/wGapDen)=(r.hi:ℝ)/256-2*(r.iy:ℝ)/256-(r.hnum:ℝ)/hScale := by
    norm_num [wGapDen,hScale]
    ring
  rw [←he']
  exact neg_le_neg (div_le_div_of_nonneg_right hle (by norm_num [wGapDen,hScale]))

theorem prefactor_real (r : NumericRow) (hr : r.good) :
    ((r.hi:ℝ)/256)^3*exp ((r.hnum:ℝ)/hScale-(r.lo:ℝ)/512)≤0.368 := by
  have h1:=hr.2.1.1
  have he : (r.gapNumer:ℝ)=r.lo*hScale-512*r.hnum := by
    unfold gapNumer
    rw [Nat.cast_sub h1,Nat.cast_mul,Nat.cast_mul]
    push_cast
    ring
  have hh:=inverse_bound (a:=r.gapNumer) (b:=gapDen) (x:=368*256^3) (y:=1000*r.hi^3) (by decide) hr.2.1.2.2.2.1
  push_cast at hh
  rw [he] at hh
  have he' : -(((r.lo:ℝ)*hScale-512*r.hnum)/gapDen)=(r.hnum:ℝ)/hScale-(r.lo:ℝ)/512 := by norm_num [gapDen,hScale]; ring
  rw [he'] at hh
  nlinarith only [hh]

end NumericRow
end Second.Frames.CompactPrincipal

