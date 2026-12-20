import Second.Frames.BaseMoments15
import SpectralChen.Transfer.GlobalResolventExpTable

/-! Directed numerical bounds for the three middle-window conductor
moments, checked from elementary exponential enclosures. -/
open Real
namespace Second.Frames
noncomputable section
open SpectralChen.Resolvent.Finite (lower prec log_bound)

structure MiddleConstants where
  B : ℝ
  J : ℝ
  beta : ℝ
  R₂3 : ℝ
  R₄3 : ℝ
  R₂15 : ℝ
  R₄15 : ℝ

def MiddleConstants.low : MiddleConstants := ⟨0.961,0.492,0.22,1.260570316,1.722774646,1.876631472,3.828234977⟩
def MiddleConstants.middle : MiddleConstants := ⟨0.962,0.465,0.162,1.243934285,1.667680046,1.825951765,3.610184921⟩
def MiddleConstants.high : MiddleConstants := ⟨0.962,0.446,0.12,1.231603236,1.628060302,1.789655764,3.458389377⟩

def MiddleConstants.positive (r : MiddleConstants) : Prop :=
  0≤ r.B ∧ 0≤ r.J ∧ 0≤ r.beta ∧ 0≤ r.R₂3 ∧ 0≤ r.R₄3 ∧ 0≤ r.R₂15 ∧ 0≤ r.R₄15

def MiddleConstants.checked (r : MiddleConstants) : Prop :=
  r.positive ∧
  r.B^2+(r.B+r.J*1.098612289)^2≤2*r.R₂3^2 ∧
  r.B^4+(r.B+r.J*1.098612289)^4≤2*r.R₄3^2 ∧
  r.B^2+(r.B+r.J*1.098612289)^2+3*(r.B+r.J*1.609437913)^2+3*(r.B+r.J*2.708050202)^2≤8*r.R₂15^2 ∧
  r.B^4+(r.B+r.J*1.098612289)^4+3*(r.B+r.J*1.609437913)^4+3*(r.B+r.J*2.708050202)^4≤8*r.R₄15^2

theorem constants_low_checked : MiddleConstants.low.checked := by norm_num [MiddleConstants.checked,MiddleConstants.positive,MiddleConstants.low]
theorem constants_middle_checked : MiddleConstants.middle.checked := by norm_num [MiddleConstants.checked,MiddleConstants.positive,MiddleConstants.middle]
theorem constants_high_checked : MiddleConstants.high.checked := by norm_num [MiddleConstants.checked,MiddleConstants.positive,MiddleConstants.high]

theorem log3_middle : log 3≤1.098612289 := by
  have h : 3*prec≤ lower 1098612289 1000000000 := by decide +kernel
  exact (log_bound (x:=3) (a:=1098612289) (b:=1000000000) (by decide) (by decide) h).trans_eq (by norm_num)

theorem log5_middle : log 5≤1.609437913 := by
  have h : 5*prec≤ lower 1609437913 1000000000 := by decide +kernel
  exact (log_bound (x:=5) (a:=1609437913) (b:=1000000000) (by decide) (by decide) h).trans_eq (by norm_num)

theorem log15_middle : log 15≤2.708050202 := by
  have h : 15*prec≤ lower 2708050202 1000000000 := by decide +kernel
  exact (log_bound (x:=15) (a:=2708050202) (b:=1000000000) (by decide) (by decide) h).trans_eq (by norm_num)

theorem MiddleConstants.moments (r : MiddleConstants) (hr : r.checked) :
  r.B^2+(r.B+r.J*log 3)^2≤2*r.R₂3^2 ∧
  r.B^4+(r.B+r.J*log 3)^4≤2*r.R₄3^2 ∧
  r.B^2+(r.B+r.J*log 3)^2+3*(r.B+r.J*log 5)^2+3*(r.B+r.J*log 15)^2≤8*r.R₂15^2 ∧
  r.B^4+(r.B+r.J*log 3)^4+3*(r.B+r.J*log 5)^4+3*(r.B+r.J*log 15)^4≤8*r.R₄15^2 := by
  obtain ⟨⟨hB,hJ,hβ,h2,h4,h2',h4'⟩,hm2,hm4,hm2',hm4'⟩:=hr
  have h3 (i : ℕ) : (r.B+r.J*log 3)^i≤(r.B+r.J*1.098612289)^i :=
    pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_nonneg (by norm_num)))) (add_le_add_right (mul_le_mul_of_nonneg_left log3_middle hJ) _) _
  have h5 (i : ℕ) : (r.B+r.J*log 5)^i≤(r.B+r.J*1.609437913)^i :=
    pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_nonneg (by norm_num)))) (add_le_add_right (mul_le_mul_of_nonneg_left log5_middle hJ) _) _
  have h15 (i : ℕ) : (r.B+r.J*log 15)^i≤(r.B+r.J*2.708050202)^i :=
    pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_nonneg (by norm_num)))) (add_le_add_right (mul_le_mul_of_nonneg_left log15_middle hJ) _) _
  exact ⟨by linarith only [h3 2,hm2],by linarith only [h3 4,hm4],by linarith only [h3 2,h5 2,h15 2,hm2'],by linarith only [h3 4,h5 4,h15 4,hm4']⟩

end
end Second.Frames

