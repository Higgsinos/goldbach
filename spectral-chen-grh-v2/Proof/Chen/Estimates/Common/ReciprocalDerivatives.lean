import SpectralChen.Reflection.GlobalOrderedWindow
import Mathlib

/-! Bounds for the corrected quadratic window before applying a shoulder. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

set_option maxHeartbeats 1200000
variable (d : Cell) {x t X : ℝ}

def R (x : ℝ) := 1 - correction x / d.b
def R1 (x : ℝ) := -(1+x+x^2+x^3)/d.b
def R2 (x : ℝ) := -(1+2*x+3*x^2)/d.b
def P (x : ℝ) := x*(1-x)*R d x
def P1 (x : ℝ) := (1-2*x)*R d x + x*(1-x)*R1 d x
def P2 (x : ℝ) := -2*R d x + 2*(1-2*x)*R1 d x + x*(1-x)*R2 d x

lemma poly_eq (hx : 0 ≤ x) (hx' : x ≤ 1) : P d x = d.W x := by
  rw [W,w,ite_eq_left ⟨hx,hx'⟩]
  rfl

lemma R_bounds (hb : 42 ≤ d.b) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ R d x ∧ R d x ≤ 1 ∧ |R1 d x| ≤ 0.1 ∧ |R2 d x| ≤ 0.15 := by
  have h₀ := d.bpos
  refine ⟨?_,?_,?_,?_⟩
  · rw [R,sub_nonneg,div_le_one h₀,correction]
    linarith only [hb,hx',pow_le_one₀ hx hx' (n:=2),pow_le_one₀ hx hx' (n:=3),
      pow_le_one₀ hx hx' (n:=4)]
  · unfold R correction
    exact sub_le_self _ (by positivity)
  · rw [R1,abs_div,abs_neg,abs_of_nonneg (by positivity),abs_of_pos h₀,div_le_iff₀ h₀]
    linarith only [hb,hx',pow_le_one₀ hx hx' (n:=2),pow_le_one₀ hx hx' (n:=3)]
  · rw [R2,abs_div,abs_neg,abs_of_nonneg (by positivity),abs_of_pos h₀,div_le_iff₀ h₀]
    linarith only [hb,hx',pow_le_one₀ hx hx' (n:=2)]

lemma P_bounds (hb : 42 ≤ d.b) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ P d x ∧ P d x ≤ x ∧ x*P d x ≤ 4/27 ∧ |P1 d x| ≤ 1.025 ∧ |P2 d x| ≤ 2.25 := by
  obtain ⟨hr,hr',h₁,h₂⟩ := R_bounds d hb hx hx'
  have h₀ := mul_nonneg hx (sub_nonneg.mpr hx')
  have h₃ : x*(1-x) ≤ 1/4 := by nlinarith only [sq_nonneg (x-1/2)]
  have h₄ : |1-2*x| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h₅ : P d x ≤ x*(1-x) := mul_le_of_le_one_right h₀ hr'
  refine ⟨mul_nonneg h₀ hr, h₅.trans (mul_le_of_le_one_right hx (sub_le_self _ hx)),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₅ hx,
      mul_nonneg (sq_nonneg (x-2/3)) (by linarith : 0 ≤ x+1/3)]
  · unfold P1
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg h₀]
    linarith only [mul_le_mul h₄ hr' hr zero_le_one,
      mul_le_mul h₃ h₁ (abs_nonneg _) (by norm_num)]
  · unfold P2
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add_left (abs_add_le _ _) _)
    simp only [abs_mul,abs_neg,abs_of_nonneg hr,abs_of_nonneg h₀,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hr',mul_le_mul h₄ h₁ (abs_nonneg _) zero_le_one,
      mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num)]

lemma derivR (x : ℝ) : HasDerivAt (R d) (R1 d x) x := by
  have h := hasDerivAt_id' x
  convert (((((h.add ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).add
    ((h.pow 4).div_const 4)).div_const d.b).const_sub 1) using 1
  all_goals first | rfl | (norm_num [R1]; ring)

lemma derivR1 (x : ℝ) : HasDerivAt (R1 d) (R2 d x) x := by
  have h := hasDerivAt_id' x
  convert ((((h.const_add 1).add (h.pow 2)).add (h.pow 3)).neg.div_const d.b) using 1
  all_goals first | rfl | (norm_num [R2] <;> ring)

lemma derivP (x : ℝ) : HasDerivAt (P d) (P1 d x) x := by
  have h := hasDerivAt_id' x
  convert (h.mul (h.const_sub 1)).mul (derivR d x) using 1
  all_goals first | rfl | (simp only [P1,Pi.mul_apply]; ring)

lemma derivP1 (x : ℝ) : HasDerivAt (P1 d) (P2 d x) x := by
  have h := hasDerivAt_id' x
  convert ((((h.const_mul 2).const_sub 1).mul (derivR d x)).add
    ((h.mul (h.const_sub 1)).mul (derivR1 d x))) using 1
  all_goals first | rfl | (norm_num [P2]; ring)

def F (X t : ℝ) := P d (t/X)/log t
def D (X t : ℝ) := P1 d (t/X)/X/log t - P d (t/X)/(t*log t^2)
def H (X t : ℝ) := P2 d (t/X)/X^2/log t - 2*P1 d (t/X)/(X*t*log t^2)
  + P d (t/X)*(log t+2)/(t^2*log t^3)

lemma derivF (hX : 0 < X) (ht : 1 < t) :
    HasDerivAt (F d X) (D d X t) t := by
  have ht₀ : 0 < t := by linarith
  have hl := log_pos ht
  have hp := (derivP d (t/X)).comp t ((hasDerivAt_id' t).div_const X)
  convert hp.fun_div (hasDerivAt_log ht₀.ne') hl.ne' using 1
  all_goals first | rfl | (simp only [D,Function.comp_apply]; field_simp <;> ring)

lemma derivD (hX : 0 < X) (ht : 1 < t) :
    HasDerivAt (D d X) (H d X t) t := by
  have ht₀ : 0 < t := by linarith
  have hl := log_pos ht
  have hp := (derivP d (t/X)).comp t ((hasDerivAt_id' t).div_const X)
  have hp' := (derivP1 d (t/X)).comp t ((hasDerivAt_id' t).div_const X)
  have h := hasDerivAt_log ht₀.ne'
  convert ((hp'.div_const X).fun_div h hl.ne').sub
    (hp.fun_div ((hasDerivAt_id' t).mul (h.pow 2)) (by dsimp; positivity)) using 1
  all_goals first | rfl | (simp [H];field_simp;ring)

end SignedReflection.Reciprocal.Window
