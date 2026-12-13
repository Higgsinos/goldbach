import SpectralChen.MellinGram
import SpectralChen.DivisorMoments
import SpectralChen.IsometryProfile

/-! # The four profile transforms and the six Gram entries used in the transfer -/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Wave

def hatA (s : ℝ) := (Real.sqrt a : ℂ)⁻¹ * ramp a s
def hatB (s : ℝ) := (Real.sqrt a : ℂ)⁻¹ * ramp b s
def hatU (s : ℝ) := (Real.sqrt c : ℂ)⁻¹ * ramp c s
def hatV (s : ℝ) := (Real.sqrt c : ℂ)⁻¹ *
  ((((alpha-beta*e:ℝ):ℂ) * ramp e s + (beta:ℂ) * curve e s) + (-(j:ℂ)) * ramp c s)

theorem hatA_integrable : Integrable hatA := (ramp_integrable a).const_mul _
theorem hatB_integrable : Integrable hatB := (ramp_integrable b).const_mul _
theorem hatU_integrable : Integrable hatU := (ramp_integrable c).const_mul _
theorem hatV_integrable : Integrable hatV :=
  ((((ramp_integrable e).const_mul ((alpha-beta*e:ℝ):ℂ)).add
    ((curve_integrable e).const_mul (beta:ℂ))).add
    ((ramp_integrable c).const_mul (-(j:ℂ)))).const_mul _

lemma inverse_sum {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    inverse (fun s => f s+g s) x = inverse f x + inverse g x := by
  unfold inverse
  simp only [add_mul]
  rw [contour_add (inverse_integrable hf x) (inverse_integrable hg x)]

lemma inverse_scale (u : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    inverse (fun s => u*f s) x = u*inverse f x := by
  unfold inverse
  simp only [mul_assoc]
  rw [contour_mul]

theorem hatA_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatA x = (Cut.pA.phi x : ℂ) := by
  unfold hatA
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pA,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatB_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatB x = (Cut.pB.phi x : ℂ) := by
  unfold hatB
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pB,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatU_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatU x = (Cut.pU.phi x : ℂ) := by
  unfold hatU
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pU,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatV_inverse {x : ℝ} (hx : 0 ≤ x) : inverse hatV x = (Cut.pV.phi x : ℂ) := by
  unfold hatV
  have h₁ := (ramp_integrable e).const_mul ((alpha-beta*e:ℝ):ℂ)
  have h₂ := (curve_integrable e).const_mul (beta:ℂ)
  have h₃ := (ramp_integrable c).const_mul (-(j:ℂ))
  have h12 : Integrable (fun s => ((alpha-beta*e:ℝ):ℂ)*ramp e s + (beta:ℂ)*curve e s) :=
    h₁.add h₂
  rw [inverse_scale,inverse_sum h12 h₃,inverse_sum h₁ h₂,
    inverse_scale,inverse_scale,inverse_scale]
  unfold inverse
  rw [ramp_inverse,curve_inverse (c_pos.le.trans c_le_e) hx,ramp_inverse]
  simp only [Cut.pV]
  push_cast
  ring

lemma sqrt_sq {r : ℝ} (hr : 0 < r) (x : ℂ) :
    (Real.sqrt r : ℂ)⁻¹*((Real.sqrt r : ℂ)⁻¹*x) = x/(r:ℂ) := by
  rw [← mul_assoc,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt hr.le,
    mul_comm,div_eq_mul_inv]

theorem pairAA : Pair hatA hatA 1 := by
  have h := ((rr a_pos.le a_pos.le le_rfl).scale_left (Real.sqrt a : ℂ)⁻¹).scale_right
    (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos,div_self (by exact_mod_cast a_pos.ne')] at h
  exact h

theorem pairAB : Pair hatA hatB 1 := by
  have h := ((rr a_pos.le b_pos.le (by norm_num [a,b,gap])).scale_left
    (Real.sqrt a : ℂ)⁻¹).scale_right (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos,div_self (by exact_mod_cast a_pos.ne')] at h
  exact h

theorem pairUU : Pair hatU hatU 1 := by
  have h := ((rr c_pos.le c_pos.le le_rfl).scale_left (Real.sqrt c : ℂ)⁻¹).scale_right
    (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos,div_self (by exact_mod_cast c_pos.ne')] at h
  exact h

theorem pairBB : Pair hatB hatB ((b/a:ℝ):ℂ) := by
  have h := ((rr b_pos.le b_pos.le le_rfl).scale_left (Real.sqrt a : ℂ)⁻¹).scale_right
    (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos] at h
  rw [Complex.ofReal_div]
  exact h

lemma rr_rev {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    Pair (ramp x) (ramp y) y := by
  have hh := pair_ramp (ramp_integrable x) hy
  rw [inverse,inverse,ramp_inverse,ramp_inverse,sub_zero,max_eq_left (hy.trans h),
    max_eq_left (sub_nonneg.mpr h),← Complex.ofReal_sub,sub_sub_cancel] at hh
  exact hh

def rawHat (s : ℝ) :=
  (((alpha-beta*e:ℝ):ℂ) * ramp e s + (beta:ℂ) * curve e s) + (-(j:ℂ)) * ramp c s

def combine (x y z : ℂ) := ((alpha-beta*e:ℝ):ℂ)*x + (beta:ℂ)*y + (-(j:ℂ))*z

lemma right_comb {f : ℝ → ℂ} {x y z : ℂ} (h : Pair f (ramp e) x)
    (h' : Pair f (curve e) y) (h'' : Pair f (ramp c) z) :
    Pair f rawHat (combine x y z) :=
  ((h.scale_right _).add_right (h'.scale_right _)).add_right (h''.scale_right _)

lemma left_comb {f : ℝ → ℂ} {x y z : ℂ} (h : Pair (ramp e) f x)
    (h' : Pair (curve e) f y) (h'' : Pair (ramp c) f z) :
    Pair rawHat f (combine x y z) :=
  ((h.scale_left _).add_left (h'.scale_left _)).add_left (h''.scale_left _)

theorem pairUV : Pair hatU hatV 1 := by
  have he := c_pos.le.trans c_le_e
  have h := ((right_comb (rr c_pos.le he c_le_e) (rc c_pos.le c_le_e)
    (rr c_pos.le c_pos.le le_rfl)).scale_left (Real.sqrt c : ℂ)⁻¹).scale_right (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos] at h
  convert h using 1 <;> try rfl
  unfold combine alpha
  push_cast
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast c_pos.ne'
  field_simp
  ring

theorem pairVV : Pair hatV hatV (Shape.K:ℂ) := by
  have he := c_pos.le.trans c_le_e
  have h₁ := right_comb (rr he he le_rfl) (rc he le_rfl) (rr_rev c_pos.le c_le_e)
  have h₂ := right_comb (cr he he le_rfl) (cc he) (cr he c_pos.le c_le_e)
  have h₃ := right_comb (rr c_pos.le he c_le_e) (rc c_pos.le c_le_e)
    (rr c_pos.le c_pos.le le_rfl)
  have h := ((left_comb h₁ h₂ h₃).scale_left
    (Real.sqrt c : ℂ)⁻¹).scale_right (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos] at h
  convert h using 1 <;> try rfl
  unfold combine Shape.K Shape.normAt
  push_cast
  ring

end SpectralChen.Mellin
