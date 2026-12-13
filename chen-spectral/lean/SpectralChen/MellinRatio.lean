import SpectralChen.MellinMajorant
import SpectralChen.MellinStrip

/-! # The vertical-line estimate for the complete zeta quotient -/
noncomputable section
namespace SpectralChen.Mellin
open Real Filter

lemma shift_im (N : ℕ) (s : ℝ) : (shift N s).im = s / Real.log N := by
  rw [shift,Complex.div_ofReal_im,line_im]

lemma shift_abs_im {N : ℕ} (hl : 1 ≤ Real.log N) (s : ℝ) :
    |(shift N s).im| ≤ ‖line s‖ := by
  rw [shift_im,abs_div,abs_of_pos (by linarith : 0 < Real.log N)]
  apply (div_le_self (abs_nonneg _) hl).trans
  simpa only [line_im] using Complex.abs_im_le_norm (line s)

lemma shift_sum_abs_im {N : ℕ} (hl : 1 ≤ Real.log N) (s t : ℝ) :
    |(shift N s + shift N t).im| ≤ ‖line (s+t)‖ := by
  rw [Complex.add_im,shift_im,shift_im,← add_div,← shift_im]
  exact shift_abs_im hl _

lemma ratio_eq {N : ℕ} (hl : 0 < Real.log N) (s t : ℝ) :
    (Real.log N : ℂ)*Z (shift N s) (shift N t) = form s t *
      (pole (shift N s+shift N t)*(pole (shift N s))⁻¹*(pole (shift N t))⁻¹) := by
  have h : (Real.log N:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold pole Z
  rw [mul_inv,mul_inv]
  generalize riemannZeta (1+(shift N s+shift N t)) = x
  generalize riemannZeta (1+shift N s) = y
  generalize riemannZeta (1+shift N t) = z
  rw [form,shift,shift,← add_div]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp [line_ne,line_add_ne]

lemma ratio_norm {a b : ℂ} {A B D : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : (1+‖a‖)*‖(pole a)⁻¹‖ ≤ A) (hb : (1+‖b‖)*‖(pole b)⁻¹‖ ≤ B)
    (hs : ‖pole (a+b)‖ ≤ D*(1+‖a+b‖)) :
    ‖pole (a+b)*(pole a)⁻¹*(pole b)⁻¹‖ ≤ A*B*D := by
  have ht : 1+‖a+b‖ ≤ (1+‖a‖)*(1+‖b‖) := by
    nlinarith [norm_add_le a b,norm_nonneg a,norm_nonneg b]
  rw [norm_mul,norm_mul]
  calc
    _ ≤ D*((1+‖a‖)*(1+‖b‖))*‖(pole a)⁻¹‖*‖(pole b)⁻¹‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hs.trans (mul_le_mul_of_nonneg_left ht hD)) (norm_nonneg _)) (norm_nonneg _)
    _ = ((1+‖a‖)*‖(pole a)⁻¹‖)*((1+‖b‖)*‖(pole b)⁻¹‖)*D := by ring
    _ ≤ _ := by gcongr

lemma form_height (s t : ℝ) :
    ‖form s t‖ * height s t ≤ ‖line s‖^2 * ‖line t‖^2 := by
  have h : ‖line (s+t)‖ ≤ ‖line s + line t‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),line_norm_sq,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      line_re,line_re,line_im,line_im]
    nlinarith
  have hp := norm_pos_iff.mpr (line_add_ne s t)
  rw [form,norm_div,norm_mul,height]
  calc
    _ ≤ ‖line s‖*‖line t‖/‖line s+line t‖*(‖line s‖*‖line t‖*‖line s+line t‖) := by gcongr
    _ = _ := by field_simp

def LZ (N : ℕ) (s t : ℝ) := (Real.log N : ℂ)*Z (shift N s) (shift N t)

theorem ratio_vertical : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ s t : ℝ,
    ‖LZ N s t‖ * height s t ≤
      C * (height s t)^(1/8:ℝ) * (‖line s‖^2 * ‖line t‖^2) := by
  obtain ⟨C,hC,h⟩ := regular_strip (by norm_num : (0:ℝ) < 1/8)
  have hc : 0 < C := by linarith
  refine ⟨C^3,by positivity,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 2)] with N hN
  change 2 ≤ Real.log N at hN
  have hl : 1 ≤ Real.log N := by linarith
  have hl' : 0 < Real.log N := by linarith
  have ha (s : ℝ) : 0 < (shift N s).re := by rw [shift,Complex.div_ofReal_re,line_re]; positivity
  have hb (s : ℝ) : (shift N s).re ≤ 1/2 := by
    rw [shift,Complex.div_ofReal_re,line_re]
    exact one_div_le_one_div_of_le (by norm_num) hN
  have hi (s : ℝ) := (h _ _ (ha s) (by linarith [hb s]) (line_norm_ge s) (shift_abs_im hl s)).2
  intro s t
  have hj := (h (shift N s+shift N t) _ (by rw [Complex.add_re]; exact add_pos (ha s) (ha t))
    (by rw [Complex.add_re]; linarith [hb s,hb t]) (line_norm_ge _) (shift_sum_abs_im hl s t)).1
  have hh := ratio_norm (by positivity) (by positivity) (by positivity) (hi s) (hi t) hj
  have he : C * ‖line s‖^(1/8:ℝ) * (C * ‖line t‖^(1/8:ℝ)) *
      (C * ‖line (s+t)‖^(1/8:ℝ)) = C^3 * height s t^(1/8:ℝ) := by
    rw [height,Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  rw [he] at hh
  rw [LZ,ratio_eq hl',norm_mul,mul_comm ‖form s t‖,mul_assoc]
  exact mul_le_mul hh (form_height s t) (mul_nonneg (norm_nonneg _) (height_pos _ _).le)
    (by have := height_pos s t; positivity)

end SpectralChen.Mellin
