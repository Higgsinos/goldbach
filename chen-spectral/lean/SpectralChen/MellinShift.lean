import SpectralChen.MellinTruncate
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # High vertical frequencies and a short horizontal shift -/

noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real

variable {s : ℂ} {x h : ℝ}

lemma dir_term (hs : 1 < s.re) (n : ℕ) : ‖(n:ℂ)^(-s)‖ ≤ (n:ℝ)⁻¹ := by
  by_cases hn : n = 0
  · simp [hn,Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))]
  have hp : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.neg_re,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)

lemma harmonic_range (m : ℕ) :
    ∑ n ∈ Finset.range m, (n:ℝ)⁻¹ ≤ 1 + Real.log m := by
  apply le_trans _ (harmonic_le_one_add_log m)
  have h : ∑ n ∈ Finset.range (m+1), (n:ℝ)⁻¹ = harmonic m := by
    rw [Finset.sum_range_succ',harmonic]
    simp
  rw [← h,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (by positivity)

lemma dir_bound (hs : 1 < s.re) (m : ℕ) : ‖dirSum s m‖ ≤ 1 + Real.log m :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => dir_term hs n).trans (harmonic_range m))

lemma dir_term_diff (hs : 1 < s.re) (hh : 0 ≤ h) (n : ℕ) :
    ‖(n:ℂ)^(-(s+h)) - (n:ℂ)^(-s)‖ ≤ (n:ℝ)⁻¹ * (Real.log n * h) := by
  by_cases hn : n = 0
  · have ht : 1 < (s+h).re := by rw [Complex.add_re,Complex.ofReal_re]; linarith
    subst n
    rw [Nat.cast_zero,Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re ht)),
      Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))]
    simp
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have he : (n:ℂ)^(-(h:ℂ)) = (Real.exp (-(Real.log n * h)):ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hn',Complex.ofReal_exp,Complex.ofReal_neg,
      Complex.ofReal_mul,Complex.ofReal_log (by positivity),Complex.ofReal_natCast,mul_neg]
  rw [neg_add,Complex.cpow_add _ _ hn',he,← mul_sub_one,norm_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Real.log_natCast_nonneg n) hh))))]
  exact mul_le_mul (dir_term hs n) (by linarith [Real.add_one_le_exp (-(Real.log n*h))])
    (neg_nonneg.mpr (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Real.log_natCast_nonneg n) hh))))) (by positivity)

lemma dir_diff (hs : 1 < s.re) (hh : 0 ≤ h) (m : ℕ) :
    ‖dirSum (s+h) m - dirSum s m‖ ≤ (1+Real.log m)*(Real.log m*h) := by
  rw [dirSum,dirSum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (harmonic_range m)
    (mul_nonneg (Real.log_natCast_nonneg m) hh))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  apply (dir_term_diff hs hh n).trans
  by_cases h0 : n = 0
  · simp [h0]
  gcongr
  exact (Finset.mem_range.mp hn).le

def cutoff (x : ℝ) := ⌈x^2⌉₊

lemma cutoff_pos (hx : 2 ≤ x) : 1 ≤ cutoff x := by
  rw [cutoff,Nat.one_le_iff_ne_zero]
  exact (Nat.ceil_pos.mpr (by nlinarith : 0 < x^2)).ne'

lemma log_cutoff (hx : 2 ≤ x) : Real.log (cutoff x) ≤ 3 * Real.log x := by
  have hp : (1:ℝ) ≤ cutoff x := by exact_mod_cast cutoff_pos hx
  have ht : (cutoff x:ℝ) ≤ x^3 := by
    apply (Nat.ceil_lt_add_one (sq_nonneg x)).le.trans
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  simpa using Real.log_le_log (by linarith) ht |>.trans_eq (Real.log_pow x 3)

theorem zeta_dir (hs : 1 < s.re) (hs' : s.re ≤ 3) (hy : 2 ≤ |s.im|) :
    ‖riemannZeta s - dirSum s (cutoff |s.im|)‖ ≤ 9/|s.im| := by
  let m := cutoff |s.im|
  have hm : (1:ℝ) ≤ m := by exact_mod_cast cutoff_pos hy
  have hp : 0 < (m:ℝ) := by linarith
  have hi : ‖∫ x : ℝ in Ioi (m:ℝ), (x:ℂ)^(-s)‖ ≤ 1 / |s.im| := by
    rw [integral_Ioi_cpow_of_lt (by simpa using hs) hp,norm_div,norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos hp]
    have hd : |s.im| ≤ ‖-s+1‖ := by simpa using Complex.abs_im_le_norm (-s+1)
    refine div_le_div₀ (by norm_num) ?_ (by linarith) hd
    apply Real.rpow_le_one_of_one_le_of_nonpos hm
    rw [Complex.add_re,Complex.neg_re,Complex.one_re]
    linarith
  have hh := truncation hs (cutoff_pos hy)
  have hz : 2*‖s‖/(m:ℝ) ≤ 8/|s.im| := by
    have hi' := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : 0 < s.re)] at hi'
    rw [div_le_div_iff₀ hp (by linarith)]
    have hm' : |s.im|^2 ≤ (m:ℝ) := Nat.le_ceil _
    nlinarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg s.im)]
  exact by
    have H := norm_sub_norm_le (riemannZeta s - dirSum s m)
      (∫ x : ℝ in Ioi (m:ℝ), (x:ℂ)^(-s))
    calc
      _ ≤ 8/|s.im| + 1/|s.im| := (sub_le_iff_le_add.mp (H.trans (hh.trans hz))).trans
        (add_le_add le_rfl hi)
      _ = _ := by ring


theorem zeta_left (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 2*‖s‖ + 1/‖-s+1‖ := by
  have ht := truncation hs (m := 1) le_rfl
  rw [dirSum,Finset.sum_range_one,Nat.cast_zero,Complex.zero_cpow
    (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs)),sub_zero,Nat.cast_one,div_one,
    integral_Ioi_cpow_of_lt (by simpa using hs) (by norm_num),Complex.ofReal_one,
    Complex.one_cpow] at ht
  have hh := (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans ht))
  rwa [norm_div,norm_neg,norm_one] at hh

theorem high_upper (hs : 1 < s.re) (hs' : s.re ≤ 3) (hy : 2 ≤ |s.im|)
    (hq : 1 ≤ Real.log |s.im|) : ‖riemannZeta s‖ ≤ 10*Real.log |s.im| := by
  have ht := (norm_sub_norm_le _ _).trans (zeta_dir hs hs' hy)
  have hh : 9/|s.im| ≤ 5 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith [dir_bound hs (cutoff |s.im|),log_cutoff hy]

lemma high_diff (hs : 1 < s.re) (hs' : s.re ≤ 2) (hy : 2 ≤ |s.im|)
    (hq : 1 ≤ Real.log |s.im|) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    ‖riemannZeta (s+h)‖ ≤ ‖riemannZeta s‖ + 18/|s.im| + 12*Real.log |s.im|^2*h := by
  have ht : (s+h).im = s.im := by simp
  have hu : (s+h).re = s.re+h := by simp
  have h₁ := zeta_dir hs (by linarith) hy
  have h₂ := zeta_dir (s := s+h) (by linarith) (by linarith) (by rwa [ht])
  rw [ht] at h₂
  have h₃ := dir_diff hs hh (cutoff |s.im|)
  have hb := log_cutoff hy
  have hc : (1+Real.log (cutoff |s.im|))*(Real.log (cutoff |s.im|)*h) ≤
      12*Real.log |s.im|^2*h := by
    have hy' := Real.log_natCast_nonneg (cutoff |s.im|)
    calc
      _ ≤ 4*Real.log |s.im| *(3*Real.log |s.im| *h) := by gcongr; linarith
      _ = _ := by ring
  rw [norm_sub_rev] at h₁
  rw [show 18/|s.im| = 9/|s.im| + 9/|s.im| by ring]
  linarith [(norm_sub_norm_le _ _).trans h₁,(norm_sub_norm_le _ _).trans h₂,
    (norm_sub_norm_le _ _).trans h₃]

end SpectralChen.Mellin
