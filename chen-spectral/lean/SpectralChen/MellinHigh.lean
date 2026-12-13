import SpectralChen.MellinShift
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! # An explicit polylogarithmic reciprocal bound above the pole -/
noncomputable section
namespace SpectralChen.Mellin
open Real Filter

lemma zeta_trig {s : ℂ} (hs : 1 < s.re) :
    1 ≤ ‖riemannZeta s.re‖^3 * ‖riemannZeta s‖^4 *
      ‖riemannZeta (s.re + 2*Complex.I*s.im)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one
    (1 : DirichletCharacter ℂ 1) (sub_pos.mpr hs) s.im
  simp only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
    Complex.ofReal_sub,Complex.ofReal_one,add_sub_cancel, norm_mul,norm_pow] at h
  rw [show (s.re:ℂ) + Complex.I*s.im = s by rw [mul_comm,Complex.re_add_im]] at h
  exact h

lemma high_lower_aux {q : ℝ} (hq : 100 ≤ q)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hA : A ≤ 7*q^32) (hC : C ≤ 20*q) (ht : 1 ≤ A^3*B^4*C) : 2/q^26 ≤ B := by
  by_contra! h
  have hq' : 0 < q := by linarith
  have ht' : 1 ≤ 109760/q^7 := by
    calc
      _ ≤ A^3*B^4*C := ht
      _ ≤ (7*q^32)^3*(2/q^26)^4*(20*q) := by gcongr
      _ = _ := by field_simp; ring
  have hm := pow_le_pow_left₀ (by norm_num) hq 7
  linarith [(le_div_iff₀ (by positivity)).mp ht']

lemma high_diff_aux {q y : ℝ} (hq : 100 ≤ q) (hy : q^32 ≤ y) :
    18/y + 12*q^2*(1/q^32) ≤ 1/q^26 := by
  have hq' : 0 < q := by linarith
  calc
    _ ≤ 18/q^32 + 12*q^2*(1/q^32) := by gcongr
    _ ≤ _ := by
      field_simp
      have h₁ := pow_le_pow_left₀ (by norm_num) hq 2
      have h₂ := pow_le_pow_left₀ (by norm_num) hq 4
      nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg q)]

theorem high_lower {s : ℂ} (hs : 1 < s.re) (hs' : s.re ≤ 2)
    (hy : 2 ≤ |s.im|) (hq : 100 ≤ Real.log |s.im|) (hy' : Real.log |s.im|^32 ≤ |s.im|) :
    1/Real.log |s.im|^26 ≤ ‖riemannZeta s‖ := by
  let q := Real.log |s.im|
  change 100 ≤ q at hq
  have hq' : 0 < q := by linarith
  have h₁ : 1 ≤ q^32 := one_le_pow₀ (by linarith)
  let d := 1/q^32
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity)).mpr h₁
  let t : ℂ := s+d
  have hr : t.re = s.re+d := by simp [t]
  have hi : t.im = s.im := by simp [t]
  have ht : 1 < t.re := by linarith
  have ht' : t.re ≤ 3 := by linarith
  have ha : ‖riemannZeta t.re‖ ≤ 7*q^32 := by
    apply (zeta_left (s := t.re) ht).trans
    have he : ‖-(t.re:ℂ)+1‖ = t.re-1 := by
      rw [neg_add_eq_sub,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      ring
    rw [he,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    have h' : 1/(t.re-1) ≤ q^32 := by
      apply (one_div_le_one_div_of_le hd (by linarith : d ≤ t.re-1)).trans
      simp [d]
    linarith
  have hc : ‖riemannZeta (t.re + 2*Complex.I*t.im)‖ ≤ 20*q := by
    let u := (t.re:ℂ) + 2*Complex.I*t.im
    have hur : u.re = t.re := by simp [u]
    have hui : |u.im| = 2*|s.im| := by simp [u,hi,abs_mul]
    have hh : q ≤ Real.log |u.im| := Real.log_le_log (by linarith : 0 < |s.im|) (by linarith)
    apply (high_upper (s := u) (by linarith) (by linarith) (by linarith) (by linarith)).trans
    rw [hui,Real.log_mul (by norm_num) (by linarith)]
    change 10*(Real.log 2+q) ≤ _
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have ht₁ := high_lower_aux hq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ha hc (zeta_trig ht)
  have hu : ‖riemannZeta t‖ ≤ ‖riemannZeta s‖ + 18/|s.im| + 12*q^2*d :=
    high_diff hs hs' hy (show 1 ≤ q by linarith) hd.le hd'
  change 1/q^26 ≤ _
  unfold d at hu
  rw [show 2/q^26 = 1/q^26 + 1/q^26 by ring] at ht₁
  linarith [high_diff_aux hq hy']

end SpectralChen.Mellin
