import SpectralChen.MellinLocal
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! # Two phases on a shifted line and the actual Euler product for Z -/

noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def phase (p : ℕ) (u : ℂ) := Complex.exp (-(Real.log p : ℂ)*u)

lemma phase_eq {p : ℕ} (hp : 0 < p) (u : ℂ) : phase p u = (p:ℂ)^(-u) := by
  rw [phase,Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast,neg_mul,mul_neg]

lemma phase_add (p : ℕ) (u v : ℂ) : phase p (u+v) = phase p u * phase p v := by
  rw [phase,phase,phase,mul_add,Complex.exp_add]

lemma phase_bound (p : ℕ) {u : ℂ} (hu : 0 ≤ u.re) : ‖phase p u‖ ≤ 1 := by
  rw [phase,Complex.norm_exp,Real.exp_le_one_iff]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (Real.log_natCast_nonneg p) hu)

lemma phase_delta (p : ℕ) {u : ℂ} (hu : 0 ≤ u.re) :
    ‖1-phase p u‖ ≤ 2*(Real.log p*‖u‖) := by
  have h : ‖-(Real.log p : ℂ)*u‖ = Real.log p * ‖u‖ := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  rcases le_total (Real.log p * ‖u‖) 1 with hx|hx
  · rw [norm_sub_rev,phase,← h]
    exact Complex.norm_exp_sub_one_le (h.trans_le hx)
  · apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith [phase_bound p hu]

lemma phase_local {p : ℕ} (hp : 2 ≤ p) {u v : ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    Local (1/p) (phase p u) (phase p v) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h,
    phase_bound p hu,phase_bound p hv⟩

/-- The argument is the small shift, including division by L. -/
def Central (L : ℝ) (u : ℂ) : Prop := 0 ≤ u.re ∧ ‖u‖ ≤ 2 / Real.sqrt L

lemma center_line {L s : ℝ} (hL : 1 ≤ L) (hs : |s| ≤ Real.sqrt L) :
    Central L ((1+s*Complex.I)/(L:ℂ)) := by
  have hL' : 0 < L := by linarith
  have hh := Real.sq_sqrt hL'.le
  constructor
  · simp [Complex.div_ofReal_re]
    positivity
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hL'.le]
  apply (div_le_div_iff₀ hL' (Real.sqrt_pos.mpr hL')).mpr
  have h : ‖1+(s:ℂ)*Complex.I‖ ≤ 2*Real.sqrt L := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [Real.sqrt_nonneg L]
  nlinarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg L)]

lemma center_S (p : ℕ) {L : ℝ} (hL : 0 < L) {u v : ℂ}
    (hu : Central L u) (hv : Central L v) :
    ‖S (phase p u) (phase p v)‖ ≤ 16 * Real.log p ^ 2 / L := by
  have hp := Real.log_natCast_nonneg p
  have ht := Real.sqrt_pos.mpr hL
  rw [S,norm_mul]
  calc
    _ ≤ 2*(Real.log p*(2/Real.sqrt L))*(2*(Real.log p*(2/Real.sqrt L))) := by
      refine mul_le_mul ((phase_delta p hu.1).trans ?_) ((phase_delta p hv.1).trans ?_)
        (norm_nonneg _) (by positivity)
      · gcongr; exact hu.2
      · gcongr; exact hv.2
    _ = _ := by field_simp; rw [Real.sq_sqrt hL.le]; ring

lemma phase_shift {p : ℕ} (hp : 0 < p) (u : ℂ) :
    (p:ℂ)^(-(1+u)) = ((1/p:ℝ):ℂ)*phase p u := by
  rw [phase_eq hp,neg_add,Complex.cpow_add _ _ (by exact_mod_cast hp.ne')]
  simp [Complex.cpow_neg]

set_option maxHeartbeats 600000 in
theorem Z_product {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (fun p : Nat.Primes => Zp (1/(p:ℝ)) (phase p u) (phase p v)) (Z u v) := by
  have hz (a : ℂ) (ha : 0 < a.re) := riemannZeta_eulerProduct_hasProd
    (s := 1+a) (by simp [ha])
  have hn (a : ℂ) (ha : 0 < a.re) : riemannZeta (1+a) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using ha)
  have h := (hz (u+v) (by simpa using add_pos hu hv)).div₀ ((hz u hu).mul (hz v hv))
    (mul_ne_zero (hn u hu) (hn v hv))
  convert h using 1
  funext p
  simp only [phase_shift p.prop.pos,phase_add,Zp,D]
  simp [div_eq_mul_inv,mul_comm,mul_assoc]
  rfl

end SpectralChen.Mellin
