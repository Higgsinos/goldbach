import SpectralChen.Transfer.GlobalResolventMicroExpand
import SpectralChen.Transfer.GlobalResolventMiddleTarget

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset

structure Tariff where
  H : ℝ
  B : ℝ
  J : ℝ
  S : ℝ
  W : ℝ

structure Tariff.Nonneg (R : Tariff) : Prop where
  height : 0 ≤ R.H
  base : 0 ≤ R.B
  slope : 0 ≤ R.J
  short : 0 ≤ R.S
  spacing : 0 ≤ R.W

namespace Tariff
variable {R : Tariff} {c : Cell} {N i d : ℕ} {u C : ℝ}

def moment (R : Tariff) (u : ℝ) := Moment.price (R.B+R.J*u) R.J

def kernel (R : Tariff) (c : Cell) (N : ℕ) (u : ℝ) (i d : ℕ) :=
  (3*R.H/(2*√(N:ℝ))) * R.moment (u+log i) * (√R.S + √(R.W*exp (c.b-2*c.Y)/i/d))

theorem Nonneg.positive (h : R.Nonneg) (hu : 0 ≤ u) : 0 ≤ R.moment u := by
  have := h.slope
  have := h.base
  unfold moment Moment.price
  positivity

theorem Nonneg.mono {x y : ℝ} (h : R.Nonneg) (hx : 0 ≤ x) (hy : x ≤ y) :
    R.moment x ≤ R.moment y := by
  have h₁ := add_nonneg h.base (mul_nonneg h.slope hx)
  have h₂ := add_le_add_right (mul_le_mul_of_nonneg_left hy h.slope) R.B
  have he := pow_le_pow_left₀ h₁ h₂ 2
  unfold moment Moment.price
  linarith only [he,mul_le_mul_of_nonneg_right h₂ h.slope]

theorem Nonneg.cost (h : R.Nonneg) (c : Cell) (N i : ℕ) (hu : 0 ≤ u) :
    ModulusCost (R.kernel c N u i) := by
  have hp := h.positive (add_nonneg hu (log_natCast_nonneg i))
  have hH := h.height
  have hb : 0 ≤ 3*R.H / (2*√(N:ℝ)) * R.moment (u+log i) := by positivity
  let V := R.W*exp (c.b-2*c.Y)/i
  have hW := h.spacing
  have hV : 0 ≤ V := div_nonneg (mul_nonneg h.spacing (exp_pos _).le) (Nat.cast_nonneg i)
  have hr (p d : ℕ) : √(R.W*exp (c.b-2*c.Y)/i/(↑(p*d:ℕ):ℝ)) =
      √(R.W*exp (c.b-2*c.Y)/i/d) / √p := by
    have he : R.W*exp (c.b-2*c.Y)/i/(↑(p*d:ℕ):ℝ) = (R.W*exp (c.b-2*c.Y)/i/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold kernel
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold kernel
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    exact add_le_add le_rfl (div_le_self (sqrt_nonneg _) hp')
  · intro p d hp
    unfold kernel
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (R.W*exp (c.b-2*c.Y)/i/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (g_pos hp).2.le (sqrt_nonneg R.S)]



theorem Nonneg.triple (h : R.Nonneg) (c : Cell) (N d : ℕ) (hu : 0 ≤ u)
    (hi : 0 < i) : R.kernel c N u i d ≤ 2*R.kernel c N u (i*3) d := by
  have hlog : log i ≤ log ((i*3:ℕ):ℝ) :=
    log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by decide)))
  have hx := add_nonneg hu (log_natCast_nonneg i)
  have hm := h.mono hx (add_le_add_right hlog u)
  have hj := h.positive hx
  have hH := h.height
  have hW := h.spacing
  have hs : √(R.W*exp (c.b-2*c.Y)/i/d) ≤ 2*√(R.W*exp (c.b-2*c.Y)/↑(i*3:ℕ)/d) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    have hpos : 0 ≤ R.W*exp (c.b-2*c.Y)/i/d := by positivity
    rw [show R.W*exp (c.b-2*c.Y)/(i*3)/d = R.W*exp (c.b-2*c.Y)/i/d/3 by ring]
    linarith
  unfold kernel
  rw [mul_left_comm (2:ℝ) (_ * _) (_ + _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity))
    (by linarith only [hs,sqrt_nonneg R.S]) (by positivity)
    (mul_nonneg (by positivity) (hj.trans hm))

theorem Nonneg.T9 {r : ℕ} (h : R.Nonneg) (hn : 0 < N) (hz : 2 ≤ c.z)
    (hY : c.Z ≤ c.Y-c.h) (hd : i*d ∣ Cell.P c.z) (hc : r.Coprime (i*d))
    (ht : c.T5 (i*d) R.J R.B) (hS : Fourier.mass (c.short N) ≤ R.S)
    (hH : c.b ≤ R.H) (hi : 0 < i) (hd' : 0 < d) (hu : log d ≤ u)
    (hsp : Fourier.spacing (c.short N) c.Q ≤ R.W*exp (c.b-2*c.Y)) :
    |c.L N (Cell.residue r (i*d)) - c.L N (Cell.reference (i*d))| / ((N:ℝ)/6) ≤
      R.kernel c N u i d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' := h.short
  have hb := c.bpos
  have hH' := h.height
  have hW := h.spacing
  have hm := c.T8_T9_target hn hz hz (exp_le_exp.mpr hY) hd hc h.slope h.base ht
  have he : log ((i*d:ℕ):ℝ) ≤ u + log i := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith only [hu]
  have hmo := h.mono (log_natCast_nonneg (i*d)) he
  have hcost : c.cost N (i*d) ≤ √R.S + √(R.W*exp (c.b-2*c.Y)/i/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right hsp
      (by positivity : (0:ℝ) ≤ ↑(i*d:ℕ)))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity),Nat.cast_mul,← div_div]
    linarith only [show 0 ≤ 2 * √R.S * √(R.W*exp (c.b-2*c.Y)/i/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * R.moment (log ((i*d:ℕ):ℝ)) * c.cost N (i*d)
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    unfold moment
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N (i*d) := Real.sqrt_nonneg _
  have h₂ := h.positive (log_natCast_nonneg (i*d))
  have h₃ := h₂.trans hmo
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)

end Tariff
end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Tariff.Nonneg.T9
