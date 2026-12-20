import Second.Frames.HalfRectangles
import SpectralChen.Reflection.GlobalOrderedFinite

/-! Finite long-window estimates at the actual modulus. The asymmetric
rectangle uses a sum of two overlapping shoulder windows, whose values
add exactly on the real interval. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SignedReflection.Targets
open DirichletCharacter

variable (c : Cell)

theorem finite_T5_refined (g : GRH) (hh : c.h=1/64) (hu : 35.8≤c.lo)
    (hv : c.Y≤c.U) (hr : c.hi≤1.81*c.lo) (d : ℕ) : c.T5 d 0.5 0.571 := by
  intro τ q hq χ hχ
  obtain ⟨hq1,hq'⟩:=mem_erase.mp hq
  letI : NeZero q:=⟨(Nat.pos_of_mem_divisors hq').ne'⟩
  have h:=Shift.finite_window hu (show c.Y-c.lo=1/64 by unfold lo; linarith) hv
    (show c.hi-c.U=1/64 by unfold hi; linarith) hr τ hq1 (χ:=χ) g.complete (mem_filter.mp hχ).2
  have e:=c.weighted_finite_error hu hv hr χ τ
  rw [norm_sub_rev] at e
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add e h).trans_eq (by ring))

theorem actual_T5_window {d : ℕ} [NeZero d] {J B₁ R ε : ℝ} (hJ : 0≤J) (hR : 1≤R)
    (hcap : (d:ℝ)<R^3) (hs : ∀ p∈c.long,R≤p) (hε : 2/√R≤ε)
    (ht : c.T5 d J B₁) (τ : ℝ) (χ : DirichletCharacter ℂ d) (hχ : χ≠1) :
    ‖twist c.long (c.smooth τ) χ‖≤J*log ((d:ℝ)*(4+|τ|))+B₁+ε := by
  have hp (p : ℕ) (hp : p∈c.long) : p.Prime ∧ R≤(p:ℝ) := ⟨(mem_filter.mp hp).2.1,hs p hp⟩
  have hw (p : ℕ) (hp : p∈c.long) : ‖c.smooth τ p‖≤1/√R := by
    rw [smooth,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c.G_bounds _).1,
      SpectralChen.Intervals.Fourier.mellin_norm]
    refine (mul_le_of_le_one_left (by positivity) (c.G_bounds _).2).trans ?_
    exact div_le_div_of_nonneg_left zero_le_one (sqrt_pos.2 (by linarith)) (sqrt_le_sqrt (hs p hp))
  have hloss:=induced_twist_loss χ hR hp hcap hw
  have hc : χ.conductor∈d.divisors.erase 1 :=
    mem_erase.mpr ⟨mt eq_one_iff_conductor_eq_one.mpr hχ,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩⟩
  have hprim:=ht τ χ.conductor hc χ.primitiveCharacter (mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩)
  have hc' : (0:ℝ)<χ.conductor := by exact_mod_cast Nat.pos_of_mem_divisors (mem_erase.mp hc).2
  have hle : (χ.conductor:ℝ)≤d := by exact_mod_cast Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hlog:=log_le_log (mul_pos hc' (by positivity)) (mul_le_mul_of_nonneg_right hle (by positivity : 0≤4+|τ|))
  have hh:=mul_le_mul_of_nonneg_left hlog hJ
  linarith only [hloss,hprim,hh,hε,norm_le_norm_sub_add (twist c.long (c.smooth τ) χ) (twist c.long (c.smooth τ) χ.primitiveCharacter)]

theorem finite_actual_T5 {d : ℕ} [NeZero d] (g : GRH)
    (hh : c.h=1/64) (hu : 35.8≤c.lo) (hv : c.Y≤c.U) (hr : c.hi≤1.81*c.lo)
    (hcap : (d:ℝ)<(exp c.lo)^3) (τ : ℝ) (χ : DirichletCharacter ℂ d) (hχ : χ≠1) :
    ‖twist c.long (c.smooth τ) χ‖≤0.5*log ((d:ℝ)*(4+|τ|))+0.60 := by
  have hR : 1≤exp c.lo := one_le_exp_iff.mpr (by linarith)
  have hs (p : ℕ) (hp : p∈c.long) : exp c.lo≤(p:ℝ) := (c.long_gt hp).le
  have hpay : 2/√(exp c.lo)≤0.029 := by
    have hroot : √(exp c.lo)=exp (c.lo/2) := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
      rw [sq_sqrt (exp_pos _).le,pow_two,←exp_add,show c.lo/2+c.lo/2=c.lo by ring]
    rw [hroot]
    have he : (2:ℝ)^7≤exp 7 := by
      have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith [exp_one_gt_d9] : (2:ℝ)≤exp 1) 7
      simpa [←exp_nat_mul] using h
    have hr' : (128:ℝ)≤exp (c.lo/2) := (by norm_num : (128:ℝ)≤2^7).trans (he.trans (exp_le_exp.mpr (by linarith)))
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  have h:=actual_T5_window c (by norm_num : (0:ℝ)≤0.5) hR hcap hs hpay (finite_T5_refined c g hh hu hv hr d) τ χ hχ
  linarith only [h]


end
end Second.Frames

