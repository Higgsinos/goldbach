import Chen.GRH.RightHalf
import BetaSharp
import OnePlusTwoGRH.Release.PrincipalFrozen
import SpectralChen.Prime.GlobalStarBudget

/-!
# Quadratic moments of actual primitive characters

The endpoints removed in the row convention carry zero weight.  This
identifies the Mellin sum on the closed interval with the discrete transform
on the half-open interval. The principal frequency is treated separately.
-/
noncomputable section
namespace SignedReflection.Targets
open Finset Real
open SpectralChen.Intervals.Rows.Quadratic

variable {N f : ℕ} [NeZero f]

omit [NeZero f] in
theorem Q_eq_closed (hN : 0 < N) (χ : DirichletCharacter ℂ f) :
    Q N χ = PrimitiveQuadraticBound.psiReal χ N := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  have he : Q N χ = ∑ n ∈ Icc 1 N, (vonWeight N n : ℂ) * χ n := by
    calc
      _ = ∑ n ∈ range (N+1), (vonWeight N n : ℂ) * χ n := by
        rw [sum_range_succ]
        simp [Q, vonWeight, kernel, div_self hN']
      _ = _ := by
        symm
        apply sum_subset
        · intro n hn
          simp only [mem_Icc,mem_range] at hn ⊢
          omega
        · intro n hn hn'
          simp only [mem_Icc,mem_range] at hn hn'
          have : n = 0 := by omega
          simp [this,vonWeight,kernel]
  rw [he,PrimitiveQuadraticBound.psiReal,Nat.floor_natCast]
  apply sum_congr rfl
  intro n _
  simp only [vonWeight,kernel,Complex.ofReal_mul]
  ring

theorem Q_mod_one (hN : 0 < N) (χ : DirichletCharacter ℂ 1) :
    Q N χ = (PrimitiveQuadratic.primitive_quad_zeta N : ℂ) := by
  rw [Q_eq_closed hN,PrimitiveQuadraticBound.psiReal,
    PrimitiveQuadratic.primitive_quad_zeta,Complex.ofReal_sum]
  apply sum_congr rfl
  intro n _
  have e : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  simp only [e,map_one,one_mul,Complex.ofReal_mul,PrimitiveQuadratic.primitive_quad_weight]

theorem GRH.quadratic (g : GRH) (hN : 0 < N)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖Q N χ - centerTerm N f‖ ≤ √N * C f +
        (1/2 + (log f+70) * (N:ℝ)^(-(1/4:ℝ))) := by
  have hx : 0 < (N:ℝ) := by positivity
  by_cases h : f = 1
  · subst f
    have hpz := OnePlusTwoGRH.Release.Independent.principal_zeta_from_grh g.complete hx
    have e : centerTerm N 1 = (((N:ℝ)/6:ℝ):ℂ) := by simp [centerTerm, delta]
    rw [Q_mod_one hN,e,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    norm_num [C, eta, delta]
    linarith only [hpz, Real.sqrt_nonneg (N:ℝ)]
  · have hb := PrimitiveQuadraticBound.primitive_quad_all_real g.complete h hp hx
    rw [Q_eq_closed hN]
    simp only [C, eta, centerTerm, delta, ite_eq_right h, zero_mul, mul_zero, add_zero,
      Complex.ofReal_zero, sub_zero]
    linarith only [hb]

/-- The uniform primitive-character budget after deleting entire prime chains. -/
theorem GRH.quadratic_star (g : GRH) (hL : 42 ≤ log N)
    {z : ℝ} (hz : z ≤ exp (log N/10)) (q : ℕ)
    (hf : (f:ℝ) ≤ √N) {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖starQ N (starPrimes N z q) χ - centerTerm N f‖ ≤ √N * (C f + 0.001) := by
  have hn : 0 < N := by
    by_contra! hn
    have e : N = 0 := by omega
    norm_num [e] at hL
  exact star_budget hL hz q hf χ (g.quadratic hn hp)

#print axioms GRH.quadratic
#print axioms GRH.quadratic_star
end SignedReflection.Targets
