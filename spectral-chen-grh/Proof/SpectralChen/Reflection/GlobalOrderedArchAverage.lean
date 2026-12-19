import SpectralChen.Reflection.GlobalOrderedArchStar
import SpectralChen.Reflection.GlobalOrderedArchOrthogonal
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SignedReflection.Targets Local DirichletCharacter
open scoped Classical
attribute [local instance] complex_roots
set_option maxHeartbeats 1800000
variable {N m d q : ℕ} [NeZero m] [NeZero d] {z ε K B : ℝ}

theorem tensor_one (hc : m.Coprime d) (ψ : DirichletCharacter ℂ m)
    (χ : DirichletCharacter ℂ d) :
    (tensor ψ χ).conductor = 1 ↔ ψ = 1 ∧ χ = 1 := by
  rw [← eq_one_iff_conductor_eq_one]
  by_cases h : ψ = 1
  · simp [tensor,h,changeLevel_eq_one_iff]
  simp [h,tensor_ne_one hc h χ]

theorem average (g : GRH) (hN : 16 ≤ (N:ℝ)) (ht : Cost N z q ε)
    (hm : 13 ≤ m) (hsmall : ∀ n ∈ small, n.Coprime m)
    (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (0.5305*(100/193)-ε-B)*m.totient)
    (χ : DirichletCharacter ℂ d) :
    (∑ ψ : DirichletCharacter ℂ m,
       ‖transform N (starWeight N (starPrimes N z q)) (tensor ψ χ) -
         centerTerm N (tensor ψ χ).conductor‖) ≤
      (m.totient:ℝ)*(√N*(eta*log ((m*d:ℕ):ℝ)-B)) := by
  have h₁ (ψ : DirichletCharacter ℂ m) (_ : ψ ∈ univ) :
      ‖transform N (starWeight N (starPrimes N z q)) (tensor ψ χ) -
         centerTerm N (tensor ψ χ).conductor‖ ≤
      √N*(eta*log ((m*d:ℕ):ℝ)+fee (induced ψ χ)*(100/193)+ε +
          (if ψ = 1 then K else 0)) := by
    let ξ := tensor ψ χ
    have : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    have hlevel : (ξ.conductor:ℝ) ≤ ((m*d:ℕ):ℝ) := Nat.cast_le.mpr
      (Nat.le_of_dvd (NeZero.pos _) ξ.conductor_dvd_level)
    have hl := log_le_log (Nat.cast_pos.mpr (NeZero.pos ξ.conductor) : 0 < (ξ.conductor:ℝ)) hlevel
    rw [induced_star he]
    refine (main_estimate g hN ht (hlevel.trans h) hl hk hk₀ ξ.primitiveCharacter_isPrimitive).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply add_le_add_right
    change K * delta (tensor ψ χ).conductor ≤ _
    by_cases hψ : ψ = 1 <;> by_cases hχ : χ = 1 <;> simp [delta,tensor_one hc,hψ,hχ,hk₀]
  apply le_trans (sum_le_sum h₁)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    card_univ,char_card,nsmul_eq_mul,nsmul_eq_mul,← sum_mul,sum_ite_eq',ite_eq_left (mem_univ _),
    mul_left_comm (m.totient:ℝ) (√(N:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  linarith only [fee_sum χ hm hsmall,hb]

end SpectralChen.Intervals.Rows.Quadratic.Mark
