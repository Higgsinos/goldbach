import SpectralChen.Reflection.GlobalOrderedArchBand
/-! At q = 11 retain only the Euler coefficients below the mark. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark.Early
open Real Finset SignedReflection.Targets Local DirichletCharacter
open scoped Classical
attribute [local instance] complex_roots
set_option maxHeartbeats 1800000
def tiny := Icc 2 10
lemma tiny_lower : 0.285 ≤ ∑ n ∈ tiny, coeff n := by
  have h2 : 128/1000 ≤ coeff 2 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 2 = 2^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h3 : 76/1000 ≤ coeff 3 := by
    refine coeff_lower (a:=10979/10000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 3 = 3^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<3) 51
    norm_num at h
    linarith only [h]
  have h4 : 23/1000 ≤ coeff 4 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 4 = 2^2 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h5 : 32/1000 ≤ coeff 5 := by
    refine coeff_lower (a:=1608/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 5 = 5^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<5) 74
    norm_num at h
    linarith only [h]
  have h7 : 17/1000 ≤ coeff 7 := by
    refine coeff_lower (a:=1945/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 7 = 7^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<7) 90
    norm_num at h
    linarith only [h]
  have h8 : 4/1000 ≤ coeff 8 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 8 = 2^3 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h9 : 5/1000 ≤ coeff 9 := by
    refine coeff_lower (a:=10979/10000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 9 = 3^2 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<3) 51
    norm_num at h
    linarith only [h]
  rw [tiny,show Icc 2 10 = Ico 2 11 by decide,sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]
  linarith only [h2,h3,h4,h5,h7,h8,h9,coeff_pos 6,coeff_pos 10]

variable {N m d q n : ℕ} [NeZero m] [NeZero d] {z ε K B : ℝ}
theorem cancel (χ : DirichletCharacter ℂ d) (hm : 11 ≤ m)
    (hn : n ∈ tiny) (hc : n.Coprime m) :
    (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ n).re) = 0 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have he : (n:ZMod m) ≠ 1 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega),← Nat.cast_one (R:=ZMod m),
      ZMod.val_natCast_of_lt (by omega)] at hh
    omega
  simp_rw [at_small _ _ hc]
  rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ he,zero_mul,Complex.zero_re]

theorem saving_sum (χ : DirichletCharacter ℂ d) (hm : 11 ≤ m)
    (hc : ∀ n ∈ tiny, n.Coprime m) :
    0.285*m.totient ≤ ∑ ψ : DirichletCharacter ℂ m, saving (induced ψ χ) := by
  unfold saving
  rw [sum_comm]
  refine le_trans (b:=∑ n ∈ tiny, ∑ ψ : DirichletCharacter ℂ m, coeff n * (1+(induced ψ χ n).re)) ?_ ?_
  swap
  ·
    refine sum_le_sum_of_subset_of_nonneg (show tiny ⊆ small by decide) ?_
    intro n _ _
    refine sum_nonneg fun ψ _ => mul_nonneg (coeff_pos n) ?_
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm (induced ψ χ n)).trans
      ((induced ψ χ).norm_le_one _))).1]
  refine le_trans (mul_le_mul_of_nonneg_right tiny_lower (Nat.cast_nonneg _)) ?_
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_sum,sum_add_distrib,cancel χ hm hn (hc n hn),sum_const,card_univ,char_card,
    nsmul_eq_mul,mul_one,add_zero]

theorem fee_sum (χ : DirichletCharacter ℂ d) (hm : 11 ≤ m)
    (hc : ∀ n ∈ tiny, n.Coprime m) :
    (∑ ψ : DirichletCharacter ℂ m, fee (induced ψ χ)) ≤ -0.5235*m.totient := by
  have he : (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ (-1)).re) = 0 := by
    simp_rw [at_neg]
    rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ (neg_ne (by omega : 2 < m)),
      zero_mul,Complex.zero_re]
  unfold fee
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,he,
    sum_const,sum_const,card_univ,char_card,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [saving_sum χ hm hc]


theorem average (g : GRH) (hN : 16 ≤ (N:ℝ)) (ht : Cost N z q ε)
    (hm : 11 ≤ m) (hsmall : ∀ n ∈ tiny, n.Coprime m)
    (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (0.5235*(100/193)-ε-B)*m.totient)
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
  linarith only [Early.fee_sum χ hm hsmall,hb]

theorem band (g : GRH) (hN : 16 ≤ (N:ℝ)) (ht : Cost N z q ε)
    (hm : 11 ≤ m) (hsmall : ∀ n ∈ tiny, n.Coprime m)
    (hc : m.Coprime d) (hunit : N.Coprime m) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (0.5235*(100/193)-ε-B)*m.totient) :
    Local.Band N d (fun n => if m ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/m.totient) (√N*(eta*log ((m*d:ℕ):ℝ)-B)) := by
  intro χ
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  apply le_of_mul_le_mul_left _ hφ
  conv_lhs => lhs; rw [← Complex.norm_natCast]
  rw [← norm_mul]
  refine le_trans (le_of_eq (congrArg norm (hit (star_support he) hunit hc χ).symm)) ?_
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (Early.average g hN ht hm hsmall hc h he hk hk₀ hb χ)
  refine sum_le_sum fun ψ _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)


end SpectralChen.Intervals.Rows.Quadratic.Mark.Early
