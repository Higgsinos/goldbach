import SpectralChen.Reflection.GlobalOrderedPacket
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! The prime-power cost in the infinite window. A divisor sum suffices
here because the lower log endpoint is large. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Powers
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum
  vonMangoldt_apply_prime vonMangoldt_apply_pow vonMangoldt_ne_zero_iff)

def bases (m : ℕ) := (Icc 1 m).filter Nat.Prime

theorem count (m p : ℕ) (hp : p.Prime) (hm : p ≤ m) :
    (m:ℝ) * (log p / p) ≤ 2 * ∑ n ∈ Icc 1 m, if p ∣ n then log p else 0 := by
  let S := (Icc 1 (m/p)).image (fun k => k*p)
  have hs : S ⊆ (Icc 1 m).filter fun n => p ∣ n := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h₁ hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp h₂⟩, dvd_mul_left _ _⟩
  have he : S.card = m/p := by
    unfold S
    rw [card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hp.pos h)]
    simp
  have h1 := Nat.div_pos hm hp.pos
  have h2 := (Nat.lt_mul_div_succ m hp.pos).le.trans (Nat.mul_le_mul_left p
    (show m/p + 1 ≤ 2 * (m/p) by omega))
  have h3 : (m:ℝ) ≤ p * (2 * (↑(m/p:ℕ):ℝ)) := by exact_mod_cast h2
  have h4 := card_le_card hs
  rw [he] at h4
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [← mul_div_assoc,div_le_iff₀ h0]
  have h5 := (Nat.cast_le.mpr h4 : (↑(m/p:ℕ):ℝ) ≤ _)
  nlinarith only [mul_le_mul_of_nonneg_right h3 (log_natCast_nonneg p),
    mul_le_mul_of_nonneg_right h5 (mul_nonneg h0.le (log_natCast_nonneg p))]

theorem avg (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ bases m, log p / p) ≤ 2 * log m := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  rw [mul_sum]
  refine (sum_le_sum (fun p hp => count m p (mem_filter.mp hp).2
    (mem_Icc.mp (mem_filter.mp hp).1).2)).trans ?_
  rw [← mul_sum,sum_comm]
  have h (n : ℕ) (hn : n ∈ Icc 1 m) :
      (∑ p ∈ bases m, if p ∣ n then log p else 0) ≤ log m := by
    obtain ⟨hp,hl⟩ := mem_Icc.mp hn
    refine le_trans ?_ (log_le_log (by exact_mod_cast hp : 0 < (n:ℝ)) (by exact_mod_cast hl))
    rw [← sum_filter,← vonMangoldt_sum]
    have hs : ((bases m).filter (fun p => p ∣ n)) ⊆ n.divisors :=
      fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,by omega⟩
    exact (sum_congr rfl (fun _ h => (vonMangoldt_apply_prime
      (mem_filter.mp (mem_filter.mp h).1).2).symm)).le.trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  simp
  ring

def error (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n / √(n:ℝ)

theorem power_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    error (p^(k+2)) ≤ (log p / p) * (3/4:ℝ)^k := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have hlog := log_natCast_nonneg p
  unfold error
  split
  · positivity
  rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hp,Nat.cast_pow,
    pow_add,Real.sqrt_mul (by positivity),Real.sqrt_sq h0.le,show √((p:ℝ)^k) = (√(p:ℝ))^k by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [← pow_mul,mul_comm k, pow_mul, Real.sq_sqrt h0.le]]
  have hh : (√(p:ℝ))⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have ht := Real.sq_sqrt h0.le
    nlinarith [Real.sqrt_nonneg (p:ℝ)]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh k)
    (div_nonneg hlog h0.le) using 1
  simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]


theorem sum_error (m : ℕ) (hm : 0 < m) :
    (∑ n ∈ range (m+1), error n) ≤ 8*log m := by
  have hpos (n : ℕ) : 0 ≤ error n := by
    unfold error
    split
    · exact le_rfl
    exact div_nonneg vonMangoldt_nonneg (sqrt_nonneg _)
  let term (n p k : ℕ) := if n = p^(k+2) then error n else 0
  have ht (n p k : ℕ) : 0 ≤ term n p k := by unfold term; split <;> simp [hpos]
  have h (n : ℕ) (hn : n ∈ range (m+1)) :
      error n ≤ ∑ p ∈ bases m, ∑ k ∈ range m, term n p k := by
    by_cases he : error n = 0
    · rw [he]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ht _ _ _
    have hnp : ¬ n.Prime := by intro h; exact he (ite_eq_left h)
    have hv : vonMangoldt n ≠ 0 := by intro h; exact he (by simp [error,h])
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hv)
    have hk' : 2 ≤ k := by
      by_contra! hlt
      have h1 : k = 1 := by omega
      exact hnp (by simpa [h1] using hp)
    have hn' : p^k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hpm : p ∈ bases m := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,
      (Nat.le_self_pow hk.ne' p).trans hn'⟩,hp⟩
    have hkm : k-2 ∈ range m := mem_range.mpr (by have := Nat.lt_pow_self (n:=k) hp.one_lt; omega)
    refine le_trans ?_ (single_le_sum (f:=fun q => ∑ i ∈ range m, term (p^k) q i)
      (fun _ _ => sum_nonneg fun _ _ => ht _ _ _) hpm)
    refine le_trans ?_ (single_le_sum (f:=term (p^k) p) (fun _ _ => ht _ _ _) hkm)
    simp [term,Nat.sub_add_cancel hk']
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  have hj (p : ℕ) (hp : p ∈ bases m) :
      (∑ n ∈ range (m+1), ∑ k ∈ range m, term n p k) ≤ (log p / p) * 4 := by
    rw [sum_comm]
    refine le_trans (b := ∑ k ∈ range m, (log p / p)*(3/4:ℝ)^k) ?_ ?_
    · refine sum_le_sum fun k _ => ?_
      simp only [term,sum_ite_eq']
      split
      · exact power_bound (mem_filter.mp hp).2 k
      have := log_natCast_nonneg p
      positivity
    rw [← mul_sum, geom_sum_eq (by norm_num : (3/4:ℝ) ≠ 1)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (log_natCast_nonneg _) (by positivity))
    rw [div_le_iff_of_neg (by norm_num : (3/4:ℝ)-1 < 0)]
    linarith [show 0 ≤ (3/4:ℝ)^m by positivity]
  refine (sum_le_sum hj).trans ?_
  rw [← sum_mul]
  linarith [avg m hm]

end SpectralChen.Intervals.Rows.Ordered.Powers
