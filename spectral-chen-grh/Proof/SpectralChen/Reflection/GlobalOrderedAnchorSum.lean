import SpectralChen.Reflection.GlobalOrderedAnchorPowers

/-! Lower bound for the actual prime reciprocal sum after the anchor. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor
open Real Finset SignedReflection.Reciprocal SignedReflection.Targets
open scoped ArithmeticFunction Classical

variable {m n p k : ℕ} {v : ℝ}

def bill (p n : ℕ) := if ∃ k : ℕ, 2 ≤ k ∧ n = p^k then (1:ℝ)/(2*(n:ℝ)) else 0

theorem bill_nonneg (p n : ℕ) : 0 ≤ bill p n := by unfold bill; split <;> positivity

theorem one_power (hn : n ∈ Ioc 1048576 m) :
    F n * Λ n ≤ (if n.Prime then 1/(n:ℝ) else 0) + ∑ p ∈ Ioc 1 m, bill p n := by
  have hn₁ := mem_Ioc.mp hn
  have hn₂ : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₁ := log_pos hn₂
  have hs : 0 ≤ ∑ p ∈ Ioc 1 m, bill p n := sum_nonneg fun p _ => bill_nonneg p n
  by_cases hp : n.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp,ite_eq_left hp,F]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) hs
    field_simp
  rw [ite_eq_right hp,zero_add]
  by_cases h : Λ n = 0
  · rw [h,mul_zero]; exact hs
  obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  have hk₂ : 2 ≤ k := by
    by_contra! hlt
    have he : k=1 := by omega
    exact hp (by simpa [he] using hp')
  have hpm : p ∈ Ioc 1 m := mem_Ioc.mpr ⟨hp'.one_lt,
    (Nat.le_self_pow (by omega : k≠0) p).trans hn₁.2⟩
  refine le_trans ?_ (single_le_sum (f:=fun p' => bill p' (p^k))
    (fun p' _ => bill_nonneg _ _) hpm)
  have he : ∃ k' : ℕ, 2 ≤ k' ∧ p^k = p^k' := ⟨k,hk₂,rfl⟩
  rw [bill,ite_eq_left he,ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp',F]
  field_simp
  rw [Nat.cast_pow,log_pow]
  have h₂ : (2:ℝ) ≤ k := by exact_mod_cast hk₂
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg p)]

theorem prime_lower (g : GRH) (hv : 19 ≤ v) :
    log (v/U)-0.0021 ≤ ∑ p ∈ (Ioc 1048576 ⌊exp v⌋₊).filter Nat.Prime, 1/(p:ℝ) := by
  let m := ⌊exp v⌋₊
  have hm : 1048576 ≤ m := Nat.le_floor (by
    push_cast
    exact (log_le_iff_le_exp (by norm_num)).mp (by change U ≤ v; linarith [bounds.2]))
  have h := sum_le_sum (fun n hn => one_power (m:=m) (n:=n) hn)
  rw [sum_add_distrib, sum_comm (s:=Ioc 1048576 m) (t:=Ioc 1 m)] at h
  have he (p : ℕ) : (∑ n ∈ Ioc 1048576 m, bill p n) = fee m p := by
    simp only [fee,powers,sum_filter,bill]
  simp_rw [he] at h
  rw [sum_filter]
  unfold m at *
  linarith only [h,weighted_lower g hv,fee_total hm]

end SpectralChen.Intervals.Rows.Ordered.Anchor
