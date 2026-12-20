import Second.Frequencies.Windows

/-! # Restoring primes from the Mellin sample

All assertions concern the physical window. At each base the first
exponent above the lower edge controls the entire geometric tail. -/

noncomputable section
namespace Second.Frequencies
open Finset Real
open SignedReflection.Reciprocal
open scoped ArithmeticFunction

set_option maxHeartbeats 1200000

def exponents (p M : ℕ) (Z : ℝ) : Finset ℕ :=
  (Ioc 1 M).filter fun k => exp Z < (p:ℝ)^k

def baseSum (p M : ℕ) (Z : ℝ) : ℝ :=
  ∑ k ∈ exponents p M Z, 1/(2*(p:ℝ)^k)

theorem power_mass {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) :
    mangoldtWeight (p^k) ≤ 1/(2*(p:ℝ)^k) := by
  have hpl := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  rw [mangoldtWeight,F,ArithmeticFunction.vonMangoldt_apply_pow (show k ≠ 0 by omega),
     ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.cast_pow,log_pow]
  field_simp
  linarith

theorem baseSum_bound (p M : ℕ) (Z : ℝ) (hp : 1 < p) :
    baseSum p M Z ≤ 1/exp Z ∧ baseSum p M Z ≤ 1/(2*(p:ℝ)*(p-1)) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hpos : 0 < (p:ℝ)-1 := by linarith
  rcases (exponents p M Z).eq_empty_or_nonempty with h|h
  · rw [baseSum,h,sum_empty]
    constructor <;> positivity
  let a := (exponents p M Z).min' h
  have ha : a ∈ exponents p M Z := min'_mem _ h
  obtain ⟨ha',hz⟩ := mem_filter.mp ha
  obtain ⟨hk,hm⟩ := mem_Ioc.mp ha'
  let f := fun j : ℕ => -(p:ℝ)/(2*(p-1)*(p:ℝ)^j)
  have bound : baseSum p M Z ≤ (p:ℝ)/(2*(p-1)*(p:ℝ)^a) := by
    calc
      _ ≤ ∑ k ∈ Ico a (M+1), 1/(2*(p:ℝ)^k) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hn
          exact mem_Ico.mpr ⟨min'_le _ _ hn,Nat.lt_succ.mpr (mem_Ioc.mp (mem_filter.mp hn).1).2⟩
        · intros
          positivity
      _ = ∑ k ∈ Ico a (M+1), (f (k+1) - f k) := by
        refine sum_congr rfl fun k _ => ?_
        unfold f
        rw [pow_succ]
        field_simp
        ring
      _ = f (M+1) - f a := sum_Ico_sub f (by omega)
      _ ≤ _ := by
        have he : f (M+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (by exact neg_nonpos.mpr (Nat.cast_nonneg p)) (by positivity)
        rw [show f a = -((p:ℝ)/(2*(p-1)*(p:ℝ)^a)) from neg_div ..]
        linarith only [he]
  constructor
  · apply bound.trans
    have h1 := mul_le_mul_of_nonneg_left hz.le (show (0:ℝ) ≤ p by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (show (p:ℝ) ≤ 2*(p-1) by linarith) (show 0 ≤ (p:ℝ)^a by positivity)
    exact (div_le_div_iff₀ (by positivity) (exp_pos _)).mpr (by linarith only [h1,h2])
  · refine bound.trans ?_
    have hh := pow_le_pow_right₀ hp1.le (show 2 ≤ a by omega)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hh hpos.le]

theorem power_over_bases (Z T : ℝ) :
    (∑ n ∈ (window Z T).filter (fun n => ¬ n.Prime), mangoldtWeight n) ≤
      ∑ p ∈ Ioc 1 ⌊exp T⌋₊, baseSum p ⌊exp T⌋₊ Z := by
  let M := ⌊exp T⌋₊
  let I := (window Z T).filter (fun n => ¬ n.Prime)
  let f := fun p k n : ℕ => if n = p^k then 1/(2*(p:ℝ)^k) else 0
  have hf : ∀ p k n, 0 ≤ f p k n := by
    intro p k n
    unfold f
    split <;> positivity
  calc
    _ ≤ ∑ n ∈ I, ∑ p ∈ Ioc 1 M, ∑ k ∈ exponents p M Z, f p k n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hwin,hnp⟩ := mem_filter.mp hn
      by_cases hz : Λ n = 0
      · rw [mangoldtWeight,hz,mul_zero]
        exact sum_nonneg fun p _ => sum_nonneg fun k _ => hf _ _ _
      obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz)
      have h2 : 2 ≤ k := by
        by_contra! he
        exact hnp (by simpa [show k = 1 by omega] using hp)
      have hM : p^k ≤ M := (mem_Ioc.mp hwin).2
      have hpk : p ∈ Ioc 1 M := mem_Ioc.mpr ⟨hp.one_lt,(Nat.le_pow hk).trans hM⟩
      have hkM : k ∈ exponents p M Z := by
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,
          (Nat.lt_pow_self hp.one_lt).le.trans hM⟩,?_⟩
        rw [← Nat.cast_pow]
        exact (mem_window.mp hwin).1
      refine le_trans ?_ (single_le_sum
        (f:=fun q => ∑ j ∈ exponents q M Z, f q j (p^k))
        (fun p _ => sum_nonneg fun k _ => hf _ _ _) hpk)
      refine le_trans ?_ (single_le_sum (f:=fun j => f p j (p^k))
        (fun j _ => hf _ _ _) hkM)
      simpa [f] using power_mass hp h2
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      rw [sum_comm]
      unfold baseSum
      refine sum_le_sum fun k hk => ?_
      unfold f
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · positivity

end Second.Frequencies

