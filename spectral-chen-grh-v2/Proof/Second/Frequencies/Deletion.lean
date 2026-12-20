import Second.Frequencies.Powers
import Second.Rows.Factors

/-! # The total mass discarded from a full Mellin window

The physical support is formed after measuring the frequencies. The
deletion estimate treats every exponent and every inactive prime once. -/

noncomputable section
namespace Second.Frequencies

open Finset Real
open SignedReflection.Targets

set_option maxHeartbeats 1000000
variable {m n N : ℕ} {Z T : ℝ}

theorem inverse_pair_telescopes (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ i ∈ Ioc m n, 1/(2*(i:ℝ)*(i-1))) =
      1/(2*(m:ℝ)) - 1/(2*(n:ℝ)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have he : Ioc n (n+1) = {n+1} := by
      ext i
      simp only [mem_Ioc,mem_singleton]
      omega
    rw [← sum_Ioc_consecutive _ h (Nat.le_succ n),he, sum_singleton,ih]
    push_cast
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [add_sub_cancel_right]
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    field_simp
    ring

theorem power_bound_sum (hZ : 9.875 ≤ Z) (hZT : Z ≤ T) :
    (∑ n ∈ (window Z T).filter (fun n => ¬ n.Prime), mangoldtWeight n) ≤
      0.00718 + 1/(2*139) := by
  let m := ⌊exp (Z/2)⌋₊
  let n := ⌊exp T⌋₊
  have hex := exp_half_bound hZ
  rw [neg_div,exp_neg] at hex
  have h139 : 139 ≤ m := by
    apply Nat.le_floor
    norm_num
    exact (show (139:ℝ) ≤ 0.00718⁻¹ by norm_num).trans
      ((inv_le_comm₀ (by norm_num : (0:ℝ)<0.00718) (by positivity)).mpr hex)
  have hm : 1 ≤ m := by omega
  have hmn : m ≤ n := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  apply (power_over_bases Z T).trans
  rw [← sum_Ioc_consecutive _ hm hmn]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _i ∈ Ioc 1 m, 1/exp Z :=
        sum_le_sum fun i hi => (baseSum_bound i n Z (mem_Ioc.mp hi).1).1
      _ ≤ (exp (Z/2))⁻¹ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
        have hl : ((m-1:ℕ):ℝ) ≤ exp (Z/2) :=
          (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (exp_pos _).le)
        have he : exp Z = exp (Z/2) ^ 2 := by
          rw [← exp_nat_mul]; congr 1; push_cast; ring
        rw [he]
        field_simp
        linarith only [hl]
      _ ≤ _ := hex
  · refine le_trans (sum_le_sum fun i hi => (baseSum_bound i n Z
      (lt_of_le_of_lt hm (mem_Ioc.mp hi).1)).2) ?_
    rw [inverse_pair_telescopes hm hmn]
    refine (sub_le_self _ (by positivity)).trans ?_
    exact one_div_le_one_div_of_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h139) (by norm_num))

def omittedPrimes (N : ℕ) (Z T : ℝ) :=
  (window Z T).filter fun p => Nat.Prime p ∧ p ∣ N

theorem window_factor_card (hn : 2 ≤ n) (hZ : 0 ≤ Z) (hZT : Z ≤ T)
    (hsize : log n < 13*Z) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ∣ n ∧ p ∈ window Z T) : P.card ≤ 12 := by
  have hdim := Second.Rows.dimension_bound (d:=12) (M:=T) (Y:=T)
    hn hZ hZT le_rfl hsize (by norm_num)
  have hset : P ⊆ Second.Rows.bandC n Z T := by
    intro p h
    obtain ⟨hp',hd,hw⟩ := hp p h
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp',hd,by omega⟩,
      logWindow (by linarith [log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))]) hw⟩
  exact (card_le_card hset).trans ((Nat.le_add_right _ _).trans hdim)

theorem deletion_bound (hn : 2 ≤ N) (hZ : 9.875 ≤ Z) (hZT : Z ≤ T)
    (hsize : log N < 13*Z) :
    deletion N Z T ≤ 0.0116 := by
  have hcard : (omittedPrimes N Z T).card ≤ 12 := by
    apply window_factor_card hn (by linarith) hZT hsize
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2,(mem_filter.mp hp).1⟩
  have hp : (∑ p ∈ omittedPrimes N Z T, mangoldtWeight p) ≤ 12*0.00718^2 := by
    calc
      _ ≤ ∑ _p ∈ omittedPrimes N Z T, 1/exp Z := by
        refine sum_le_sum fun p h => ?_
        obtain ⟨hp',hp'',_⟩ := mem_filter.mp h
        rw [weight_prime hp'']
        exact one_div_le_one_div_of_le (exp_pos _) (mem_window.mp hp').1.le
      _ ≤ _ := by
        have hex : 1/exp Z ≤ 0.00718^2 := by
          have he : exp (-Z/2)^2 = exp (-Z) := by
            rw [← exp_nat_mul]; congr 1; push_cast; ring
          have hh := pow_le_pow_left₀ (exp_pos _).le (exp_half_bound hZ) 2
          rwa [he,exp_neg,← one_div] at hh
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast hcard) hex (by positivity) (by norm_num)
  have he : window Z T \ trueWindow N Z T =
      ((window Z T).filter fun p => ¬ p.Prime) ∪ omittedPrimes N Z T := by
    ext i
    simp only [trueWindow,omittedPrimes,mem_sdiff,mem_filter,mem_union]
    tauto
  have hd : Disjoint ((window Z T).filter fun p => ¬ p.Prime) (omittedPrimes N Z T) := by
    rw [disjoint_left]
    exact fun _ h k => (mem_filter.mp h).2 (mem_filter.mp k).2.1
  rw [deletion,he,sum_union hd]
  linarith only [power_bound_sum hZ hZT,hp]

#print axioms deletion_bound
end Second.Frequencies

