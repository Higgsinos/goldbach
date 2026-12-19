import Chen.Estimates.Common.ReciprocalMangoldt
import SpectralChen.Reflection.GlobalOrderedPowers

/-! Finite-window cost of prime powers. Squares use the logarithmic
divisor moment. The powers starting with the cube have a common
exponential saving and then a geometric tail for each prime. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Real Finset SpectralChen.Intervals.Rows.Ordered
open scoped ArithmeticFunction
set_option maxHeartbeats 800000
variable {u v : ℝ} {p : ℕ}

private lemma exp_saving (hu : 35.8 ≤ u) : exp (-u/6) ≤ 0.003 := by
  have hh : 340 ≤ exp (u/6) := calc
    _ ≤ (2.7:ℝ)^5 * (1+0.96+0.96^2/2) := by norm_num
    _ ≤ (exp 1)^5 * exp 0.96 := by
      gcongr
      · linarith only [exp_one_gt_d9]
      · have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.96) 3
        norm_num [sum_range_succ] at h
        linarith only [h]
    _ = exp (↑(5:ℕ)*1+0.96) := by rw [exp_add,exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]

private lemma geometric_factor (hp : p.Prime) : exp (-log p/3) ≤ 0.8 := by
  have h : 0.23 ≤ log p/3 := by
    have ht := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    linarith only [ht,log_two_gt_d9]
  have hh := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.23) 3).trans (exp_le_exp.mpr h)
  norm_num [sum_range_succ] at hh
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]

def highPower (p k : ℕ) : ℝ := 0.003 * (log p / p) * 0.8^k

private lemma high_pos (p k : ℕ) : 0 ≤ highPower p k := by
  have := log_natCast_nonneg p
  unfold highPower
  positivity

private lemma power_saving (hu : 35.8 ≤ u) (hp : p.Prime) (k : ℕ)
    (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    Powers.error (p^(k+3)) ≤ highPower p k := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp₀ := hp.pos
  have hn : 0 < (↑(p^(k+3):ℕ):ℝ) := by positivity
  have ho : 1/√(↑(p^(k+3):ℕ):ℝ) ≤ exp (-u/6) * (1/(p:ℝ)) * exp (-log p/3)^k := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div one_ne_zero (by positivity),log_one,log_sqrt hn.le,log_mul (by positivity)
      (by positivity),log_pow,log_mul (by positivity) (by positivity),log_exp,log_exp,
      log_div one_ne_zero hp'.ne', log_one,Nat.cast_pow,log_pow]
    rw [Nat.cast_pow,log_pow] at h
    push_cast at h ⊢
    linarith only [h]
  unfold Powers.error
  split
  · exact high_pos _ _
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right (exp_saving hu)
    (by positivity : 0 ≤ 1/(p:ℝ))) (pow_le_pow_left₀ (exp_pos _).le (geometric_factor hp) k)
      (by positivity) (by positivity)
  unfold highPower
  have h₂ := mul_le_mul_of_nonneg_left (ho.trans h₁) (log_natCast_nonneg p)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

private lemma sum_delta {m : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (idx : ℕ → ℕ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ range (m+1), ∑ k ∈ s, if n = idx k then f k else 0) ≤ ∑ k ∈ s, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact hf k

lemma power_cost_fine (hu : 35.8 ≤ u) (hv : u ≤ v) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n else 0) ≤
      (v-u)/2 + 1.9 + 0.01*v := by
  let m := ⌊exp v⌋₊
  let M := ⌊exp (v/3)⌋₊
  let I := Ioc ⌊exp (u/2)⌋₊ ⌊exp (v/2)⌋₊
  let sq := fun n : ℕ => ∑ d ∈ I, if n = d^2 then Λ d / d else 0
  let big := fun n : ℕ => ∑ p ∈ Powers.bases M,
    ∑ k ∈ range m, if n = p^(k+3) then highPower p k else 0
  have hsq (d : ℕ) : 0 ≤ Λ d / d :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hs₀ (n : ℕ) : 0 ≤ sq n := sum_nonneg fun d _ => ite_nonneg (hsq d) le_rfl
  have hb₀ (n : ℕ) : 0 ≤ big n :=
    sum_nonneg fun p _ => sum_nonneg fun k _ => ite_nonneg (high_pos p k) le_rfl
  have point (n : ℕ) (hn : n ∈ range (m+1)) :
      (if u < log n then Powers.error n else 0) ≤ sq n + big n := by
    have hpos := add_nonneg (hs₀ n) (hb₀ n)
    split
    case isFalse => exact hpos
    rename_i hlog
    by_cases h : Powers.error n = 0
    · rwa [h]
    have hnp : ¬ n.Prime := fun hp => h (ite_eq_left hp)
    have hvn : Λ n ≠ 0 := fun he => h (by simp [Powers.error,he])
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvn)
    have hk₂ : 2 ≤ k := by
      by_contra! hlt
      have he : k = 1 := by omega
      exact hnp (by simpa [he] using hp)
    have hn' : p^k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp₀ := hp.pos
    have hupper := (log_le_iff_le_exp (by positivity : 0 < (↑(p^k:ℕ):ℝ))).mpr
      ((Nat.cast_le.mpr hn').trans (Nat.floor_le (exp_pos v).le))
    rw [Nat.cast_pow,log_pow] at hupper
    by_cases e : k = 2
    · subst k
      rw [Nat.cast_pow,log_pow] at hlog
      push_cast at hlog hupper
      have hpi : p ∈ I := mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
        ((lt_log_iff_exp_lt hp').mp (by linarith only [hlog])),
        Nat.le_floor ((log_le_iff_le_exp hp').mp (by linarith only [hupper]))⟩
      apply le_add_of_le_of_nonneg _ (hb₀ _)
      refine le_trans ?_ (single_le_sum (f := fun d => if p^2 = d^2 then Λ d / d else 0)
        (fun d _ => ite_nonneg (hsq d) le_rfl) hpi)
      rw [Powers.error,ite_eq_right hnp,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        Nat.cast_pow,sqrt_sq hp'.le,ite_eq_left rfl]
    have hk₃ : 3 ≤ k := by omega
    have hpm : p ∈ Powers.bases M := by
      have he : (3:ℝ) ≤ k := by exact_mod_cast hk₃
      have hl : log p ≤ v/3 := by
        linarith only [hupper,mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor
        ((log_le_iff_le_exp hp').mp hl)⟩,hp⟩
    have hkm : k-3 ∈ range m := mem_range.mpr (by have := Nat.lt_pow_self (n:=k) hp.one_lt; omega)
    apply le_add_of_nonneg_of_le (hs₀ _) _
    let term (q j : ℕ) := if p^k = q^(j+3) then highPower q j else 0
    have ht (q j : ℕ) : 0 ≤ term q j := ite_nonneg (high_pos q j) le_rfl
    refine le_trans ?_ (single_le_sum (f := fun q => ∑ j ∈ range m, term q j)
      (fun q _ => sum_nonneg fun j _ => ht q j) hpm)
    refine le_trans ?_ (single_le_sum (f := term p) (fun j _ => ht p j) hkm)
    have h := power_saving hu hp (k-3) (by rwa [Nat.sub_add_cancel hk₃])
    rw [Nat.sub_add_cancel hk₃] at h
    simpa only [term,Nat.sub_add_cancel hk₃,ite_true] using h
  have h₁ : (∑ n ∈ range (m+1), sq n) ≤ v/2-u/2+1.9 :=
    (sum_delta I (fun d => Λ d/d) (fun d => d^2) hsq).trans
      (square_sum (by linarith) (by linarith))
  have h₂ : (∑ n ∈ range (m+1), big n) ≤ 0.01*v := by
    unfold big
    rw [sum_comm]
    have hj (p : ℕ) (_ : p ∈ Powers.bases M) :
        (∑ n ∈ range (m+1), ∑ k ∈ range m, if n = p^(k+3) then highPower p k else 0)
          ≤ 0.015*(log p/p) := by
      apply le_trans (sum_delta _ (highPower p) (fun k => p^(k+3)) (high_pos p))
      unfold highPower
      rw [← mul_sum,geom_sum_eq (by norm_num : (0.8:ℝ) ≠ 1)]
      have h : ((0.8:ℝ)^m-1)/(0.8-1) ≤ 5 := by
        rw [div_le_iff_of_neg (by norm_num : (0.8:ℝ)-1 < 0)]
        linarith only [show 0 ≤ (0.8:ℝ)^m by positivity]
      linarith only [mul_le_mul_of_nonneg_left h (div_nonneg (log_natCast_nonneg p)
        (Nat.cast_nonneg p))]
    have hM : 0 < M := Nat.floor_pos.mpr (one_le_exp_iff.mpr (by linarith))
    have hlog : log M ≤ v/3 := (log_le_iff_le_exp (by exact_mod_cast hM)).mpr
      (Nat.floor_le (exp_pos _).le)
    apply le_trans (sum_le_sum hj)
    rw [← mul_sum]
    linarith only [Powers.avg M hM,hlog]
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib]
  linarith only [h₁,h₂]

theorem power_cost (hu : 35.8 ≤ u) (hv : u ≤ v) (hv' : v ≤ 1.81*u) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n else 0) ≤ 0.53*u := by
  linarith only [power_cost_fine hu hv,hu,hv']

#print axioms power_cost
end SignedReflection.Reciprocal
