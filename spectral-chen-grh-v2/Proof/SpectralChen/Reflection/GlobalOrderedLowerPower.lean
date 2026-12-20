import SpectralChen.Reflection.GlobalOrderedLowerCubes
import Chen.Estimates.Common.ReciprocalMangoldt
import SpectralChen.Reflection.GlobalOrderedPowers

/-! Weighted contribution of prime powers below the middle bands. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real Finset SignedReflection.Reciprocal
open scoped ArithmeticFunction
set_option maxHeartbeats 800000
variable {u v a b : ℝ} {p : ℕ}

lemma square_sum (ha : 7.6 ≤ a) (hb : 11.5 ≤ b) (hab : a ≤ b) :
    (∑ d ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊, Λ d / d) ≤ b-a+1.9 := by
  have hy : 65536 ≤ ⌊exp b⌋₊ := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]
    push_cast
    linarith only [hb,log_two_lt_d9]
  have hx : 1024 ≤ ⌊exp a⌋₊ := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [show (1024:ℝ) = 2^10 by norm_num,log_pow]
    push_cast
    linarith only [ha,log_two_lt_d9]
  have hsub := Nat.floor_mono (exp_le_exp.mpr hab)
  have h₁ := mangoldtMoment_lower (show 0 < ⌊exp a⌋₊ by omega)
  have h₂ := mangoldtMoment_upper hy
  have h₃ : log ⌊exp b⌋₊ ≤ b := (log_le_iff_le_exp
    (by exact_mod_cast (show 0 < ⌊exp b⌋₊ by omega))).mpr (Nat.floor_le (exp_pos _).le)
  have h₄ : a - 0.1 ≤ log ⌊exp a⌋₊ := by
    have h₀ : (1024:ℝ) ≤ ⌊exp a⌋₊ := by exact_mod_cast hx
    have h := log_le_sub_one_of_pos (show 0 < exp a/(⌊exp a⌋₊:ℝ) by
      exact div_pos (exp_pos _) (by linarith))
    rw [log_div (exp_pos _).ne' (by linarith),log_exp] at h
    have hh : exp a/(⌊exp a⌋₊:ℝ) ≤ 1.1 :=
      (div_le_iff₀ (by linarith : (0:ℝ)<⌊exp a⌋₊)).mpr (by linarith [Nat.lt_floor_add_one (exp a)])
    linarith only [hh,h]
  have hd : Ioc 0 ⌊exp b⌋₊ \ Ioc 0 ⌊exp a⌋₊ = Ioc ⌊exp a⌋₊ ⌊exp b⌋₊ := by
    ext n; simp only [mem_sdiff,mem_Ioc]; omega
  rw [← hd,sum_sdiff_eq_sub (Ioc_subset_Ioc_right hsub)]
  unfold mangoldtMoment at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]



lemma cube_le (hu : 0 < u) (hp : p.Prime) (k : ℕ) (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    Powers.error (p^(k+3)) / log (↑(p^(k+3):ℕ):ℝ) ≤ cube u p k / 3 := by
  have hl := hu.trans h
  have he : 3*log p ≤ log (↑(p^(k+3):ℕ):ℝ) := by
    rw [Nat.cast_pow,log_pow]
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (log_natCast_nonneg p)]
  have hpn := hp.pos
  have hs : 0 < √(↑(p^(k+3):ℕ):ℝ) := by positivity
  rw [cube,ite_eq_left h,Powers.error]
  split
  · rw [zero_div]; positivity
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),ArithmeticFunction.vonMangoldt_apply_prime hp]
  field_simp
  linarith only [he]

private lemma sum_delta {m : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (idx : ℕ → ℕ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ range (m+1), ∑ k ∈ s, if n = idx k then f k else 0) ≤ ∑ k ∈ s, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact hf k

lemma power_cost_fine (hu : 15.2 ≤ u) (hv₀ : 23 ≤ v) (hv : u ≤ v) (hv' : v ≤ 1.58*u) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n / log n else 0) ≤
      0.527 := by
  let m := ⌊exp v⌋₊
  let M := ⌊exp (v/3)⌋₊
  let I := Ioc ⌊exp (u/2)⌋₊ ⌊exp (v/2)⌋₊
  let sq := fun n : ℕ => ∑ d ∈ I, if n = d^2 then Λ d / d / u else 0
  let big := fun n : ℕ => ∑ p ∈ Powers.bases M,
    ∑ k ∈ range m, if n = p^(k+3) then cube u p k / 3 else 0
  have hsq (d : ℕ) : 0 ≤ Λ d / d / u :=
    div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (by linarith)
  have hs₀ (n : ℕ) : 0 ≤ sq n := sum_nonneg fun d _ => ite_nonneg (hsq d) le_rfl
  have hb₀ (n : ℕ) : 0 ≤ big n :=
    sum_nonneg fun p _ => sum_nonneg fun k _ => ite_nonneg (div_nonneg (cube_pos u p k) (by norm_num)) le_rfl
  have point (n : ℕ) (hn : n ∈ range (m+1)) :
      (if u < log n then Powers.error n / log n else 0) ≤ sq n + big n := by
    have hpos := add_nonneg (hs₀ n) (hb₀ n)
    split
    case isFalse => exact hpos
    rename_i hlog
    by_cases h : Powers.error n = 0
    · rwa [h,zero_div]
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
      have hlog' := hlog
      rw [Nat.cast_pow,log_pow] at hlog
      push_cast at hlog hupper
      have hpi : p ∈ I := mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
        ((lt_log_iff_exp_lt hp').mp (by linarith only [hlog])),
        Nat.le_floor ((log_le_iff_le_exp hp').mp (by linarith only [hupper]))⟩
      apply le_add_of_le_of_nonneg _ (hb₀ _)
      refine le_trans ?_ (single_le_sum (f := fun d => if p^2 = d^2 then Λ d / d / u else 0)
        (fun d _ => ite_nonneg (hsq d) le_rfl) hpi)
      rw [Powers.error,ite_eq_right hnp,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        Nat.cast_pow,sqrt_sq hp'.le,ite_eq_left rfl]
      exact div_le_div_of_nonneg_left (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hp'.le) (by linarith) (by rw [Nat.cast_pow] at hlog'; exact hlog'.le)
    have hk₃ : 3 ≤ k := by omega
    have hpm : p ∈ Powers.bases M := by
      have he : (3:ℝ) ≤ k := by exact_mod_cast hk₃
      have hl : log p ≤ v/3 := by
        linarith only [hupper,mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor
        ((log_le_iff_le_exp hp').mp hl)⟩,hp⟩
    have hkm : k-3 ∈ range m := mem_range.mpr (by have := Nat.lt_pow_self (n:=k) hp.one_lt; omega)
    apply le_add_of_nonneg_of_le (hs₀ _) _
    let term (q j : ℕ) := if p^k = q^(j+3) then cube u q j / 3 else 0
    have ht (q j : ℕ) : 0 ≤ term q j := ite_nonneg (div_nonneg (cube_pos u q j) (by norm_num)) le_rfl
    refine le_trans ?_ (single_le_sum (f := fun q => ∑ j ∈ range m, term q j)
      (fun q _ => sum_nonneg fun j _ => ht q j) hpm)
    refine le_trans ?_ (single_le_sum (f := term p) (fun j _ => ht p j) hkm)
    have h := cube_le (by linarith : 0 < u) hp (k-3) (by rwa [Nat.sub_add_cancel hk₃])
    rw [Nat.sub_add_cancel hk₃] at h
    simpa only [term,Nat.sub_add_cancel hk₃,ite_true] using h
  have h₁ : (∑ n ∈ range (m+1), sq n) ≤ 0.415 := by
    apply le_trans (sum_delta I (fun d => Λ d/d/u) (fun d => d^2) hsq)
    rw [← sum_div,div_le_iff₀ (by linarith : 0 < u)]
    linarith only [square_sum (by linarith : 7.6 ≤ u/2) (by linarith : 11.5 ≤ v/2)
      (by linarith),hu,hv']
  have h₂ : (∑ n ∈ range (m+1), big n) ≤ 0.112 := by
    unfold big
    rw [sum_comm]
    have hj (p : ℕ) (hp : p ∈ Powers.bases M) :
        (∑ n ∈ range (m+1), ∑ k ∈ range m, if n = p^(k+3) then cube u p k /3 else 0)
          ≤ fee p /3 := by
      apply le_trans (sum_delta _ (fun k => cube u p k /3) (fun k => p^(k+3))
        (fun k => div_nonneg (cube_pos _ _ _) (by norm_num)))
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (cube_fee hu (mem_filter.mp hp).2) (by norm_num)
    apply le_trans (sum_le_sum hj)
    rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    have hsub : Powers.bases M ⊆ range (M+1) := fun p hp => mem_range.mpr
      (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hp).1).2)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => fee_pos p)).trans
      ((fee_sum _).trans (by norm_num))
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib]
  linarith only [h₁,h₂]

end SpectralChen.Intervals.Rows.Ordered.Lower
