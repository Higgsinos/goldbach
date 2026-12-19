import SpectralChen.Reflection.GlobalOrderedMicroAverage
import SpectralChen.Reflection.GlobalOrderedLowerPower
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Finset Real SignedReflection.Targets
open SpectralChen.Lanes (shift shift_le)
open Lower (cube cube_pos cube_le)
open scoped ArithmeticFunction
set_option maxHeartbeats 1200000
variable {u v : ℝ} {i j : ℕ}

private lemma sum_delta {m : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (idx : ℕ → ℕ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ range (m+1), ∑ k ∈ s, if n = idx k then f k else 0) ≤ ∑ k ∈ s, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact hf k

lemma power_cost_fine (g : GRH) (hu : 7 ≤ u) (hi : 80 ≤ i) (hj : i ≤ j)
    (hi' : (i:ℝ)/16 ≤ u) (hj' : v ≤ (j:ℝ)/16) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n / log n else 0) ≤
      (Shell.M i j:ℝ)/10^9/2 + 0.182 := by
  let m := ⌊exp v⌋₊
  let M := ⌊exp (v/3)⌋₊
  let I := (Ioc ⌊exp (u/2)⌋₊ ⌊exp (v/2)⌋₊).filter Nat.Prime
  let sq := fun n : ℕ => ∑ d ∈ I, if n = d^2 then 1 / (d:ℝ) / 2 else 0
  let big := fun n : ℕ => ∑ p ∈ Powers.bases M,
    ∑ k ∈ range m, if n = p^(k+3) then cube u p k / 3 else 0
  have hsq (d : ℕ) : 0 ≤ 1 / (d:ℝ) / 2 :=
    by positivity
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
      have hpi : p ∈ I := mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
        ((lt_log_iff_exp_lt hp').mp (by linarith only [hlog])),
        Nat.le_floor ((log_le_iff_le_exp hp').mp (by linarith only [hupper]))⟩,hp⟩
      apply le_add_of_le_of_nonneg _ (hb₀ _)
      refine le_trans ?_ (single_le_sum (f := fun d => if p^2 = d^2 then 1 / (d:ℝ) / 2 else 0)
        (fun d _ => ite_nonneg (hsq d) le_rfl) hpi)
      rw [Powers.error,ite_eq_right hnp,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        Nat.cast_pow,sqrt_sq hp'.le,ite_eq_left rfl]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp,log_pow]
      have hl : 0 < log p := by linarith
      push_cast
      field_simp
      exact le_rfl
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
  have h₁ : (∑ n ∈ range (m+1), sq n) ≤ (Shell.M i j:ℝ)/10^9/2 := by
    apply le_trans (sum_delta I (fun d => 1/(d:ℝ)/2) (fun d => d^2) hsq)
    rw [← sum_div]
    refine div_le_div_of_nonneg_right (Shell.mass g hi hj ?_) (by norm_num)
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
    rw [← not_le,shift_le (by decide) hp'.pos,shift_le (by decide) hp'.pos,not_le]
    norm_num only [Nat.cast_ofNat]
    exact ⟨hp',(exp_le_exp.mpr (by linarith only [hi'] : (i:ℝ)/32 ≤ u/2)).trans_lt
      ((Nat.floor_lt (exp_pos _).le).mp hl),((Nat.cast_le.mpr hr).trans
        (Nat.floor_le (exp_pos _).le)).trans (exp_le_exp.mpr (by linarith only [hj']))⟩
  have h₂ : (∑ n ∈ range (m+1), big n) ≤ 0.182 := by
    unfold big
    rw [sum_comm]
    have hj (p : ℕ) (hp : p ∈ Powers.bases M) :
        (∑ n ∈ range (m+1), ∑ k ∈ range m, if n = p^(k+3) then cube u p k /3 else 0)
          ≤ (∑ k ∈ range m, cube u p k) /3 := by
      apply le_trans (sum_delta _ (fun k => cube u p k /3) (fun k => p^(k+3))
        (fun k => div_nonneg (cube_pos _ _ _) (by norm_num)))
      rw [← sum_div]

    apply le_trans (sum_le_sum hj)
    rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    linarith only [average hu M m]
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib]
  linarith only [h₁,h₂]

end SpectralChen.Intervals.Rows.Ordered.Micro
