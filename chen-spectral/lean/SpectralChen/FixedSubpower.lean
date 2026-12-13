import SpectralChen.FixedInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Subpower bounds for the factors in the fixed-modulus estimates

A single term of a sufficiently high divisor moment controls the
maximum of the divisor function throughout its range.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Filter Real

theorem log_loss_eventually (k : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (C*(1+log N))^k ≤ (N:ℝ)^ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).bound
    (show 0 < ((2*C)^k)⁻¹ by positivity)
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, hlog] with N hN hL
  change 1 ≤ log N at hL
  have hp : 0 ≤ log N := by linarith
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
  calc
    _ ≤ (2*C*log N)^k := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ ≤ _ := by
      rw [mul_pow]
      exact (le_inv_mul_iff₀ (by positivity)).mp hN

theorem tau_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ N → tau n ≤ (N:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hk' : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < 2/ε) hk)
  have he : 2 ≤ ε*k := by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hk).le
  filter_upwards [log_loss_eventually (2^k) (C:=1) (ε:=1) one_pos one_pos,
    eventually_ge_atTop 1] with N hN hN₁
  rw [one_mul, Real.rpow_one] at hN
  intro n hn hn'
  apply (pow_le_pow_iff_left₀ (tau_nonneg n) (by positivity) hk'.ne').mp
  calc
    _ ≤ ∑ i ∈ Icc 1 N, tau i ^ k := single_le_sum
      (fun i _ => pow_nonneg (tau_nonneg i) k) (mem_Icc.mpr ⟨hn,hn'⟩)
    _ ≤ N * (1 + log N)^(2^k) := tau_moment N k
    _ ≤ (N:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN₁) (by simpa using he)

def logScale := 2 + (log 2)⁻¹ + 2*log 2

theorem logScale_pos : 0 < logScale := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold logScale
  positivity

theorem logScale_bound {N X : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (hx : X ≤ 2*N) :
    1+log ((X:ℝ)^2) ≤ logScale*(1+log N) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hL := log_nonneg hN'
  have ht := log_le_log (by positivity : 0 < (X:ℝ)) (show (X:ℝ) ≤ 2*N by exact_mod_cast hx)
  rw [log_mul (by norm_num) (by positivity)] at ht
  rw [log_pow, Nat.cast_ofNat]
  unfold logScale
  have hi : 0 < (log 2)⁻¹ := by positivity
  nlinarith

theorem dyadicLoss_nonneg (r : ℕ) : 0 ≤ dyadicLoss r := by
  unfold dyadicLoss frequencyLoss
  positivity

theorem dyadicLoss_bound {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    dyadicLoss r ≤ (logScale*(1+log N))^8 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hN : 1 ≤ N := hr.trans hrN
  have hL := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  have ht := log_le_log (by positivity : 0 < (r:ℝ)) (show (r:ℝ) ≤ N by exact_mod_cast hrN)
  have h₁ : ((Nat.log 2 r : ℕ):ℝ)+1 ≤ logScale*(1+log N) := by
    have hb := Real.natLog_le_logb r 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at hb
    unfold logScale
    have hi : 0 < (log 2)⁻¹ := by positivity
    nlinarith
  have h₂ := logScale_bound hN (X:=2*r) (by omega) (by omega)
  push_cast at h₂
  have h₃ : 0 ≤ log ((2*(r:ℝ))^2) :=
    log_nonneg (one_le_pow₀ (by have : 1 ≤ (r:ℝ) := (by exact_mod_cast hr); linarith))
  unfold dyadicLoss frequencyLoss
  rw [show 8 = 4+4 by rfl, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
    (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)

theorem fourint_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, [NeZero r] → 1 < r → r ≤ N →
      ∀ m n X : ℕ, m ≤ n → n ≤ X → 0 < X →
      (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4) ≤
        320*(r:ℝ)*(X:ℝ)^2*(N:ℝ)^ε := by
  filter_upwards [eventually_ge_atTop 1, tau_subpower (show 0 < ε/8 by positivity),
    log_loss_eventually 8 logScale_pos (show 0 < ε/2 by positivity)] with N hN ht hl
  intro r _ hr hrN m n X hmn hn hX
  refine (fourint hr (by omega : N ≠ 0) hmn hn hX).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul (pow_le_pow_left₀ (tau_nonneg N) (ht N hN le_rfl) 4)
    ((dyadicLoss_bound hr.le hrN).trans hl) (dyadicLoss_nonneg _) (by positivity)).trans_eq ?_
  rw [← rpow_natCast _ 4, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  congr 1
  push_cast
  ring

theorem fourpoly_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) [NeZero r] (X : ℕ) (s : Finset ℕ) (a : ℕ → ℂ),
      1 ≤ X → X ≤ 2*N → s ⊆ Icc 1 X → (∀ i ∈ s, ‖a i‖ ≤ (N:ℝ)^(ε/8)) →
      (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
        ((r:ℝ)+X^2)*(X:ℝ)^2*(N:ℝ)^ε := by
  filter_upwards [eventually_ge_atTop 1,
    log_loss_eventually 4 logScale_pos (show 0 < ε/2 by positivity)] with N hN hl
  intro r _ X s a hX hx hs ha
  refine (fourpoly r s a hs ha).trans ?_
  rw [mul_assoc _ _ (((N:ℝ)^(ε/8))^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : 0 ≤ log ((X:ℝ)^2) :=
    log_nonneg (one_le_pow₀ (by exact_mod_cast hX))
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
    (logScale_bound hN hX hx) 4).trans hl) (by positivity : 0 ≤ ((N:ℝ)^(ε/8))^4)).trans_eq ?_
  rw [← rpow_natCast _ 4, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  congr 1
  push_cast
  ring

end SpectralChen.LargeSieve