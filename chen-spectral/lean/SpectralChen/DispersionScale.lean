import SpectralChen.DispersionSaving
import SpectralChen.FixedLow
import SpectralChen.DivisorTotient
import SpectralChen.UnitProgression

/-!
# Common scale for the two-modulus estimate
-/

noncomputable section
namespace SpectralChen.Mixed
open Finset Real Filter LargeSieve SpectralChen.Matrix Wave
open scoped Classical

def exponent : ℝ := gap / 100

theorem exponent_pos : 0 < exponent := by unfold exponent gap; norm_num

structure Prepared (b : Band) (N : ℕ) (Z : ℝ) : Prop where
  hn : 2 ≤ N
  hz : 320 ≤ Z
  hL : ∀ d ∈ b.mods N, Z^400*d ≤ N
  hQ : ∀ q ∈ moduli N, Z^160*q ≤ N
  hR : ∀ q ∈ moduli N, Z^80*(q:ℝ)^2 ≤ N
  hA : ∀ d ∈ b.mods N, |b.cf N d| ≤ Z
  ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ Z
  hlog : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ Z
  hsum : (1+log N)^2 ≤ Z

variable {N : ℕ} {Z : ℝ} {b : Band}

theorem Prepared.pos (h : Prepared b N Z) : 0 < Z := by linarith [h.hz]
theorem Prepared.one (h : Prepared b N Z) : 1 ≤ Z := by linarith [h.hz]
theorem Prepared.npos (h : Prepared b N Z) : 0 < N := (by have := h.hn; omega)
theorem Prepared.tauN (h : Prepared b N Z) : tau N ≤ Z := h.ht N h.npos le_rfl
theorem Prepared.harmonic (h : Prepared b N Z) :
    (∑ d ∈ Icc 1 N, 1 / (d.totient:ℝ)) ≤ Z := (totient_harmonic N).trans h.hsum

theorem pow_of_len {d : ℕ} {a : ℝ} (hn : 2 ≤ N) (hd : 0 < d)
    (hl : len N d < a) : (d:ℝ) ≤ (N:ℝ)^a := by
  have hp : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hn)
  have hlog := (div_lt_iff₀ (log_pos hp)).mp hl
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity)]
  exact hlog.le

theorem exponent_bound {x y : ℝ} {n k : ℕ} (hn : 1 ≤ N) {d : ℕ}
    (hd : (d:ℝ) ≤ (N:ℝ)^x) (hy : y*n + x*k ≤ 1) :
    ((N:ℝ)^y)^n * (d:ℝ)^k ≤ N := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (N:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd k)
    (by positivity : 0 ≤ ((N:ℝ)^y)^n)).trans ?_
  rw [← rpow_natCast _ n, ← rpow_natCast _ k, ← rpow_mul hp'.le,
    ← rpow_mul hp'.le, ← rpow_add hp']
  exact (rpow_le_rpow_of_exponent_le hp hy).trans_eq (rpow_one _)

theorem prepared_eventually (b : Band) (hb : b.size ≤ 4/5) :
    ∀ᶠ N : ℕ in atTop, Prepared b N ((N:ℝ)^exponent) := by
  have hl := (tendsto_rpow_atTop exponent_pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 320), eventually_ge_atTop 2,
    cf_subpower b exponent_pos, tau_subpower exponent_pos,
    log_loss_eventually 1 logScale_pos exponent_pos,
    log_loss_eventually 2 one_pos exponent_pos] with N hz hn ha ht hlog hs
  have hn₁ : 1 ≤ N := by omega
  refine ⟨hn,hz,?_,?_,?_,ha,ht,?_,by rwa [one_mul] at hs⟩
  · intro d hd
    have h := Band.mem.mp hd
    have hx := pow_of_len hn h.1.1 (h.2.2.2.trans_le hb)
    simpa only [pow_one] using exponent_bound (y:=exponent) (n:=400) (k:=1) hn₁ hx
      (by unfold exponent gap; norm_num)
  · intro q hq
    have h := mem_filter.mp hq
    have hx := pow_of_len hn (mem_Icc.mp h.1).1 h.2.2
    simpa only [pow_one] using exponent_bound (y:=exponent) (n:=160) (k:=1) hn₁ hx
      (by unfold exponent gap; norm_num)
  · intro q hq
    have h := mem_filter.mp hq
    have hx := pow_of_len hn (mem_Icc.mp h.1).1 h.2.2
    exact exponent_bound hn₁ hx (by unfold exponent gap; norm_num)
  · have ht' := Real.natLog_le_logb N 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at ht'
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    have h₃ := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hn₁)
    have h₄ : 0 < (log 2)⁻¹ := by positivity
    rw [pow_one,logScale] at hlog
    nlinarith

end SpectralChen.Mixed