import SpectralChen.BoxEnergy

/-!
# Polynomial and logarithmic scales for boxes

The smaller power scale W controls short factors and losses from
coprimality. The logarithmic scale Z controls conductor cutoffs and
the savings required after summing the primitive characters.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix Mixed Filter
open scoped Classical

structure Frame (N : ℕ) (Z W : ℝ) : Prop where
  hn : 16 ≤ N
  hz : 1000 ≤ Z
  hw : Z^500 ≤ W
  room : W^2000 ≤ N
  hR : ∀ q ∈ moduli N, W^80*(q:ℝ)^2 ≤ N
  ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ W
  hlog : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ Z
  hsum : (1+log N)^4 ≤ Z

variable {N : ℕ} {Z W : ℝ}

namespace Frame

theorem zpos (p : Frame N Z W) : 0 < Z := by linarith [p.hz]
theorem zone (p : Frame N Z W) : 1 ≤ Z := by linarith [p.hz]
theorem zw (p : Frame N Z W) : Z ≤ W :=
  (le_self_pow₀ p.zone (by decide : (500:ℕ) ≠ 0)).trans p.hw
theorem wone (p : Frame N Z W) : 1 ≤ W := p.zone.trans p.zw
theorem wpos (p : Frame N Z W) : 0 < W := p.zpos.trans_le p.zw
theorem npos (p : Frame N Z W) : 0 < N := (by have := p.hn; omega)
theorem tauN (p : Frame N Z W) : tau N ≤ W := p.ht N p.npos le_rfl
theorem hL (p : Frame N Z W) : 0 ≤ log N := log_nonneg (by exact_mod_cast p.npos)
theorem log_one (p : Frame N Z W) : 1+log N ≤ Z :=
  (le_self_pow₀ (by linarith [p.hL] : 1 ≤ 1+log N) (by decide : (4:ℕ) ≠ 0)).trans p.hsum

theorem log_two (p : Frame N Z W) : (1+log N)^2 ≤ Z :=
  (pow_le_pow_right₀ (by linarith [p.hL] : 1 ≤ 1+log N) (by decide : 2 ≤ 4)).trans p.hsum

theorem harmonic (p : Frame N Z W) :
    (∑ d ∈ Icc 1 N, 1 / (d.totient:ℝ)) ≤ Z := (totient_harmonic N).trans p.log_two

theorem logs_size (p : Frame N Z W) : ((logs N).card:ℝ) ≤ Z := by
  simp only [logs, card_range, Nat.cast_add, Nat.cast_one]
  linarith [p.hlog]

theorem tau_cut (p : Frame N Z W) {M : ℕ} (hM : M ≤ N) :
    (∑ n ∈ Icc 1 M, tau n ^ 2) ≤ M*Z := by
  have hz := p.zpos
  by_cases hm : M = 0
  · simp [hm]
  refine (tau_moment M 2).trans ?_
  have h₁ := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  have h₂ := log_le_log (by positivity : 0 < (M:ℝ)) (by exact_mod_cast hM : (M:ℝ) ≤ N)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (add_le_add_right h₂ 1) 4).trans p.hsum) (by positivity)

end Frame

def powerIndex (δ : ℝ) := min (δ/2000) Mixed.exponent

theorem power_pos {δ : ℝ} (hδ : 0 < δ) : 0 < powerIndex δ :=
  lt_min (by positivity) exponent_pos

theorem large_log_scale (D : ℕ) (hd : 10 ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      1000 ≤ (log N)^D ∧ ((Nat.log 2 N : ℕ):ℝ)+2 ≤ (log N)^D ∧
      (1+log N)^4 ≤ (log N)^D := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop (1000+(log 2)⁻¹))] with N hN
  change 1000+(log 2)⁻¹ ≤ log N at hN
  have hx : 0 < log 2 := log_pos (by norm_num)
  have hi : 0 < (log 2)⁻¹ := by positivity
  have hp : 1 ≤ log N := by linarith
  have h := Real.natLog_le_logb N 2
  rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at h
  have h₁ : 1+log N ≤ (log N)^2 := by nlinarith
  exact ⟨(by linarith : 1000 ≤ log N).trans (le_self_pow₀ hp (by omega)),
    (by nlinarith : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ (log N)^2).trans
      (pow_le_pow_right₀ hp (by omega)),
    (pow_le_pow_left₀ (by linarith) h₁ 4).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hp (by omega))⟩

theorem frame_eventually {δ : ℝ} (hδ : 0 < δ) (D : ℕ) (hd : 10 ≤ D) :
    ∀ᶠ N : ℕ in atTop, Frame N ((log N)^D) ((N:ℝ)^powerIndex δ) := by
  filter_upwards [large_log_scale D hd, tau_subpower (power_pos hδ),
    log_loss_eventually (D*500) one_pos (power_pos hδ),eventually_ge_atTop 16]
    with N h ht hg hn
  have hp : 1 ≤ (N:ℝ) := by norm_cast; omega
  have hL := log_nonneg hp
  have hi := min_le_right (δ/2000) Mixed.exponent
  refine ⟨hn,h.1,?_,?_,?_,ht,h.2.1,h.2.2⟩
  · rw [one_mul] at hg
    rw [← pow_mul]
    exact (pow_le_pow_left₀ hL (by linarith : log N ≤ 1+log N) _).trans hg
  · rw [← rpow_natCast _ 2000, ← rpow_mul (by positivity)]
    refine (rpow_le_rpow_of_exponent_le hp ?_).trans_eq (rpow_one _)
    unfold powerIndex
    push_cast
    unfold Mixed.exponent Wave.gap at hi ⊢
    linarith
  · intro q hq
    have hq' := mem_filter.mp hq
    have hx := pow_of_len (show 2 ≤ N by omega) (mem_Icc.mp hq'.1).1 hq'.2.2
    refine exponent_bound (by omega) hx ?_
    unfold powerIndex
    push_cast
    unfold Mixed.exponent Wave.gap at hi ⊢
    linarith

end SpectralChen.Boxes