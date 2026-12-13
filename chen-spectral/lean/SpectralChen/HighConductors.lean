import SpectralChen.IntermediateConductors
import SpectralChen.Chen
import SpectralChen.FixedFamilies

/-!
# Positive signed mass near the top of the conductor range

The equality of the two limiting matrix elements is used before estimating
the conductor pieces. The denominator is the same for all four tensors.
-/

noncomputable section
namespace SpectralChen.Matrix
open Filter Wave Band LargeSieve Real
open scoped Topology Classical

lemma signed_ineq (a b c d : ℂ) :
    ‖3/20*a - b - c - 3/10*d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  apply le_trans (norm_sub_le _ _)
  apply add_le_add
  · apply le_trans (norm_sub_le _ _)
    apply add_le_add_left
    apply le_trans (norm_sub_le _ _)
    apply add_le_add_left
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num [norm_div])
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num [norm_div])

theorem intermediate_sum {δ ε : ℝ} (hδ : 0 < δ) (hd : δ < 1) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (∑ χ ∈ middleChars N δ, ‖(reflectedWaves N).signedKernel χ‖) ≤
        4 * (N:ℝ)^(2-δ/12+ε) := by
  obtain ⟨ha,hb,hc,hd',_,_,hg⟩ := Band.sizes
  filter_upwards [
    mixed_norm_rev (b := AB) (by linarith) mild_prime hδ hd he,
    mixed_norm (b := UV) (by linarith) mild_linear hδ hd he,
    mixed_norm (b := UU) (by linarith) mild_square hδ hd he,
    mixed_norm_rev (b := AA) (by linarith) mild_long hδ hd he]
    with N h₁ h₂ h₃ h₄
  intro inst
  simp_rw [asBands]
  refine le_trans (Finset.sum_le_sum (fun χ _ => signed_ineq _ _ _ _)) ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [h₁,h₂,h₃,h₄]

theorem denominator_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in evenInfinity, (N:ℝ)^(2-ε) ≤ H N * N.totient := by
  have hev : ∀ᶠ N in evenInfinity, Even N :=
    eventually_even_iff.mpr ⟨1,fun _ _ h => h⟩
  filter_upwards [hev, eventually_even_ge 2,
    (log_loss_eventually 2 (C:=2) (by norm_num) he).filter_mono even_mono]
    with N h₀ hN hL
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hl := log_pos hn
  have hv := (H_pos hN)
  have ht : 0 < N.totient := Nat.totient_pos.mpr (by omega)
  have hv' : 0 < H N * (N.totient:ℝ) := by positivity
  have h : volume N ^ 2 / (H N * N.totient) ≤ 1 := by
    rw [fraction_identity N hN]
    linarith [fraction_le (by omega) h₀]
  rw [div_le_iff₀ hv',one_mul] at h
  apply le_trans _ h
  rw [Real.rpow_sub hp,Real.rpow_two,volume,div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (le_trans (pow_le_pow_left₀ (by positivity) (by linarith) _) hL)

theorem intermediate_bound {δ ε : ℝ} (hδ : 0 < δ) (hd : δ < 1) (he : 0 < ε) :
    ∀ᶠ N : ℕ in evenInfinity, ∀ [NeZero N],
      ‖signedMass (middleChars N δ)‖ ≤ 4 * (N:ℝ)^(-δ/12+ε) := by
  have he' := half_pos he
  filter_upwards [(intermediate_sum hδ hd he').filter_mono even_mono,
    denominator_lower he', eventually_even_ge 2] with N h₁ h₂ hN
  intro inst
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [signedMass,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (H_pos hN),Complex.norm_natCast]
  refine le_trans (div_le_div₀ (by positivity) ((norm_sum_le _ _).trans h₁)
    (by positivity) h₂) ?_
  rw [mul_div_assoc,← Real.rpow_sub hp]
  exact le_of_eq (congrArg (fun t : ℝ => 4*(N:ℝ)^t) (by ring))

theorem high_positive {δ : ℝ} (hδ : 0 < δ) (hu : δ < 1) :
    ∀ᶠ N : ℕ in evenInfinity, ∀ [NeZero N],
      1/6000 < (signedMass (highChars N δ)).re := by
  have hm : 0.001602 ≤ margin := by
    unfold margin
    linarith [Endpoint.row_bound,Endpoint.column_bound]
  have ht : Tendsto (fun N : ℕ => (reflectedWaves N).net N (H N))
      evenInfinity (𝓝 margin) := matrix_limits.net
  have hz : Tendsto (fun N : ℕ => 4 * (N:ℝ)^(-δ/12+δ/24))
      evenInfinity (𝓝 0) := by
    rw [show -δ/12+δ/24 = -(δ/24) by ring]
    simpa only [mul_zero,Function.comp_apply] using (((tendsto_rpow_neg_atTop (by positivity : 0 < δ/24)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 4).mono_left even_mono
  have hev : ∀ᶠ N in evenInfinity, Even N :=
    eventually_even_iff.mpr ⟨1,fun _ _ h => h⟩
  filter_upwards [hev, eventually_even_ge 2,
    Metric.tendsto_nhds.mp ht 0.000003 (by norm_num),
    Metric.tendsto_nhds.mp (SpectralChen.Mellin.singleKernels.independent_limit progressions) 0.000003 (by norm_num),
    hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.000003)),
    intermediate_bound hδ hu (show 0 < δ/24 by positivity)]
    with N he hN h₁ h₂ h₃ h₄
  intro inst
  have h₀ : N ≠ 0 := by omega
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  have hh := (Complex.abs_re_le_norm (signedMass (middleChars N δ))).trans h₄
  have hr := residual_fraction h₀ he hm
  have ha := mul_le_mul_of_nonneg_left h₂.2.le (fraction_nonneg N)
  rw [conductor_split hu hN,Complex.sub_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_re]
  change 4 * (N:ℝ)^(-δ/12+δ/24) < 0.000003 at h₃
  linarith only [h₁.1,ha,h₃, (le_abs_self _).trans hh, hr, fraction_le h₀ he]

/-- The two conductor blocks at twice a prime and twice its square. -/
theorem top_families :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ℓ.Prime →
        1/6000 < (signedMass (conductorChars (2*ℓ) ℓ)).re ∧
        1/6000 < (signedMass (conductorChars (2*ℓ^2) (ℓ^2))).re :=
  family_positive (high_positive (δ := 1/2) (by norm_num) (by norm_num))

end SpectralChen.Matrix
