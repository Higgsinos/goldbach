import SpectralChen.PrincipalCharacter

/-!
# A bound for the intermediate conductors on the four actual tensors

Both sides of the unit-group transform are unnormalized. The second
moment of the short side supplies the saving, and the other side
needs just its pointwise divisor bound and Parseval.
-/

noncomputable section
namespace SpectralChen.Matrix
open Filter Wave Band LargeSieve Real
open scoped Classical

def Mild (f : Sample) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ m ∈ center N, |f N m| ≤ (N:ℝ)^ε

theorem mild_weight (b : Band) : Mild b.weight := by
  intro ε he
  filter_upwards [cf_subpower b (show 0 < ε/2 by positivity),
    tau_subpower (show 0 < ε/2 by positivity)] with N hcf ht
  intro m hm
  have hN := (mem_center.mp hm).1
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [b.expand hm,← Finset.sum_filter]
  let s := (b.mods N).filter (fun d => d ∣ m)
  have hsub : s ⊆ m.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,center_nonzero hm⟩
  have hc : (s.card:ℝ) ≤ (N:ℝ)^(ε/2) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub : (s.card:ℝ) ≤ m.divisors.card)
      (ht m (Nat.pos_of_ne_zero (center_nonzero hm)) hN.le)
  calc
    _ ≤ ∑ d ∈ s, |b.cf N d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, (N:ℝ)^(ε/2) :=
      Finset.sum_le_sum fun d hd => hcf d (Finset.mem_filter.mp hd).1
    _ ≤ (N:ℝ)^(ε/2) * (N:ℝ)^(ε/2) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hn,add_halves]

theorem Mild.of_le {f g : Sample} (hf : Mild f)
    (hg : ∀ N, ∀ m ∈ center N, |g N m| ≤ |f N m|) : Mild g := by
  intro ε h
  exact (hf ε h).mono fun N hN m hm => (hg N m hm).trans (hN m hm)

theorem mild_prime : Mild primes := by
  intro ε h
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro m _
  have hu := one_le_rpow (by exact_mod_cast hN : (1:ℝ) ≤ N) h.le
  unfold primes primeWeight
  split <;> simp <;> linarith

theorem mild_linear : Mild linearRow := by
  apply (mild_weight AB).of_le
  intro N m hm
  let w := reflectedWaves N
  rw [linearRow,(actual hm).1,abs_of_nonneg (w.G_nonneg m ratio_ge)]
  exact (le_add_of_nonneg_right (w.G₂_nonneg m)).trans (w.cost_le m ratio_ge)

theorem mild_square : Mild squareRow := by
  apply (mild_weight AB).of_le
  intro N m hm
  let w := reflectedWaves N
  rw [squareRow,(actual hm).1,abs_of_nonneg (w.G₂_nonneg m)]
  exact (le_add_of_nonneg_left (w.G_nonneg m ratio_ge)).trans (w.cost_le m ratio_ge)

theorem mild_long : Mild highColumn := by
  apply (mild_weight VV).of_le
  intro N m hm
  rw [(actual hm).2.2.2.2.2,highColumn,WaveData.longColumn]
  split <;> simp [sq_nonneg]

theorem Mild.parseval {f : Sample} (h : Mild f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ s : Finset (DirichletCharacter ℂ N),
    (∑ χ ∈ s, ‖unitTransform (center N) (f N) χ‖ ^ 2) ≤ (N:ℝ)^(2+ε) := by
  filter_upwards [h (ε/2) (by positivity),eventually_ge_atTop 1] with N hN h₁
  intro _ s
  have hp : (0:ℝ) < N := by exact_mod_cast h₁
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => sq_nonneg _))
  rw [center_parseval]
  have ht : (N.totient:ℝ) ≤ N := by exact_mod_cast Nat.totient_le N
  have hc : ((center N).card:ℝ) ≤ N := by
    exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ (Finset.range N)))
      (Finset.card_range N).le
  calc
    _ ≤ (N:ℝ) * ∑ _ ∈ center N, ((N:ℝ)^(ε/2))^2 := by
      apply mul_le_mul ht _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp.le
      refine Finset.sum_le_sum fun m hm => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hN m hm) 2
    _ ≤ (N:ℝ) * (N*((N:ℝ)^(ε/2))^2) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      gcongr
    _ = _ := by
      rw [Real.rpow_add hp,Real.rpow_two,sq ((N:ℝ)^(ε/2)),
        ← Real.rpow_add hp, add_halves]
      ring

lemma norm_tensor {N : ℕ} (J D : ℕ → ℝ) (χ : DirichletCharacter ℂ N) :
    ‖signedTensor J D χ‖ =
      ‖unitTransform (center N) J χ‖ * ‖unitTransform (center N) D χ‖ := by
  have hx : ‖χ (-1)‖ ^ 2 = 1 := by
    rw [← norm_pow,← map_pow,neg_one_sq,map_one,norm_one]
  have he : ‖χ (-1)‖ = 1 := by nlinarith [norm_nonneg (χ (-1))]
  rw [signedTensor,norm_mul,norm_mul,he,one_mul]
  simp

theorem mixed_norm {b : Band} (hb : b.size ≤ 1/2) {J : Sample} (hj : Mild J)
    {δ ε : ℝ} (hδ : 0 < δ) (hd : δ < 1) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (∑ χ ∈ middleChars N δ, ‖signedTensor (J N) (b.weight N) χ‖) ≤
        (N:ℝ)^(2-δ/12+ε) := by
  filter_upwards [hj.parseval he,lowD b hb hδ hd he,eventually_ge_atTop 1]
    with N hp hl hN
  intro inst
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  simp_rw [norm_tensor]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  refine le_trans (mul_le_mul (hp (middleChars N δ)) hl
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) ?_
  rw [sq,← Real.rpow_add hn,← Real.rpow_add hn]
  exact le_of_eq (congrArg (fun t : ℝ => (N:ℝ)^t) (by ring))

theorem mixed_norm_rev {b : Band} (hb : b.size ≤ 1/2) {J : Sample} (hj : Mild J)
    {δ ε : ℝ} (hδ : 0 < δ) (hd : δ < 1) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (∑ χ ∈ middleChars N δ, ‖signedTensor (b.weight N) (J N) χ‖) ≤
        (N:ℝ)^(2-δ/12+ε) := by
  filter_upwards [mixed_norm hb hj hδ hd he] with N ht
  intro inst
  refine le_trans (Finset.sum_le_sum fun χ _ => ?_) ht
  rw [norm_tensor,norm_tensor,mul_comm]

end SpectralChen.Matrix
