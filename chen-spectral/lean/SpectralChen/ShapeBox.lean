import SpectralChen.ShapeBoxEstimate

/-!
# Progression estimates for the actual compact samples

The input concerning the principal terms consists only of univariate
mass limits. All six weighted estimates follow from the same box
hypothesis. Each test is nonnegative, so its own convergent mass
bounds the exceptional amplitude.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes Filter Finset Real
open scoped Classical Topology

structure Masses : Prop where
  bSq : ∀ i, Tendsto (mass (bTest i)) evenInfinity (𝓝 (shapeSections.bSq i))
  vSq : ∀ i, Tendsto (mass (vTest i)) evenInfinity (𝓝 (shapeSections.vSq i))
  cost : ∀ i, Tendsto (mass (costTest i)) evenInfinity (𝓝 (shapeSections.paid i))
  high : ∀ i, Tendsto (mass (highTest i)) evenInfinity (𝓝 (shapeSections.high i))
  linear : ∀ i, ∃ x, Tendsto (mass (gTest i)) evenInfinity (𝓝 x)

theorem size_le {f : Sample} {x : ℝ} (hm : Tendsto (mass f) evenInfinity (𝓝 x))
    (hp : ∀ N m, 0 ≤ f N m) :
    ∀ᶠ N in evenInfinity, size N (f N) ≤ (x+1)*volume N := by
  filter_upwards [hm.eventually (gt_mem_nhds (show x < x+1 by linarith)),eventually_even_ge 2]
    with N hN hn
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    unfold volume
    positivity
  simp only [size,abs_of_nonneg (hp _ _)]
  exact ((div_lt_iff₀ hv).mp hN).le

theorem distribution (h : Uniform) {F : Form} (hf : Stable F)
    {i : ℕ} {x : ℝ} {f : Sample} (he : sample i F = f)
    (hp : ∀ N m, 0 ≤ f N m) (hm : Tendsto (mass f) evenInfinity (𝓝 x)) :
    Distribution f x := by
  subst f
  obtain ⟨r,E,hr,ha,he⟩ := estimate h i hf (size_le hm hp)
  exact ⟨hm,r,E,x+1,hr,ha,he⟩

theorem prime_distribution (h : Uniform)
    (hm : Tendsto (mass primes) evenInfinity (𝓝 1)) : Distribution primes 1 := by
  have hp (N m) : 0 ≤ primes N m := by
    unfold primes primeWeight
    split <;> norm_num
  have hf : ∀ᶠ N in evenInfinity, IsFamily N (δ 0) 1 0 (primes N) := by
    filter_upwards [eventually_even_ge 1024] with N hN
    refine ⟨{0},fun _ => single 0 N,by simp,fun _ _ => prime_box hN 0 le_rfl,?_⟩
    intro m hm'
    have hmem : m ∈ Ioc 0 N := mem_Ioc.mpr ⟨by
      have := center_gt_one (by omega) hm'
      omega,(mem_center.mp hm').1.le⟩
    simp [primes,primeWeight,single,hmem]
  obtain ⟨r,E,hr,ha,he⟩ := h.estimate primes (δ_pos 0) le_rfl hf (size_le hm hp)
  exact ⟨hm,r,E,1+1,hr,ha,he⟩

theorem progressions (h : Uniform) (hp : Distribution primes 1)
    (hm : Masses) : ProgressionEstimates := by
  have hs (N) : 1 ≤ (reflectedWaves N).s := Wave.ratio_ge
  refine ⟨hp,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · apply distribution h stable_B.square (i:=i) rfl _ (hm.bSq i)
    intro N m
    unfold sample restrictTo
    split <;> positivity
  · apply distribution h stable_V.square (i:=i) rfl _ (hm.vSq i)
    intro N m
    unfold sample restrictTo
    split <;> positivity
  · apply distribution h stable_paid (sample_paid i) _ (hm.cost i)
    intro N m
    unfold costTest restrictTo
    split
    · exact add_nonneg ((reflectedWaves N).G_nonneg _ (hs N)) ((reflectedWaves N).G₂_nonneg _)
    exact le_rfl
  · apply distribution h stable_high (sample_high i) _ (hm.high i)
    intro N m
    unfold highTest restrictTo
    split_ifs <;> positivity
  obtain ⟨x,hx⟩ := hm.linear i
  refine ⟨x,distribution h stable_linear (sample_linear i) ?_ hx⟩
  intro N m
  unfold gTest restrictTo
  split
  · exact (reflectedWaves N).G_nonneg _ (hs N)
  exact le_rfl

end SpectralChen.ShapeBox
