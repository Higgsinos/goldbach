import SpectralChen.Dispersion
import SpectralChen.ProofLink

/-!
# The real weights in the two arithmetic transfers

For the linear error in G, the two progressions share both their
principal mass and their exceptional amplitude. The former cancels in
the difference because the two Mellin residues coincide.
-/

noncomputable section
namespace SpectralChen.Matrix
open Wave Band Filter
open scoped Topology Classical

def restrictTo (i : ℕ) (f : Sample) : Sample :=
  fun N m => if compactRow i N m then f N m else 0

def primes : Sample := fun _ m => primeWeight m
def bTest (i : ℕ) := restrictTo i (fun N m => (reflectedWaves N).B m ^ 2)
def vTest (i : ℕ) := restrictTo i (fun N m => (reflectedWaves N).V m ^ 2)
def costTest (i : ℕ) := restrictTo i (fun N m =>
  (reflectedWaves N).G m + (reflectedWaves N).G₂ m)
def gTest (i : ℕ) := restrictTo i (fun N m => (reflectedWaves N).G m)
def highTest (i : ℕ) := restrictTo i (fun N m =>
  if 4 ≤ m.primeFactorsList.length then (reflectedWaves N).V m ^ 2 else 0)

lemma pair_eq {N : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ m ∈ center N, ∀ y ∈ center N, f m y = g m y) :
    pairMean N (H N) f = pairMean N (H N) g := by
  unfold pairMean
  exact congrArg (· / H N) (Finset.sum_congr rfl fun m hm => h m hm _ (reflect_center hm))

theorem prime_eq :
    (fun N => (reflectedWaves N).crossPrime N (H N)) = bracket primes AB.weight := by
  funext N
  rw [bracket_swap]
  apply pair_eq
  intro m hm y _
  rw [(actual hm).1]
  rfl

theorem BU_eq : total WaveData.BU = bracket BB.weight UU.weight := by
  funext N
  apply pair_eq
  intro m hm y hy
  rw [(actual hm).2.2.2.2.1,(actual hy).2.2.1]
  rfl

theorem AU_eq : total WaveData.AU = bracket AA.weight UU.weight := by
  funext N
  apply pair_eq
  intro m hm y hy
  rw [(actual hm).2.2.2.1,(actual hy).2.2.1]
  rfl

theorem AV_eq : total WaveData.AV = bracket VV.weight AA.weight := by
  funext N
  rw [bracket_swap]
  apply pair_eq
  intro m hm y hy
  rw [(actual hm).2.2.2.1,(actual hy).2.2.2.2.2]
  rfl

theorem rowB_eq (i : ℕ) : rowMean WaveData.BU i = bracket (bTest i) UU.weight := by
  funext N
  apply pair_eq
  intro m _ y hy
  rw [(actual hy).2.2.1]
  simp [onRows,bTest,restrictTo,WaveData.BU,ite_mul]

theorem colV_eq (i : ℕ) : colMean WaveData.AV i = bracket (vTest i) AA.weight := by
  funext N
  rw [bracket_swap]
  apply pair_eq
  intro m hm y _
  rw [(actual hm).2.2.2.1]
  simp [onCols,vTest,restrictTo,WaveData.AV,mul_ite]

theorem rowCost_eq (i : ℕ) : rowMean WaveData.paid i = bracket (costTest i) UU.weight := by
  funext N
  apply pair_eq
  intro m _ y hy
  rw [(actual hy).2.2.1]
  simp [onRows,costTest,restrictTo,WaveData.paid,ite_mul]

theorem rowDefect_eq (i : ℕ) : rowMean WaveData.defect i =
    fun N => bracket (gTest i) UV.weight N - bracket (gTest i) UU.weight N := by
  funext N
  unfold bracket
  rw [← mean_sub]
  apply pair_eq
  intro m _ y hy
  simp only [onRows,gTest,restrictTo,WaveData.defect,(actual hy).2.1,(actual hy).2.2.1]
  split <;> ring

theorem colHigh_eq (i : ℕ) : colMean WaveData.highCost i = bracket (highTest i) AA.weight := by
  funext N
  rw [bracket_swap]
  apply pair_eq
  intro m hm y _
  rw [(actual hm).2.2.2.1]
  simp [onCols,highTest,restrictTo,WaveData.highCost,mul_ite]

/-- Limits of the purely multiplicative kernels. They contain no primality
tests on the second coordinate and no additive relation. -/
structure KernelEstimates : Prop where
  ab : Mellin AB 1
  uv : Mellin UV 1
  uu : Mellin UU 1
  aa : Mellin AA 1
  bbuu : Tendsto (doubleKernel BB UU) evenInfinity (𝓝 (b/a))
  aauu : Tendsto (doubleKernel AA UU) evenInfinity (𝓝 1)
  vvaa : Tendsto (doubleKernel VV AA) evenInfinity (𝓝 Shape.K)

/-- Only univariate masses and discrepancies of actual progressions.
No restricted moment with a second wave appears in these data. -/
structure ProgressionEstimates : Prop where
  prime : Distribution primes 1
  bSq : ∀ i, Distribution (bTest i) (shapeSections.bSq i)
  vSq : ∀ i, Distribution (vTest i) (shapeSections.vSq i)
  cost : ∀ i, Distribution (costTest i) (shapeSections.paid i)
  high : ∀ i, Distribution (highTest i) (shapeSections.high i)
  linear : ∀ i, ∃ x, Distribution (gTest i) x

theorem compact (hk : KernelEstimates) (hd : ProgressionEstimates) :
    CompactMoments shapeSections Shape.K := by
  obtain ⟨hab,huv,huu,haa,_⟩ := sizes
  constructor
  · rw [prime_eq]
    simpa only [one_mul] using hd.prime.pair hab.le hk.ab
  · rw [BU_eq]
    exact (dispersion_of_size BB (by norm_num [size,BB,Cut.pB,Cut.linear,b,gap])).pair huu hk.bbuu
  · rw [AU_eq]
    exact (dispersion_of_size AA (by norm_num [size,AA,Cut.pA,Cut.linear,a])).pair huu hk.aauu
  · rw [AV_eq]
    exact (dispersion_of_size VV (by norm_num [size,VV,Cut.pV,e,gap])).pair haa hk.vvaa
  · intro i
    rw [rowB_eq]
    simpa only [mul_one] using (hd.bSq i).pair huu hk.uu
  · intro i
    rw [colV_eq]
    simpa only [mul_one] using (hd.vSq i).pair haa hk.aa
  · intro i
    rw [rowCost_eq]
    simpa only [mul_one] using (hd.cost i).pair huu hk.uu
  · intro i
    obtain ⟨x,hx⟩ := hd.linear i
    rw [rowDefect_eq]
    simpa only [sub_self] using (hx.pair huv.le hk.uv).sub (hx.pair huu hk.uu)
  · intro i
    rw [colHigh_eq]
    simpa only [mul_one] using (hd.high i).pair haa hk.aa

end SpectralChen.Matrix
