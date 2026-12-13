import SpectralChen.SingleModulus
import SpectralChen.GraphTransfer
import SpectralChen.FixedReflection

/-!
# Exhaustion of the one-variable means in the principal character

The absolute estimate on the discarded G rows uses the same square B²
as the two-coordinate transfer. The signed principal term needs only
the mass of G + G₂.
-/

noncomputable section
namespace SpectralChen.Matrix
open Filter Wave Band
open scoped Topology Classical

/-- These six scalar limits are the one-variable version of the Mellin
calculation. -/
structure SingleKernels : Prop where
  aa : Tendsto (oneKernel AA) evenInfinity (𝓝 1)
  bb : Tendsto (oneKernel BB) evenInfinity (𝓝 (b/a))
  ab : Tendsto (oneKernel AB) evenInfinity (𝓝 1)
  uu : Tendsto (oneKernel UU) evenInfinity (𝓝 1)
  uv : Tendsto (oneKernel UV) evenInfinity (𝓝 1)
  vv : Tendsto (oneKernel VV) evenInfinity (𝓝 Shape.K)

def linearRow : Sample := fun N m => (reflectedWaves N).G m
def squareRow : Sample := fun N m => (reflectedWaves N).G₂ m
def paidRow : Sample := fun N m => linearRow N m + squareRow N m
def highColumn : Sample := fun N m => (reflectedWaves N).longColumn m

lemma mass_congr {f g : Sample} {N : ℕ}
    (h : ∀ m ∈ center N, f N m = g N m) : mass f N = mass g N := by
  rw [mass,mass,Finset.sum_congr rfl h]

lemma mass_monotone {N : ℕ} (hN : 1 < N) {f g : Sample}
    (h : ∀ m ∈ center N, f N m ≤ g N m) : mass f N ≤ mass g N :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (volume_pos hN).le

lemma mass_abs {N : ℕ} (hN : 1 < N) {f g : Sample}
    (h : ∀ m ∈ center N, |f N m| ≤ g N m) : |mass f N| ≤ mass g N := by
  rw [mass,mass,abs_div,abs_of_pos (volume_pos hN)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum h)) (volume_pos hN).le

lemma mass_sub (f g : Sample) (N : ℕ) :
    mass (fun k m => f k m - g k m) N = mass f N - mass g N := by
  simp only [mass,Finset.sum_sub_distrib,sub_div]

lemma mass_add (f g : Sample) (N : ℕ) :
    mass (fun k m => f k m + g k m) N = mass f N + mass g N := by
  simp only [mass,Finset.sum_add_distrib,add_div]

lemma mass_mul (x : ℝ) (f : Sample) (N : ℕ) :
    mass (fun k m => x * f k m) N = x * mass f N := by
  simp only [mass,← Finset.mul_sum,mul_div_assoc]

lemma paid_pos (N m : ℕ) : 0 ≤ paidRow N m :=
  add_nonneg ((reflectedWaves N).G_nonneg m ratio_ge) ((reflectedWaves N).G₂_nonneg m)

lemma paid_tail {N : ℕ} (hN : 1 < N) (i : ℕ) {t : ℝ} (ht : 0 < t) :
    2*t*|mass paidRow N - mass (costTest i) N| ≤
      mass BB.weight N - mass (bTest i) N + t^2 * mass AA.weight N := by
  rw [← mass_sub, ← abs_of_pos (show 0 < 2*t by positivity),← abs_mul,
    ← mass_mul,← mass_sub,← mass_mul,← mass_add]
  apply mass_abs hN
  intro m hm
  have ha := (actual hm).2.2.2.1
  have hb := (actual hm).2.2.2.2.1
  have he : costTest i N m = if compactRow i N m then paidRow N m else 0 := rfl
  by_cases hi : compactRow i N m
  · simp only [he,hi,ite_true,sub_self,mul_zero,abs_zero,ha,hb,bTest,restrictTo,zero_add]
    positivity
  · simp only [he,hi,ite_false,sub_zero,ha,hb,bTest,restrictTo,abs_mul,
      abs_of_nonneg (paid_pos N m),abs_of_pos (show 0 < 2*t by positivity)]
    let w := reflectedWaves N
    have hu : paidRow N m ≤ |w.A m| * |w.B m| := by
      rw [← abs_mul]
      exact w.cost_le m ratio_ge
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*t)).trans ?_
    have hx := sq_nonneg (|w.B m| - t*|w.A m|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at hx
    change 2*t*(|w.A m| * |w.B m|) ≤ w.B m ^ 2 + t ^ 2 * w.A m ^ 2
    linarith only [hx]

lemma high_tail {N : ℕ} (hN : 1 < N) (i : ℕ) :
    |mass highColumn N - mass (highTest i) N| ≤ mass VV.weight N - mass (vTest i) N := by
  rw [← mass_sub,← mass_sub]
  apply mass_abs hN
  intro m hm
  simp only [highColumn,WaveData.longColumn,highTest,vTest,restrictTo,(actual hm).2.2.2.2.2]
  by_cases hi : compactRow i N m
  · simp [hi]
  · simp only [hi,ite_false,sub_zero]
    split
    · exact (abs_of_nonneg (sq_nonneg _)).le
    · rw [abs_zero]
      exact sq_nonneg _

theorem SingleKernels.massA (h : SingleKernels) :
    Tendsto (mass AA.weight) evenInfinity (𝓝 1) :=
  mass_of_kernel (by norm_num [size,AA,Cut.pA,Cut.linear,a]) h.aa

theorem SingleKernels.massF (h : SingleKernels) :
    Tendsto (mass AB.weight) evenInfinity (𝓝 1) :=
  mass_of_kernel (by rw [sizes.1]; norm_num [gap]) h.ab

theorem SingleKernels.massU (h : SingleKernels) :
    Tendsto (mass UU.weight) evenInfinity (𝓝 1) :=
  mass_of_kernel (sizes.2.2.1.trans (by norm_num [gap])) h.uu

theorem SingleKernels.massUV (h : SingleKernels) :
    Tendsto (mass UV.weight) evenInfinity (𝓝 1) :=
  mass_of_kernel (by rw [sizes.2.1]; norm_num [gap]) h.uv

theorem SingleKernels.paid (h : SingleKernels) (hd : ProgressionEstimates) :
    Tendsto (mass paidRow) evenInfinity (𝓝 rowIntegral) := by
  have hb := mass_of_kernel (b := BB)
    (by norm_num [size,BB,Cut.pB,Cut.linear,b,gap]) h.bb
  refine exhaust_tendsto hb h.massA (fun i => (hd.bSq i).principal)
    shape_limits.bSq (fun i => (hd.cost i).principal) shape_limits.paid ?_
  intro t ht
  refine ⟨1,fun i => ?_⟩
  filter_upwards [eventually_even_ge 2] with N hN
  rw [one_mul]
  exact paid_tail hN i ht

theorem SingleKernels.high (h : SingleKernels) (hd : ProgressionEstimates) :
    Tendsto (mass highColumn) evenInfinity (𝓝 columnIntegral) := by
  have hv := mass_of_kernel (b := VV) (by norm_num [size,VV,Cut.pV,e,gap]) h.vv
  refine exhaust_nonneg hv (fun i => (hd.vSq i).principal)
    shape_limits.vSq (fun i => (hd.high i).principal) shape_limits.high ?_
  intro i
  exact (eventually_even_ge 2).mono fun N hN => high_tail hN i

def margin := 3/20 - rowIntegral - 3/10 * columnIntegral

def independent (N : ℕ) :=
  3/20 * mass AB.weight N * mass primes N -
   mass linearRow N * mass UV.weight N -
   mass squareRow N * mass UU.weight N -
   3/10 * mass AA.weight N * mass highColumn N

theorem SingleKernels.independent_limit (h : SingleKernels) (hd : ProgressionEstimates) :
    Tendsto independent evenInfinity (𝓝 margin) := by
  have hpu := h.paid hd
  have hpr := hd.prime.principal
  have he : Tendsto (fun N => mass linearRow N *
      (mass UV.weight N - mass UU.weight N)) evenInfinity (𝓝 0) := by
    refine bounded_zero (v := fun N => mass paidRow N *
        |mass UV.weight N - mass UU.weight N|)
      (by simpa using hpu.mul (h.massUV.sub h.massU).abs) ?_
    filter_upwards [eventually_even_ge 2] with N hN
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mass_abs hN
    intro m _
    rw [linearRow,abs_of_nonneg ((reflectedWaves N).G_nonneg m ratio_ge)]
    exact le_add_of_nonneg_right ((reflectedWaves N).G₂_nonneg m)
  have ht := ((((h.massF.const_mul (3/20)).mul hpr).sub
    (hpu.mul h.massU)).sub he).sub ((h.massA.const_mul (3/10)).mul (h.high hd))
  simp only [mul_one,sub_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro N
  have hp : mass paidRow N = mass linearRow N + mass squareRow N := mass_add _ _ _
  simp only [independent,hp]
  ring

end SpectralChen.Matrix
