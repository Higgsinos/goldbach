import SpectralChen.AbsoluteLocal
import SpectralChen.AbsoluteMix
import SpectralChen.AbsoluteMass
import SpectralChen.Chen

/-!
# Absolute and signed defects on the reflected integer graph
The same graph, normalisation, waves and arithmetic inputs are used for
all three comparisons. Both the clipping multiplier and the compact
section are fixed before N tends to infinity through the even integers.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace SpectralChen.Absolute
open Wave Shape ShapeBox

open SpectralChen.Matrix SpectralChen.Matrix.Band

def unsigned (N : ℕ) := pairMean N (H N) fun m y => |(reflectedWaves N).defect m y|
def plus (N : ℕ) := pairMean N (H N) fun m y => max ((reflectedWaves N).defect m y) 0
def minus (N : ℕ) := pairMean N (H N) fun m y => max (-(reflectedWaves N).defect m y) 0
def signed (N : ℕ) := (reflectedWaves N).defectMoment N (H N)

theorem unsigned_eq (N : ℕ) : unsigned N = pairMean N (H N) fun m y =>
    (reflectedWaves N).G m *
      |(reflectedWaves N).U y * ((reflectedWaves N).V y - (reflectedWaves N).U y)| := by
  apply pair_eq
  intro m _ y _
  rw [WaveData.defect,abs_mul,abs_of_nonneg ((reflectedWaves N).G_nonneg m ratio_ge)]

theorem signed_limit : Tendsto signed evenInfinity (𝓝 0) := matrix_limits.defect

private theorem distribution {F : Form} (hf : Stable F) (hi : Integrable (liftShape 1 F) law)
    (hp : ∀ l, 0 ≤ F l) (k : ℕ) :
    Distribution (sample k F) (sectionMean k (liftShape 1 F)) := by
  rw [Sampling.section_eq _ _ hi]
  refine ShapeBox.distribution Boxes.uniform_verified hf rfl ?_ (Sampling.layers.limit hf k)
  intro N m
  unfold sample restrictTo
  split
  · exact hp _
  exact le_rfl

private theorem sampled_row (k N m : ℕ) :
    0 ≤ sample k credit N m ∧ sample k credit N m ≤ D2 N m/2 ∧
    sample k credit N m ≤ (reflectedWaves N).G m ∧
    sample k pay N m = sample k credit N m - (sample k credit N m)^2 / D2 N m := by
  have ht := congrFun (congrFun (sample_linear k) N) m
  simp only [sample,gTest,restrictTo] at ht ⊢
  split at ht
  next h =>
    rw [ite_eq_left h,ite_eq_left h]
    have hc := credit_bounds (Wave.lengths N m)
    exact ⟨hc.1,hc.2.2,hc.2.1.trans_eq ht,rfl⟩
  next h =>
    have hd : 0 ≤ D2 N m := sq_nonneg _
    simp only [ite_eq_right h]
    exact ⟨le_rfl,by positivity,(reflectedWaves N).G_nonneg m ratio_ge,by simp⟩

private theorem sampled_column (k N y : ℕ) :
    sample k J N y ≤ comparison N y - R ((reflectedWaves N).U y) ((reflectedWaves N).V y) := by
  unfold sample restrictTo
  split
  · exact le_rfl
  exact QR_nonneg _ _

def trial (k N : ℕ) :=
  bracket (sample k pay) UU.weight N -
    3 * (bracket (sample k credit) UV.weight N - bracket (sample k credit) UU.weight N) +
    (1/4) * (bracket (sample k J) D2 N - bracket D2 comparison N)

def trialMass (k : ℕ) :=
  sectionMean k (liftShape 1 pay) +
    (1/4)*(sectionMean k (liftShape 1 J) - (0.51+0.49*Shape.K))

theorem trial_limit (k : ℕ) : Tendsto (trial k) evenInfinity (𝓝 (trialMass k)) := by
  have hp := distribution stable_pay pay_integrable (fun l => (pay_bounds l).1) k
  have hg := distribution stable_credit credit_integrable (fun l => (credit_bounds l).1) k
  have hj := distribution stable_J J_integrable (fun _ => QR_nonneg _ _) k
  have hr := hp.pair sizes.2.2.1 Mellin.kernelEstimates.uu
  have ha := (hg.pair sizes.2.1.le Mellin.kernelEstimates.uv).sub
    (hg.pair sizes.2.2.1 Mellin.kernelEstimates.uu)
  have hb := (D_pair hj).sub D_average
  unfold trial trialMass
  simpa only [mul_one,sub_self,mul_zero,sub_zero] using
    (hr.sub (ha.const_mul 3)).add (hb.const_mul (1/4))

theorem trial_le (k : ℕ) {N : ℕ} (hn : 1 < N) :
    trial k N ≤ 7 * unsigned N := by
  rw [trial,bracket_swap (sample k J),unsigned_eq]
  simp only [bracket,← mean_mul,← mean_sub,← mean_add]
  apply div_le_div_of_nonneg_right _ (H_pos hn).le
  apply Finset.sum_le_sum
  intro m hm
  have hy := reflect_center hm
  dsimp only
  rw [(actual hy).2.2.1,(actual hy).2.1]
  obtain ⟨hg,hl,hh,hf⟩ := sampled_row k N m
  exact local_bound hg (sq_nonneg _) hl hh hf (sampled_column k N _)

theorem budget_mass : ∃ k, 7 * 0.001646 < trialMass k := by
  have hm := (sectionMean_tendsto pay_integrable).add
    (((sectionMean_tendsto J_integrable).sub_const (0.51+0.49*Shape.K)).const_mul (1/4))
  have hk : Shape.K < 1.721678 := by norm_num [Shape.K,normAt,alpha,j,beta,c,e,gap]
  have ht : 7 * (0.001646:ℝ) < (∫ w, liftShape 1 pay w ∂law) +
      (1/4)*((∫ w, liftShape 1 J w ∂law) - (0.51+0.49*Shape.K)) := by
    linarith only [pay_lower,J_lower,hk]
  exact (hm.eventually (Ioi_mem_nhds ht)).exists

theorem absolute_lower : ∀ᶠ N in evenInfinity, 0.001646 < unsigned N := by
  obtain ⟨k,hk⟩ := budget_mass
  filter_upwards [(trial_limit k).eventually (Ioi_mem_nhds hk),eventually_even_ge 2]
    with N hN hN'
  have h : 7*0.001646 < trial k N := hN
  linarith only [h,trial_le k hN']

private theorem split_sign (N : ℕ) :
    plus N + minus N = unsigned N ∧ plus N - minus N = signed N := by
  unfold plus minus unsigned signed WaveData.defectMoment
  rw [← mean_add,← mean_sub]
  constructor <;> apply pair_eq <;> intro m _ y _
  · exact max_zero_add_max_neg_zero_eq_abs_self _
  rcases le_total 0 ((reflectedWaves N).defect m y) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring

theorem both_signs :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0.000822 < plus N ∧ 0.000822 < minus N := by
  apply eventually_even_iff.mp
  filter_upwards [absolute_lower,
    signed_limit.eventually (Ioi_mem_nhds (by norm_num : (-0.000002:ℝ) < 0)),
    signed_limit.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 0.000002))] with N hn hl hr
  obtain ⟨h₁,h₂⟩ := split_sign N
  change -0.000002 < signed N at hl
  change signed N < 0.000002 at hr
  constructor <;> linarith only [hn,hl,hr,h₁,h₂]

end SpectralChen.Absolute
