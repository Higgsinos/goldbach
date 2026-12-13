import SpectralChen.TwoFactorCreditShape
import SpectralChen.Chen

/-!
# Two-factor energy on the reflected graph

The counterfactual calibration changes only the rows with exactly two
prime factors, counted with multiplicity. Repeated factors are retained
in the full graph. The compact cutoff and the existing row-tail estimate
allow the same arithmetic transfer as in the original comparison.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace SpectralChen.TwoFactor
open Shape Wave ShapeBox

open SpectralChen.Matrix SpectralChen.Matrix.Band

def extraG (w : WaveData) (m : ℕ) :=
  if m.primeFactorsList.length = 2 then firstMass w.s (w.A m) (w.B m) else 0
def extraCharge (w : WaveData) (m : ℕ) :=
  if m.primeFactorsList.length = 2 then charge w.s (w.A m) (w.B m) else 0
def extraPaid (w : WaveData) (m y : ℕ) := extraCharge w m * w.U y ^ 2
def extraDefect (w : WaveData) (m y : ℕ) :=
  extraG w m * (w.U y * (w.V y - w.U y))

theorem extra_bounds (w : WaveData) (hs : 1 ≤ w.s) (m : ℕ) :
    0 ≤ extraG w m ∧ extraG w m ≤ extraCharge w m ∧ extraCharge w m ≤ |w.F m| := by
  obtain ⟨hp,hq,hr⟩ := masses_bound hs (w.A m) (w.B m)
  unfold extraG extraCharge
  split
  · exact ⟨hp,by rw [charge_eq]; exact le_add_of_nonneg_right hq,hr⟩
  exact ⟨le_rfl,le_rfl,abs_nonneg _⟩

theorem paid_control (w : WaveData) (hs : 1 ≤ w.s) : w.controlled (extraPaid w) := by
  intro m y
  obtain ⟨h₁,h₂,h₃⟩ := extra_bounds w hs m
  rw [extraPaid,abs_mul,abs_of_nonneg (h₁.trans h₂),abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ |w.F m| * w.U y ^ 2 := mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
    _ = |w.B m * w.U y| * (|w.A m| * |w.U y|) := by
      rw [WaveData.F,abs_mul,abs_mul,← sq_abs (w.U y)]
      ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)

theorem defect_control (w : WaveData) (hs : 1 ≤ w.s) : w.controlled (extraDefect w) := by
  intro m y
  obtain ⟨h₁,h₂,h₃⟩ := extra_bounds w hs m
  rw [extraDefect,abs_mul,abs_of_nonneg h₁,abs_mul]
  have hG := h₂.trans h₃
  have hD : |w.V y - w.U y| ≤ |w.U y| + |w.V y| := by rw [add_comm]; exact abs_sub _ _
  calc
    _ ≤ |w.F m| * (|w.U y| * (|w.U y| + |w.V y|)) := by gcongr
    _ = _ := by rw [WaveData.F,abs_mul,abs_mul]; ring

private theorem test {F : Form} (hf : Stable F) (hp : ∀ l, 0 ≤ F l) (k : ℕ) :
    Distribution (sample k F) (Sampling.finiteLimit F k) := by
  refine ShapeBox.distribution Boxes.uniform_verified hf rfl ?_ (Sampling.layers.limit hf k)
  intro N m
  unfold sample restrictTo
  split
  · exact hp _
  exact le_rfl

theorem paid_rows (k : ℕ) :
    Tendsto (rowMean extraPaid k) evenInfinity (𝓝 (sectionMean k (liftShape 1 cost))) := by
  have h := (test stable_cost cost_pos k).pair sizes.2.2.1 Mellin.kernelEstimates.uu
  rw [mul_one,← Sampling.section_eq _ _ cost_integrable] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  apply pair_eq
  intro m _ y hy
  rw [(actual hy).2.2.1]
  simp only [onRows,extraPaid,sample,restrictTo]
  split
  next hm =>
    simp only [cost,exactlyTwo,Wave.lengths,List.length_map,hm.1.dedup,extraCharge,reflectedWaves]
  exact zero_mul _

theorem defect_rows (k : ℕ) :
    Tendsto (rowMean extraDefect k) evenInfinity (𝓝 0) := by
  have hp : ∀ l, 0 ≤ gainTwo l := by
    intro l
    unfold gainTwo exactlyTwo
    split
    · exact (masses_bound ratio_ge _ _).1
    exact le_rfl
  have hf := test stable_gain hp k
  have h := (hf.pair sizes.2.1.le Mellin.kernelEstimates.uv).sub
    (hf.pair sizes.2.2.1 Mellin.kernelEstimates.uu)
  rw [sub_self] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  unfold bracket
  rw [← mean_sub]
  apply pair_eq
  intro m _ y hy
  simp only [onRows,sample,restrictTo,extraDefect,(actual hy).2.1,(actual hy).2.2.1]
  split
  next hm =>
    simp only [gainTwo,exactlyTwo,Wave.lengths,List.length_map,hm.1.dedup,extraG,reflectedWaves]
    ring
  ring

theorem paid_limit :
    Tendsto (total extraPaid) evenInfinity (𝓝 (∫ w, liftShape 1 cost w ∂law)) :=
  compact_moments.row_limit shape_limits paid_control paid_rows (sectionMean_tendsto cost_integrable)

theorem defect_limit : Tendsto (total extraDefect) evenInfinity (𝓝 0) :=
  compact_moments.row_limit shape_limits defect_control (b := fun _ => 0)
    defect_rows tendsto_const_nhds

theorem energy_lower : ∀ᶠ N in evenInfinity, 0.309 < total extraPaid N + total extraDefect N := by
  have ht := paid_limit.add defect_limit
  exact ht.eventually (Ioi_mem_nhds (by linarith only [cost_mass] :
    0.309 < (∫ w, liftShape 1 cost w ∂law) + 0))

end SpectralChen.TwoFactor

