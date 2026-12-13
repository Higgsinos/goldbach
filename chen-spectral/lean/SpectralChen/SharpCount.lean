import SpectralChen.PaperCount

/-!
# Counting with the strict endpoint bounds

Using eventual inequalities at the two limiting masses avoids spending
a common error allowance on four different moments. The price of each
admissible row is at most (2/5)(3/20).
-/

noncomputable section
namespace SpectralChen.Endpoint
open Wave Shape Filter MeasureTheory Set

theorem row_sharp : rowIntegral < 0.12759715 := by
  rw [rowIntegral,row_shape_integral]
  let f := fun w => charge ratio (wave A w) (wave B w)
  have he : rowCost = rows.indicator f := by
    ext w
    by_cases hw : 2 ≤ w.1 <;> simp [rowCost, rows, Set.indicator, hw, f]
  rw [he,integral_indicator rows_measurable]
  have ha := (memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A
  have hb := (memLp_two_iff_integrable_sq mem_B₀.aestronglyMeasurable).mp mem_B₀
  have hd : Integrable (fun w => (wave B w-wave B₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_B.sub mem_B₀).aestronglyMeasurable).mp (mem_B.sub mem_B₀)
  have hf := charge_integrable (μ := law) ratio_ge measurable_A measurable_B ha
    ((memLp_two_iff_integrable_sq mem_B.aestronglyMeasurable).mp mem_B)
  have h₁ := ha.const_mul (0.000000021:ℝ)
  have h₂ := hb.const_mul (0.000000001:ℝ)
  have h₃ := hd.const_mul (12500000:ℝ)
  have hc := (h₁.add h₂).add h₃
  have hu := integral_mono (hf.integrableOn (s:=rows))
    (cost₀_integrable.integrableOn.add hc.integrableOn) (fun w =>
      charge_upper (wave A w) (wave B₀ w) (wave B w))
  rw [integral_add' cost₀_integrable.integrableOn hc.integrableOn,split_row] at hu
  have ht := setIntegral_le_integral (s:=rows) hc (Eventually.of_forall fun w => by
    simp only [Pi.add_apply]
    positivity)
  rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul,norm_A,norm_B₀,row_difference] at ht
  apply hu.trans_lt
  norm_num [gap,a] at ht ⊢
  linarith only [ht,third_sharp,high_sharp]

end SpectralChen.Endpoint

namespace SpectralChen
open Filter

/-- Price before paying the signed residual, in the normalization H. -/
def certifiedPrice (N : ℕ) :=
  (3/20)*(reflectedWaves N).crossPrime N (H N) - 0.12759715 - (3/10)*0.06925269

theorem price_limit : Tendsto certifiedPrice evenInfinity (nhds 0.001627043) := by
  have h := ((matrix_limits.cross.const_mul (3/20:ℝ)).sub_const
    0.12759715).sub_const ((3/10)*0.06925269)
  rw [show (3/20:ℝ)*1-0.12759715-(3/10)*0.06925269 = 0.001627043 by norm_num] at h
  exact h

theorem signed_price : ∀ᶠ N in evenInfinity,
    0.001627 < certifiedPrice N - (reflectedWaves N).defectMoment N (H N) ∧
    certifiedPrice N - (reflectedWaves N).defectMoment N (H N) ≤ (reflectedWaves N).net N (H N) := by
  have h := price_limit.sub matrix_limits.defect
  rw [sub_zero] at h
  filter_upwards [h.eventually (Ioi_mem_nhds (by norm_num : (0.001627:ℝ) < 0.001627043)),
    matrix_limits.short.eventually (Iio_mem_nhds Endpoint.row_sharp),
    matrix_limits.long.eventually (Iio_mem_nhds Endpoint.column_sharp)] with N hN hr hc
  refine ⟨hN,?_⟩
  change (reflectedWaves N).shortMoment N (H N) < 0.12759715 at hr
  change (reflectedWaves N).longMoment N (H N) < 0.06925269 at hc
  unfold certifiedPrice WaveData.net
  linarith only [hr,hc]

theorem sharp_count :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (ROut N : ℝ) + singularSeries N * N / (74 * Real.log N ^ 2) <
        (R₁ N : ℝ) + R₂ N := by
  apply eventually_even_iff.mp
  filter_upwards [signed_price,waves_eventually,eventually_even_ge 5] with N hp hw hn
  have hh := H_pos (show 1 < N by omega)
  have hm := lt_of_lt_of_le hp.1 (hp.2.trans (hw.net_le hn hh))
  have hr : 0 ≤ (RCenter N : ℝ)/H N := by positivity
  have hc : (1:ℝ)/37 < RCenter N / H N := by
    linarith only [hm,mul_le_mul_of_nonneg_right hw.b_le hr]
  have he : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N := by
    exact_mod_cast exact_count N
  have hd : singularSeries N * N / (74 * Real.log N ^ 2) = H N / 37 := by
    unfold H scale
    rw [div_div]; ring
  rw [he,hd]
  exact add_lt_add_right (by linarith only [(lt_div_iff₀ hh).mp hc]) _

theorem PaperCount.sharp_statement :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (PaperCount.paper N (PaperCount.outside N) : ℝ) + singularSeries N * N / (74 * Real.log N ^ 2) <
        (PaperCount.paper N (fun m => m.primeFactorsList.length = 1) : ℝ) +
        PaperCount.paper N (fun m => m.primeFactorsList.length = 2) := by
  obtain ⟨M,h⟩ := sharp_count
  refine ⟨M,fun N hN he => ?_⟩
  rw [PaperCount.first,PaperCount.second,PaperCount.out]
  exact h N hN he

end SpectralChen
