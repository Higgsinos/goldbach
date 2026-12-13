import SpectralChen.MellinRatio
import SpectralChen.MellinIntegrals

/-! # Absorbing the excluded primes on all vertical lines -/
noncomputable section
namespace SpectralChen.Mellin
open Filter Real

lemma left_height (s t : ℝ) : |s| ≤ height s t := by
  apply le_trans (by simpa only [line_im] using Complex.abs_im_le_norm (line s) : |s| ≤ ‖line s‖)
  rw [height,mul_assoc]
  exact le_mul_of_one_le_right (norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le (line_norm_ge _) (line_norm_ge _))

lemma right_height (s t : ℝ) : |t| ≤ height s t := by
  simpa only [height,add_comm t s,mul_comm ‖line t‖ ‖line s‖] using left_height t s

def centralCost := Real.exp 1
def outerCost := Real.exp (256/Real.log 2)*Real.exp ((768:ℕ)*Real.log 2)

lemma outerCost_eq : outerCost = Real.exp (256/Real.log 2)*2^768 := by
  rw [outerCost,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
def partCost := centralCost + outerCost

lemma outerCost_pos : 0 < outerCost := by unfold outerCost; positivity

lemma centralCost_pos : 0 < centralCost := Real.exp_pos 1

lemma partCost_pos : 0 < partCost := by
  rw [partCost]
  exact add_pos centralCost_pos outerCost_pos

theorem moving_part : ∀ᶠ N : ℕ in atTop, ∀ (k : Kernel) (H : ℝ), k.Valid → 1 ≤ H →
    (H ≤ Real.sqrt (Real.log N) → k.Small (Real.log N)) →
      ‖k.part N‖ ≤ partCost * H^(1/8:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm : Tendsto (fun N => 1024*cost N) atTop (nhds 0) := by
    simpa using cost_limit.const_mul 1024
  filter_upwards [Kernel.part_vertical,hm.eventually (gt_mem_nhds zero_lt_one),
    hl.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1,
    hl.eventually (eventually_log_power 768 (by norm_num : (0:ℝ) < 1/16))]
    with N hn hc hL hN hp
  intro k H hk hH h
  have ht : 1 ≤ H^(1/8:ℝ) := Real.one_le_rpow hH (by norm_num)
  rcases le_total H (Real.sqrt (Real.log N)) with h₁|h₁
  · have hb := (norm_sub_norm_le _ _).trans (Kernel.part_bound hN (h h₁))
    rw [norm_one] at hb
    have he : ‖k.part N‖ ≤ centralCost :=
      (sub_le_sub_iff_right _).mp hb |>.trans (Real.exp_le_exp.mpr hc.le)
    exact (he.trans (le_add_of_nonneg_right outerCost_pos.le)).trans (le_mul_of_one_le_right partCost_pos.le ht)
  · have hx : Real.log N ^ (1/16:ℝ) ≤ H^(1/8:ℝ) := by
      apply le_trans _ (Real.rpow_le_rpow (Real.sqrt_nonneg _) h₁ (by norm_num : (0:ℝ) ≤ 1/8))
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Real.log_natCast_nonneg N)]
      norm_num
    apply (hn k hk).trans
    rw [Kernel.lineBound,mul_pow,← mul_assoc,← outerCost_eq]
    exact mul_le_mul (show outerCost ≤ partCost from le_add_of_nonneg_left centralCost_pos.le) (hp.trans hx)
      (by positivity) partCost_pos.le

def residueCost := partCost * Kernel.tailConstant

lemma tailConstant_pos : 0 < Kernel.tailConstant := Real.exp_pos _
lemma residueCost_pos : 0 < residueCost := by
  rw [residueCost]
  exact mul_pos partCost_pos tailConstant_pos

lemma mean_tail_norm (N : ℕ) {u v : ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖meanTail N u v‖ ≤ Kernel.tailConstant := by
  apply le_of_tendsto (Tendsto.norm (mean_multipliable N hu hv).hasProd)
  filter_upwards with s
  apply (Kernel.prod_norm s _).trans
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun p _ => mean_bound N hu hv p).trans
    (Kernel.major_summable.sum_le_tsum s (by intros; unfold Kernel.major; positivity)))

lemma short_height {N : ℕ} (hN : 1 ≤ Real.log N) {s t : ℝ}
    (h : height s t ≤ Real.sqrt (Real.log N)) :
    Central (Real.log N) (shift N s) ∧ Central (Real.log N) (shift N t) :=
  ⟨center_line hN ((left_height s t).trans h),center_line hN ((right_height s t).trans h)⟩

theorem single_growth : ∀ᶠ N : ℕ in atTop, ∀ s t : ℝ,
    let k := Kernel.single (shift N s) (shift N t)
    ‖k.part N‖ ≤ partCost * height s t^(1/8:ℝ) ∧
    ‖k.residue N‖ ≤ residueCost * height s t^(1/8:ℝ) ∧
    ‖meanResidue N (shift N s) (shift N t)‖ ≤ residueCost * height s t^(1/8:ℝ) := by
  filter_upwards [moving_part,eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with N h hN hL
  intro s t
  let k := Kernel.single (shift N s) (shift N t)
  have hk : k.Valid := ⟨(shift_pos hN s).le,(shift_pos hN t).le⟩
  have hp := h k _ hk (height_ge s t) (short_height hL)
  have hb (x : ℂ) (hx : ‖x‖ ≤ Kernel.tailConstant) :
      ‖k.part N*x‖ ≤ residueCost * height s t^(1/8:ℝ) := by
    rw [norm_mul,residueCost,mul_right_comm partCost]
    exact mul_le_mul hp hx (norm_nonneg _) ((norm_nonneg _).trans hp)
  exact ⟨hp,hb _ (Kernel.tail_norm hk _),hb _ (mean_tail_norm N hk.1 hk.2)⟩

theorem double_growth : ∀ᶠ N : ℕ in atTop, ∀ s t a b : ℝ,
    let k := Kernel.double (shift N s) (shift N t) (shift N a) (shift N b)
    ‖k.residue N‖ ≤ residueCost * (height s t * height a b)^(1/8:ℝ) := by
  filter_upwards [moving_part,eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with N h hN hL
  intro s t a b
  let k := Kernel.double (shift N s) (shift N t) (shift N a) (shift N b)
  have hk : k.Valid := ⟨(shift_pos hN s).le,(shift_pos hN t).le,(shift_pos hN a).le,
    (shift_pos hN b).le⟩
  have hp := h k _ hk (one_le_mul_of_one_le_of_one_le (height_ge s t) (height_ge a b))
    (fun hm => by
      have ha := short_height hL ((le_mul_of_one_le_right (height_pos s t).le
        (height_ge a b)).trans hm)
      have hb := short_height hL ((le_mul_of_one_le_left (height_pos a b).le
        (height_ge s t)).trans hm)
      exact ⟨ha.1,ha.2,hb⟩)
  change ‖k.part N*k.tail (fun p => p ∣ N)‖ ≤ _
  rw [norm_mul,residueCost,mul_right_comm partCost]
  exact mul_le_mul hp (Kernel.tail_norm hk _) (norm_nonneg _) ((norm_nonneg _).trans hp)

end SpectralChen.Mellin
