import SpectralChen.Reflection.GlobalOrderedPowers
import SpectralChen.Reflection.GlobalOrderedInfinite

/-! Absolute bounds on both parts of the actual short-prime moment.
Only an elementary logarithmic divisor estimate is needed in this range. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SpectralChen.Intervals.Fourier
variable (c : Cell) {N p : ℕ} {L : ℝ}

theorem step (hp : 0 < p) :
    1 / √(p:ℝ) ≤ 2 * (√(p:ℝ) - √(↑(p-1:ℕ):ℝ)) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ (by positivity)]
  have he := sq_nonneg (√(p:ℝ) - √(↑(p-1:ℕ):ℝ))
  have ha := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (p-1))
  have hb := Real.sq_sqrt hp0.le
  rw [Nat.cast_sub hp,Nat.cast_one] at ha he ⊢
  nlinarith only [ha,hb,he]

theorem telescoping (Q : ℕ) :
    (∑ p ∈ range (Q+1), (√(p:ℝ) - √(↑(p-1:ℕ):ℝ))) = √(Q:ℝ) := by
  induction Q with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.add_sub_cancel]
    ring

theorem spacing_bound (N : ℕ) : spacing (c.short N) c.Q ≤ 4 * (c.Q:ℝ) := by
  have hs : c.short N ⊆ range (c.Q+1) := filter_subset _ _
  have h (p : ℕ) (hp : p ∈ c.short N) :
      √((c.Q:ℝ)/p) - 1 ≤ √(c.Q:ℝ) * (2 * (√(p:ℝ) - √(↑(p-1:ℕ):ℝ))) := by
    refine (sub_le_self _ zero_le_one).trans ?_
    rw [Real.sqrt_div (by positivity),div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (step (mem_filter.mp hp).2.1.pos) (sqrt_nonneg _)
  have hh := sum_le_sum h
  rw [← mul_sum,← mul_sum] at hh
  have hg := sum_le_sum_of_subset_of_nonneg hs
    (f:=fun p : ℕ => √(p:ℝ) - √(↑(p-1:ℕ):ℝ)) (fun p _ _ => sub_nonneg.mpr
      (sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)))
  rw [telescoping] at hg
  unfold spacing
  have he := mul_le_mul_of_nonneg_left hg (sqrt_nonneg (c.Q:ℝ))
  rw [Real.mul_self_sqrt (by positivity)] at he
  linarith only [hh,he]

theorem mass_bound (N : ℕ) (hl : 4600 ≤ L) :
    Fourier.mass ((infinite L hl).short N) ≤ 8 := by
  let b := infinite L hl
  have hQ : b.Q = ⌊exp (L/3)⌋₊ := infinite_Q L hl
  have hQ0 : 0 < b.Q := hQ.symm ▸ (show 0 < ⌊exp (L/3)⌋₊ from
    Nat.le_floor (by simpa using one_le_exp_iff.mpr (by linarith : 0 ≤ L/3)))
  have hp : b.short N ⊆ Powers.bases b.Q := by
    intro p h
    have hpr := (mem_filter.mp h).2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,b.short_le N p h⟩,hpr⟩
  have ha : 0 < b.Z := by simp only [b,infinite]; linarith
  apply le_of_mul_le_mul_left _ ha
  unfold Fourier.mass
  rw [mul_sum]
  have ht (p : ℕ) (h : p ∈ b.short N) : b.Z * (1/(p:ℝ)) ≤ log p / p := by
    obtain ⟨_,hp,hz,_⟩ := mem_filter.mp h
    have hw := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mpr hz
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hw.le (by positivity)
  refine (sum_le_sum ht).trans ((sum_le_sum_of_subset_of_nonneg hp
    (fun p _ _ => div_nonneg (log_natCast_nonneg p) (by positivity))).trans
    ((Powers.avg _ hQ0).trans ?_))
  have hQ' : (b.Q:ℝ) ≤ exp (L/3) := hQ ▸ Nat.floor_le (exp_pos _).le
  have hh := log_le_log (Nat.cast_pos.mpr hQ0) hQ'
  rw [log_exp] at hh
  change 2 * log b.Q ≤ 0.089 * L * 8
  linarith

theorem cost_bound (N d : ℕ) (hl : 4600 ≤ L) :
    (infinite L hl).cost N d ≤ 3 + 2 * √(exp (L/3) / d) := by
  let b := infinite L hl
  have hs := b.spacing_bound N
  have hq : (b.Q:ℝ) ≤ exp (L/3) := by
    rw [show b.Q = _ from infinite_Q L hl]
    exact Nat.floor_le (exp_pos _).le
  have h := add_le_add (mass_bound N hl)
    (div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hq
      (by norm_num : (0:ℝ) ≤ 4))) (by positivity : (0:ℝ) ≤ d))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,h.trans ?_⟩
  rw [mul_div_assoc]
  nlinarith [Real.sqrt_nonneg (exp (L/3) / d),
    Real.sq_sqrt (by positivity : 0 ≤ exp (L/3) / d)]

end SpectralChen.Intervals.Rows.Ordered.Cell
