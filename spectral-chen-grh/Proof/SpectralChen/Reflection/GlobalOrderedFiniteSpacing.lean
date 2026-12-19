import SpectralChen.Reflection.GlobalOrderedSpacing

/-! The full negative term in the spacing sum reduces the bound by a factor two. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real Finset SpectralChen.Intervals.Fourier
variable (c : Cell)

theorem spacing_sharp (N : ℕ) : spacing (c.short N) c.Q ≤ 2 * (c.Q:ℝ) := by
  let S := (range (c.Q+1)).erase 0
  have hs : c.short N ⊆ S := fun p hp => mem_erase.mpr
    ⟨(mem_filter.mp hp).2.1.ne_zero, (mem_filter.mp hp).1⟩
  have hu (p : ℕ) (hp : p ∈ S) :
      0 ≤ √((c.Q:ℝ)/p)-1 := by
    have hp0 : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (mem_erase.mp hp).1
    have hle : (p:ℝ) ≤ c.Q := by
      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hp).2)
    exact sub_nonneg.mpr (Real.one_le_sqrt.mpr ((one_le_div hp0).mpr hle))
  have hh (p : ℕ) (hp : p ∈ S) :
      √((c.Q:ℝ)/p) ≤ √(c.Q:ℝ) * (2 * (√(p:ℝ)-√(↑(p-1:ℕ):ℝ))) := by
    rw [Real.sqrt_div (by positivity),div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (step (Nat.pos_of_ne_zero (mem_erase.mp hp).1))
      (sqrt_nonneg _)
  have he := sum_le_sum hh
  have htel : ∑ p ∈ S, (√(p:ℝ)-√(↑(p-1:ℕ):ℝ)) = √(c.Q:ℝ) := by
    unfold S
    have h := sum_erase_add (range (c.Q+1))
      (fun p : ℕ => √(p:ℝ)-√(↑(p-1:ℕ):ℝ)) (by simp : 0 ∈ range (c.Q+1))
    rw [telescoping] at h
    simpa using h
  rw [← mul_sum,← mul_sum,htel,mul_left_comm,Real.mul_self_sqrt (by positivity)] at he
  have hcard : S.card = c.Q := by
    unfold S
    rw [card_erase_of_mem (by simp),card_range,Nat.add_sub_cancel]
  unfold spacing
  refine mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => hu p hp)).trans ?_) (by norm_num)
  rw [sum_sub_distrib,sum_const,hcard,nsmul_eq_mul]
  linarith

theorem spacing_finite (N : ℕ) :
    spacing (c.short N) c.Q ≤ 2 * exp (c.b-2*c.Y) :=
  (c.spacing_sharp N).trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (exp_pos _).le) (by norm_num))

end SpectralChen.Intervals.Rows.Ordered.Cell
