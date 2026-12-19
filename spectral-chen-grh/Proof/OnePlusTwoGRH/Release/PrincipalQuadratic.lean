import Mathlib

namespace OnePlusTwoGRH.Release.Independent

open scoped BigOperators

noncomputable def quadraticWeight (N n : ℕ) : ℝ := (n : ℝ) * ((N : ℝ) - n) / (N : ℝ)^2

private theorem sum_difference (f w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, w (i+1) * (f (i+1) - f i)) =
      w N * f N - w 0 * f 0 + ∑ i ∈ Finset.range N, (w i - w (i+1)) * f i := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

private theorem psi_succ (i : ℕ) :
    Chebyshev.psi ((i+1 : ℕ) : ℝ) - Chebyshev.psi (i : ℝ) =
      ArithmeticFunction.vonMangoldt (i+1) := by
  have next : Finset.Ioc 0 (i+1) = insert (i+1) (Finset.Ioc 0 i) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  simp only [Chebyshev.psi, Nat.floor_natCast, next,
    Finset.sum_insert (by simp : i+1 ∉ Finset.Ioc 0 i), add_sub_cancel_right]

private theorem sum_index (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_square (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) + 1)^2) = (N : ℝ) * ((N : ℝ) + 1) * (2 * N + 1) / 6 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_quadratic {N : ℕ} (pos : 0 < N) :
    (∑ i ∈ Finset.range N, quadraticWeight N (i+1)) = (N : ℝ)/6 - 1/(6*(N : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  calc
    _ = ∑ i ∈ Finset.range N, ((N : ℝ)*((i : ℝ)+1) - ((i : ℝ)+1)^2) / (N : ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [quadraticWeight, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_index N, sum_square N]
      field_simp
      <;> ring

private theorem weight_step_bound {i N : ℕ} (before : i < N) :
    |quadraticWeight N i - quadraticWeight N (i+1)| ≤ 1/(N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt before
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast before
  have eq : quadraticWeight N i - quadraticWeight N (i+1) =
      (2*(i : ℝ)+1-N) / (N : ℝ)^2 := by simp only [quadraticWeight, Nat.cast_add, Nat.cast_one]; ring
  rw [eq, abs_div, abs_of_pos (pow_pos hn _), div_le_div_iff₀ (pow_pos hn _) hn]
  have h : |2*(i : ℝ)+1-N| ≤ N := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [mul_one, one_mul, pow_two] using mul_le_mul_of_nonneg_right h hn.le

theorem principal_quadratic_error_of_pointwise {N : ℕ} (pos : 0 < N)
    (error : ∀ i : ℕ, i ≤ N → |Chebyshev.psi (i : ℝ) - (i : ℝ)| ≤ 79 * Real.sqrt (N : ℝ)) :
    |(∑ i ∈ Finset.range N, quadraticWeight N (i+1) * ArithmeticFunction.vonMangoldt (i+1)) -
      (N : ℝ)/6| ≤ 80 * Real.sqrt (N : ℝ) := by
  let err (i : ℕ) := Chebyshev.psi (i : ℝ) - (i : ℝ)
  have abel := sum_difference err (quadraticWeight N) N
  have step (i : ℕ) : err (i+1) - err i = ArithmeticFunction.vonMangoldt (i+1) - 1 := by
    dsimp [err]
    rw [Nat.cast_add, Nat.cast_one]
    have h := psi_succ i
    push_cast at h
    linarith only [h]
  simp_rw [step, mul_sub, mul_one] at abel
  rw [Finset.sum_sub_distrib, sum_quadratic pos] at abel
  simp only [quadraticWeight, sub_self, mul_zero, zero_div, Nat.cast_zero, zero_mul, sub_zero, zero_add] at abel
  let tail := ∑ i ∈ Finset.range N, (quadraticWeight N i - quadraticWeight N (i+1)) * err i
  have rewrite :
      (∑ i ∈ Finset.range N, quadraticWeight N (i+1) * ArithmeticFunction.vonMangoldt (i+1)) -
        (N : ℝ)/6 = tail - 1/(6*(N : ℝ)) := by
    have h : (∑ i ∈ Finset.range N, quadraticWeight N (i+1) * ArithmeticFunction.vonMangoldt (i+1)) -
        ((N : ℝ)/6 - 1/(6*(N : ℝ))) = tail := abel
    linarith only [h]
  have hn : 0 < (N : ℝ) := by exact_mod_cast pos
  have tailBound : |tail| ≤ 79 * Real.sqrt (N : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(quadraticWeight N i - quadraticWeight N (i+1)) * err i| := by
        simpa only [tail, Real.norm_eq_abs] using
          norm_sum_le (Finset.range N) (fun i => (quadraticWeight N i - quadraticWeight N (i+1)) * err i)
      _ ≤ ∑ i ∈ Finset.range N, (1/(N : ℝ)) * (79 * Real.sqrt (N : ℝ)) := by
        apply Finset.sum_le_sum
        intro i member
        have ih := Finset.mem_range.mp member
        rw [abs_mul]
        exact mul_le_mul (weight_step_bound ih) (error i ih.le) (abs_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have unit : (1 : ℝ) ≤ N := by exact_mod_cast pos
  have root : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by simpa using Real.sqrt_le_sqrt unit
  have smallTail : |1/(6*(N : ℝ))| ≤ Real.sqrt (N : ℝ) := by
    rw [abs_of_pos (by positivity)]
    exact ((div_le_iff₀ (by positivity)).2 (by linarith only [unit])).trans root
  rw [rewrite]
  calc
    _ ≤ |tail| + |1/(6*(N : ℝ))| := by simpa only [Real.norm_eq_abs] using norm_sub_le tail (1/(6*(N : ℝ)))
    _ ≤ _ := by linarith only [tailBound, smallTail]

end OnePlusTwoGRH.Release.Independent
