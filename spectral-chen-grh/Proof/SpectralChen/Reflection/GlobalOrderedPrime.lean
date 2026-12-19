import SpectralChen.Reflection.GlobalOrderedZeros
import SpectralChen.Reflection.GlobalOrderedPowers

/-! Pass from the von Mangoldt sum to the prime window in T5, keeping
the frequency shift on the critical line. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

variable (c : Cell) {q n : ℕ}

def lo := c.Y - c.h
def hi := c.U + c.h

theorem ramp (h : c.Y ≤ c.U) (x : ℝ) :
    smoothlimit_ramp c.lo c.Y c.U c.hi x = c.G x / max c.lo x := by
  have hp := c.hpos
  unfold smoothlimit_ramp G lo hi
  rw [show x-(c.Y-c.h) = x-c.Y+c.h by ring,show c.U+c.h-x = c.U-x+c.h by ring,
    show c.Y-(c.Y-c.h) = c.h by ring,add_sub_cancel_left]
  rcases le_total x c.Y with hx|hx
  · have hu : 1 ≤ (c.U-x+c.h)/c.h := (le_div_iff₀ hp).mpr (by linarith)
    rw [min_eq_left hu,max_eq_right zero_le_one,mul_one,← min_assoc,
      min_eq_left ((min_le_left _ _).trans hu)]
  have hl : 1 ≤ (x-c.Y+c.h)/c.h := (le_div_iff₀ hp).mpr (by linarith)
  rw [min_eq_left hl,max_eq_right zero_le_one,one_mul,← min_assoc,min_eq_left hl]

theorem zero_of_outside {x : ℝ} (h : ¬(c.lo < x ∧ x < c.hi)) : c.G x = 0 := by
  unfold G
  apply max_eq_left
  refine (min_le_right _ _).trans ?_
  by_cases hx : c.lo < x
  · have hu : c.hi ≤ x := le_of_not_gt fun he => h ⟨hx,he⟩
    unfold hi at hu
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) c.hpos.le)
  unfold lo at hx
  exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) c.hpos.le)

def weighted (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :=
  smoothlimit_gm_coefficient χ n * smoothlimit_window c.lo c.Y c.U c.hi τ (log n)

theorem weighted_eq (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q) (τ : ℝ)
    (hn : 0 < n) :
    c.weighted χ τ n = χ n * vonMangoldt n *
      ((c.G (log n) / max c.lo (log n):ℝ):ℂ) * Fourier.mellin τ n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [weighted,smoothlimit_gm_coefficient,smoothlimit_window,c.ramp h,mellin_eq,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),
    Complex.ofReal_log hn'.le,Complex.ofReal_natCast,line]
  push_cast
  rw [mul_comm (Complex.log _)]
  ring

theorem weighted_finite (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) =
      ∑ n ∈ range (⌊exp c.hi⌋₊+1), c.weighted χ τ n := by
  apply tsum_eq_sum
  intro n hn
  have hp : ⌊exp c.hi⌋₊ < n := by simp at hn; omega
  have hn' : 0 < n := by omega
  have hout : ¬ (c.lo < log n ∧ log n < c.hi) := fun hs =>
    hp.not_ge (Nat.le_floor ((log_lt_iff_lt_exp (by exact_mod_cast hn' : 0 < (n:ℝ))).mp hs.2).le)
  change c.weighted χ τ n = 0
  rw [c.weighted_eq h χ τ hn',c.zero_of_outside hout,zero_div,Complex.ofReal_zero,mul_zero,zero_mul]

theorem weighted_prime (hu : 0 < c.lo) (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (hp : n.Prime) :
    c.weighted χ τ n =
      if (n.Prime ∧ c.lo < log n ∧ log n < c.hi) then c.smooth τ n * χ n else 0 := by
  rw [c.weighted_eq h χ τ hp.pos,vonMangoldt_apply_prime hp]
  by_cases hx : c.lo < log n ∧ log n < c.hi
  · rw [ite_eq_left ⟨hp,hx⟩,max_eq_right hx.1.le,Complex.ofReal_div,smooth]
    have hn : (log n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu.trans hx.1).ne'
    field_simp
  simp [hx,c.zero_of_outside hx]

theorem weighted_error (hu : 0 < c.lo) (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (n : ℕ) :
    ‖c.weighted χ τ n -
      (if n.Prime ∧ c.lo < log n ∧ log n < c.hi then c.smooth τ n * χ n else 0)‖ ≤
      Powers.error n / c.lo := by
  by_cases hp : n.Prime
  · simp only [c.weighted_prime hu h χ τ hp,sub_self,norm_zero,Powers.error,
      ite_eq_left hp,zero_div,le_refl]
  have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hz := (c.G_bounds (log n)).1
  have hh : 0 < max c.lo (log n) := hu.trans_le (le_max_left _ _)
  rw [ite_eq_right (fun he => hp he.1),sub_zero,Powers.error,ite_eq_right hp]
  by_cases hn : n = 0
  · subst n
    simp [weighted,smoothlimit_gm_coefficient]
  rw [c.weighted_eq h χ τ (Nat.pos_of_ne_zero hn),norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hΛ,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),Fourier.mellin_norm]
  have hw : c.G (log n) / max c.lo (log n) ≤ 1 / c.lo :=
    div_le_div₀ (by norm_num) (c.G_bounds _).2 hu (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_of_le_one_left hΛ (χ.norm_le_one _)) hw (by positivity) hΛ) (by positivity)).trans_eq ?_
  ring


theorem weighted_difference (hu : 0 < c.lo) (h : c.Y ≤ c.U) (hv : c.hi / c.lo ≤ 2)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 16 := by
  have hh : 0 < c.hi := by unfold lo at hu; unfold hi; linarith [c.hpos]
  let m := ⌊exp c.hi⌋₊
  have hm : 0 < m := Nat.le_floor (by simpa using one_le_exp_iff.mpr hh.le)
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_error hu h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hu]
  have hl := log_le_log (Nat.cast_pos.mpr hm) (Nat.floor_le (exp_pos c.hi).le)
  rw [log_exp] at hl
  change (∑ i ∈ range (m+1), Powers.error i) ≤ 16*c.lo
  linarith only [Powers.sum_error m hm,hl,(div_le_iff₀ hu).mp hv]

theorem tail_T5 (grh : smoothlimit_grh) (hh : c.h = 1) (hu : 1500 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : 3/2 ≤ c.hi/c.lo) (hv' : c.hi/c.lo ≤ 2) (d : ℕ) :
    c.T5 d 1 30 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Zeros.window hu (show c.Y-c.lo = 1 by unfold lo; linarith) h
    (show c.hi-c.U = 1 by unfold hi; linarith) hv hv' τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.weighted_difference (by linarith) h hv' χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))

end SpectralChen.Intervals.Rows.Ordered.Cell
