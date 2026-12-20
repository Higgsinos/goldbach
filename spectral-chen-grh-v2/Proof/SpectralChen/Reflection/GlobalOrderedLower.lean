import SpectralChen.Reflection.GlobalOrderedLowerWindow
import SpectralChen.Reflection.GlobalOrderedLowerPower
import SpectralChen.Reflection.GlobalOrderedFiniteF1

/-! Lower-window long twists, fixed-modulus F1 and packet F1 under the
same GRH hypothesis used by the global target. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SignedReflection.Targets SpectralChen.Intervals.Fourier

variable (c : Cell) {q N d : ℕ} {D M α β L J B₁ : ℝ}

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
theorem weighted_supported_fine (hu : 0 < c.lo) (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (n : ℕ) :
    ‖c.weighted χ τ n -
      (if n.Prime ∧ c.lo < log n ∧ log n < c.hi then c.smooth τ n * χ n else 0)‖ ≤
      (if c.lo < log n then Powers.error n / log n else 0) := by
  by_cases hn' : c.lo < log n
  swap
  · rw [ite_eq_right hn']
    have h' := c.weighted_supported hu h χ τ n
    rwa [ite_eq_right hn',zero_div] at h'
  rw [ite_eq_left hn']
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
  have hw : c.G (log n) / max c.lo (log n) ≤ 1 / log n :=
    div_le_div₀ (by norm_num) (c.G_bounds _).2 (hu.trans hn') (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_of_le_one_left hΛ (χ.norm_le_one _)) hw (by positivity) hΛ) (by positivity)).trans_eq ?_
  ring



theorem weighted_lower_error (hu : 15.2 ≤ c.lo) (h : c.Y ≤ c.U) (hv₀ : 23 ≤ c.hi)
    (hv : c.hi ≤ 1.58*c.lo) (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 0.527 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported_fine hl h χ τ n)).trans ?_)
  exact Lower.power_cost_fine hu hv₀ hh hv

theorem lower_T5 (g : GRH) (hh : c.h = 1/64) (hu : 15.2 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 23 ≤ c.hi) (hv : c.hi ≤ 1.58*c.lo) (hp : Lower.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.961 ≤ B₁) (d : ℕ) : c.T5 d J B₁ := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have hf₀ := Nat.pos_of_mem_divisors hf
  have : NeZero f := ⟨hf₀.ne'⟩
  have hw := Lower.window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) (by linarith) hp τ hf' (χ := χ) g.complete
    (mem_filter.mp hχ).2
  have he := c.weighted_lower_error hu h hv₀ hv χ τ
  rw [norm_sub_rev] at he
  have hlog := log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hf₀ : (1:ℝ) ≤ f) (by linarith [abs_nonneg τ] : 1 ≤ 4+|τ|))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hw).trans
    (by linarith only [hb,mul_le_mul_of_nonneg_right hj hlog]))

theorem lower_F1 (g : GRH) (hh : c.h = 1/64) (hu : 15.2 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 23 ≤ c.hi) (hv : c.hi ≤ 1.58*c.lo) (hp : Lower.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.961 ≤ B₁)
    (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    (hd : d ∣ P D) (hc : N.Coprime d) :
    |c.L N (residue N d) - c.L N (reference d)| / B .first N c.z ≤
      3*c.b/(2*√(N:ℝ)*V N c.z) * c.cost N d * Moment.price (B₁+J*log d) J :=
  c.F1_modulus hn hz hD hY hd hc (by linarith [hp.nonneg,hp.beta]) (by linarith)
    (c.lower_T5 g hh hu h hv₀ hv hp hj hb d)

theorem lower_packet (g : GRH) (hh : c.h = 1/64) (hu : 15.2 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 23 ≤ c.hi) (hv : c.hi ≤ 1.58*c.lo) (hp : Lower.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.961 ≤ B₁)
    (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    {A : Finset ℕ} (ha : A ⊆ active N D) (a : ℕ → ℝ) :
    |(∑ d ∈ A, a d * c.L N (residue N d)) -
      (∑ d ∈ A, a d * c.L N (reference d))| / B .first N c.z ≤
      3*c.b / (2*√(N:ℝ)*V N c.z) *
        ∑ d ∈ A, |a d| * c.cost N d * Moment.price (B₁+J*log d) J :=
  c.packet_bound hn hz hD hY ha (by linarith [hp.nonneg,hp.beta]) (by linarith)
    (fun d _ => c.lower_T5 g hh hu h hv₀ hv hp hj hb d) a

end SpectralChen.Intervals.Rows.Ordered.Cell
