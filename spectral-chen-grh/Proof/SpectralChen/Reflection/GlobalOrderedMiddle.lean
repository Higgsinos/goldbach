import SpectralChen.Reflection.GlobalOrderedMiddleWindow
import SpectralChen.Reflection.GlobalOrderedMiddlePower
import SpectralChen.Reflection.GlobalOrderedFiniteF1

/-! Middle-window long twists, fixed-modulus F1 and packet F1 under the
same GRH hypothesis used by the global target. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SignedReflection.Targets SpectralChen.Intervals.Fourier

variable (c : Cell) {q N d : ℕ} {D M α β L J B₁ : ℝ}

theorem weighted_middle_error (hu : 19 ≤ c.lo) (h : c.Y ≤ c.U) (hv₀ : 24 ≤ c.hi)
    (hv : c.hi ≤ 1.7*c.lo) (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 0.75 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported hl h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hl]
  exact Middle.power_cost hu hv₀ hh hv

theorem middle_T5 (g : GRH) (hh : c.h = 1/64) (hu : 19 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.7*c.lo) (hp : Middle.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.962 ≤ B₁) (d : ℕ) : c.T5 d J B₁ := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have hf₀ := Nat.pos_of_mem_divisors hf
  have : NeZero f := ⟨hf₀.ne'⟩
  have hw := Middle.window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) hv hp τ hf' (χ := χ) g.complete
    (mem_filter.mp hχ).2
  have he := c.weighted_middle_error hu h hv₀ hv χ τ
  rw [norm_sub_rev] at he
  have hlog := log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hf₀ : (1:ℝ) ≤ f) (by linarith [abs_nonneg τ] : 1 ≤ 4+|τ|))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hw).trans
    (by linarith only [hb,mul_le_mul_of_nonneg_right hj hlog]))

theorem middle_F1 (g : GRH) (hh : c.h = 1/64) (hu : 19 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.7*c.lo) (hp : Middle.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.962 ≤ B₁)
    (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    (hd : d ∣ P D) (hc : N.Coprime d) :
    |c.L N (residue N d) - c.L N (reference d)| / B .first N c.z ≤
      3*c.b/(2*√(N:ℝ)*V N c.z) * c.cost N d * Moment.price (B₁+J*log d) J :=
  c.F1_modulus hn hz hD hY hd hc (by linarith [hp.nonneg,hp.beta]) (by linarith)
    (c.middle_T5 g hh hu h hv₀ hv hp hj hb d)

theorem middle_packet (g : GRH) (hh : c.h = 1/64) (hu : 19 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.7*c.lo) (hp : Middle.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.962 ≤ B₁)
    (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    {A : Finset ℕ} (ha : A ⊆ active N D) (a : ℕ → ℝ) :
    |(∑ d ∈ A, a d * c.L N (residue N d)) -
      (∑ d ∈ A, a d * c.L N (reference d))| / B .first N c.z ≤
      3*c.b / (2*√(N:ℝ)*V N c.z) *
        ∑ d ∈ A, |a d| * c.cost N d * Moment.price (B₁+J*log d) J :=
  c.packet_bound hn hz hD hY ha (by linarith [hp.nonneg,hp.beta]) (by linarith)
    (fun d _ => c.middle_T5 g hh hu h hv₀ hv hp hj hb d) a

end SpectralChen.Intervals.Rows.Ordered.Cell
