import SpectralChen.Reflection.GlobalOrderedFinite
import SpectralChen.Reflection.GlobalOrderedFiniteSpacing
import SpectralChen.Reflection.GlobalOrderedGridProduct
import Chen.GRH.RightHalf

/-! The actual fixed-modulus F1 estimate in the S09 range. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SignedReflection.Targets SpectralChen.Intervals.Fourier

variable (c : Cell) {N d : ℕ} {D : ℝ}

theorem finite_mass (g : GRH) (hz : 9.875 ≤ c.Z) (hw : c.Z ≤ c.b-2*c.Y) (N : ℕ) :
    Fourier.mass (c.short N) ≤ log ((c.b-2*c.Y)/c.Z)+0.002 := by
  refine Grid.T15 g hz hw _ ?_
  intro p hp
  obtain ⟨-,h,hz',-⟩ := mem_filter.mp hp
  exact ⟨h,hz',(Nat.cast_le.mpr (c.short_le N p hp)).trans (Nat.floor_le (exp_pos _).le)⟩

theorem finite_cost (g : GRH) (hz : 9.875 ≤ c.Z) (hw : c.Z ≤ c.b-2*c.Y) (N d : ℕ) :
    c.cost N d ≤ √(log ((c.b-2*c.Y)/c.Z)+0.002 + 2*exp (c.b-2*c.Y)/d) :=
  sqrt_le_sqrt (add_le_add (c.finite_mass g hz hw N)
    (div_le_div_of_nonneg_right (c.spacing_finite N) (Nat.cast_nonneg _)))

theorem finite_F1 (g : GRH) (hn : 4 ≤ N) (hz : 9.875 ≤ c.Z)
    (hh : c.h = 1/64) (hu : 35.8 ≤ c.lo) (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo)
    (hD : 2 ≤ D) (hY : D ≤ exp c.lo) (hd : d ∣ P D) (hc : N.Coprime d) :
    |c.L N (residue N d) - c.L N (reference d)| / B .first N c.z ≤
      (3*c.b*c.Z / (2*√(N:ℝ)*0.738)) *
        √(log ((c.b-2*c.Y)/c.Z)+0.002 + 2*exp (c.b-2*c.Y)/d) *
        Moment.price (0.60+0.5*log d) 0.5 := by
  have hz₀ : 0 < c.Z := by linarith
  have hn₀ : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hl : 2 ≤ c.z := by unfold z; linarith only [add_one_le_exp c.Z,hz]
  have hw : c.Z ≤ c.b-2*c.Y := by unfold U at h; linarith
  have ht := c.finite_T5 g.complete hh hu h hv d
  refine (c.F1_modulus hn hl hD hY hd hc (by norm_num) (by norm_num) ht).trans ?_
  have hp : 0 ≤ Moment.price (0.60+0.5*log d) 0.5 := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have hb := c.bpos
  have hs := sqrt_pos.mpr hn₀
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul ?_ (c.finite_cost g hz hw N d) (sqrt_nonneg _) (by positivity)) hp
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (Grid.V_lower g hz N)
      (by positivity : 0 ≤ 2*√(N:ℝ)))).trans_eq ?_
  field_simp

end SpectralChen.Intervals.Rows.Ordered.Cell
