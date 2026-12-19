import SpectralChen.Reflection.GlobalOrderedLowerCost
import SpectralChen.Reflection.GlobalOrderedLowerTable
/-! The T9 estimates on the actual short set, including the coprimality cut. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real SignedReflection.Targets SpectralChen.Intervals.Fourier
open SpectralChen.Lanes (shift shift_le)
set_option maxHeartbeats 1200000
variable {i j : ℕ} {s : Finset ℕ} {c : Cell}

theorem spacing_le (g : GRH) (hi : 80 ≤ i) (hj : i ≤ j)
    (hs : ∀ p ∈ s, p.Prime ∧ i < shift 32 p ∧ shift 32 p ≤ j)
    {Q : ℕ} (hq : (Q:ℝ) ≤ exp ((j:ℝ)/32)) :
    spacing s Q ≤ (D i j:ℝ)/10^9*exp ((j:ℝ)/32) := by
  have hr := Rpos
  apply le_of_mul_le_mul_right _ (show 0 < (R:ℝ)^2 by positivity)
  have hd := mul_le_mul_of_nonneg_left (debit g hi hj hs) (exp_pos ((j:ℝ)/32)).le
  rw [show (D i j:ℝ)/10^9*exp ((j:ℝ)/32)*(R:ℝ)^2 =
    exp ((j:ℝ)/32)*((D i j:ℝ)/10^9*(R:ℝ)^2) by ring]
  refine le_trans ?_ hd
  rw [spacing,mul_sum,sum_mul,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,_,he⟩ := hs p hp
  rw [← mul_assoc (exp _)]
  refine le_trans ?_ (shape hp he)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (sqrt_le_sqrt (div_le_div_of_nonneg_right hq
      (Nat.cast_nonneg _))) le_rfl) (by norm_num)) (sq_nonneg _)

theorem bounds (g : GRH) (hi : 80 ≤ i) (hj : i ≤ j)
    (hz : (i:ℝ)/32 ≤ c.Z) (hy : c.b-2*c.Y ≤ (j:ℝ)/32) (N : ℕ) :
    Fourier.mass (c.short N) ≤ (M i j:ℝ)/10^9 ∧
    spacing (c.short N) c.Q ≤ (D i j:ℝ)/10^9*exp ((j:ℝ)/32) := by
  have hq : (c.Q:ℝ) ≤ exp ((j:ℝ)/32) :=
    (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr hy)
  have hs (p : ℕ) (hp : p ∈ c.short N) :
      p.Prime ∧ i < shift 32 p ∧ shift 32 p ≤ j := by
    obtain ⟨-,h,hz',-⟩ := mem_filter.mp hp
    rw [← not_le,shift_le (by decide) h.pos,shift_le (by decide) h.pos,not_le]
    norm_num only [Nat.cast_ofNat]
    exact ⟨h,(exp_le_exp.mpr hz).trans_lt hz',(Nat.cast_le.mpr (c.short_le N p hp)).trans hq⟩
  exact ⟨mass g hi hj hs,spacing_le g hi hj hs hq⟩

theorem cost (g : GRH) (hi : 80 ≤ i) (hj : i ≤ j)
    (hz : (i:ℝ)/32 ≤ c.Z) (hy : c.b-2*c.Y ≤ (j:ℝ)/32) (N d : ℕ) :
    c.cost N d ≤ √((M i j:ℝ)/10^9 + (D i j:ℝ)/10^9 * exp ((j:ℝ)/32)/d) := by
  obtain ⟨ha,hb⟩ := bounds g hi hj hz hy N
  exact sqrt_le_sqrt (add_le_add ha (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)))

end SpectralChen.Intervals.Rows.Ordered.Shell
