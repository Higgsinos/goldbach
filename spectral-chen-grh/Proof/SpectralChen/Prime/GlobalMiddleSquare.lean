import SpectralChen.Prime.GlobalMiddleAbel
import Chen.Estimates.Middle.ReciprocalSmallShift

/-! The loss from square divisors. The estimates also apply to any
subset of the active prime marks, for further subdivisions of a row. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset Corrections SignedReflection.Targets
variable {N : ℕ} {Z Y U X V₀ t b : ℝ}

def SquareTail {b : ℝ} (Z X : ℝ) : Prop := ∀ s : Finset ℕ,
  (∀ q ∈ s, q.Prime ∧ exp Z < (q:ℝ) ∧ (q:ℝ) ≤ exp b) →
    (∑ q ∈ s, (1/((q:ℝ)-1) - 1/(q:ℝ))) ≤ X

theorem inner_price (g : GRH) {i : ℕ} (hi : 200 ≤ i)
    (he : Z = (i:ℝ)/32) (hb : Z ≤ b) : SquareTail (b:=b) Z (0.18*exp (-Z)) := by
  have hz : 6.25 ≤ Z := by
    have h : (200:ℝ) ≤ i := by exact_mod_cast hi
    linarith only [he,h]
  have h : Initial Z 0.02 := by
    by_cases h : i < 316
    · rw [he]
      exact fun _ hx => SignedReflection.Reciprocal.Small.shifted g hi h hx
    have ht : 9.875 ≤ Z := by
      have h' : (316:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt h)
      linarith only [he,h']
    exact fun t ht' s hs => (initial_high g ht t ht' s hs).trans (by linarith)
  intro s hs
  apply (h.square (by linarith) hb s hs).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6.25) hz]) (exp_pos _).le

theorem inner_squares (hN : 4 ≤ N) (hb : log N ≤ b) (ht : SquareTail (b:=b) Z X)
    (hU : 0 ≤ U) (hs : ∀ q ∈ activeBand N (exp Z) (exp t),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+U) / (q^2 : ℕ).totient) :
    ∑ q ∈ band N (exp Z) (exp t), S .first N (exp Z) (q^2) ≤
      B .first N (exp Z) * (1+U) * X + (exp t+1)*((exp Z+1)*(log N/4)) := by
  apply (marked_squares N (exp_pos _).le (exp_pos _).le).trans
  apply add_le_add _ le_rfl
  have hf : activeBand N (exp Z) (exp t) ⊆ outer N (exp Z) :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hpr : (N:ℝ) ≤ exp b :=
    (log_le_iff_le_exp (by exact_mod_cast (show 0 < N by omega))).mp hb
  have hu := ht (activeBand N (exp Z) (exp t)) (fun q hq => by
    obtain ⟨hh,hp,hl⟩ := mem_filter.mp (hf hq)
    exact ⟨hp,hl,(Nat.cast_le.mpr (mem_range.mp hh).le).trans hpr⟩)
  have hpos := B_pos hN .first (exp Z)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [←inverse_totient (mem_filter.mp (hf hq)).2.1,← div_eq_mul_one_div]
  exact hs q hq

theorem outside (hN : 4 ≤ N) (hb : log N ≤ b) (ht : SquareTail (b:=b) t X)
    (hx : 0 ≤ X) (hV : 0 < V₀) (hV' : V₀ ≤ V N (exp Z)) :
    (∑ q ∈ outer N (exp t), S .first N (exp Z) (q^2)) ≤
      B .first N (exp Z) * (1.5*b/V₀*X) := by
  have hpr : (N:ℝ) ≤ exp b :=
    (log_le_iff_le_exp (by exact_mod_cast (show 0 < N by omega))).mp hb
  have hu := ht (outer N (exp t)) (fun q hq => by
    obtain ⟨hh,hp,hl⟩ := mem_filter.mp hq
    exact ⟨hp,hl,(Nat.cast_le.mpr (mem_range.mp hh).le).trans hpr⟩)
  have hL := log_natCast_nonneg N
  have h₀ := hL.trans hb
  calc
    _ ≤ ↑N*(log N/4)*(∑ q ∈ outer N (exp t), (1/((q:ℝ)-1) - 1/(q:ℝ))) := by
      rw [mul_sum]
      exact sum_le_sum fun q hq => square_piece (mem_filter.mp hq).2.1
    _ ≤ ↑N*(log N/4)*X := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ ↑N*V N (exp Z)/6 * (1.5*b/V₀*X) := by
      have hh : log N * V₀ ≤ b * V N (exp Z) :=
        mul_le_mul hb hV' hV.le h₀
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hh hx]
    _ = _ := rfl

end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.inner_squares
#print axioms SpectralChen.Resolvent.Finite.Middle.outside
