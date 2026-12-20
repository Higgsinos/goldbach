import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Second.Flow

open Set Filter
open scoped Topology

noncomputable section

/-- Comparison for an arbitrary bounded family of differentiable paths. The
comparison is proved on the individual paths and does not differentiate a sup. -/
theorem family_comparison {κ : Type*} (f f' : κ → ℝ → ℝ)
    {A B m M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (h0 : ∀ k, f k 0 ≤ A) (hbd : ∀ k t, t ∈ Icc (0:ℝ) 1 → f k t ≤ M)
    (hd : ∀ k t, HasDerivAt (f k) (f' k t) t)
    (hstep : ∀ k t, t ∈ Icc (0:ℝ) 1 → ∀ E : ℝ, 0 ≤ E →
      (∀ j, f j t ≤ E) → f' k t ≤ m * (E + B)) :
    ∀ k t, t ∈ Icc (0:ℝ) 1 → f k t ≤ (A + B) * Real.exp (m*t) - B := by
  let G := fun t : ℝ => (A+B) * Real.exp (m*t) - B
  let R := fun (n : ℕ) (t : ℝ) => M * ((m*t)^n / (Nat.factorial n : ℝ))
  have hG0 : G 0 = A := by simp [G]
  have hGnon : ∀ t, 0 ≤ t → 0 ≤ G t := by
    intro t ht
    have he : 1 ≤ Real.exp (m*t) := Real.one_le_exp (mul_nonneg hm ht)
    change 0 ≤ (A+B) * Real.exp (m*t) - B
    have h := mul_le_mul_of_nonneg_left he (add_nonneg hA hB)
    linarith
  have hGderiv : ∀ t, HasDerivAt G (m*(G t+B)) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul m).exp.const_mul (A+B)).sub_const B
    convert h using 1
    · rfl
    · change m * ((A+B) * Real.exp (m*t) - B + B) = _
      simp only [id_eq]
      ring
  have hRnon : ∀ n t, 0 ≤ t → 0 ≤ R n t := by
    intro n t ht
    simp only [R]
    positivity
  have hRderiv : ∀ n t, HasDerivAt (R (n+1)) (m*R n t) t := by
    intro n t
    have h := ((((hasDerivAt_id t).const_mul m).pow (n+1)).div_const
      (Nat.factorial (n+1) : ℝ)).const_mul M
    convert h using 1
    · funext y
      simp [R, Pi.pow_apply]
    · change m * (M * ((m*t)^n / (Nat.factorial n : ℝ))) = _
      simp only [id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_one]
      have hn : (↑n + 1 : ℝ) ≠ 0 := by positivity
      have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      field_simp
      <;> ring
  have hR0 : ∀ n, R (n+1) 0 = 0 := by intro n; simp [R]
  have hiter : ∀ n k t, t ∈ Icc (0:ℝ) 1 → f k t ≤ G t + R n t := by
    intro n
    induction n with
    | zero =>
      intro k t ht
      have h := hbd k t ht
      have hG := hGnon t ht.1
      simp [R]
      linarith
    | succ n ih =>
      intro k t ht
      let W := fun s : ℝ => G s + R (n+1) s - f k s
      have hW : ∀ s, HasDerivAt W (m*(G s+B)+m*R n s-f' k s) s := by
        intro s
        exact ((hGderiv s).add (hRderiv n s)).sub (hd k s)
      have hmon : MonotoneOn W (Icc (0:ℝ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        · exact (show Differentiable ℝ W from fun s => (hW s).differentiableAt).continuous.continuousOn
        · exact (show Differentiable ℝ W from fun s => (hW s).differentiableAt).differentiableOn
        · intro s hs
          have hs' : s ∈ Icc (0:ℝ) 1 := interior_subset hs
          have hds := hstep k s hs' (G s+R n s)
            (add_nonneg (hGnon s hs'.1) (hRnon n s hs'.1)) (fun j => ih j s hs')
          rw [(hW s).deriv]
          linarith [hds]
      have hcompare := hmon (show (0:ℝ) ∈ Icc 0 1 by norm_num) ht ht.1
      have hz : 0 ≤ W 0 := by
        change 0 ≤ G 0 + R (n+1) 0 - f k 0
        rw [hG0, hR0]
        linarith [h0 k]
      have ht' := hz.trans hcompare
      change 0 ≤ G t + R (n+1) t - f k t at ht'
      linarith
  intro k t ht
  have hlim : Tendsto (fun n : ℕ => G t + R n t) atTop (𝓝 (G t)) := by
    have hzero := (Real.summable_pow_div_factorial (m*t)).tendsto_atTop_zero
    have hmul := tendsto_const_nhds.mul hzero (f := fun _ : ℕ => M)
    have hadd := tendsto_const_nhds.add hmul (f := fun _ : ℕ => G t)
    simpa [R] using hadd
  exact ge_of_tendsto' hlim (fun n => hiter n k t ht)

/-- The weighted affine update for the common defect budget. -/
theorem affine_at_one {κ : Type*} (f f' : κ → ℝ → ℝ)
    {A B A' B' β m b α M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hα : Real.exp m - 1 ≤ α)
    (h0 : ∀ k, f k 0 ≤ A+β*B) (hbd : ∀ k t, t ∈ Icc (0:ℝ) 1 → f k t ≤ M)
    (hd : ∀ k t, HasDerivAt (f k) (f' k t) t)
    (hstep : ∀ k t, t ∈ Icc (0:ℝ) 1 → ∀ E : ℝ, 0 ≤ E →
      (∀ j, f j t ≤ E) → f' k t ≤ m * (E + A' + β*b*B')) :
    ∀ k, f k 1 ≤ (A+α*(A+A')) + β*(B+α*(B+b*B')) := by
  have hcmp := family_comparison f f' (A := A+β*B) (B := A'+β*b*B')
    (by positivity) (by positivity) hm hM h0 hbd hd (by
      intro k t ht E hE hf
      have h := hstep k t ht E hE hf
      linarith)
  intro k
  have hh := hcmp k 1 (by norm_num)
  rw [mul_one] at hh
  calc
    f k 1 ≤ (A+β*B+A'+β*b*B')*Real.exp m - (A'+β*b*B') := by linarith
    _ = A+β*B + (Real.exp m - 1)*(A+β*B+A'+β*b*B') := by ring
    _ ≤ A+β*B + α*(A+β*B+A'+β*b*B') := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hα (by positivity))
    _ = _ := by ring

end
end Second.Flow


