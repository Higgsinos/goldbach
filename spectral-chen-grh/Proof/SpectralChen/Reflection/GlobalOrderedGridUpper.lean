import SpectralChen.Reflection.GlobalOrderedAnchorSum
import SpectralChen.Reflection.GlobalOrderedGridClock
import Chen.Estimates.Common.ReciprocalRatio

/-! A uniform absolute upper bound on the reflected sieve product. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
  SignedReflection.Reciprocal.Clock SpectralChen.Resolvent

theorem v_upper (g : GRH) {r : ℝ} (hr : 19 ≤ r) :
    v (P r ++ seven) ≤ 0.743/r := by
  let s := (P r ++ seven).toFinset
  let a := s.filter (fun p => p ≤ 1048576)
  let b := s.filter (fun p => ¬p ≤ 1048576)
  have hs (p : ℕ) : p ∈ s ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp r := by
    exact List.mem_toFinset.trans (mem_P_seven (by linarith))
  have h₁ : Anchor.U*W a ≤ 0.7413 := by
    refine Anchor.upper a (fun p hp => ((hs _).mp (mem_filter.mp hp).1).2.1) ?_
    intro p hp hp' hp''
    have he : (1048576:ℝ) ≤ exp r := (log_le_iff_le_exp (by norm_num)).mp
      (by change Anchor.U ≤ r; linarith [Anchor.bounds.2])
    exact mem_filter.mpr ⟨(hs _).mpr ⟨hp,hp',(Nat.cast_le.mpr hp'').trans he⟩,hp''⟩
  have h₂ : ∀ p ∈ b, 3 ≤ p := fun p hp => ((hs _).mp (mem_filter.mp hp).1).2.1
  have h₃ : b = (Ioc 1048576 ⌊exp r⌋₊).filter Nat.Prime := by
    ext p
    unfold b
    rw [mem_filter,hs,mem_filter,mem_Ioc,Nat.le_floor_iff (exp_pos _).le]
    constructor
    · rintro ⟨⟨hp,-,he⟩,hh⟩
      exact ⟨⟨not_le.mp hh,he⟩,hp⟩
    rintro ⟨⟨hh,he⟩,hp⟩
    exact ⟨⟨hp,by omega,he⟩,not_le.mpr hh⟩
  have hu : 0 < Anchor.U := by linarith [Anchor.bounds.1]
  have hr₀ : 0 < r := by linarith
  have h₄ : log (W b * (r/Anchor.U)) ≤ 0.0021 := by
    rw [log_mul (W_pos h₂).ne' (by positivity)]
    have hl := log_W_upper b h₂
    have ht := Anchor.prime_lower g hr
    rw [← h₃] at ht
    linarith only [hl,ht]
  have h₅ := (log_le_iff_le_exp (mul_pos (W_pos h₂) (by positivity))).mp h₄
  have h₆ : exp 0.0021 ≤ 1.0022 := by
    have he := add_one_le_exp (-0.0021)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
    linarith only [he,exp_pos 0.0021]
  have h₇ := mul_le_mul h₁ (h₅.trans h₆) (mul_pos (W_pos h₂) (by positivity)).le (by norm_num)
  have hp : W a * W b = W s := prod_filter_mul_prod_filter_not _ _ _
  rw [v_eq_W,le_div_iff₀ hr₀]
  change W s * r ≤ 0.743
  rw [← hp,show W a * W b * r = Anchor.U*W a*(W b*(r/Anchor.U)) by field_simp]
  exact h₇.trans (by norm_num)

end SpectralChen.Intervals.Rows.Ordered.Grid
