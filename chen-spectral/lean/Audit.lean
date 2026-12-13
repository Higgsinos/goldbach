import SpectralChen

/-! # Public statements and their kernel dependencies -/

example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧
        ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
         ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ N = p + q * r) :=
  SpectralChen.ordinary_explicit

open scoped Classical
open Finset SpectralChen

/-- Central prime summands, expressed using only standard arithmetic and finite sets. -/
theorem SpectralChen.Audit.central_count :
    ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → Even N →
     (N : ℝ) / (74 * Real.log N ^ 2) <
        (((Finset.range N).filter (fun p => p.Prime ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ p.Coprime N ∧
          ((N-p).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p + q*r))).card : ℝ) := by
  obtain ⟨n₀, hh⟩ := sharp_count
  refine ⟨n₀, fun N hn he => ?_⟩
  have hc : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N := by
    exact_mod_cast exact_count N
  have hs := hh N hn he
  rw [hc] at hs
  have hl : (N : ℝ) / (74 * Real.log N ^ 2) ≤
      singularSeries N * N / (74 * Real.log N ^ 2) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) (singularSeries_lower N))
      (by positivity)
  have hck : (N : ℝ) / (74 * Real.log N ^ 2) < (RCenter N : ℝ) := by
    linarith only [hl, hs]
  have le : RCenter N ≤ ((Finset.range N).filter (fun p => p.Prime ∧ N ≤ 4*p ∧
      4*p ≤ 3*N ∧ p.Coprime N ∧
      ((N-p).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p + q*r))).card := by
    refine card_le_card_of_injOn (fun m => N-m) ?_ ?_
    · intro m hm
      obtain ⟨hc, hp, pn⟩ := mem_filter.mp hm
      obtain ⟨hmN, _, _, _⟩ := mem_center.mp hc
      obtain ⟨hnm,hu,hv,hw⟩ := mem_center.mp (reflect_center hc)
      refine mem_filter.mpr ⟨mem_range.mpr hnm,pn,hu,hv,hw,?_⟩
      rw [Nat.sub_sub_self hmN.le]
      rcases hp with hmp | ⟨q,r,hq,hr,hmul⟩
      · exact Or.inl hmp
      · exact Or.inr ⟨q,r,hq,hr,by
          change N = N-m + q*r
          rw [← hmul]
          exact (Nat.sub_add_cancel hmN.le).symm⟩
    · intro x hx y hy heq
      have hx' := (mem_center.mp (mem_filter.mp hx).1).1
      have hy' := (mem_center.mp (mem_filter.mp hy).1).1
      dsimp at heq
      omega
  exact lt_of_lt_of_le hck (Nat.cast_le.mpr le)

#check SpectralChen.Audit.central_count
#check SpectralChen.PaperCount.sharp_statement
#check SpectralChen.joint_comparison
#check SpectralChen.ordinary_explicit
#check SpectralChen.PaperCount.paper_statement
#check SpectralChen.Matrix.high_positive
#check SpectralChen.Matrix.top_families
#check SpectralChen.RowMinimum.wave_minimum

#print axioms SpectralChen.Audit.central_count
#print axioms SpectralChen.ordinary_explicit
#print axioms SpectralChen.positive_count
#print axioms SpectralChen.PaperCount.paper_statement
#print axioms SpectralChen.quantitative
#print axioms SpectralChen.compact_moments
#print axioms SpectralChen.progressions
#print axioms SpectralChen.Boxes.small_verified
#print axioms SpectralChen.Boxes.uniform_verified
#print axioms SpectralChen.Sampling.extra_layers
#print axioms SpectralChen.Mellin.kernelEstimates
#print axioms SpectralChen.Endpoint.high_sharp
#print axioms SpectralChen.Endpoint.row_bound
#print axioms SpectralChen.Endpoint.column_bound
#print axioms SpectralChen.Matrix.high_positive
#print axioms SpectralChen.Matrix.top_families

#print axioms SpectralChen.PaperCount.sharp_statement
#print axioms SpectralChen.Endpoint.row_sharp
#print axioms SpectralChen.Absolute.absolute_lower
#print axioms SpectralChen.Absolute.both_signs
#print axioms SpectralChen.sign_comparison
#print axioms SpectralChen.TwoFactor.prime_bound
#print axioms SpectralChen.TwoFactor.comparison
#print axioms SpectralChen.joint_comparison

#print axioms SpectralChen.RowMinimum.gap_identity
#print axioms SpectralChen.RowMinimum.wave_feasible
#print axioms SpectralChen.RowMinimum.wave_minimum
