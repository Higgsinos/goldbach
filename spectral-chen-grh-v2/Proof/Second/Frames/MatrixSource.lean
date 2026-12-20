import Second.Frames.JointGram
import Second.Frames.TwistedSource

/-! The masked matrix estimate at one pair of actual column labels.
The CRT bijection converts the tensor family to the full character family
of the column modulus before applying the twisted source estimate. -/

open scoped BigOperators Classical
open Finset Real

namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier

variable (c : Cell)

theorem union_primes {s d e : Finset ℕ} {N U : ℕ}
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U) :
    ∀ p ∈ d ∪ e, p.Prime := by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact (prime_mem_label hd hp).1
  · exact (prime_mem_label he hp).1

theorem union_level_coprime {s d e : Finset ℕ} {N U : ℕ}
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U) :
    (level s).Coprime (level (d ∪ e)) := by
  unfold level
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  have hpr : p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ level s * N ∧ p ≤ U := by
    rcases mem_union.mp hp with hp|hp
    · exact prime_mem_label hd hp
    · exact prime_mem_label he hp
  exact (hpr.1.coprime_iff_not_dvd.mpr
    (fun h => hpr.2.2.1 (dvd_mul_of_dvd_left h N))).symm

theorem union_level_odd {s d e : Finset ℕ} {N U : ℕ}
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U) :
    Odd (level (d ∪ e)) := by
  unfold level
  apply Finset.prod_induction _ Odd
  · exact fun _ _ ha hb => ha.mul hb
  · exact odd_one
  intro p hp
  have hpr : p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ level s * N ∧ p ≤ U := by
    rcases mem_union.mp hp with hp|hp
    · exact prime_mem_label hd hp
    · exact prime_mem_label he hp
  exact hpr.1.odd_of_ne_two (by omega)

theorem toCharacter_eq_one {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (ψ : LocalFamily s) : toCharacter s ψ = 1 ↔ ψ = (fun _ => 1) := by
  constructor
  · intro h
    exact toCharacter_injective hs (h.trans (toCharacter_principal s).symm)
  · rintro rfl
    exact toCharacter_principal s

theorem jointMoment_eq {s d e : Finset ℕ} {N U : ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (ψ : LocalFamily s) (χ : Family d e) :
    jointMoment c N s d e ψ χ =
      complexMass c N (fun n => toCharacter s ψ n * toCharacter (d∪e) χ n) := by
  unfold jointMoment complexMass tensorEval
  apply sum_congr rfl
  intro i hi
  change _ = (c.density N i : ℂ) * (toCharacter s ψ (prod i) * toCharacter (d∪e) χ (prod i))
  rw [toCharacter_eval hs, toCharacter_eval (union_primes hd he)]
  unfold localEval
  ring

theorem sum_jointMoment_eq {s d e : Finset ℕ} {N U : ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (ψ : LocalFamily s) :
    (∑ χ ∈ univ.filter (fun χ : Family d e =>
      ψ ≠ (fun _ => 1) ∨ χ ≠ tensorPrincipal d e),
      ‖jointMoment c N s d e ψ χ‖) =
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (level (d∪e)) =>
      toCharacter s ψ ≠ 1 ∨ χ ≠ 1),
      ‖complexMass c N (fun n => toCharacter s ψ n * χ n)‖ := by
  let E := completeCharacters (union_primes hd he)
  rw [sum_filter, sum_filter]
  symm
  calc
    _ = ∑ χ : Family d e,
      if toCharacter s ψ ≠ 1 ∨ E χ ≠ 1 then
        ‖complexMass c N (fun n => toCharacter s ψ n * E χ n)‖ else 0 := by
      exact (Equiv.sum_comp E (fun χ =>
        if toCharacter s ψ ≠ 1 ∨ χ ≠ 1 then
          ‖complexMass c N (fun n => toCharacter s ψ n * χ n)‖ else 0)).symm
    _ = _ := by
      apply sum_congr rfl
      intro χ hχ
      change (if toCharacter s ψ ≠ 1 ∨ toCharacter (d∪e) χ ≠ 1 then
        ‖complexMass c N (fun n => toCharacter s ψ n * toCharacter (d∪e) χ n)‖ else 0) = _
      have hψ : toCharacter s ψ ≠ 1 ↔ ψ ≠ (fun _ => 1) :=
        not_congr (toCharacter_eq_one hs ψ)
      have hχ' : toCharacter (d∪e) χ ≠ 1 ↔ χ ≠ tensorPrincipal d e :=
        not_congr (toCharacter_eq_one (union_primes hd he) χ)
      simp only [hψ, hχ', jointMoment_eq c hs hd he]

theorem concrete_matrix_bound {s d e : Finset ℕ} {N U : ℕ} (hN : 0 < N)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hα : 0 < baseAlpha s N) (hz : 2 ≤ c.z)
    (hunit : ∀ i ∈ c.sample N, (prod i).Coprime (level s))
    (hl : ∀ r ∈ c.long, r.Coprime (level s * level (d∪e)))
    {J B₁ : ℝ} (hj : 0 ≤ J) (hb : 0 ≤ B₁)
    (ht : c.T5 (level s * level (d∪e)) J B₁) :
    |jointGram c N s d e - (if d=e then principalOrdered c N d else 0)| ≤
      (2^s.card*singleWeight d e *
        (c.b/4 * ((level (d∪e)).totient:ℝ) * c.cost N (level (d∪e)) *
          (√(N:ℝ)*Moment.price (B₁+J*log ((level s*level (d∪e):ℕ):ℝ)) J))) /
        ((N:ℝ)/6) := by
  let k := level s
  let l := level (d∪e)
  letI : NeZero k := ⟨(level_pos hs).ne'⟩
  letI : NeZero l := ⟨(level_pos (union_primes hd he)).ne'⟩
  letI : NeZero (k*l) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hC : 0 ≤ B₁+J*log ((k*l:ℕ):ℝ) :=
    add_nonneg hb (mul_nonneg hj (log_natCast_nonneg _))
  refine joint_nonprincipal_bound c N hN hs hd he hα hunit _ ?_ ?_
  · have hbp := c.bpos
    unfold Moment.price cost
    positivity
  · intro ψ
    rw [sum_jointMoment_eq c hs hd he]
    exact twisted_T8_T9 c hN (union_level_coprime hd he) hz (union_level_odd hd he)
      hl (toCharacter s ψ) hj hb ht

end
end Second.Frames

