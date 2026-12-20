import Second.Frames.AsymGram
import Second.Frames.AsymSource

/-! Complete CRT reduction of an asymmetric ordered Gram matrix. -/
open scoped BigOperators Classical
open Finset Real

namespace Second.Frames.AsymFrame
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier

variable (f : AsymFrame)
theorem jointMoment_eq {s d e : Finset ℕ} {N U : ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (ψ : LocalFamily s) (χ : Family d e) :
    jointMoment f N s d e ψ χ =
      complexMass f N (fun n => toCharacter s ψ n * toCharacter (d∪e) χ n) := by
  unfold jointMoment complexMass tensorEval
  apply sum_congr rfl
  intro i hi
  change _ = (f.density N i : ℂ) * (toCharacter s ψ (prod i) * toCharacter (d∪e) χ (prod i))
  rw [toCharacter_eval hs, toCharacter_eval (union_primes hd he)]
  unfold localEval
  ring

theorem sum_jointMoment_eq {s d e : Finset ℕ} {N U : ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (ψ : LocalFamily s) :
    (∑ χ ∈ univ.filter (fun χ : Family d e =>
      ψ ≠ (fun _ => 1) ∨ χ ≠ tensorPrincipal d e),
      ‖jointMoment f N s d e ψ χ‖) =
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (level (d∪e)) =>
      toCharacter s ψ ≠ 1 ∨ χ ≠ 1),
      ‖complexMass f N (fun n => toCharacter s ψ n * χ n)‖ := by
  let E := completeCharacters (union_primes hd he)
  rw [sum_filter, sum_filter]
  symm
  calc
    _ = ∑ χ : Family d e,
      if toCharacter s ψ ≠ 1 ∨ E χ ≠ 1 then
        ‖complexMass f N (fun n => toCharacter s ψ n * E χ n)‖ else 0 := by
      exact (Equiv.sum_comp E (fun χ =>
        if toCharacter s ψ ≠ 1 ∨ χ ≠ 1 then
          ‖complexMass f N (fun n => toCharacter s ψ n * χ n)‖ else 0)).symm
    _ = _ := by
      apply sum_congr rfl
      intro χ hχ
      change (if toCharacter s ψ ≠ 1 ∨ toCharacter (d∪e) χ ≠ 1 then
        ‖complexMass f N (fun n => toCharacter s ψ n * toCharacter (d∪e) χ n)‖ else 0) = _
      have hψ : toCharacter s ψ ≠ 1 ↔ ψ ≠ (fun _ => 1) :=
        not_congr (toCharacter_eq_one hs ψ)
      have hχ' : toCharacter (d∪e) χ ≠ 1 ↔ χ ≠ tensorPrincipal d e :=
        not_congr (toCharacter_eq_one (union_primes hd he) χ)
      simp only [hψ, hχ', jointMoment_eq f hs hd he]

theorem concrete_matrix_bound {s d e : Finset ℕ} {N U Q : ℕ} (hN : 0 < N)
    (hf : f.primes) (ha : 0 ≤ f.a) (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hα : 0 < baseAlpha s N) (hodd : ∀ q ∈ f.short, Odd q)
    (hQ : ∀ q ∈ f.short, q ≤ Q)
    (hunit : ∀ i ∈ f.sample, (prod i).Coprime (level s))
    (hl₁ : ∀ r ∈ f.long₁, r.Coprime (level s * level (d∪e)))
    (hl₂ : ∀ r ∈ f.long₂, r.Coprime (level s * level (d∪e)))
    {J B₁ : ℝ} (hj : 0 ≤ J) (hb : 0 ≤ B₁)
    (ht : f.T5 (level s * level (d∪e)) J B₁) :
    |f.jointGram N s d e - (if d=e then f.principalOrdered N d else 0)| ≤
      (2^s.card*singleWeight d e *
        (f.a*f.kernel.b * ((level (d∪e)).totient:ℝ) * f.cost (level (d∪e)) Q *
          (√(N:ℝ)*Moment.price (B₁+J*log ((level s*level (d∪e):ℕ):ℝ)) J))) /
        ((N:ℝ)/6) := by
  let k := level s
  let l := level (d∪e)
  letI : NeZero k := ⟨(level_pos hs).ne'⟩
  letI : NeZero l := ⟨(level_pos (union_primes hd he)).ne'⟩
  letI : NeZero (k*l) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hC : 0 ≤ B₁+J*log ((k*l:ℕ):ℝ) :=
    add_nonneg hb (mul_nonneg hj (log_natCast_nonneg _))
  refine f.joint_nonprincipal_bound N hN hs hd he hα hunit _ ?_ ?_
  · have hbp := f.kernel.bpos
    unfold Moment.price cost
    positivity
  · intro ψ
    rw [sum_jointMoment_eq f hs hd he]
    exact f.T8_T9 hf ha hN (union_level_coprime hd he) (union_level_odd hd he)
      hodd hQ hl₁ hl₂ (toCharacter s ψ) hj hb ht

end
end Second.Frames.AsymFrame

