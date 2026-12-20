import Second.Frames.AsymMatrix
import Second.Frames.AsymInduced

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.AsymFrame
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier

variable (f : AsymFrame)
theorem concrete_matrix_bound_all {s d e : Finset ℕ} {N U Q : ℕ} (hN : 0 < N)
    (hf : f.primes) (ha : 0 ≤ f.a) (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hα : 0 < baseAlpha s N) (hodd : ∀ q ∈ f.short, Odd q)
    (hQ : ∀ q ∈ f.short, q ≤ Q)
    (hunit : ∀ i ∈ f.sample, (prod i).Coprime (level s))
    {J B₁ : ℝ} (hj : 0 ≤ J) (hb : 0 ≤ B₁)
    (ht : f.T5all (level s * level (d∪e)) J B₁) :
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
    exact f.T8_T9_all hf ha hN (union_level_coprime hd he) (union_level_odd hd he)
      hodd hQ (toCharacter s ψ) hj hb ht

end
end Second.Frames.AsymFrame


