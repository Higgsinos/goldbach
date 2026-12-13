import SpectralChen.BoxAggregate
import SpectralChen.BoxWeights

/-!
# Distribution of boxes with a common exceptional character

The primitive prime estimate at logarithmic conductor is the sole
input to the distribution theorem. The loss from divisor weights
and from a family of boxes is allowed in the logarithmic scale.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter SpectralChen.Matrix
open scoped Classical Topology

theorem boxes (h : SmallInput) : Uniform := by
  intro A j δ B hδ hB
  let k := 2^(2*j+1)
  let D := 10 + A + k
  obtain ⟨S,ht,hS⟩ := uniform_inputs h (D:=D) ((Nat.le_add_right 10 A).trans (Nat.le_add_right _ k)) hδ B
  refine ⟨D*40,S,ht,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hS,hl.eventually (eventually_ge_atTop 2)] with N p hn
  intro f hf
  change 2 ≤ log N at hn
  let Z := (log N)^D
  have hz : 1000 ≤ Z := p.hz
  have hz' : 0 < Z := p.toFrame.zpos
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hL : 1 ≤ log N := by linarith
  have h₁ : (1+log N)^k ≤ Z^2 := by
    refine (pow_le_pow_left₀ (by linarith) (by nlinarith : 1+log N ≤ (log N)^2) k).trans ?_
    unfold Z
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ hL (by unfold D; omega)
  have h₂ : weightedError (S N) f (2*j) ≤ N*Z^4 := by
    refine (rough_moment _ (by have := p.hn; omega) _ hb hf.bounded).trans ?_
    have h₃ : 4*B ≤ Z*Z :=
      mul_le_mul (by linarith only [hz]) p.hb hb hz'.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg N)) h₁
      (by positivity) (by positivity)).trans_eq (by ring)
  have h₃ : weightedError (S N) f j ^ 2 ≤ ((N:ℝ)/Z)^2 := by
    refine (weighted_cauchy _ _ _).trans ?_
    refine (mul_le_mul (raw_error p hf) h₂ (by unfold weightedError; positivity)
      (by positivity)).trans ?_
    calc
      _ ≤ (N:ℝ)/Z^6 * (N*Z^4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ p.toFrame.zone (by decide : 6 ≤ 30))
      _ = _ := by field_simp
  refine (le_of_sq_le_sq h₃ (by positivity : 0 ≤ (N:ℝ)/Z)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hL ((Nat.le_add_left A 10).trans (Nat.le_add_right _ k)))

theorem family_uniform (h : SmallInput) (A j J : ℕ) (δ B : ℝ) (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ C : ℕ, ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, IsFamily N δ B J f →
        weightedError (S N) f j ≤ N/(log N)^A :=
  (boxes h).family A j J δ B hδ hB

theorem family_estimate (h : SmallInput) (f : Sample) {δ B C : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hB : 1 ≤ B)
    (hf : ∀ᶠ N in evenInfinity, IsFamily N δ B J (f N))
    (hm : ∀ᶠ N in evenInfinity, (∑ m ∈ center N, |f N m|) ≤ C*volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
      Tendsto (normError (error f r E)) evenInfinity (𝓝 0) :=
  (boxes h).estimate f hδ hB hf hm

end SpectralChen.Boxes