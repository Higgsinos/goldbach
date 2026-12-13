import SpectralChen.Dispersion
import SpectralChen.Vaughan

/-!
# Uniform boxes for ordered prime factorizations

A rectangular restriction on an ordered tuple is represented by the
interval for its first prime and a bounded multiplicity on the remaining
product. A singleton has its own interval restriction. The parameter B
bounds the full multiplicity and the multiplicity on that remaining
product.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter SpectralChen.Matrix
open scoped ComplexConjugate Classical

structure Star (N Q : ℕ) where
  r : ℕ
  ξ : DirichletCharacter ℂ r
  valid : r = N+1 ∨ (1 < r ∧ r ≤ Q ∧ ξ.IsPrimitive)

abbrev PrimitiveIndex := Σ r : ℕ, DirichletCharacter ℂ r

def cutoff (C N : ℕ) := ⌊(log N)^C⌋₊

def SmallAt (N Q A : ℕ) (δ : ℝ) (S : Star N Q) : Prop :=
  ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
    1 < r → r ≤ Q → χ.IsPrimitive → (⟨r,χ⟩ : PrimitiveIndex) ≠ ⟨S.r,S.ξ⟩ →
      ∀ x : ℕ, (N:ℝ)^δ ≤ x → x ≤ N →
        ‖∑ p ∈ Icc 1 x with p.Prime, χ p‖ ≤ x/(log N)^A

def SmallInput : Prop :=
  ∀ (C A : ℕ) (δ : ℝ), 0 < δ →
    ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, SmallAt N (cutoff C N) A δ (S N)

def single (x y m : ℕ) : ℝ := if m ∈ Ioc x y ∧ m.Prime then 1 else 0

def rectangle (x y : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ Ioc x y with p.Prime ∧ p ∣ m, a (m/p)

structure IsBox (N : ℕ) (δ B : ℝ) (f : ℕ → ℝ) : Prop where
  bounded : ∀ m ∈ center N, |f m| ≤ B
  rough : ∀ m ∈ center N, f m ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ m → (N:ℝ)^δ ≤ p
  shape : (∃ x y : ℕ, x ≤ y ∧ y ≤ N ∧ ∀ m ∈ center N, f m = single x y m) ∨
    (∃ (x y : ℕ) (a : ℕ → ℝ), x ≤ y ∧ y ≤ N ∧ (N:ℝ)^δ ≤ (x:ℝ)+1 ∧
      (∀ u ∈ Icc 1 N, |a u| ≤ B ∧ (a u ≠ 0 → (N:ℝ)^δ ≤ u)) ∧
      ∀ m ∈ center N, f m = rectangle x y a m)

def amplitude {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) : ℝ :=
  (conj (S.ξ N) * ∑ m ∈ center N, (f m:ℂ)*S.ξ m).re / volume N

def residual {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  (∑ m ∈ center N, if q ∣ N-m then f m else 0) -
    ((∑ m ∈ center N, f m) + if S.r ∣ q then volume N * amplitude S f else 0) / q.totient

def weightedError {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) (j : ℕ) :=
  ∑ q ∈ moduli N, (q.divisors.card:ℝ)^j * |residual S f q|

def IsFamily (N : ℕ) (δ B : ℝ) (J : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (g : ℕ → ℕ → ℝ), (s.card:ℝ) ≤ (log N)^J ∧
    (∀ i ∈ s, IsBox N δ B (g i)) ∧
    ∀ m ∈ center N, f m = ∑ i ∈ s, g i m

def Uniform : Prop :=
  ∀ (A j : ℕ) (δ B : ℝ), 0 < δ → 1 ≤ B →
    ∃ C : ℕ, ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, IsBox N δ B f →
        weightedError (S N) f j ≤ N/(log N)^A

end SpectralChen.Boxes