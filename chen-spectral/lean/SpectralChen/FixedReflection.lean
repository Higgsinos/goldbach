import SpectralChen.ReflectedSums
import SpectralChen.LargeSieveCharacters

/-!
# Signed fixed-modulus reflection

The character at minus one forces the two coordinates to sum to the
modulus on the central interval. We retain the sign before summing
over any subset of the characters.
-/

noncomputable section
namespace SpectralChen
open Finset
open scoped ComplexConjugate Classical

namespace LargeSieve

variable {N : ℕ} [NeZero N]

def unitTransform (s : Finset ℕ) (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) :=
  ∑ m ∈ s, (J m : ℂ) * conj (χ m)

def signedTensor (J D : ℕ → ℝ) (χ : DirichletCharacter ℂ N) :=
  χ (-1) * unitTransform (center N) J χ * conj (unitTransform (center N) D χ)

theorem signed_delta {m y : ℕ} (hm : m ∈ center N) (hy : y ∈ center N) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * conj (χ m) * χ y) =
    if N-m = y then (N.totient : ℂ) else 0 := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (mem_center.mp hm).2.2.2
  have h₁ := (mem_center.mp hm).1
  have h₂ := (mem_center.mp hy).1
  have h₃ := (mem_center.mp (reflect_center hm)).1
  have he : ((m:ZMod N) = (-1)*(y:ZMod N)) ↔ N-m = y := by
    rw [neg_one_mul, ← neg_eq_iff_eq_neg]
    have hs : ((N-m : ℕ):ZMod N) = -(m:ZMod N) := by
      rw [Nat.cast_sub h₁.le, ZMod.natCast_self, zero_sub]
    rw [← hs]
    constructor
    · intro h
      have hh := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt h₃, ZMod.val_natCast_of_lt h₂] at hh
    · exact fun h => congrArg Nat.cast h
  simp only [← he]
  rw [← char_delta hu]
  refine sum_congr rfl fun χ _ => ?_
  rw [map_mul]
  ring

theorem signed_tensor_sum (J D : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ N, signedTensor J D χ) =
      (N.totient : ℂ) * ((∑ m ∈ center N, J m * D (N-m) : ℝ) : ℂ) := by
  have he (χ : DirichletCharacter ℂ N) :
      signedTensor J D χ = ∑ m ∈ center N, ∑ y ∈ center N,
      (χ (-1) * conj (χ m) * χ y) * ((J m : ℂ) * D y) := by
    rw [signedTensor, unitTransform, unitTransform, map_sum, mul_sum _ _ (χ (-1)), sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [sum_comm, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  have aux : (∑ y ∈ center N, ∑ χ : DirichletCharacter ℂ N,
      (χ (-1) * conj (χ m) * χ y) * ((J m : ℂ) * D y)) =
      ∑ y ∈ center N, if N-m = y then (N.totient:ℂ) * ((J m : ℂ) * D y) else 0 := by
    refine sum_congr rfl fun y hy => ?_
    rw [← sum_mul, signed_delta hm hy, ite_mul, zero_mul]
  rw [aux]
  simp [reflect_center hm]

theorem signed_mean (J D : ℕ → ℝ) (H : ℝ) :
    (∑ χ : DirichletCharacter ℂ N, signedTensor J D χ) / ((H:ℂ) * N.totient) =
      (pairMean N H (fun m y => J m * D y) : ℂ) := by
  have ht : (N.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  rw [signed_tensor_sum, pairMean, Complex.ofReal_div, mul_comm (H:ℂ)]
  exact mul_div_mul_left _ _ ht

end LargeSieve

namespace WaveData
open LargeSieve

variable {N : ℕ} [NeZero N]

def longColumn (w : WaveData) (y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then w.V y ^ 2 else 0

def signedKernel (w : WaveData) (χ : DirichletCharacter ℂ N) :=
  3/20 * signedTensor w.F primeWeight χ -
    signedTensor w.G (fun y => w.U y * w.V y) χ -
    signedTensor w.G₂ (fun y => w.U y ^ 2) χ -
    3/10 * signedTensor (fun m => w.A m ^ 2) w.longColumn χ

theorem longColumn_factor (w : WaveData) (m y : ℕ) :
    w.A m ^ 2 * w.longColumn y = w.highCost m y := by
  unfold longColumn highCost
  split <;> simp

theorem split_short (w : WaveData) (N : ℕ) (H : ℝ) :
    w.shortMoment N H + w.defectMoment N H = w.signedMoment N H +
      pairMean N H (fun m y => w.G₂ m * w.U y ^ 2) := by
  rw [defect_eq, shortMoment, shortG]
  have he : pairMean N H (fun m y => (w.G m + w.G₂ m)*w.U y ^ 2) =
      pairMean N H (fun m y => w.G m*w.U y ^ 2) +
      pairMean N H (fun m y => w.G₂ m*w.U y ^ 2) := by
    simp only [pairMean, add_mul, sum_add_distrib, add_div]
  rw [he]
  ring

/-- The entire signed Fourier sum of the four tensors, at the modulus
of reflection itself, is the net contribution in the counting theorem. -/
theorem signedKernel_sum (w : WaveData) (H : ℝ) :
    (∑ χ : DirichletCharacter ℂ N, w.signedKernel χ) / ((H:ℂ) * N.totient) =
      (w.net N H : ℂ) := by
  simp only [signedKernel, sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc, signed_mean]
  have he : pairMean N H (fun m y => w.A m ^ 2 * w.longColumn y) = w.longMoment N H := by
    simp only [pairMean, longColumn_factor, longMoment]
  rw [he, net, sub_sub _ (w.shortMoment N H) (w.defectMoment N H), split_short]
  unfold crossPrime signedMoment
  push_cast
  ring

end WaveData
end SpectralChen