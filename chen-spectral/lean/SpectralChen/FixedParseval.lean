import SpectralChen.FixedReflection
import SpectralChen.FixedPair

/-!
# Parseval on a subset of one full system of representatives
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped ComplexConjugate Classical

variable {N : ℕ} [NeZero N]

def middleChars (N : ℕ) [NeZero N] (δ : ℝ) : Finset (DirichletCharacter ℂ N) :=
  univ.filter fun χ : DirichletCharacter ℂ N =>
    1 < χ.conductor ∧ (χ.conductor:ℝ) ≤ (N:ℝ)^(1-δ)

theorem unit_delta {m y : ℕ} (hm : m < N) (hy : y < N) :
    (∑ χ : DirichletCharacter ℂ N, conj (χ m) * χ y) =
    if m = y ∧ m.Coprime N then (N.totient : ℂ) else 0 := by
  have he : ((m : ZMod N) = (y : ZMod N)) ↔ m = y := by
    constructor
    · intro h
      have hh := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hy] at hh
    · exact fun h => congrArg Nat.cast h
  by_cases hc : m.Coprime N
  · rw [char_delta ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
    simp only [he, and_iff_left hc]
  · simp [hc, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]

theorem unit_parseval (s : Finset ℕ) (hs : s ⊆ range N) (J : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ N, ‖unitTransform s J χ‖^2) =
      (N.totient:ℝ) * ∑ m ∈ s with m.Coprime N, J m ^ 2 := by
  have he (χ : DirichletCharacter ℂ N) :
      ((‖unitTransform s J χ‖^2:ℝ):ℂ) =
      ∑ m ∈ s, ∑ y ∈ s, (conj (χ m) * χ y) * ((J m:ℂ) * J y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      unitTransform, map_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sum_filter,
    Complex.ofReal_sum, mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  have hm' := mem_range.mp (hs hm)
  have aux : (∑ y ∈ s, ∑ χ : DirichletCharacter ℂ N,
      (conj (χ m) * χ y) * ((J m:ℂ) * J y)) =
      ∑ y ∈ s, if m = y ∧ m.Coprime N then (N.totient:ℂ)*((J m:ℂ)*J y) else 0 := by
    refine sum_congr rfl fun y hy => ?_
    rw [← sum_mul, unit_delta hm' (mem_range.mp (hs hy)), ite_mul, zero_mul]
  rw [aux]
  by_cases hc : m.Coprime N
  · rw [ite_eq_left hc]
    simp [and_iff_left hc, hm, sq]
  · simp [hc]

theorem center_parseval (N : ℕ) [NeZero N] (J : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ N, ‖unitTransform (center N) J χ‖^2) =
      (N.totient:ℝ) * ∑ m ∈ center N, J m ^ 2 := by
  have h : (center N).filter (fun m => m.Coprime N) = center N :=
    filter_true_of_mem (fun _ hm => (mem_center.mp hm).2.2.2)
  rw [unit_parseval (center N) (filter_subset _ _), h]

end SpectralChen.LargeSieve