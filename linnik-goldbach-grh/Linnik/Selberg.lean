import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # The exact Selberg weight ℓ¹ norm

Equation (31) of `linnik12-proof.md`. All the weights and sums in this identity
are rational. For the strict cutoff at `z`, the cofactor condition is
`d * v < z`, so no rounding of `z / d` is needed.
-/

open Finset
open scoped BigOperators

namespace Linnik

/-- The squarefree integers below `z` coprime to `2 * h`. -/
noncomputable def selbergSupport (h z : ℕ) : Finset ℕ := by
  classical
  exact (range z).filter fun d => Squarefree d ∧ d.Coprime (2 * h)

/-- The finite Euler product defining `g(d)`. -/
def selbergGFactor (d : ℕ) : ℚ :=
  ∏ p ∈ d.primeFactors, ((p : ℚ) - 2)⁻¹

/-- The normalization `G_h`. -/
noncomputable def selbergG (h z : ℕ) : ℚ :=
  ∑ d ∈ selbergSupport h z, selbergGFactor d

/-- The weighted sum `D_h`. -/
noncomputable def selbergD (h z : ℕ) : ℚ :=
  ∑ d ∈ selbergSupport h z, (d : ℚ) * selbergGFactor d

/-- The cofactors contributing to `G_{hd}(z / d)` at a supported `d`. -/
noncomputable def selbergCofactors (h z d : ℕ) : Finset ℕ :=
  (range z).filter fun v => d * v ∈ selbergSupport h z

/-- The explicit Selberg weight, extended by zero off its support. -/
noncomputable def selbergWeight (h z d : ℕ) : ℚ :=
  if d ∈ selbergSupport h z then
    ((ArithmeticFunction.moebius d : ℚ) * (d.totient : ℚ) * selbergGFactor d *
      (∑ v ∈ selbergCofactors h z d, selbergGFactor v)) / selbergG h z
  else 0

private theorem mem_selbergSupport {h z d : ℕ} :
    d ∈ selbergSupport h z ↔ d < z ∧ Squarefree d ∧ d.Coprime (2 * h) := by
  classical
  simp [selbergSupport]

/-- On the support, the cofactor conditions are exactly those of the paper. -/
theorem mem_selbergCofactors {h z d v : ℕ} (hd : d ∈ selbergSupport h z) :
    v ∈ selbergCofactors h z d ↔
      d * v < z ∧ Squarefree v ∧ v.Coprime (2 * (h * d)) := by
  obtain ⟨_, hds, hdh⟩ := mem_selbergSupport.mp hd
  have hcop : v.Coprime (2 * (h * d)) ↔ v.Coprime (2 * h) ∧ v.Coprime d := by
    rw [← mul_assoc, Nat.coprime_mul_iff_right]
  simp only [selbergCofactors, mem_filter, mem_range, mem_selbergSupport,
    Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left, hcop]
  constructor
  · rintro ⟨_, hlt, ⟨hdv, _, hvs⟩, _, hvh⟩
    exact ⟨hlt, hvs, hvh, hdv.symm⟩
  · rintro ⟨hlt, hvs, hvh, hvd⟩
    have hle : v ≤ d * v := Nat.le_of_dvd
      (Nat.pos_of_ne_zero (mul_ne_zero hds.ne_zero hvs.ne_zero)) (dvd_mul_left v d)
    exact ⟨hle.trans_lt hlt, hlt, ⟨hvd.symm, hds, hvs⟩, hdh, hvh⟩

private theorem selbergGFactor_mul {d v : ℕ} (hdv : d.Coprime v) :
    selbergGFactor (d * v) = selbergGFactor d * selbergGFactor v := by
  simp only [selbergGFactor, hdv.primeFactors_mul, Finset.prod_union hdv.disjoint_primeFactors]

private theorem selbergGFactor_nonneg (d : ℕ) : 0 ≤ selbergGFactor d := by
  unfold selbergGFactor
  refine Finset.prod_nonneg fun p hp => inv_nonneg.mpr (sub_nonneg.mpr ?_)
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le

private theorem selberg_sum_pairs (h z : ℕ) :
    (∑ d ∈ selbergSupport h z, ∑ v ∈ selbergCofactors h z d,
      (d.totient : ℚ) * (selbergGFactor d * selbergGFactor v)) = selbergD h z := by
  classical
  let P := ((range z) ×ˢ (range z)).filter fun p : ℕ × ℕ =>
    p.1 * p.2 ∈ selbergSupport h z
  have hPair (p : ℕ × ℕ) : p ∈ P ↔ p.1 ∈ selbergSupport h z ∧
      p.2 ∈ selbergCofactors h z p.1 := by
    simp only [P, selbergCofactors, mem_filter, mem_product, mem_range]
    constructor
    · rintro ⟨⟨_, hv⟩, hp⟩
      obtain ⟨hlt, hs, hc⟩ := mem_selbergSupport.mp hp
      have hdvd : p.1 ∣ p.1 * p.2 := dvd_mul_right _ _
      exact ⟨mem_selbergSupport.mpr
        ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hdvd).trans_lt hlt,
          hs.of_mul_left, (Nat.coprime_mul_iff_left.mp hc).1⟩, hv, hp⟩
    · rintro ⟨hd, hv, hp⟩
      exact ⟨⟨(mem_selbergSupport.mp hd).1, hv⟩, hp⟩
  have hmaps (p : ℕ × ℕ) (hp : p ∈ P) : p.1 * p.2 ∈ selbergSupport h z :=
    (mem_filter.mp hp).2
  have hFiber (u : ℕ) (hu : u ∈ selbergSupport h z) :
      P.filter (fun p => p.1 * p.2 = u) = u.divisorsAntidiagonal := by
    have hu' := mem_selbergSupport.mp hu
    ext p
    simp only [mem_filter, Nat.mem_divisorsAntidiagonal]
    constructor
    · exact fun hp => ⟨hp.2, hu'.2.1.ne_zero⟩
    · rintro ⟨rfl, hne⟩
      exact ⟨mem_filter.mpr
        ⟨mem_product.mpr
          ⟨mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (dvd_mul_right _ _)).trans_lt hu'.1),
            mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (dvd_mul_left _ _)).trans_lt hu'.1)⟩,
          hu⟩, rfl⟩
  calc
    _ = ∑ p ∈ P, (p.1.totient : ℚ) * (selbergGFactor p.1 * selbergGFactor p.2) :=
      (Finset.sum_finset_product P _ _ hPair).symm
    _ = ∑ p ∈ P, (p.1.totient : ℚ) * selbergGFactor (p.1 * p.2) := by
      refine sum_congr rfl fun p hp => ?_
      have hs := (mem_selbergSupport.mp (hmaps p hp)).2.1
      rw [selbergGFactor_mul (Nat.coprime_of_squarefree_mul hs)]
    _ = ∑ u ∈ selbergSupport h z,
        ∑ p ∈ P.filter (fun p => p.1 * p.2 = u),
          (p.1.totient : ℚ) * selbergGFactor (p.1 * p.2) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = selbergD h z := by
      unfold selbergD
      refine sum_congr rfl fun u hu => ?_
      rw [hFiber u hu]
      calc
        _ = ∑ p ∈ u.divisorsAntidiagonal, (p.1.totient : ℚ) * selbergGFactor u := by
          refine sum_congr rfl fun p hp => ?_
          rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
        _ = (u : ℚ) * selbergGFactor u := by
          rw [Nat.sum_divisorsAntidiagonal (fun d _ => (d.totient : ℚ) * selbergGFactor u),
            ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]

/-- The exact sum of the absolute Selberg weights, equation (31). -/
theorem selberg_l1_identity (h z : ℕ) :
    (∑ d ∈ selbergSupport h z, |selbergWeight h z d|) =
      selbergD h z / selbergG h z := by
  have hG : 0 ≤ selbergG h z := Finset.sum_nonneg fun d _ => selbergGFactor_nonneg d
  calc
    _ = ∑ d ∈ selbergSupport h z,
        ((d.totient : ℚ) * selbergGFactor d *
          (∑ v ∈ selbergCofactors h z d, selbergGFactor v)) / selbergG h z := by
      refine sum_congr rfl fun d hd => ?_
      have hμ : |(ArithmeticFunction.moebius d : ℚ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (mem_selbergSupport.mp hd).2.1
      have hcof : 0 ≤ ∑ v ∈ selbergCofactors h z d, selbergGFactor v :=
        Finset.sum_nonneg fun v _ => selbergGFactor_nonneg v
      have htot : 0 ≤ (d.totient : ℚ) := Nat.cast_nonneg _
      rw [selbergWeight, ite_eq_left hd]
      simp only [abs_div, abs_mul, hμ, one_mul, abs_of_nonneg htot,
        abs_of_nonneg (selbergGFactor_nonneg d), abs_of_nonneg hcof, abs_of_nonneg hG]
    _ = (∑ d ∈ selbergSupport h z, ∑ v ∈ selbergCofactors h z d,
        (d.totient : ℚ) * (selbergGFactor d * selbergGFactor v)) / selbergG h z := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    _ = _ := by rw [selberg_sum_pairs]

end Linnik
