import SpectralChen.Samples.GlobalLocalMask
import SpectralChen.Transfer.GlobalResolventFinitePrime
import Mathlib.Data.List.Perm.Subperm

/-! Agreement of the true and reference measurements with the local
twists. Square marks are allowed. Their underlying prime can be
deleted before evaluating the progression, since the target is a unit. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open Finset Real
open scoped Classical

variable {N p q d n : ℕ} {z : ℝ} {I J K A : List ℕ}

theorem star_support {E : Finset ℕ} (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ E) :
    Support N d (starWeight N E) := by
  intro n _ hw
  have hp : IsPrimePow n := by
    by_contra h
    simp [starWeight,vonWeight,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h] at hw
  obtain ⟨p,k,hpr,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  by_contra h
  have hd : p ∣ d := by
    by_contra hq
    exact h ((hpr.coprime_iff_not_dvd.mpr hq).pow_left k)
  rw [starWeight_pow N E hpr hk.ne',ite_eq_left (he p hpr hd)] at hw
  exact hw rfl

theorem star_delete {b : ℕ} (ht : n < N) (hc : N.Coprime q)
    (hb : b ∣ q) (hd : q ∣ N-n) :
    starWeight N (starPrimes N z q) n = starWeight N (starPrimes N z b) n := by
  have hq : n.minFac ∣ q → ¬n.minFac.Prime := by
    intro hh hp
    have hm := Nat.minFac_dvd n
    have hdn := (Nat.dvd_sub_iff_left ht.le hm).mp (hh.trans hd)
    exact hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hdn hh)
  have h₁ : n.minFac ∉ ({q}:Finset ℕ).filter Nat.Prime := by
    intro h
    exact hq (dvd_of_eq (mem_singleton.mp (mem_filter.mp h).1)) (mem_filter.mp h).2
  have h₂ : n.minFac ∉ ({b}:Finset ℕ).filter Nat.Prime := by
    intro h
    have e : n.minFac = b := mem_singleton.mp (mem_filter.mp h).1
    exact hq (e.symm ▸ hb) (mem_filter.mp h).2
  simp only [starWeight,starPrimes,mem_union,h₁,h₂,or_false]

theorem joint_observation {b : ℕ} (hN : N.Coprime q) (hb : b ∣ q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    SpectralChen.Resolvent.primeRows N z q (joint N I J) =
      ap N (q*J.prod) (masked N I (starWeight N (starPrimes N z b))) / ((N:ℝ)/6) := by
  unfold SpectralChen.Resolvent.primeRows ap
  rw [sum_div]
  change (∑ n ∈ range N, (if q ∣ N-n then starWeight N (starPrimes N z q) n /
    ((N:ℝ)/6) else 0) * joint N I J (SpectralChen.Resolvent.residue N n)) = _
  refine sum_congr rfl fun n hn => ?_
  rw [joint,bits,hit_prod (mem_range.mp hn) hJ hp ha]
  have hm : q * J.prod ∣ N-n ↔ q ∣ N-n ∧ J.prod ∣ N-n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hq : q ∣ N-n
  · rw [star_delete (b:=b) (mem_range.mp hn) hN hb hq]
    by_cases hj : J.prod ∣ N-n <;> simp [hm,hq,hj,masked,div_mul_eq_mul_div]
  · simp [hm,hq]

theorem joint_reference {P : List ℕ} (hR : P ++ seven = K ++ I)
    (hd : (P ++ seven).Nodup) (hJ : J.Nodup) (hs : J ⊆ K)
    (ha : ∀ p ∈ J, ¬p ∣ N) (q : ℕ) :
    primeReference P q (joint N I J) =
      1/(q.totient:ℝ) * (prob N I * (J.map g).prod) := by
  obtain ⟨J',hj,hk⟩ := List.subperm_of_subset hJ hs
  have hact : ∀ p ∈ J', ¬p ∣ N := fun p hp => ha p (hj.mem_iff.mp hp)
  have hh : joint N I J = joint N I J' := by
    funext ω
    unfold joint bits
    rw [(hj.map (fun p => hit N p ω)).prod_eq]
  rw [hh,primeReference,LinearMap.smul_apply,smul_eq_mul,hR]
  unfold joint
  rw [hR] at hd
  rw [mixed_hits hd hk hact,(hj.map g).prod_eq]

#print axioms joint_reference
#print axioms joint_observation
end SpectralChen.Intervals.Rows.Quadratic.Local
