import SpectralChen.Transfer.GlobalResolventReflect

noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Finset Real

structure ReflectInput (c : Cell) (N : ℕ) (P : List ℕ) (C : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ log N
  height : c.b = log N
  cutoff : 2 ≤ c.z
  support : c.Z ≤ c.Y - c.h
  nodup : (P ++ seven).Nodup
  primes : ∀ p ∈ P ++ seven, Nat.Prime p ∧ 3 ≤ p
  late : ∀ p ∈ P, 9 ≤ p
  min : 3 ≤ log N * v (P ++ seven)
  scale : 1 ≤ C
  mass : c.L N (fun _ => 1) ≤ 0.2814 * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) (P ++ seven) ≤ C * v (P ++ seven)

namespace ReflectInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C key : ℝ}
    (h : ReflectInput c N P C)
include h

theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P = J ++ I) (ha : A.Sublist J)
    (hu : ∀ a ∈ c.sample N, prod a < N → prob (N * prod a) (I ++ seven) ≤ B) :
    0 ≤ reflectedRef c N P (Sample.mixed N I A) ∧
    reflectedRef c N P (Sample.mixed N I A) ≤ B * 0.2814 * (A.map g).prod := by
  have hf : P ++ seven = J ++ (I ++ seven) := by simp [he]
  have hd := h.nodup
  have hp := h.primes
  rw [hf] at hd hp
  have hg := g_product_pos (A:=A) fun p hm => (hp p (by simp [ha.subset hm])).2
  have hn := h.positive
  have hw (a : Cell.Triple) := div_nonneg (c.density_nonneg N a)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  have hsum : ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) ≤ 0.2814 := by
    rw [←sum_div,div_le_iff₀ (by positivity)]
    simpa [Cell.L] using h.mass
  simp only [reflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hf]
  constructor
  · apply sum_nonneg
    intro a _
    exact mul_nonneg (hw a) (conditional_bound hd hp ha).1
  calc
    _ ≤ ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) * (B*(A.map g).prod) := by
      apply sum_le_sum
      intro a hm
      by_cases hl : prod a < N
      · apply mul_le_mul_of_nonneg_left _ (hw a)
        exact (conditional_bound hd hp ha).2.trans (mul_le_mul_of_nonneg_right
          (hu a hm hl) hg.le)
      · rw [c.density_zero hn (not_lt.mp hl),zero_div,zero_mul,zero_mul]
    _ ≤ _ := by
      rw [←sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hsum (mul_nonneg hB hg.le)]


theorem reference_main (he : P = J ++ I) (ha : A.Sublist J) :
    reflectedRef c N P (Sample.mixed N I A) ≤ C * v (I ++ seven) * 0.2814 * (A.map g).prod := by
  have hf : P ++ seven = J ++ (I ++ seven) := by simp [he]
  have hd := h.nodup
  have hp := h.primes
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) hd (fun p hm => (hp p hm).2)).2.2
  rw [hf] at hd hp
  have ht : 0 < v (I ++ seven) := v_pos fun p hm => (hp p (by simp [hm])).2
  have hc := h.scale
  apply (h.reference_bound (B:=C * v (I++seven)) (by
    exact mul_nonneg (zero_le_one.trans hc) ht.le) he ha ?_).2
  intro a hm hl
  have hu := prob_prefix (N:=N * prod a) hd (fun p h => (hp p h).2)
  rw [←hf] at hu
  apply le_of_mul_le_mul_right _ hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (h.survival a hm hl) ht.le).trans_eq (by ring))

theorem lattice (he : P = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ N) :
    -(reflectedSample c N P key C).E I A ≤ 1.005 * v (I ++ seven) := by
  have hf : P ++ seven = J ++ (I ++ seven) := by simp [he]
  have hd := h.nodup
  have hp := h.primes
  have hmin := h.min
  rw [hf] at hd hp hmin
  have hm : 3 ≤ log N * v (I ++ seven) :=
    hmin.trans (mul_le_mul_of_nonneg_left (v_mono fun p h => (hp p h).2)
      (log_natCast_nonneg _))
  have hu : (reflectedSample c N P key C).unitMass = 0.2814 := by
    simp [Sample.unitMass,reflectedSample,Sample.M]
  apply Sample.LatticeBounds.lattice (k:=9*log N)
  refine ⟨h.large,h.scale,by exact Nat.one_pos,fun p h' => h.late p
    (by simp [he,ha.subset h']),by linarith only [h.large],cap_small h.large hm,?_,?_,?_⟩
  · intro K hk
    rw [hu]
    have hs := (hk.trans ha).trans (List.sublist_append_left J (I ++ seven))
    exact reflection_mixed h.positive h.cutoff h.support h.height (hd.sublist hs)
      (fun p h => (hp p (hs.subset h)).1) (fun p h => hact p (hk.subset h))
      (fun p h => (hp p (hs.subset h)).2) I
  · intro K hk
    rw [hu]
    have h' := h.reference_bound (B:=1) zero_le_one he (hk.trans ha)
      (fun a _ _ => (prob_range (hd.sublist (List.sublist_append_right J (I ++ seven)))
        (fun p h => (hp p (by simp [h])).2)).2.1)
    rw [one_mul] at h'
    exact h'
  · rw [hu]
    exact h.reference_main he ha

end ReflectInput
end SpectralChen.Resolvent

#print axioms SpectralChen.Resolvent.ReflectInput.lattice
