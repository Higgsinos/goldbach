import SpectralChen.Transfer.GlobalResolventFiniteCap

/-! Lattice bounds for the actual ordered product sample.
The normalizing mass M belongs to the given cell. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset

variable {c : Cell} {N : ℕ} {I J : List ℕ}
theorem residue_nonnegative (N u : ℕ) (I J : List ℕ) :
    0 ≤ joint N I J (residue N u) := by
  unfold joint
  refine mul_nonneg ?_ ?_
  · induction I with
    | nil => exact zero_le_one
    | cons p R ih =>
      rw [prefixMask,SignedStep.extend]
      apply mul_nonneg ih
      unfold hit residue
      split_ifs <;> norm_num
  · unfold bits
    apply List.prod_nonneg
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    unfold hit residue
    split_ifs <;> norm_num


theorem reflection_mixed {M : ℝ} (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : 0.20 ≤ M) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) :
    0 ≤ reflection c N (joint N I J) ∧
    reflection c N (joint N I J) ≤ 12*c.b * M * (J.map g).prod := by
  rw [reflection_eq]
  constructor
  · exact div_nonneg (sum_nonneg (fun a _ => mul_nonneg (c.density_nonneg N a)
      (residue_nonnegative N (prod a) I J))) (by positivity)
  let F := fun u => joint N I J (residue N u)
  have hk := c.lattice_bound hN hz ha (c.fiber_six N) (F:=F)
    (fun u => residue_nonnegative N u I J)
  have hj := list_primes_pos hp
  have hw : Cell.latticeSum N c.z F ≤ (N:ℝ)/J.prod * (1/4) := by
    unfold Cell.latticeSum
    calc
      _ ≤ ∑ u ∈ Cell.lattice N c.z, if J.prod ∣ N-u then (1:ℝ)/4 else 0 := by
        apply sum_le_sum
        intro u hu
        have hn := mem_range.mp (mem_filter.mp hu).1
        have hb' : Cell.w ((u:ℝ)/N) ≤ 1/4 := by
          unfold Cell.w
          split <;> nlinarith [sq_nonneg ((u:ℝ)/N-1/2)]
        dsimp only [F,joint,bits]
        rw [hit_prod hn hd hp hact,mask_value _ hn]
        split_ifs <;> norm_num; exact hb'
      _ ≤ ∑ u ∈ range N, if J.prod ∣ N-u then (1:ℝ)/4 else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split <;> norm_num
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (lattice_count hj N) (by norm_num)
  have hd' := hk.trans (mul_le_mul_of_nonneg_left hw
    (by have := c.bpos; positivity))
  refine (div_le_div_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans ?_
  have hG := prod_nat_g ho
  have hℓ := c.bpos
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [mul_le_mul hb hG (by norm_num) (by linarith)]


structure ReflectInput (c : Cell) (N : ℕ) (P : List ℕ) (C M : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ log N
  height : c.b ≤ 1.05 * log N
  lower : 0.20 ≤ M
  cutoff : 2 ≤ c.z
  support : c.Z ≤ c.Y - c.h
  nodup : (P ++ seven).Nodup
  primes : ∀ p ∈ P ++ seven, Nat.Prime p ∧ 3 ≤ p
  min : 3.6 ≤ log N * v (P ++ seven)
  scale : 1 ≤ C
  mass : c.L N (fun _ => 1) ≤ M * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) (P ++ seven) ≤ C * v (P ++ seven)

namespace ReflectInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key : ℝ}
    (h : ReflectInput c N P C M)
include h

theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (hu : ∀ a ∈ c.sample N, prod a < N → prob (N * prod a) I ≤ B) :
    0 ≤ reflectedRef c N P (joint N I A) ∧
    reflectedRef c N P (joint N I A) ≤ B * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  rw [hf] at hd hp
  have hg := g_product_pos (A:=A) fun p hm => (hp p (by simp [ha.subset hm])).2
  have hn := h.positive
  have hw (a : Cell.Triple) := div_nonneg (c.density_nonneg N a)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  have hsum : ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) ≤ M := by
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


theorem reference_main (he : P ++ seven = J ++ I) (ha : A.Sublist J) :
    reflectedRef c N P (joint N I A) ≤ C * v I * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) hd (fun p hm => (hp p hm).2)).2.2
  rw [hf] at hd hp
  have ht : 0 < v I := (prob_range (N:=N) (hd.sublist (List.sublist_append_right _ _)) (fun p hm => (hp p (by simp [hm])).2)).2.2
  have hc := h.scale
  apply (h.reference_bound (B:=C * v I) (by
    exact mul_nonneg (zero_le_one.trans hc) ht.le) he ha ?_).2
  intro a hm hl
  have hu := prob_prefix (N:=N * prod a) hd (fun p h => (hp p h).2)
  rw [←hf] at hu
  apply le_of_mul_le_mul_right _ hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (h.survival a hm hl) ht.le).trans_eq (by ring))


theorem finite_product_cap :
    Lattice (reflectedSample c N P key C) (M/0.2814) 1.007 (12*c.b) (P++seven) := by
  have hm := h.lower
  have hs : 0 < M / 0.2814 := div_pos (by linarith only [hm]) (by norm_num)
  have hu : unitPrice (reflectedSample c N P key C) (M/0.2814) = M := by
    simp [unitPrice,reflectedSample,Sample.M]
    <;> ring
  have hp := h.primes
  refine ⟨h.large,h.scale,hs,Nat.one_pos,fun p hm => (hp p hm).2,
    by linarith only [c.bmin],?_,?_,?_⟩
  · have hl := h.large
    have hl' : 0 < log N := by linarith
    simp only [Sample.lam,Sample.L,reflectedSample]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.min hl'.le,h.height]
  · intro J I A he ha hact
    rw [hu]
    have hs' := ha.trans (show J.Sublist (P ++ seven) by rw [he]; exact List.sublist_append_left _ _)
    exact reflection_mixed h.positive h.cutoff h.support h.lower (h.nodup.sublist hs')
      (fun p hm => (hp p (hs'.subset hm)).1) hact (fun p hm => (hp p (hs'.subset hm)).2) I
  · intro J I A he ha _
    rw [hu]
    have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
    have hr := h.reference_bound zero_le_one he ha
      (fun _ _ _ => (prob_range (h.nodup.sublist hi)
        (fun p hm => (hp p (hi.subset hm)).2)).2.1)
    rw [one_mul] at hr
    exact ⟨hr.1,hr.2,h.reference_main he ha⟩

theorem product_seed {r t h' : ℝ} (hr : c.b ≤ r) :
    Covers (reflectedSample c N P key C) (M/0.2814) t h' (P++seven) []
      (fun _ => (13*r,1.007)) := by
  have hc := h.finite_product_cap (key:=key)
  apply hc.seed
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,c.bpos,mul_le_mul_of_nonneg_right hu c.bpos.le]

end ReflectInput
end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.ReflectInput.finite_product_cap
#print axioms SpectralChen.Resolvent.Finite.ReflectInput.product_seed
