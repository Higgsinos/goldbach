import SpectralChen.Samples.GlobalFineBox
import SpectralChen.Clocks.GlobalLaneCharge

/-! An ordered scan shared by prime and prime square readings. Both
orders use the same denominator and one ceiling per reciprocal mass. -/
noncomputable section
namespace SpectralChen.Lanes.Fine
open Real Finset
open SignedReflection.Targets (GRH)
set_option maxHeartbeats 1500000

def read (X k j : ℕ) := S+fetch X (k-j)
def sqRead (X k R j : ℕ) := if 2*j ≤ k then min (read X k (2*j)) R else R

def sweep (A F : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => sweep A F i l + A (i+l) * F (i+l+1)

def first (X k i j : ℕ) :=
  sweep prime (read X k) i (min 832 j-i) +
    if 832 < j then charge 64 X k 832 j else 0

def second (X k R i j : ℕ) :=
  sweep square (sqRead X k R) i (min 832 j-i)

variable {i j k R X : ℕ} {s : Finset ℕ}

theorem val_read (X k j : ℕ) :
    val (read X k j) = 1 + val (fetch X (k-j)) := by
  have h := positive
  unfold read val
  rw [Nat.cast_add,add_div,div_self h.ne']

theorem sweep_value (A F : ℕ → ℕ) (i l : ℕ) :
    units (sweep A F i l) =
      ∑ j ∈ Ioc i (i+l), val (A (j-1))*val (F j) := by
  induction l with
  | zero => simp [sweep,units]
  | succ l ih =>
    rw [←Nat.add_assoc,sum_Ioc_succ_top (Nat.le_add_right i l),Nat.add_sub_cancel,
      sweep,units_add,ih]
    congr 1
    unfold units val
    rw [Nat.cast_mul]
    ring

theorem charge_on (a : ℕ → ℝ) (A F : ℕ → ℕ)
    (hi : i ≤ j) (_hj : j ≤ 832)
    (hs : ∀ q ∈ s, q.Prime ∧ exp ((i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((j:ℝ)/64))
    (ha : ∀ u ∈ Ioc i j, ∀ t : Finset ℕ, (∀ q ∈ t, q.Prime ∧ shift 64 q = u) →
      (∑ q ∈ t, a q) ≤ val (A (u-1))) :
    (∑ q ∈ s, val (F (shift 64 q))*a q) ≤ units (sweep A F i (j-i)) := by
  have hf : ∀ q ∈ s, shift 64 q ∈ Ioc i j := by
    intro q hq
    obtain ⟨hp,h₁,h₂⟩ := hs q hq
    rw [mem_Ioc,←not_le,shift_le (by decide) hp.pos,shift_le (by decide) hp.pos,Nat.cast_ofNat]
    exact ⟨h₁.not_ge,h₂⟩
  rw [sweep_value, Nat.add_sub_of_le hi, ←sum_fiberwise_of_maps_to (g:=shift 64) hf]
  apply sum_le_sum
  intro u hu
  let t := s.filter fun q => shift 64 q = u
  have ht : ∀ q ∈ t, q.Prime ∧ shift 64 q = u := by
    intro q hq
    exact ⟨(hs q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (ha u hu t ht) (val_nonneg _))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun q hq => by rw [(ht q hq).2, mul_comm])

theorem early (hi : 96 ≤ i) (hij : i ≤ j) (hj : j ≤ 832)
    (hs : ∀ q ∈ s, q.Prime ∧ exp ((i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((j:ℝ)/64))
    (F : ℕ → ℕ) :
    (∑ q ∈ s, val (F (shift 64 q))/((q:ℝ)-1)) ≤ units (sweep prime F i (j-i)) := by
  simp_rw [div_eq_mul_one_div (val _)]
  apply charge_on _ _ _ hij hj hs
  intro u hu t ht
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
  exact (box (i:=u-1) (by omega) (by omega) t
    (by rw [Nat.sub_add_cancel (by omega)]; exact ht)).1

theorem sq_total (hi : 96 ≤ i) (hij : i ≤ min 832 j)
    (hs : ∀ q ∈ s, q.Prime ∧ exp ((i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((min 832 j:ℕ)/64)) :
    (∑ q ∈ s, val (sqRead X k R (shift 64 q))/((q:ℝ)*((q:ℝ)-1))) ≤
      units (second X k R i j) := by
  simp_rw [div_eq_mul_one_div (val _)]
  apply charge_on _ _ _ hij (min_le_left _ _) hs
  intro u hu t ht
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
  exact (box (i:=u-1) (by omega) (by omega) t
    (by rw [Nat.sub_add_cancel (by omega)]; exact ht)).2

theorem pr_total (G : GRH) (hi : 96 ≤ i) (hij : i ≤ min 832 j)
    (hs : ∀ q ∈ s, q.Prime ∧ exp ((i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((j:ℝ)/64))
    (hm : Monotone (fun l => val (read X k l))) :
    (∑ q ∈ s, val (read X k (shift 64 q))/((q:ℝ)-1)) ≤ units (first X k i j) := by
  unfold first
  split
  · rename_i hj
    rw [min_eq_left hj.le,units_add,←sum_filter_add_sum_filter_not s
      (fun p => (p:ℝ) ≤ exp ((↑(832:ℕ):ℝ)/64))]
    apply add_le_add
    · exact early hi (hij.trans (min_le_left _ _)) le_rfl (fun q hq => by
        obtain ⟨hp,he⟩ := mem_filter.mp hq
        exact ⟨(hs q hp).1,(hs q hp).2.1,he⟩) _
    · let T := s.filter fun p : ℕ => ¬(p:ℝ) ≤ exp ((↑(832:ℕ):ℝ)/64)
      have hf : ∀ q ∈ T, q.Prime ∧ exp ((↑(832:ℕ):ℝ)/↑(64:ℕ)) < (q:ℝ) ∧
          (q:ℝ) ≤ exp ((j:ℝ)/↑(64:ℕ)) := by
        intro q hq
        obtain ⟨hp,he⟩ := mem_filter.mp hq
        rw [show (↑(64:ℕ):ℝ) = 64 by norm_num]
        exact ⟨(hs q hp).1,lt_of_not_ge he,(hs q hp).2.2⟩
      have hh := marked_far G (by decide : 13*64 ≤ 832) (by decide)
        (by norm_num) hj T hf (fun l => val (read X k l)) (fun _ => val_nonneg _) hm
      apply hh.trans
      simp_rw [val_read,fetch_lane]
      exact (charge_cost _ _ _ _ _ hj.le).le
  · rename_i hj
    rw [min_eq_right (le_of_not_gt hj),add_zero]
    exact early hi (hij.trans (min_le_right _ _)) (by omega) hs _

#print axioms pr_total
#print axioms sq_total
end SpectralChen.Lanes.Fine
