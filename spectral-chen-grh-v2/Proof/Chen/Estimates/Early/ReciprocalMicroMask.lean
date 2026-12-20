import Chen.Estimates.Early.ReciprocalMicroBoxes
import Chen.Estimates.Early.ReciprocalMicroPack
import Chen.Estimates.Early.ReciprocalMicroScore
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
set_option maxRecDepth 32768

def raw (i : ℕ) := box i % (chunk-1)
def token (t i : ℕ) := if pass t (104-i) then 1 else 0
def mark (t : ℕ) := vec chunk (token t) 105
def masked (t i : ℕ) := lane (box i * mark t) 104

def massOK (i : ℕ) := decide
  (raw i = vec 1 (lane (box i)) 105 ∧ box i < chunk^105 ∧
    (256 ≤ i → raw i * 105 < chunk))

set_option maxHeartbeats 30000000 in
theorem masses : ∀ j : Fin 738, massOK (96+j.val) = true := by decide +kernel

lemma mass_spec (hi : 96 ≤ i) (ht : i < 834) :
    raw i = vec 1 (lane (box i)) 105 ∧ box i < chunk^105 ∧
    (256 ≤ i → raw i * 105 < chunk) := by
  have h := masses ⟨i-96,by omega⟩
  change massOK (96+(i-96)) = true at h
  rw [Nat.add_sub_cancel' hi,massOK,decide_eq_true_eq] at h
  exact h

lemma raw_eq (hi : 96 ≤ i) (ht : i < 834) : raw i = ∑ j ∈ range 105, lane (box i) j := by
  rw [(mass_spec hi ht).1,vec_one]

lemma masked_eq (hi : 256 ≤ i) (ht : i < 834) : masked t i =
    ∑ j ∈ range 105, if pass t j then lane (box i) j else 0 := by
  obtain ⟨hv,hb,hm⟩ := mass_spec (by omega : 96 ≤ i) ht
  have hp : vec 1 (token t) 105 ≤ 105 := by
    rw [vec_one]
    exact (sum_le_sum (s:=range 105) (g:=fun _ => 1) (fun j _ => by unfold token; split <;> simp)).trans (by simp)
  have h := vec_prod (B:=chunk) (by unfold chunk; positivity) (lane (box i)) (token t)
    105 105 104 (by rw [←hv]; exact (Nat.mul_le_mul_left _ hp).trans_lt (hm hi))
  have hr : vec chunk (lane (box i)) 105 = box i := (vec_read chunk _ _).trans (Nat.mod_eq_of_lt hb)
  rw [hr] at h
  refine h.trans ?_
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [sum_eq_single_of_mem (104-j) (by simp;omega)]
  · have he : j+(104-j)=104 := by omega
    simp [he,token,show 104-(104-j)=j by omega]
  · intro l _ hl
    rw [if_neg (by omega)]

open Real

lemma raw_bound (hi : 96 ≤ i) (ht : i < 834) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (i/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((i:ℝ)+1)/64)) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (raw i:ℝ)/10000000000 := by
  rw [raw_eq hi ht,Nat.cast_sum,sum_div,←sum_fiberwise_of_maps_to (t:=range 105)
    (g:=cls) (fun p _ => mem_range.mpr (Nat.mod_lt p (by decide : 0 < 105)))]
  refine sum_le_sum fun j _ => box_band hi ht j _ ?_
  intro p hp
  obtain ⟨hp,hj⟩ := mem_filter.mp hp
  exact ⟨(hs p hp).1,hj,(hs p hp).2⟩

lemma masked_bound (hi : 256 ≤ i) (ht : i < 834) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ pass t (cls p) ∧ exp (i/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((i:ℝ)+1)/64)) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (masked t i:ℝ)/10000000000 := by
  rw [masked_eq hi ht,Nat.cast_sum,sum_div,←sum_fiberwise_of_maps_to (t:=range 105)
    (g:=cls) (fun p _ => mem_range.mpr (Nat.mod_lt p (by decide : 0 < 105)))]
  refine sum_le_sum fun j _ => ?_
  split
  · refine box_band (by omega : 96 ≤ i) ht j _ ?_
    intro p hp
    obtain ⟨hp,hj⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1,hj,(hs p hp).2.2⟩
  · rename_i hn
    have he : s.filter (fun p => cls p = j) = ∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨hp,rfl⟩
      exact hn (hs p hp).2.1
    simp [he]
end SignedReflection.Reciprocal.Micro
