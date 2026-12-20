import Second.Flow.Transport
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

namespace Second.Flow

open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_index_list (L : List ι) (hL : L.Nodup) (f : ι→ℝ)
    (g : ℕ→ℝ) (hg : ∀ i (hi : i < L.length),g i=f L[i]) :
    (∑ i∈range L.length,g i)=∑ p∈L.toFinset,f p := by
  apply sum_bij (fun i hi => L[i]'(mem_range.mp hi))
  · intro i hi
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · intro i hi j hj h
    exact (List.getElem_inj hL).mp h
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
    exact ⟨i,mem_range.mpr hi,rfl⟩
  · intro i hi
    exact hg i (mem_range.mp hi)

/-- Coupling from terminal capacities on an arbitrary set of coordinates.
The supplied ordering is used only to identify the cumulative mass
intervals. -/
theorem transport_finset (A : Finset ι) (L : List ι) (hL : L.Nodup) (hA : L.toFinset=A)
    (f : ι→ℝ) (req : ι→ℕ) (slot : ℕ→ℕ) (g : ℕ→ℝ) (m : ℕ)
    (hf : ∀ p∈A,0 < f p) (hg : ∀ j,0 ≤ g j)
    (hsort : L.Pairwise (fun p q => req q ≤ req p)) (hslot : Antitone slot)
    (hmass : ∀ u, (∑ p∈A.filter (fun p => u ≤ req p),f p) ≤ ∑ j∈(range m).filter (fun j => u ≤ slot j),g j) :
    ∃ w : ι→ℕ→ℝ,
      (∀ p j,0 ≤ w p j) ∧
      (∀ p∈A, ∑ j∈range m,w p j=1) ∧
      (∀ p∉A,∀ j,w p j=0) ∧
      (∀ j < m,∑ p,f p*w p j ≤ g j) ∧
      (∀ p j, j < m → 0 < w p j → req p ≤ slot j) := by
  let F : ℕ→ℝ := fun i => if hi : i < L.length then f L[i] else 1
  let R : ℕ→ℕ := fun i => if hi : i < L.length then req L[i] else 0
  have hmem (i : ℕ) (hi : i < L.length) : L[i]∈A := by
    rw [←hA]; exact List.mem_toFinset.mpr (List.getElem_mem hi)
  have hf' : ∀ i,0 < F i := by
    intro i
    unfold F
    split <;> rename_i hi
    · exact hf _ (hmem i hi)
    · norm_num
  have hsort' : Antitone R := by
    intro i j hij
    unfold R
    by_cases h1 : j < L.length
    · have h0 : i < L.length := hij.trans_lt h1
      rw [dif_pos h1,dif_pos h0]
      rcases lt_or_eq_of_le hij with ht|rfl
      · exact List.pairwise_iff_getElem.mp hsort i j h0 h1 ht
      · rfl
    · rw [dif_neg h1]
      exact Nat.zero_le _
  have htail : ∀ u, (∑ i∈(range L.length).filter (fun i => u ≤ R i),F i) ≤ ∑ j∈(range m).filter (fun j => u ≤ slot j),g j := by
    intro u
    rw [sum_filter]
    have he := sum_index_list L hL (fun p => if u ≤ req p then f p else 0)
      (fun i => if u ≤ R i then F i else 0) (by intro i hi; simp [F,R,hi])
    rw [he,hA,←sum_filter]
    exact hmass u
  obtain ⟨w,hw,hrow,hcol,hshift⟩ := transport_amplitudes F g R slot L.length m hf' hg hsort' hslot htail
  let W := fun p j => if p∈A then w (L.idxOf p) j else 0
  have hidx : ∀ p∈A,L.idxOf p < L.length := by
    intro p hp
    exact List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (hA.symm ▸ hp))
  have hread : ∀ p (hp : p∈A), L[L.idxOf p]'(hidx p hp)=p := by
    intro p hp
    exact List.idxOf_get (hidx p hp)
  refine ⟨W,?_,?_,?_,?_,?_⟩
  · intro p j
    unfold W; split
    · exact hw _ _
    · exact le_rfl
  · intro p hp
    simpa [W,hp] using hrow _ (hidx p hp)
  · intro p hp j
    simp [W,hp]
  · intro j hj
    have he : (∑ p,f p*W p j)=∑ i∈range L.length,F i*w i j := by
      have hsplit : (∑ p,f p*W p j)=∑ p∈A,f p*W p j := by
        rw [←sum_subset (s₁:=A) (s₂:=univ) (subset_univ _) (fun p _ hp => by simp [W,hp])]
      rw [hsplit,←hA]
      symm
      apply sum_index_list L hL
      intro i hi
      have hp := hmem i hi
      unfold F W
      rw [dif_pos hi,if_pos hp]
      have hn : L.idxOf L[i]=i := by
        apply (List.getElem_inj hL).mp
        exact hread _ hp
      rw [hn]
    rw [he]
    exact hcol j hj
  · intro p j hj hp
    have hpA : p∈A := by
      by_contra! h
      simp [W,h] at hp
    have hh := hshift (L.idxOf p) (hidx p hpA) j hj (by simpa [W,hpA] using hp)
    simpa [R,hidx p hpA,hread p hpA] using hh

end
end Second.Flow
