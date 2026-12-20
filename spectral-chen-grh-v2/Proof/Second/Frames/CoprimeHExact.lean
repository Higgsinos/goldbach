import Second.Frames.CoprimeHarmonic
import Conjectures.Goldbach.GmDirichletZeroCount

/-! Exact harmonic removal of a prime from a finite coprime sample,
and the harmonic asymptotic with a directed real endpoint. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem coprimeH_remove (P : Finset ℕ) (U p : ℕ) (hp : p.Prime) (hnot : p∉P)
    (hP : ∀ q∈P,q.Prime) :
    coprimeH (insert p P) U=coprimeH P U-(1/(p:ℝ))*coprimeH P (U/p) := by
  let T:=coprimeRange P U
  let S:=T.filter (fun n=>p∣n)
  let A:=coprimeRange P (U/p)
  let F (n : ℕ):=p*n
  have hmap : A.image F=S := by
    ext n
    constructor
    · intro hn
      obtain ⟨m,hm,rfl⟩:=mem_image.mp hn
      obtain ⟨hmem,hcop⟩:=mem_filter.mp hm
      obtain ⟨hm1,hm2⟩:=mem_Icc.mp hmem
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact Nat.mul_pos hp.pos hm1,?_⟩,?_⟩,?_⟩
      · dsimp [F]
        exact Nat.mul_comm p m ▸ (Nat.le_div_iff_mul_le hp.pos).mp hm2
      · intro q hq hdiv
        have hq' := hP q hq
        obtain h|h:= hq'.dvd_mul.mp hdiv
        · exact hnot ((Nat.prime_dvd_prime_iff_eq hq' hp).mp h ▸ hq)
        · exact hcop q hq h
      · dsimp [F]; exact dvd_mul_right p m
    · intro hn
      obtain ⟨hn',hd⟩:=mem_filter.mp hn
      obtain ⟨hn'',hc⟩:=mem_filter.mp hn'
      obtain ⟨hn1,hn2⟩:=mem_Icc.mp hn''
      obtain ⟨m,rfl⟩:=hd
      have hm1 : 1≤m := by
        by_contra! h
        have e : m=0 := by omega
        rw [e,Nat.mul_zero] at hn1
        omega
      refine mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1,?_⟩,?_⟩,rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hn2)
      · intro q hq hd
        exact hc q hq (dvd_mul_of_dvd_right hd p)
  have hinj : Set.InjOn F ↑A := by
    intro x hx y hy h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hmass : (∑ n∈S,1/(n:ℝ))=(1/(p:ℝ))*coprimeH P (U/p) := by
    rw [←hmap,sum_image hinj]
    change _=(1/(p:ℝ))*(∑ m∈A,1/(m:ℝ))
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    dsimp [F]
    push_cast
    simp [one_div, mul_inv_rev, mul_comm]
  have hremain : coprimeRange (insert p P) U=T.filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [T,coprimeRange,mem_filter,mem_insert]
    constructor
    · rintro ⟨hn,hall⟩
      exact ⟨⟨hn,fun q hq=>hall q (Or.inr hq)⟩,hall p (Or.inl rfl)⟩
    · rintro ⟨⟨hn,hall⟩,hp⟩
      exact ⟨hn,fun q hq=>hq.elim (fun he=>he.symm ▸ hp) (hall q)⟩
  have hsplit := sum_filter_add_sum_filter_not T (fun n=>p∣n) (fun n=>1/(n:ℝ))
  change (∑ n∈S,1/(n:ℝ)) + (∑ n∈T.filter (fun n=>¬p∣n),1/(n:ℝ))=coprimeH P U at hsplit
  unfold coprimeH at ⊢
  rw [hremain]
  change _=coprimeH P U-(1/(p:ℝ))*coprimeH P (U/p)
  linarith only [hsplit,hmass]

theorem coprimeH_union (P R : Finset ℕ) (hdis : Disjoint P R) (hR : ∀ p∈R,2≤p)
    (U : ℕ) (s : ℝ) (hs : densityProduct P*s≤coprimeH P U) :
    densityProduct (P∪R)*s≤coprimeH (P∪R) U := by
  induction R using Finset.induction_on with
  | empty => simpa using hs
  | @insert r R hr ih =>
    have hnp : r∉P∪R := by
      have hh := disjoint_left.mp hdis
      simp only [mem_union,not_or]
      exact ⟨fun h=>hh h (mem_insert_self _ _),hr⟩
    have hnn : 0≤1-1/(r:ℝ) := by
      have h : (2:ℝ)≤r := by exact_mod_cast hR r (mem_insert_self _ _)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have h := ih (by exact hdis.mono_right (subset_insert _ _)) (fun q hq=>hR q (mem_insert_of_mem hq))
    rw [union_insert,densityProduct,prod_insert hnp,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hnn).trans (coprimeH_drop_prime (P∪R) U r (by
      have hh:=hR r (mem_insert_self _ _); omega))

theorem coprimeH_extend {P Q : Finset ℕ} (hPQ : P⊆Q) (hQ : ∀ p∈Q,2≤p)
    (U : ℕ) (s : ℝ) (hs : densityProduct P*s≤coprimeH P U) :
    densityProduct Q*s≤coprimeH Q U := by
  simpa [union_sdiff_of_subset hPQ] using
    (coprimeH_union P (Q\P) (by exact disjoint_left.mpr (fun _ h hp=> (mem_sdiff.mp hp).2 h)) (fun q hq=>hQ q (mem_sdiff.mp hq).1) U s hs)

end
end Second.Frames


