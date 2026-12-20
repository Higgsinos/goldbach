import Second.Frames.MiddleInteger

/-! Trace from the checked integer prefix. Every contributing integer
maps to its genuine squarefree column, with precisely the inverse column
weight. Ineligible integer entries carry zero trace. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem eligibleInteger_label {n U : ℕ} (hn : eligibleInteger n) (hU : n≤U) :
    n.primeFactors∈labels 15 1 U := by
  unfold labels
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
  · intro p hp
    obtain ⟨hpr,hd,_⟩:=Nat.mem_primeFactors.mp hp
    have hp30 := hn.2.2.of_dvd_left hd
    have hnd := hpr.coprime_iff_not_dvd.mp hp30
    have h2 := hpr.two_le
    have h3 : 3≤p := by
      by_contra! h
      have he:p=2:=by omega
      exact hnd (he ▸ (by decide : 2∣30))
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hn.1 hd).trans hU)),hpr,h3,?_⟩
    intro h
    exact hnd (h.trans (by decide : 15*1∣30))
  · rwa [Nat.prod_primeFactors_of_squarefree hn.2.1]

theorem trace_prefix_lower (U : ℕ) : (∑ n∈Icc 1 U,(traceInt n:ℝ)/middleScale)≤
    columnMass (labels 15 1 U) colH := by
  let S := (Icc 1 U).filter eligibleInteger
  have he : (∑ n∈Icc 1 U,(traceInt n:ℝ)/middleScale)=∑ n∈S,(traceInt n:ℝ)/middleScale := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hns
    have h : ¬eligibleInteger n := by intro hp; exact hns (mem_filter.mpr ⟨hn,hp⟩)
    simp [traceInt,h]
  rw [he]
  have hs : S.image Nat.primeFactors⊆labels 15 1 U := by
    intro d hd
    obtain ⟨n,hn,rfl⟩:=mem_image.mp hd
    exact eligibleInteger_label (mem_filter.mp hn).2 (mem_Icc.mp (mem_filter.mp hn).1).2
  have hinj : Set.InjOn Nat.primeFactors ↑S := by
    intro n hn m hm h
    have h1:=Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2.2.1
    have h2:=Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2.2.1
    rw [h] at h1
    exact h1.symm.trans h2
  apply sum_le_sum_of_injOn Nat.primeFactors hinj hs
  · intro n hn
    have hE:=(mem_filter.mp hn).2
    have hl:=eligibleInteger_label hE (mem_Icc.mp (mem_filter.mp hn).1).2
    have he : level n.primeFactors=n := Nat.prod_primeFactors_of_squarefree hE.2.1
    rw [←labelWeight,level_colDen hl,he]
    exact traceInt_lower hE
  · intro d hd _
    exact sq_nonneg _

end
end Second.Frames

