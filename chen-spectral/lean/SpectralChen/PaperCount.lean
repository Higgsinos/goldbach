import SpectralChen.Chen

/-!
# Counts indexed by the prime summand

Reflection exchanges the index m used in the formal count and the
prime p used in the paper. A repeated factor contributes one point.
-/

noncomputable section
open SpectralChen Finset
open scoped Classical
namespace SpectralChen.PaperCount

def paper (N : ℕ) (A : ℕ → Prop) : ℕ :=
  ((range N).filter (fun p => p.Prime ∧ 2 ≤ N-p ∧ A (N-p))).card

theorem change_index (N : ℕ) (A : ℕ → Prop) (hA : ∀ m, A m → 2 ≤ m) :
    paper N A = ((range N).filter (fun m => A m ∧ (N-m).Prime)).card := by
  refine card_bij (fun p _ => N-p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h,hp,_,ha⟩ := mem_filter.mp hp
    have hl := mem_range.mp h
    have hv := hp.pos
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),ha,by rwa [Nat.sub_sub_self hl.le]⟩
  · intro a ha b hb hab
    have h₁ := mem_range.mp (mem_filter.mp ha).1
    have h₂ := mem_range.mp (mem_filter.mp hb).1
    omega
  · intro m hm
    obtain ⟨h,ha,hp⟩ := mem_filter.mp hm
    have h₁ := hA m ha
    have h₂ := mem_range.mp h
    refine ⟨N-m,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,?_⟩,Nat.sub_sub_self h₂.le⟩
    rwa [Nat.sub_sub_self h₂.le,and_iff_right h₁]

theorem first (N : ℕ) : paper N (fun m => m.primeFactorsList.length = 1) = R₁ N := by
  rw [change_index _ _ (fun _ h => (prime_iff_length.mpr h).two_le),R₁]
  congr 1
  ext m
  simp only [mem_filter,prime_iff_length]

theorem semipos (m : ℕ) (h : m.primeFactorsList.length = 2) : 2 ≤ m := by
  obtain ⟨q,r,hq,hr,rfl⟩ := semiprime_iff_length.mpr h
  exact hq.two_le.trans (Nat.le_mul_of_pos_right _ hr.pos)

theorem second (N : ℕ) : paper N (fun m => m.primeFactorsList.length = 2) = R₂ N := by
  rw [change_index _ _ semipos,R₂]
  congr 1
  ext m
  simp only [mem_filter]

def outside (N m : ℕ) :=
  (m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2) ∧
    ¬ (N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)

theorem out (N : ℕ) : paper N (outside N) = ROut N := by
  have hA (m : ℕ) (h : outside N m) : 2 ≤ m :=
    h.1.elim (fun ha => (prime_iff_length.mpr ha).two_le) (semipos m)
  rw [change_index N _ hA,ROut,validRows]
  congr 1
  ext m
  have hP : Partner m ↔ m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2 := by
    rw [Partner,semiprime_iff_length,prime_iff_length]
  rw [mem_filter,mem_filter,Finset.mem_sdiff,mem_range,mem_center,hP,outside]
  tauto

/-- The inequality in Section 1 with the prime as the summation index. -/
theorem paper_statement :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (paper N (outside N) : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) ≤
        (paper N (fun m => m.primeFactorsList.length = 1) : ℝ) +
        paper N (fun m => m.primeFactorsList.length = 2) := by
  obtain ⟨M,h⟩ := quantitative
  refine ⟨M,fun N hN he => ?_⟩
  rw [first,second,out]
  exact (h N hN he).le

end SpectralChen.PaperCount
