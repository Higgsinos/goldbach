import Second.Frames.MiddleTriple
import Second.Frames.MiddleInteger

/-! Three positive radical factors are transported injectively to the
integer prefix arrays. The optional omission of 7 is used only if 7 is
an actual divisor of the even target. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def middleRange (omit7 : Bool) (U : ℕ) :=
  (Icc 1 U).filter (fun n=>eligibleInteger n ∧ (omit7=true→¬7∣n))

theorem label_phiWeight {K N U : ℕ} {d : Finset ℕ} (h3 : 3∣K) (h5 : 5∣K) (hd : d∈labels K N U) :
    phiWeight d=(level d).totient/(colDen (level d):ℝ) := by
  unfold phiWeight
  rw [level_colDen hd]
  ring

theorem middleRange_level {K N U : ℕ} {omit7 : Bool} (h3 : 3∣K) (h5 : 5∣K)
    (h7 : omit7=true→7∣K*N) {d : Finset ℕ} (hd : d∈labels K N U) : level d∈middleRange omit7 U := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨label_level_pos hd,label_level_le hd⟩,label_eligibleInteger h3 h5 hd,?_⟩
  intro he hdiv
  have hp : 7∈d := by
    rw [←Nat.primeFactors_prod (fun p hp=>(prime_mem_label hd hp).1)]
    exact Nat.mem_primeFactors.mpr ⟨by decide,hdiv,(label_level_pos hd).ne'⟩
  exact (prime_mem_label hd hp).2.2.1 (h7 he)

theorem middleRange_level_restrict {K N U g : ℕ} {omit7 : Bool} (h3 : 3∣K) (h5 : 5∣K)
    (h7 : omit7=true→7∣K*N) (hg : 0< g) {d : Finset ℕ}
    (hd : d∈(labels K N U).filter (fun d=>g*level d≤ U)) : level d∈middleRange omit7 (U/g) := by
  obtain ⟨hd,hcap⟩:=mem_filter.mp hd
  obtain ⟨hmem,he⟩:=mem_filter.mp (middleRange_level h3 h5 h7 hd)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨label_level_pos hd,(Nat.le_div_iff_mul_le hg).mpr (by simpa [mul_comm] using hcap)⟩,he⟩

def intPhiWeight (n : ℕ) : ℝ := (n.totient:ℝ)/(colDen n:ℝ)

theorem intPhiWeight_nonneg (n : ℕ) : 0≤ intPhiWeight n := by unfold intPhiWeight; positivity

theorem triple_integer_bound {K N U : ℕ} {omit7 : Bool} (h3 : 3∣K) (h5 : 5∣K)
    (h7 : omit7=true→7∣K*N) (F : ℕ→ℝ) (hf : ∀ n,0≤ F n) :
    (∑ g∈labels K N U,∑ j∈(labels K N U).filter (fun j=>level g*level j≤ U),
      ∑ k∈(labels K N U).filter (fun k=>level g*level k≤ U),phiWeight g*phiWeight j*phiWeight k*F (level g*level j*level k))≤
    ∑ g∈middleRange omit7 U,∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),
      intPhiWeight g*intPhiWeight j*intPhiWeight k*F (g*j*k) := by
  let J:=labels K N U
  have h1 : J.image level⊆middleRange omit7 U := by
    intro n hn
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hn
    exact middleRange_level h3 h5 h7 hd
  have h2 (g : ℕ) (hg : 0< g) : (J.filter (fun d=>g*level d≤ U)).image level⊆middleRange omit7 (U/g) := by
    intro n hn
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hn
    exact middleRange_level_restrict h3 h5 h7 hg hd
  refine sum_le_sum_of_injOn level labels_level_injective h1 ?_ ?_
  · intro g hg
    have hg0:=label_level_pos hg
    rw [label_phiWeight h3 h5 hg]
    refine sum_le_sum_of_injOn level (labels_level_injective.mono (filter_subset _ _)) (h2 (level g) hg0) ?_ ?_
    · intro j hj
      rw [label_phiWeight h3 h5 (mem_filter.mp hj).1]
      refine sum_le_sum_of_injOn level (labels_level_injective.mono (filter_subset _ _)) (h2 (level g) hg0) ?_ ?_
      · intro k hk
        rw [label_phiWeight h3 h5 (mem_filter.mp hk).1]
        rfl
      · intro k hk _
        unfold intPhiWeight
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) (hf _)
    · intro j hj _
      apply sum_nonneg
      intro k hk
      exact mul_nonneg (mul_nonneg (mul_nonneg (intPhiWeight_nonneg _) (intPhiWeight_nonneg _)) (intPhiWeight_nonneg _)) (hf _)
  · intro g hg _
    apply sum_nonneg
    intro j hj
    apply sum_nonneg
    intro k hk
    exact mul_nonneg (mul_nonneg (mul_nonneg (intPhiWeight_nonneg _) (intPhiWeight_nonneg _)) (intPhiWeight_nonneg _)) (hf _)

end
end Second.Frames

