import Second.Early.LowUnitBlocks
import Chen.Estimates.Early.ReciprocalMicroGeometry

/-! The signed tensor contraction is evaluated on the actual reciprocal
prime vector in a logarithmic bin. Only after summing all frequency
blocks is the positive coordinatewise arithmetic certificate read. -/
namespace Second.Early
noncomputable section
open Finset Real SignedReflection.Reciprocal.Micro
open scoped Classical

set_option maxHeartbeats 2000000

theorem unit105_of_prime_class {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : unit105 (cls p) := by
  have h (q : ℕ) (hq : q.Prime) (hq7 : q ≤ 7) : p%q ≠ 0 := by
    intro hq0
    have hd := Nat.dvd_of_mod_eq_zero hq0
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    omega
  unfold unit105 cls
  rw [Nat.mod_mod_of_dvd p (by decide : 3∣105),Nat.mod_mod_of_dvd p (by decide : 5∣105),Nat.mod_mod_of_dvd p (by decide : 7∣105)]
  exact ⟨h 3 (by decide) (by decide),h 5 (by decide) (by decide),h 7 (by decide) (by decide)⟩

def lowBinSpectralMass (t i : ℕ) : ℝ :=
  ∑ j ∈ range 105,(lane (box i) j:ℝ)*unitResponse105 t j

theorem lowBinSpectralMass_le {t i : ℕ} (hi : 256 ≤ i) (ht : i < 834) :
    lowBinSpectralMass t i ≤ (masked t i:ℝ) := by
  unfold lowBinSpectralMass
  rw [masked_eq hi ht,Nat.cast_sum]
  apply sum_le_sum
  intro j hj
  unfold unitResponse105
  split
  · rename_i hu
    by_cases h : pass t j=true
    · have hread := tensorResponse105_read (t:=t) hu
      rw [show test t j=1 by exact if_pos h] at hread
      simp [h,hread]
    · have hf : pass t j=false := Bool.eq_false_iff.mpr h
      have hcan := tensorCancellation105 hu hf
      have hz : tensorResponse105 t j=0 := by linarith only [hcan.1]
      simp [hz,hf]
  · simp only [mul_zero]
    split <;> simp

theorem lowSpectral_mass_bound {t i : ℕ} (hi : 256 ≤ i) (ht : i < 834) (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime ∧ exp (i/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((i:ℝ)+1)/64)) :
    (∑ p ∈ s,1/(p:ℝ)*unitResponse105 t (cls p)) ≤ (masked t i:ℝ)/10000000000 := by
  rw [←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls) (fun p _=>mem_range.mpr (Nat.mod_lt p (by decide : 0 < 105)))]
  have hbound (j : ℕ) (hj : j ∈ range 105) :
      (∑ p ∈ s.filter (fun p=>cls p=j),1/(p:ℝ)*unitResponse105 t (cls p)) ≤ 
        (lane (box i) j:ℝ)/10000000000*unitResponse105 t j := by
    have hh : (∑ p ∈ s.filter (fun p=>cls p=j),1/(p:ℝ)*unitResponse105 t (cls p))=
        (∑ p ∈ s.filter (fun p=>cls p=j),1/(p:ℝ))*unitResponse105 t j := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    rw [hh]
    apply mul_le_mul_of_nonneg_right _ (unitResponse105_bounds t j).1
    apply box_band (by omega : 96 ≤ i) ht j
    intro p hp
    obtain ⟨hp,hj'⟩:=mem_filter.mp hp
    exact ⟨(hs p hp).1,hj',(hs p hp).2⟩
  refine (sum_le_sum hbound).trans ?_
  have he : (∑ j ∈ range 105,(lane (box i) j:ℝ)/10000000000*unitResponse105 t j)=lowBinSpectralMass t i/10000000000 := by
    unfold lowBinSpectralMass
    rw [sum_div]
    apply sum_congr rfl
    intro j hj
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (lowBinSpectralMass_le (t:=t) hi ht) (by norm_num)

end
end Second.Early





