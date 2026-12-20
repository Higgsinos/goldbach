import Chen.Estimates.Early.ReciprocalMicroBand
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {p y l : ℕ} {s : Finset ℕ}
def variance (s : Finset ℕ) (y l i : ℕ) : ℝ :=
  feeAt l (y+i) * mass s y i - longPrice l (y+i)

lemma discrepancy (G : GRH) (hs : Above s y) (hy : 96 ≤ y) (l a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, variance s y l i ≤ if b ≤ 834-y then (0:ℝ) else (l:ℝ)*18000000 := by
  have low : ∀ a b, b ≤ 834-y → (∑ i ∈ Ico a b, variance s y l i) ≤ 0 := by
    intro a b hb
    apply sum_nonpos
    intro i hi
    have hi' := (mem_Ico.mp hi).2
    have hh : y+i < 834 := by omega
    simpa only [variance,feeAt,longPrice,ite_eq_left hh,Nat.cast_one,one_mul,sub_nonpos]
      using mass_bound hy hh hs
  have high : ∀ a b, 834-y ≤ a → a ≤ b →
      (∑ i ∈ Ico a b, variance s y l i) ≤ (l:ℝ)*18000000 := by
    intro a b ha hb
    have he : ∀ i ∈ Ico a b, variance s y l i = (l:ℝ)*(mass s y i-price (y+i)) := by
      intro i hi
      have := (mem_Ico.mp hi).1
      simp [variance,feeAt,longPrice,show ¬ y+i < 834 by omega,mul_sub]
    rw [sum_congr rfl he,←mul_sum,sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (tail_mass G hs (by omega) hb))
      (by positivity)
  split
  · exact low _ _ (by assumption)
  by_cases ha : 834-y ≤ a
  · exact high _ _ ha hab
  rw [←sum_Ico_consecutive _ (le_of_not_ge ha) (by omega : 834-y ≤ b)]
  exact add_le_of_nonpos_of_le (low _ _ le_rfl) (high _ _ le_rfl (by omega))

lemma mass_fiber (hs : Above s y) (hn : ∀ p ∈ s, bin p-y < n) (l : ℕ) (g : ℕ → ℝ) :
    (∑ p ∈ s, (E:ℝ)/p * feeAt l (bin p) * g (bin p-y)) =
      ∑ i ∈ range n, feeAt l (y+i) * mass s y i * g i := by
  rw [←sum_fiberwise_of_maps_to (t:=range n) (g:=fun p => bin p-y)
    (fun p hp => mem_range.mpr (hn p hp))]
  refine sum_congr rfl fun i _ => ?_
  rw [mass,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have he := (mem_filter.mp hp).2
  have hh := (group_spec hs hp).2
  rw [he,hh]
  ring

lemma weighted (G : GRH) (hs : Above s y) (hy : 96 ≤ y)
    (hn : ∀ p ∈ s, bin p-y < n) (l : ℕ) (f : ℕ → ℕ) (fz : f 0 = 0) (hk : k ≤ n) :
    (∑ p ∈ s, (E:ℝ)/p * feeAt l (bin p) * f (k-(bin p-y))) ≤
      ↑(∑ i ∈ range n, longPrice l (y+i) * f (k-i)) +
      (l:ℝ)*18000000*upcost f (k-(834-y)) := by
  have hh := variation_bound (d:=variance s y l) f fz
    (show 0 ≤ (l:ℝ)*18000000 by positivity)
    (fun a b hab _ => discrepancy G hs hy l a b hab) hk
  simp only [variance,sub_mul,sum_sub_distrib] at hh
  rw [mass_fiber hs hn l (fun i => f (k-i)),Nat.cast_sum,add_comm]
  simp only [Nat.cast_mul]
  exact sub_le_iff_le_add.mp hh
end SignedReflection.Reciprocal.Micro
