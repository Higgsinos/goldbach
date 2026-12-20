import Second.Frames.TraceCancellation
import Second.Frames.CompactHarmonicNorm

/-! Column deletion and the exact finite normalization in the middle
interval. The removal is charged only through the actual prime divisors. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows

variable {K N U p : ℕ}

theorem labels_mul_prime (hp : p.Prime) :
    labels K (N*p) U=(labels K N U).filter (fun d=>p∉d) := by
  ext d
  simp only [labels,mem_filter,mem_powerset,eligible,subset_iff,mem_filter,mem_range]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨⟨fun q hq=>?_,h2⟩,?_⟩
    · obtain ⟨hh,hpr,h3,hnd⟩:=h1 hq
      exact ⟨hh,hpr,h3,fun h=>hnd (show q∣K*(N*p) by rw [←Nat.mul_assoc]; exact dvd_mul_of_dvd_left h p)⟩
    · intro h
      exact (h1 h).2.2.2 (dvd_mul_of_dvd_right (dvd_mul_left p N) K)
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨fun q hq=>?_,h2⟩
    obtain ⟨hh,hpr,hq3,hnd⟩:=h1 hq
    refine ⟨hh,hpr,hq3,?_⟩
    intro h
    rw [←Nat.mul_assoc,hpr.dvd_mul] at h
    exact h.elim hnd (fun hd=>h3 ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hd ▸ hq))

theorem column_remove_prime (hp : p.Prime) (h3 : 3≤ p) :
    columnMass (labels K N U) colH * vlocal p≤ columnMass (labels K (N*p) U) colH := by
  have h:=column_loss_one K N U p h3
  have hs:=sum_filter_add_sum_filter_not (labels K N U) (fun d=>p∈d) (fun d=>(colH d)^2)
  rw [labels_mul_prime hp]
  unfold columnMass vlocal at ⊢
  rw [mul_sub,mul_one,mul_one_div]
  unfold columnMass at h
  linarith only [h,hs]

def removedProduct (P : Finset ℕ) : ℝ := ∏ p∈P,vlocal p

theorem removedProduct_nonneg {P : Finset ℕ} (hP : ∀ p∈P,3≤ p) : 0≤ removedProduct P := by
  unfold removedProduct
  apply prod_nonneg
  intro p hp
  have hh : (3:ℝ)≤ p := by exact_mod_cast hP p hp
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))

theorem column_remove_product (P : Finset ℕ) (hP : ∀ p∈P,p.Prime ∧ 3≤ p) (N : ℕ) :
    columnMass (labels K N U) colH * removedProduct P≤ columnMass (labels K (N*∏ p∈P,p) U) colH := by
  induction P using Finset.induction_on generalizing N with
  | empty => simp [removedProduct]
  | @insert p P hp ih =>
    have hh:=hP p (mem_insert_self _ _)
    have hi := ih (fun q hq=>hP q (mem_insert_of_mem hq)) (N*p)
    unfold removedProduct at hi ⊢
    rw [prod_insert hp,prod_insert hp,←mul_assoc,←Nat.mul_assoc]
    exact (mul_le_mul_of_nonneg_right (column_remove_prime (K:=K) (N:=N) (U:=U) hh.1 hh.2)
      (removedProduct_nonneg fun q hq=>(hP q (mem_insert_of_mem hq)).2)).trans hi

end
end Second.Frames



