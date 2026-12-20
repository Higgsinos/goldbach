import Second.Frames.BaseBlocks
import Second.Frames.MatrixSource

/-! The conductor of an induced product divides the product of its active
prime coordinates. A principal local factor contributes one to this
upper bound. -/
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section

def activeConductor (s : Finset ℕ) (ψ : LocalFamily s) : ℕ :=
  ∏ p : s,if ψ p=1 then 1 else p.val

theorem conductor_prod_dvd {m : ℕ} [NeZero m] {ι : Type*} (S : Finset ι)
    (χ : ι→DirichletCharacter ℂ m) (f : ι→ℕ) (hf : ∀ i∈S,(χ i).conductor∣f i) :
    (∏ i∈S,χ i).conductor∣∏ i∈S,f i := by
  induction S using Finset.induction_on with
  | empty => simp [conductor_one]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    refine (conductor_mul_dvd_lcm_conductor (χ i) (∏ j∈S,χ j)).trans (Nat.lcm_dvd ?_ ?_)
    · exact dvd_mul_of_dvd_left (hf i (mem_insert_self _ _)) _
    · exact dvd_mul_of_dvd_right (ih (fun j hj=>hf j (mem_insert_of_mem hj))) _

theorem activeConductor_pos {s : Finset ℕ} (hs : ∀ p∈s,p.Prime) (ψ : LocalFamily s) :
    0<activeConductor s ψ := by
  unfold activeConductor
  exact Nat.pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p _=>by
    split_ifs
    · decide
    · exact (hs p.val p.property).ne_zero)

theorem toCharacter_conductor_dvd {s : Finset ℕ} (hs : ∀ p∈s,p.Prime) (ψ : LocalFamily s) :
    (toCharacter s ψ).conductor∣activeConductor s ψ := by
  letI : NeZero (level s) := ⟨(level_pos hs).ne'⟩
  unfold toCharacter activeConductor
  apply conductor_prod_dvd
  intro p hp
  letI : NeZero p.val := ⟨(hs p.val p.property).ne_zero⟩
  change (changeLevel (show p.val∣level s from dvd_prod_of_mem (fun q=>q) p.property) (ψ p)).conductor∣_
  rw [conductor_changeLevel]
  by_cases h : ψ p=1
  · rw [ite_eq_left h,h]
    simp [conductor_one]
  · rw [ite_eq_right h]
    exact (ψ p).conductor_dvd_level

theorem toCharacter_conductor_le {s : Finset ℕ} (hs : ∀ p∈s,p.Prime) (ψ : LocalFamily s) :
    (toCharacter s ψ).conductor≤activeConductor s ψ :=
  Nat.le_of_dvd (activeConductor_pos hs ψ) (toCharacter_conductor_dvd hs ψ)

theorem activeConductor_dvd {s : Finset ℕ} (ψ : LocalFamily s) : activeConductor s ψ∣level s := by
  unfold activeConductor level
  rw [←prod_coe_sort s (fun p : ℕ=>p)]
  apply prod_dvd_prod_of_dvd
  intro p hp
  split_ifs <;> simp

theorem lift_conductor_dvd {k l : ℕ} [NeZero (k*l)] (ψ : DirichletCharacter ℂ k)
    (χ : DirichletCharacter ℂ l) (f : ℕ) (hf : ψ.conductor∣f) :
    (changeLevel (dvd_mul_right k l) ψ*changeLevel (dvd_mul_left l k) χ).conductor∣f*l := by
  refine (conductor_mul_dvd_lcm_conductor _ _).trans (Nat.lcm_dvd ?_ ?_)
  · rw [conductor_changeLevel]
    exact dvd_mul_of_dvd_left hf l
  · rw [conductor_changeLevel]
    exact dvd_mul_of_dvd_right χ.conductor_dvd_level f

end
end Second.Frames
