import SpectralChen.Clocks.GlobalLaneSplit

/-! Terminal domination of the actual prime masses. Every tail is
compared at the same integral shift as the directed computation. -/
noncomputable section
namespace SpectralChen.Lanes
open SignedReflection.Targets
open SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra grid_bound)
open Real Finset

variable {K i j u r : ℕ} {Z : ℝ}

theorem aux_tail (K u i : ℕ) :
    tail u (planAux K i) =
      val (∑ k ∈ Ioc (max (firstBin K) (u-1)) (firstBin K+i), tick K k) := by
  induction i with
  | zero =>
    rw [Ioc_eq_empty_of_le (by omega : firstBin K+0 ≤ max (firstBin K) (u-1))]
    simp [planAux,tail,val]
  | succ i ih =>
    simp only [planAux,tail,ih]
    by_cases hh : u ≤ firstBin K + (i+1)
    · rw [ite_eq_left hh,←Nat.add_assoc,
        sum_Ioc_succ_top (by omega : max (firstBin K) (u-1) ≤ firstBin K+i)]
      unfold val
      rw [Nat.cast_add,add_div,add_comm]
    · rw [ite_eq_right hh,zero_add,Ioc_eq_empty_of_le
        (by omega : firstBin K+i ≤ max (firstBin K) (u-1)),Ioc_eq_empty_of_le
        (by omega : firstBin K+(i+1) ≤ max (firstBin K) (u-1))]

theorem plan_tail (hr : firstBin K ≤ r) (hu : u ≤ r) :
    tail u (plan K r) =
      val ((∑ k ∈ Ioc (max (firstBin K) (u-1)) r, tick K k)+extra K r) := by
  rw [plan,tail,ite_eq_left hu,aux_tail,lengthTo,Nat.add_sub_of_le hr]
  unfold val
  rw [Nat.cast_add,add_div,add_comm]

theorem real_tail {L : List ℕ} (hd : L.Nodup) (K u : ℕ) :
    tail u (charges (shift K) L) =
      ∑ p ∈ L.toFinset.filter (fun p => u ≤ shift K p), 1/((p:ℝ)-2) := by
  rw [sum_filter,List.sum_toFinset _ hd]
  clear hd
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [charges,List.map_cons,tail,List.sum_cons] at *
    exact congrArg ((if u ≤ shift K p then mass p else 0) + ·) ih

theorem transport_mass_base (G : GRH) (hK : K ∣ 32) (hk : 0 < K)
    (hz : 4.875 ≤ Z) (he : Z = (r:ℝ)/K) (hr : firstBin K ≤ r) (u : ℕ) :
    tail u (charges (shift K) (outerList Z)) ≤ tail u (plan K r) := by
  have htop : ∀ p ∈ outerList Z, shift K p ≤ r := by
    intro p hp
    obtain ⟨hp,-,ht⟩ := (mem_outer_base hz).mp hp
    rw [he] at ht
    exact (shift_le hk hp.pos).mpr ht
  rw [real_tail (outer_nodup _)]
  by_cases hu : u ≤ r
  · rw [plan_tail hr hu]
    let i := max (firstBin K) (u-1)
    have hi : firstBin K ≤ i := le_max_left _ _
    have hil : i ≤ r := by unfold i; omega
    have hh : ∀ p ∈ (outerList Z).toFinset.filter (fun p => u ≤ shift K p),
        Nat.Prime p ∧ exp (153/32) < (p:ℝ) ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp (r/K) := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨hp,hl,ht⟩ := (mem_outer_base hz).mp (List.mem_toFinset.mp hp)
      rw [he] at ht
      have h₁ := first_lt hk hp hl
      have h₂ : i < shift K p := by unfold i; omega
      rw [←not_le,shift_le hk hp.pos,not_le] at h₂
      exact ⟨hp,hl,h₂,ht⟩
    have hf := grid_bound G hK hk hi hil _ hh
    simpa only [val,S,Nat.cast_pow,Nat.cast_ofNat] using hf
  have hz' : ((outerList Z).toFinset.filter (fun p => u ≤ shift K p)) = ∅ := by
    apply filter_false_of_mem
    intro p hp
    have h := htop p (List.mem_toFinset.mp hp)
    omega
  rw [hz',sum_empty]
  apply tail_nonnegative
  intro x hx
  rw [plan,List.mem_cons] at hx
  rcases hx with rfl|hx
  · exact val_nonneg _
  suffices hh : ∀ n : ℕ, ∀ y ∈ planAux K n, 0 ≤ y.2 by exact hh _ _ hx
  intro n
  induction n with
  | zero => simp [planAux]
  | succ n ih =>
    intro y hy
    simp only [planAux,List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact val_nonneg _
    · exact ih _ hy

theorem transport_mass (G : GRH) (hK : K ∣ 32) (hk : 0 < K)
    (hz : 9.875 ≤ Z) (he : Z = (r:ℝ)/K) (hr : firstBin K ≤ r) (u : ℕ) :
    tail u (charges (shift K) (outerList Z)) ≤ tail u (plan K r) :=
  transport_mass_base G hK hk (by linarith) he hr u

#print axioms transport_mass_base
#print axioms transport_mass
end SpectralChen.Lanes
