import SpectralChen.Reflection.GlobalOrderedTicks
import Second.Flow.AtomCore

namespace Second.Flow.Atoms

open Finset Real
open SpectralChen.Intervals.Rows.Ordered.Ticks (scale charge charge_bound step_exp)
noncomputable section

lemma atomCharge_bound {m : ℕ} (hm : 3 ≤ m) :
    ((m:ℝ)-1)/((m:ℝ)-2) ≤ (atomCharge m:ℝ)/scale := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_left (charge_bound hm) (show 0 ≤ (m:ℝ)-1 by linarith)
  change _ ≤ (((m-1)*charge m:ℕ):ℝ)/scale
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  convert h using 1 <;> ring

lemma atomTest_sound {n m s w k : ℕ} (hn : 3 ≤ n) (ho : m%2=1) (hm : m=n+2*k)
    (he : atomTest n m s w k=true) (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime ∧ n < p ∧ p ≤ m) :
    (∑ p ∈ A, ((p:ℝ)-1)/((p:ℝ)-2)) ≤ (s:ℝ)/scale := by
  induction k generalizing m s w A with
  | zero =>
    have h : A=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by have := hA p hp; omega)
    rw [h,sum_empty]
    positivity
  | succ k ih =>
    have hprev : ∀ p ∈ A.erase m, p.Prime ∧ n < p ∧ p ≤ m-2 := by
      intro p hp
      obtain ⟨hh,hp⟩ := mem_erase.mp hp
      obtain ⟨hp,h₁,h₂⟩ := hA p hp
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      exact ⟨hp,h₁,by omega⟩
    have hm' : m-2=n+2*k := by omega
    have ho' : (m-2)%2=1 := by omega
    simp only [atomTest] at he
    split at he
    · rw [Bool.and_eq_true,decide_eq_true_eq] at he
      have h := ih ho' hm' he.2 _ hprev
      rw [Nat.cast_sub he.1,sub_div] at h
      by_cases hp : m ∈ A
      · rw [←sum_erase_add _ _ hp]
        linarith only [h,atomCharge_bound (by omega : 3 ≤ m)]
      · rw [erase_eq_of_notMem hp] at h
        linarith only [h,show 0 ≤ (atomCharge m:ℝ)/scale by positivity]
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    have hp : m ∉ A := by
      intro h
      obtain ⟨h₁,h₂,h₃⟩ := he.1
      rcases (Nat.dvd_prime (hA _ h).1).mp (Nat.dvd_of_mod_eq_zero h₃) with h|h <;> omega
    rw [erase_eq_of_notMem hp] at hprev
    exact ih ho' hm' he.2 _ hprev

lemma atom_valid_bound {j b : ℕ} (hl : 154 ≤ j) (hvalid : AtomValid j b)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime ∧ exp (((j:ℝ)-1)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ A, ((p:ℝ)-1)/((p:ℝ)-2)) ≤ (b:ℝ)/10^14 := by
  obtain ⟨n,m,w,k,he⟩ := hvalid
  rw [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hn,-,ho,hm,h₁,h₂⟩,he⟩ := he
  have ha : (n:ℝ) ≤ exp (((j:ℝ)-1)/32) := by
    rw [show ((j:ℝ)-1)/32 = (↑(j-1:ℕ):ℝ)*(1/32) by rw [Nat.cast_sub (by omega)]; push_cast; ring,exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) step_exp.1 (j-1))
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hb : exp ((j:ℝ)/32) < m+2 := by
    rw [show (j:ℝ)/32 = (j:ℝ)*(1/32) by ring,exp_nat_mul]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le step_exp.2 j) ?_
    rw [div_pow,div_lt_iff₀ (by positivity)]
    exact_mod_cast h₂
  rw [show (10:ℝ)^14 = (scale:ℝ) by norm_num [scale]]
  refine atomTest_sound hn ho hm he A ?_
  intro p hp
  obtain ⟨hp,h₃,h₄⟩ := hA p hp
  have h₅ : n < p := Nat.cast_lt.mp (ha.trans_lt h₃)
  have h₆ : p < m+2 := by exact_mod_cast h₄.trans_lt hb
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact ⟨hp,h₅,by omega⟩

end
end Second.Flow.Atoms

