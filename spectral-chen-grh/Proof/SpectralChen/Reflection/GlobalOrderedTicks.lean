import SpectralChen.Reflection.GlobalOrderedTicksData
import Chen.Estimates.Common.Reciprocal

/-! Absolute reciprocal masses in each log cell, rounded upwards. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Ticks
open Finset Real
variable {k n m w b : ℕ}

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem charge_bound (hm : 3 ≤ m) :
    1/((m:ℝ)-2) ≤ (charge m:ℝ)/scale := by
  have he : scale ≤ (m-2)*charge m := by
    have := Nat.div_add_mod (scale+(m-3)) (m-2)
    have := Nat.mod_lt (scale+(m-3)) (by omega : 0 < m-2)
    unfold charge
    omega
  have hm' : (2:ℝ)< m := by exact_mod_cast (by omega : 2< m)
  rw [div_le_div_iff₀ (by linarith) scale_pos,one_mul,mul_comm]
  have he' := (Nat.cast_le (α:=ℝ)).mpr he
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat] at he'
  exact he'

theorem test_sound (hn : 3 ≤ n) (ho : m%2=1) (hm : m = n+2*k) (he : test n m b w k = true)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ n < p ∧ p ≤ m) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ (b:ℝ)/scale := by
  induction k generalizing m b w s with
  | zero =>
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by have := hs p hp; omega
    rw [h,sum_empty]
    positivity
  | succ k ih =>
    have hprev : ∀ p ∈ s.erase m, p.Prime ∧ n < p ∧ p ≤ m-2 := by
      intro p hp
      obtain ⟨hh,hp⟩ := mem_erase.mp hp
      obtain ⟨hp,h₁,h₂⟩ := hs p hp
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      exact ⟨hp,h₁,by omega⟩
    have hm' : m-2 = n+2*k := by omega
    have ho' : (m-2)%2=1 := by omega
    simp only [test] at he
    split at he
    · rw [Bool.and_eq_true,decide_eq_true_eq] at he
      have h := ih ho' hm' he.2 _ hprev
      rw [Nat.cast_sub he.1,sub_div] at h
      by_cases hp : m ∈ s
      · rw [← sum_erase_add _ _ hp]
        linarith only [h,charge_bound (by omega : 3≤ m)]
      rw [erase_eq_of_notMem hp] at h
      linarith only [h,show 0 ≤ (charge m:ℝ)/scale by positivity]
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    have hp : m ∉ s := by
      intro h
      obtain ⟨h₁,h₂,h₃⟩ := he.1
      rcases (Nat.dvd_prime (hs _ h).1).mp (Nat.dvd_of_mod_eq_zero h₃) with h|h <;> omega
    rw [erase_eq_of_notMem hp] at hprev
    exact ih ho' hm' he.2 _ hprev

theorem step_exp :
    10317434074/10000000000 ≤ exp (1/32) ∧ exp (1/32) ≤ 10317434075/10000000000 := by
  have h := abs_le.mp (exp_bound (by norm_num : |(1:ℝ)/32| ≤ 1) (by decide : 0 < 7))
  norm_num [sum_range_succ,Nat.factorial] at h
  constructor <;> linarith only [h.1,h.2]

theorem bound (j : ℕ) (hl : 154 ≤ j) (hh : j ≤ 416) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (((j:ℝ)-1)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ (table j:ℝ)/10^14 := by
  obtain ⟨n,m,w,k,he⟩ := certificate j hl hh
  rw [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hn,-,ho,hm,h₁,h₂⟩,he⟩ := he
  have ha : (n:ℝ) ≤ exp (((j:ℝ)-1)/32) := by
    rw [show ((j:ℝ)-1)/32 = (↑(j-1:ℕ):ℝ)*(1/32) by rw [Nat.cast_sub (by omega)]; push_cast;ring,
      exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) step_exp.1 (j-1))
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hb : exp ((j:ℝ)/32) < m+2 := by
    rw [show (j:ℝ)/32 = (j:ℝ)*(1/32) by ring,exp_nat_mul]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le step_exp.2 j) ?_
    rw [div_pow,div_lt_iff₀ (by positivity)]
    exact_mod_cast h₂
  rw [show (10:ℝ)^14 = (scale:ℝ) by norm_num [scale]]
  refine test_sound hn ho hm he s ?_
  intro p hp
  obtain ⟨hp,h₃,h₄⟩ := hs p hp
  have h₅ : n < p := Nat.cast_lt.mp (ha.trans_lt h₃)
  have h₆ : p < m+2 := by exact_mod_cast h₄.trans_lt hb
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact ⟨hp,h₅,by omega⟩

end SpectralChen.Intervals.Rows.Ordered.Ticks
