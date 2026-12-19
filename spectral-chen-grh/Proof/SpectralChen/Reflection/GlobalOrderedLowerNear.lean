import SpectralChen.Reflection.GlobalOrderedTicks
/-! The additional absolute bins down to log p = 2.5. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real Ticks
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def datum (j : ℕ) := if j ≤ 153 then
  (0xd1c1e0d02500d99946869500ddbe540f3d00e6867ff16d00eb2eb63eb600f515bb3944000000000000000000000000010b9f1600bd000000000000011f71fb3033000000000000012e60a12c0e0000000000000147ee34336201516f8b0c0f00000000000001663374189e000000000000000000000000018aa0d257de0198798d5f7100000000000000000000000001c887da3d7e000000000000000000000000000000000000020566c4238f0000000000000000000000000237e12eb0640000000000000255006c290700000000000000000000000002993afc2db70000000000000000000000000000000000000000000000000000000000000322dd420235000000000000035e55f190980000000000000000000000000000000000000000000000000000000000000000000000000454b7a44c310000000000000000000000000000000000000000000000000000000000000559978eb8790000000000000000000000000000000000000610344c6aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000844a468345e000000000000000000000000 >>> (48*(j-81)))%2^48 else Ticks.table j

def oddB (j : ℕ) := 2*((10317434075^j/10000000000^j+1)/2)-1

def check (j : ℕ) : Bool :=
  let n := oddB (j-1)
  let m := oddB j
  let w := (0xc070000500003000000000300c000000000c05000070000001403000000000301c000000300000000000000300000000050000300000000000000300005000000000000003000070000000000000030000000000000000000300000000000000000005000000000300000000000000000000000000000300000000050000000000000000000000000000030000000000000000000000000000000000000000000000000000003000000000000000000000000000000 >>> (20*(j-81)))%2^20
  let k := (m-n)/2
  (decide (3 ≤ n ∧ n%2 = 1 ∧ m%2 = 1 ∧ m = n+2*k ∧
    n * 10000000000^(j-1) ≤ 10317434074^(j-1) ∧
    10317434075^j < (m+2) * 10000000000^j) && test n m (datum j) w k)

theorem checked : (List.range 154).all (fun j => decide (j < 81) || check j) = true := by
  decide +kernel

theorem near (j : ℕ) (hl : 81 ≤ j) (hh : j ≤ 416) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (((j:ℝ)-1)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ (datum j:ℝ)/10^14 := by
  by_cases hj : j ≤ 153
  swap
  · rw [datum,ite_eq_right hj]
    exact Ticks.bound j (by omega) hh s hs
  have he := List.all_eq_true.mp checked j (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at he
  replace he := he.resolve_left (not_lt.mpr hl)
  simp only [check] at he
  let n := oddB (j-1)
  let m := oddB j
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
  rw [show (10:ℝ)^14 = (Ticks.scale:ℝ) by norm_num [Ticks.scale]]
  refine test_sound hn ho hm he s ?_
  intro p hp
  obtain ⟨hp,h₃,h₄⟩ := hs p hp
  have h₅ : n < p := Nat.cast_lt.mp (ha.trans_lt h₃)
  have h₆ : p < m+2 := by exact_mod_cast h₄.trans_lt hb
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact ⟨hp,h₅,by omega⟩


end SpectralChen.Intervals.Rows.Ordered.Shell
