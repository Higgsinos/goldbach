import Chen.Finite.BitPrime
import Chen.Count.Quantitative

/-! Disjoint first coordinates give a lower bound for the count, with
no coprimality or window requirement at the small end. -/
namespace SignedReflection.FiniteBits
open Packets.Quantitative Finset Real
set_option maxHeartbeats 1200000
variable {a u N : ℕ} {bs : List Block}

theorem one_witness (hm : N ≤ bound) (he : Even N) (ha : a ≤ N) (ha' : a%2 = 0)
    (hlen : 0 < bs.length) (hc : test a u bs = true) : 1 ≤ Rstar N := by
  classical
  cases bs with
  | nil => simp at hlen
  | cons b bs =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨p,_,_,hp,hp',hq⟩ := hit b hc.1.2 ha hm he ha'
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hp,hp',Or.inl hq⟩⟩

theorem distinct (hm : N ≤ bound) (he : Even N) (hN : 100000 ≤ N) (ha : a ≤ N)
    (ha' : a%2=0) (hc : test a u bs = true) :
    bs.length ≤ ((representations N).filter (fun p => u < p)).card := by
  classical
  induction bs generalizing a u with
  | nil => simp
  | cons b bs ih =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨p,hlo,hhi,hp,hp',hq⟩ := hit b hc.1.2 ha hm he ha'
    let s := (representations N).filter fun t => b.hi < t
    have h₁ : bs.length ≤ s.card := ih hN (by decide) hc.2
    have h₂ : p ∉ s := fun h => hhi.not_gt (mem_filter.mp h).2
    have h₃ : insert p s ⊆ (representations N).filter (fun t => u < t) := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hp,hp',Or.inl hq⟩,hc.1.1.trans_le hlo⟩
      · obtain ⟨ht,ht'⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨ht,(hc.1.1.trans_le (hlo.trans hhi)).trans ht'⟩
    apply le_trans _ (card_le_card h₃)
    rw [List.length_cons,card_insert_of_notMem h₂]
    exact Nat.succ_le_succ h₁

theorem eight (hm : N ≤ bound) (he : Even N) (hN : 100000 ≤ N) : 8 ≤ Rstar N := by
  have hh := distinct hm he hN (by omega : 4 ≤ N) (by decide) checked
  rw [length_ok] at hh
  exact hh.trans (card_filter_le _ _)

theorem single (hm : N ≤ bound) (he : Even N) (hN : 4 ≤ N) : 1 ≤ Rstar N :=
  one_witness hm he hN (by decide) (by rw [length_ok];decide) checked

theorem exp_bound (k : ℕ) : exp (k:ℝ) ≤ (2719/1000:ℝ)^k := by
  have h₁ := pow_le_pow_left₀ (exp_pos 1).le
    (show exp 1 ≤ 2719/1000 by linarith only [exp_one_lt_d9.le]) k
  rwa [←exp_nat_mul,mul_one] at h₁

theorem below14 (h : log N < 14) : N ≤ bound := by
  by_cases hn : N=0
  · omega
  have hl := exp_bound 14
  norm_num at hl
  have hh := (log_lt_iff_lt_exp (by positivity : 0 < (N:ℝ))).mp h
  unfold bound
  exact_mod_cast (by linarith only [hl,hh] : (N:ℝ) ≤ 1210000)

theorem card_to_lower {c k : ℕ} (hk : 0 < k) (hc : c ≤ Rstar N) (hu : N < 1000*k^2*c)
    (hl : exp (k:ℝ) ≤ N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hn : (0:ℝ) < N := (exp_pos _).trans_le hl
  have hL := (le_log_iff_exp_le hn).mpr hl
  have hL' : 0 < log N := (Nat.cast_pos.mpr hk).trans_le hL
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 1000*(log N)^2)).mpr
  calc
    _ < 1000*(k:ℝ)^2*c := by exact_mod_cast hu
    _ ≤ (1000*(log N)^2)*Rstar N := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 2) (by norm_num))
      (Nat.cast_le.mpr hc) (by positivity) (by positivity)
    _ = _ := mul_comm _ _

theorem below_count (hN : 4 ≤ N) (he : Even N) (hm : N ≤ bound) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have h1 := single hm he hN
  rcases lt_or_ge N 1000 with h|h
  · apply card_to_lower (k:=1) (by decide) h1 (by norm_num; exact h)
    exact (exp_bound 1).trans (le_trans (b:=(4:ℝ)) (by norm_num) (by exact_mod_cast hN))
  rcases lt_or_ge N 30000 with h'|h'
  · apply card_to_lower (k:=6) (by decide) h1 (by norm_num;omega)
    exact (exp_bound _).trans (le_trans (b:=(1000:ℝ)) (by norm_num) (by exact_mod_cast h))
  rcases lt_or_ge N 100000 with h|h
  · apply card_to_lower (k:=10) (by decide) h1 (by norm_num; exact h)
    exact (exp_bound _).trans (le_trans (b:=(30000:ℝ)) (by norm_num) (by exact_mod_cast h'))
  have h8 := eight hm he h
  rcases lt_or_ge N 900000 with h'|h'
  · apply card_to_lower (k:=11) (by decide) h8 (by norm_num;omega)
    exact (exp_bound _).trans (le_trans (b:=(100000:ℝ)) (by norm_num) (by exact_mod_cast h))
  apply card_to_lower (k:=13) (by decide) h8 (by unfold bound at hm; norm_num; omega)
  exact (exp_bound _).trans (le_trans (b:=(900000:ℝ)) (by norm_num) (by exact_mod_cast h'))

theorem finite_count (hN : 4 ≤ N) (he : Even N) (hu : log N < 14) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N :=
  below_count hN he (below14 hu)

#print axioms single
#print axioms eight
#print axioms finite_count
end SignedReflection.FiniteBits
