import SpectralChen.Reflection.GlobalOrderedEarlyAverage
import SpectralChen.Transfer.GlobalResolventMicroSlice
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark.Early
open Real Finset SignedReflection.Targets
open SpectralChen.Resolvent.Finite (log_bound)
open SignedReflection.Targets.Micro (weight)
set_option maxHeartbeats 1800000
variable {N f q p : ℕ} {s : Finset ℕ} {z : ℝ}
theorem short (h : ∀ p ∈ s, p.Prime ∧ p ≤ 10) :
    ∑ p ∈ s, Micro.weight p ≤ 6.4 := by
  have hs : s ⊆ (range 11).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h p hp).2),(h p hp).1⟩
  have ht : s.card ≤ 4 := (card_le_card hs).trans (by decide +kernel)
  have he := log_bound (a:=24) (b:=10) (x:=10) (by decide) (by decide) (by decide +kernel)
  norm_num at he
  have hb : ∀ p ∈ s, Micro.weight p ≤ 1.6 := by
    intro p hp
    have hq : (1:ℝ) < p := by exact_mod_cast (h p hp).1.one_lt
    have hv : (0:ℝ) < p := by linarith
    have hu := (log_le_log hv (show (p:ℝ) ≤ 10 by exact_mod_cast (h p hp).2)).trans he
    have hr := (div_le_one (sub_pos.mpr hq)).mpr (log_le_sub_one_of_pos hv)
    unfold Micro.weight
    rw [mul_add,←div_eq_mul_one_div,←div_eq_mul_one_div]
    linarith only [hu,hr]
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  have hh : (s.card:ℝ) ≤ 4 := by exact_mod_cast ht
  linarith

theorem long (hn : 0 < N) (hb : log N ≤ 21) (hq : (q:ℝ) ≤ √N)
    (h : ∀ p ∈ s, Nat.Prime p ∧ 10 < p ∧ (p ∣ N ∨ p = q)) :
    ∑ p ∈ s, Micro.weight p ≤ 11.025 := by
  let a := s.erase q
  have hs : a ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hpr,_,hor⟩ := h p hp
    exact hpr.mem_primeFactors (hor.resolve_right hne) hn.ne'
  have hd : (∏ p ∈ a, p) ∣ N :=
    (prod_dvd_prod_of_subset _ _ (fun t : ℕ => t) hs).trans (Nat.prod_primeFactors_dvd N)
  have ha : (∑ p ∈ a, log p) ≤ log N := by
    rw [←exp_le_exp,exp_sum,exp_log (by positivity : (0:ℝ)<N)]
    apply le_trans (b:=∏ p ∈ a, (p:ℝ))
    · apply le_of_eq
      exact prod_congr rfl fun p hp => exp_log
        (by exact_mod_cast (Nat.mem_primeFactors.mp (hs hp)).1.pos)
    rw [←Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn hd)
  have hu : (∑ p ∈ s, log p) ≤ 31.5 := by
    by_cases hm : q ∈ s
    · have hp : (0:ℝ)<q := by exact_mod_cast (h q hm).1.pos
      have hx := log_le_log hp hq
      rw [log_sqrt (Nat.cast_nonneg _)] at hx
      rw [←add_sum_erase _ _ hm]
      change log q + (∑ p ∈ a, log p) ≤ _
      linarith
    · simp only [a,erase_eq_of_notMem hm] at ha
      linarith
  apply le_trans (b:=∑ p ∈ s, log p * 0.35)
  · apply sum_le_sum
    intro p hp
    have hh : (11:ℝ) ≤ p := by exact_mod_cast (h p hp).2.1
    exact mul_le_mul_of_nonneg_left (by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10)
        (show 10 ≤ (p:ℝ)-1 by linarith)]) (log_natCast_nonneg _)
  rw [← sum_mul]
  linarith

theorem bound [NeZero q] (hN : 0 < N) (hl : 14 ≤ log N) (hu : log N ≤ 21)
    (hf : (q:ℝ) ≤ √N) :
    6.4 + 11.025 + (1/2+(log q+70)*(N:ℝ)^(-(1/4:ℝ))) ≤ √N*0.02 := by
  have hn : (0:ℝ) < N := by positivity
  have he : 1090 ≤ √N := by
    have ht := log_bound (a:=14) (b:=2) (x:=1090) (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    rw [←log_le_log_iff (by norm_num) (by positivity),log_sqrt hn.le]
    linarith
  have hq := log_le_log (by exact_mod_cast NeZero.pos q : (0:ℝ) < q) hf
  rw [log_sqrt hn.le] at hq
  have hx : (N:ℝ)^(-(1/4:ℝ)) ≤ 1/32 := by
    rw [rpow_def_of_pos hn,mul_neg,exp_neg,←one_div]
    have ht := log_bound (a:=7) (b:=2) (x:=32) (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    apply one_div_le_one_div_of_le (by norm_num)
    rw [← log_le_log_iff (by norm_num) (by positivity),log_exp]
    linarith
  have hv := mul_le_mul (show log q+70 ≤ 81 by linarith) hx
    (by positivity : 0 ≤ (N:ℝ)^(-(1/4:ℝ))) (by norm_num)
  linarith

theorem early_cost (hl : 14 ≤ log N) (hu : log N ≤ 21) (hz : z < 11)
    (hq : (q:ℝ) ≤ √N) : Cost N z q 0.02 := by
  intro f inst hf χ
  have hn : 0 < N := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  let s := starPrimes N z q
  have hs := starQ_geometric hn (E:=s)
    (fun p h => ((mem_starPrimes hn).mp h).1) χ
  have hc := sum_filter_add_sum_filter_not s (fun p => p ≤ 10) Micro.weight
  have ha := Early.short (s:=s.filter (fun p => p ≤ 10))
    (fun p h => ⟨((mem_starPrimes hn).mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hb := Early.long hn hu hq (s:=s.filter (fun p => ¬p ≤ 10)) (by
    intro p h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨hpr,hh⟩ := (mem_starPrimes hn).mp hm
    have ht : (11:ℝ) ≤ p := by exact_mod_cast (show 11 ≤ p by omega)
    exact ⟨hpr,lt_of_not_ge hp,hh.resolve_left (by linarith)⟩)
  have hd := add_le_add ha hb
  rw [hc] at hd
  have he := hs.trans hd
  unfold s at he
  unfold tail
  linarith only [he,Early.bound hn hl hu hf]


end SpectralChen.Intervals.Rows.Quadratic.Mark.Early
