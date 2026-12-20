import Chen.GRH.TrueWindow
import SpectralChen.Transfer.GlobalResolventExpTable

/-! The primitive window on 21 ≤ log N ≤ 43. Small prime bases are
charged once. All other bases lie in the radical of N or at the mark. -/
noncomputable section
namespace SignedReflection.Targets
open Real Finset SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent.Finite (log_bound)
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Micro
variable {N q p : ℕ} {s : Finset ℕ}

def weight (p : ℕ) := log p * (1/4 + 1/((p:ℝ)-1))

theorem short (h : ∀ p ∈ s, p.Prime ∧ p ≤ 240) :
    ∑ p ∈ s, weight p ≤ 123.5 := by
  have hs : s ⊆ (range 241).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h p hp).2),(h p hp).1⟩
  have ht : s.card ≤ 52 := (card_le_card hs).trans (by decide +kernel)
  have he := log_bound (a:=11) (b:=2) (x:=240) (by decide) (by decide) (by decide +kernel)
  norm_num at he
  have hb : ∀ p ∈ s, weight p ≤ 2.375 := by
    intro p hp
    have hq : (1:ℝ) < p := by exact_mod_cast (h p hp).1.one_lt
    have hv : (0:ℝ) < p := by linarith
    have hu := (log_le_log hv (show (p:ℝ) ≤ 240 by exact_mod_cast (h p hp).2)).trans he
    have hr := (div_le_one (sub_pos.mpr hq)).mpr (log_le_sub_one_of_pos hv)
    unfold weight
    rw [mul_add,←div_eq_mul_one_div,←div_eq_mul_one_div]
    linarith only [hu,hr]
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  have hh : (s.card:ℝ) ≤ 52 := by exact_mod_cast ht
  linarith

theorem long (hn : 0 < N) (hb : log N ≤ 43) (hq : (q:ℝ) ≤ √N)
    (h : ∀ p ∈ s, Nat.Prime p ∧ 240 < p ∧ (p ∣ N ∨ p = q)) :
    ∑ p ∈ s, weight p ≤ 16.575 := by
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
  have hu : (∑ p ∈ s, log p) ≤ 65 := by
    by_cases hm : q ∈ s
    · have hp : (0:ℝ)<q := by exact_mod_cast (h q hm).1.pos
      have hx := log_le_log hp hq
      rw [log_sqrt (Nat.cast_nonneg _)] at hx
      rw [←add_sum_erase _ _ hm]
      change log q + (∑ p ∈ a, log p) ≤ _
      linarith
    · simp only [a,erase_eq_of_notMem hm] at ha
      linarith
  apply le_trans (b:=∑ p ∈ s, log p * 0.255)
  · apply sum_le_sum
    intro p hp
    have hh : (240:ℝ) < p := by exact_mod_cast (h p hp).2.1
    exact mul_le_mul_of_nonneg_left (by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<200)
        (show 200 ≤ (p:ℝ)-1 by linarith)]) (log_natCast_nonneg _)
  rw [← sum_mul]
  linarith

theorem bound [NeZero q] (hN : 0 < N) (hl : 21 ≤ log N) (hu : log N ≤ 43)
    (hf : (q:ℝ) ≤ √N) :
    123.5 + 16.575 + (1/2+(log q+70)*(N:ℝ)^(-(1/4:ℝ))) ≤ √N*0.004 := by
  have hn : (0:ℝ) < N := by positivity
  have he : 36000 ≤ √N := by
    have ht := log_bound (a:=21) (b:=2) (x:=36000) (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    rw [←log_le_log_iff (by norm_num) (by positivity),log_sqrt hn.le]
    linarith
  have hq := log_le_log (by exact_mod_cast NeZero.pos q : (0:ℝ) < q) hf
  rw [log_sqrt hn.le] at hq
  have hx : (N:ℝ)^(-(1/4:ℝ)) ≤ 1/100 := by
    rw [rpow_def_of_pos hn,mul_neg,exp_neg,←one_div]
    have ht := log_bound (a:=5) (b:=1) (x:=100) (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    apply one_div_le_one_div_of_le (by norm_num)
    rw [← log_le_log_iff (by norm_num) (by positivity),log_exp]
    linarith
  have hv := mul_le_mul (show log q+70 ≤ 92 by linarith) hx
    (by positivity : 0 ≤ (N:ℝ)^(-(1/4:ℝ))) (by norm_num)
  linarith

end Micro

theorem GRH.quadratic_star_micro {N f : ℕ} [NeZero f] (g : GRH)
    (hl : 21 ≤ log N) (hu : log N ≤ 43) {z : ℝ} (hz : z ≤ 240)
    (q : ℕ) (hq : (q:ℝ) ≤ √N) (hf : (f:ℝ) ≤ √N)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖starQ N (starPrimes N z q) χ - centerTerm N f‖ ≤ √N * (C f + 0.004) := by
  have hn : 0 < N := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  let s := starPrimes N z q
  have hs := starQ_geometric hn (E:=s)
    (fun p h => ((mem_starPrimes hn).mp h).1) χ
  have hc := sum_filter_add_sum_filter_not s (fun p => p ≤ 240) Micro.weight
  have ha := Micro.short (s:=s.filter (fun p => p ≤ 240))
    (fun p h => ⟨((mem_starPrimes hn).mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hb := Micro.long hn hu hq (s:=s.filter (fun p => ¬p ≤ 240)) (by
    intro p h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨hpr,hh⟩ := (mem_starPrimes hn).mp hm
    have ht : (240:ℝ) < p := by exact_mod_cast lt_of_not_ge hp
    exact ⟨hpr,lt_of_not_ge hp,hh.resolve_left (by linarith)⟩)
  have hd := add_le_add ha hb
  rw [hc] at hd
  have he := hs.trans hd
  rw [←sub_add_sub_cancel _ (Q N χ) (centerTerm N f)]
  apply le_trans (norm_add_le _ _)
  unfold s at he
  linarith only [g.quadratic hn hp,he,Micro.bound hn hl hu hf]

#print axioms GRH.quadratic_star_micro
end SignedReflection.Targets
