import SpectralChen.Reflection.GlobalOrderedArchPrimitive
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SignedReflection.Targets
variable {N f q : ℕ} {z ε : ℝ}

def Cost (N : ℕ) (z : ℝ) (q : ℕ) (ε : ℝ) := ∀ {f : ℕ} [NeZero f], (f:ℝ) ≤ √N →
  ∀ χ : DirichletCharacter ℂ f,
    ‖starQ N (starPrimes N z q) χ - Q N χ‖ + tail N f ≤ ε*√N

theorem high_cost (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (q : ℕ) :
    Cost N z q 0.001 := by
  intro f inst hf χ
  have hn : 0 < N := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,log_zero] at hL
    norm_num at hL
  have he : ∀ p ∈ starPrimes N z q, Nat.Prime p :=
    fun _ hp => ((mem_starPrimes hn).mp hp).1
  exact (add_le_add_left (starQ_log hn he χ) _).trans (star_cost_budget hL hz q hf)

theorem micro_cost (hl : 21 ≤ log N) (hu : log N ≤ 43) (hz : z ≤ 240)
    (hq : (q:ℝ) ≤ √N) : Cost N z q 0.004 := by
  intro f inst hf χ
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
  unfold s at he
  unfold tail
  linarith only [he,Micro.bound hn hl hu hf]

theorem main_estimate [NeZero f] (g : GRH) (hN : 16 ≤ (N:ℝ))
    (hc : Cost N z q ε) {M K : ℝ} (hf : (f:ℝ) ≤ √N) (hl : log f ≤ M)
    (hk : 1.06 ≤ eta*M + K) (hk₀ : 0 ≤ K)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖starQ N (starPrimes N z q) χ - centerTerm N f‖ ≤
      √N*(eta*M + fee χ*(100/193) + ε + K*delta f) := by
  have ht : 0 < N := Nat.cast_pos.mp (by linarith : 0 < (N:ℝ))
  have hq : ‖Q N χ - centerTerm N f‖ ≤
      √N*(eta*M + fee χ*(100/193) + K*delta f) + tail N f := by
    by_cases he : f=1
    · refine (g.quadratic ht hp).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)) _)
      rw [C,delta,ite_eq_left he,show log f=0 by rw [he,Nat.cast_one,log_one]]
      linarith only [hk,fee_lower χ]
    rw [delta,ite_eq_right he,mul_zero,add_zero]
    refine (nonprincipal g he hp hN).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_left ?_ _) (sqrt_nonneg _)) _)
    exact mul_le_mul_of_nonneg_left hl (by norm_num [eta])
  rw [←sub_add_sub_cancel _ (Q N χ) (centerTerm N f)]
  exact (norm_add_le _ _).trans (by linarith only [hc hf χ,hq])

end SpectralChen.Intervals.Rows.Quadratic.Mark
