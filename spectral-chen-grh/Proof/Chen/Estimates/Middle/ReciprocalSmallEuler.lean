import Chen.Estimates.Middle.ReciprocalSmallEulerData
import Chen.Estimates.Common.ReciprocalPrimes

noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Resolvent Clock
open SpectralChen.Intervals.Rows (V)
set_option maxHeartbeats 1500000
variable {t : Item} {Z : ℝ} {p : ℕ}

lemma exp_cap {n b i : ℕ} (hn : 0 < n) (hb : n ≤ 2^b)
    (h : i*10^9*Window.Fast.q n (2^b)+32*Window.Fast.p n (2^b)*10^9 <
      32*b*693147180*Window.Fast.q n (2^b)) :
    exp (i/32) < n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hq,hh⟩ := Window.Fast.pq_log hn hb
  have hi : (i:ℝ)*10^9*Window.Fast.q n (2^b)+32*Window.Fast.p n (2^b)*(10:ℝ)^9 <
      32*(b:ℝ)*693147180*Window.Fast.q n (2^b) := by exact_mod_cast h
  apply (lt_log_iff_exp_lt hp).mp
  rw [Nat.cast_pow, Nat.cast_ofNat,log_div (by positivity) hp.ne',log_pow,
    le_div_iff₀ hq] at hh
  apply lt_of_mul_lt_mul_right _ hq.le
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg b)) hq.le
  linarith only [he,hh,hi,mul_nonneg (Nat.cast_nonneg b) hq.le]

lemma W_checked (ht : t ∈ points) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (t.i/32)) :
    (t.r:ℝ)/10^10 ≤ W s := by
  obtain ⟨hv,h⟩ := certificates ht
  unfold Item.valid at hv
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true hv
  have hx := exp_cap (show 0 < t.n+2 by omega) ha hb
  have hh := h s (by
    intro p hp
    obtain ⟨hpr,hl,hu⟩ := hs p hp
    have he : p < t.n+2 := by exact_mod_cast hu.trans_lt hx
    have ho := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
    exact ⟨hpr,hl,by omega⟩)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<10^10)]
  linarith only [hh]

lemma mem_seven_four (hZ : 4 ≤ Z) :
    p ∈ P Z ++ seven ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp Z := by
  rw [List.mem_append,mem_P,mem_seven]
  have h : (20:ℝ) ≤ exp Z := by
    have h₁ := pow_le_pow_left₀ (by norm_num : 0 ≤ (2.7:ℝ)) (by linarith only [exp_one_gt_d9] : 2.7 ≤ exp 1) 4
    rw [←exp_nat_mul] at h₁
    exact le_trans (by norm_num) (h₁.trans (exp_le_exp.mpr (by norm_num; exact hZ)))
  constructor
  · rintro (⟨hp,h₁,h₂⟩|⟨hp,h₁,h₂⟩)
    · exact ⟨hp,by omega,h₂⟩
    · exact ⟨hp,h₁,(show (p:ℝ) ≤ 20 by exact_mod_cast h₂).trans h⟩
  · rintro ⟨hp,h₁,h₂⟩
    by_cases hh : p ≤ 20
    · exact Or.inr ⟨hp,h₁,hh⟩
    · exact Or.inl ⟨hp,by omega,h₂⟩

lemma v_checked (ht : t ∈ points) (hZ : 4 ≤ Z) (he : Z = t.i/32) :
    (t.r:ℝ)/10^10 ≤ v (P Z ++ seven) := by
  subst Z
  rw [v_eq_W]
  exact W_checked ht _ fun _ hp => (mem_seven_four hZ).mp (List.mem_toFinset.mp hp)

lemma v_V (hZ : 4 ≤ Z) (N : ℕ) : v (P Z ++ seven) ≤ V N (exp Z) := by
  rw [v_eq_W,W,V]
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h,h₁,h₂,-⟩ := mem_filter.mp hp
    exact List.mem_toFinset.mpr ((mem_seven_four hZ).mpr ⟨h₁,h₂,
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h))).trans
        (Nat.floor_le (exp_pos _).le)⟩)
  · intro p hp
    have h := ((mem_seven_four hZ).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_nonneg.mpr (g_pos h).2.le
  · intro p hp _
    have h := ((mem_seven_four hZ).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_le_self _ (g_pos h).1.le


end SignedReflection.Reciprocal.Small
#print axioms SignedReflection.Reciprocal.Small.v_checked
