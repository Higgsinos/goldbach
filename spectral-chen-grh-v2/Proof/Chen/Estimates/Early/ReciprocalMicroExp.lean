import Chen.Estimates.Early.ReciprocalMicroWindowData
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset Real SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1600000
variable {x y b : ℝ} {i n m k t : ℕ}
open SpectralChen.Resolvent.Finite (prec prec_pos squares_le inverse_bound)
variable {c u r w : ℕ}

theorem flo_le (hk : k < 1024) :
    (flo k:ℝ)/S ≤ exp (-((k:ℝ)/64)) ∧ exp (-((k:ℝ)/64)) ≤ (↑(flo k+1:ℕ):ℝ)/S := by
  have h := expChecked ⟨k,hk⟩
  change expCheck k = true at h
  simp only [expCheck,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hp := prec_pos
  have hh : (negLower k:ℝ) ≤ prec * exp (-((k:ℝ)/64)) := by
    let z : ℝ := -(k:ℝ)/(64*2^72)
    have he : (↑(prec-k*prec/(64*2^72):ℕ):ℝ) ≤ prec * exp z := by
      by_cases hd : k*prec/(64*2^72) ≤ prec
      · rw [Nat.cast_sub hd]
        apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp z) hp.le)
        have hx : ((↑(k*prec/(64*2^72):ℕ)):ℝ)*(64*2^72) = (k:ℝ)*prec := by
          exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h₃)
        unfold z
        linarith
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hd),Nat.cast_zero]
        positivity
    have he' := squares_le 72 he
    rw [show z*2^72 = -((k:ℝ)/64) by unfold z; ring] at he'
    exact he'
  constructor
  · rw [div_le_iff₀ S_pos,mul_comm]
    apply le_of_mul_le_mul_right _ hp
    apply (show (flo k:ℝ)*prec ≤ (S:ℝ)*negLower k by exact_mod_cast h₁).trans
    exact (mul_le_mul_of_nonneg_left hh S_pos.le).trans_eq (by ring)
  · rw [le_div_iff₀ S_pos,mul_comm]
    simpa only [Nat.cast_ofNat] using inverse_bound (by norm_num : 0 < (64:ℕ)) h₂

theorem Prices.win (h : Prices c u r w) {d : Cell} (hc : d.b ≤ c)
    (hx : 0 < x) (hx' : x ≤ 1) (hi : i < k+1024)
    (hl : (k:ℝ)-i < 64*log x) (hu : 64*log x ≤ k+(u:ℝ)-i) :
    x*d.W x ≤ (lane32 w (i-k):ℝ)/E := by
  have hki : k < i := by
    exact_mod_cast (show (k:ℝ) < i by linarith [log_nonpos hx.le hx'])
  have hm : i-k < 1024 := by omega
  have he := h.check ⟨i-k,hm⟩
  change windowCheck c u r w (i-k) = true at he
  simp only [windowCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  have hw := he.2.resolve_left (by omega)
  refine window_sound hc ((flo_le hm).1.trans ?_) (le_trans ?_ (flo_le (k:=i-k-u) (by omega)).2) hx' hw
  · rw [← le_log_iff_exp_le hx,Nat.cast_sub hki.le]; linarith
  · rw [← log_le_iff_le_exp hx]
    by_cases hsub : u ≤ i-k
    · rw [Nat.cast_sub hsub,Nat.cast_sub hki.le]; linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : i-k ≤ u),Nat.cast_zero]
      linarith [log_nonpos hx.le hx']

end SignedReflection.Reciprocal.Micro
