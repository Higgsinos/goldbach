import SpectralChen.Reflection.GlobalOrderedShortTheta
import SpectralChen.Reflection.GlobalOrderedShortFee

/-! Summation of successive clipped prices. Each increment is charged
against the logarithmic mass of the true remaining short primes. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.ShortGrid
open Real Finset SignedReflection.Targets

variable {x : ℝ} {y z i a r h h' b u n : ℕ} {s : Finset ℕ}

theorem theta_rem (g : GRH) (hy : (y:ℝ) ≤ 128*x) (hs : ∀ p ∈ s, p.Prime)
    (hr : exp (-(i:ℝ)/128)*T ≤ r) :
    (∑ p ∈ s.filter (fun p : ℕ => (p:ℝ)<exp (x-i/128)), log p) * (1000*T) ≤
      (density y i:ℝ)*r*exp x := by
  have hsub : s.filter (fun p : ℕ => (p:ℝ)<exp (x-i/128)) ⊆
      (Ioc 0 ⌊exp (x-i/128)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hs p hp).pos,Nat.le_floor he.le⟩,hs p hp⟩
  have hθ : (∑ p ∈ s.filter (fun p : ℕ => (p:ℝ)<exp (x-i/128)), log p) ≤
      Chebyshev.theta (exp (x-i/128)) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_natCast_nonneg p)
  have he := hθ.trans (theta g (show (y:ℝ) ≤ 128*(x-i/128)+i by linarith))
  rw [show x-(i:ℝ)/128 = x+ (-(i:ℝ)/128) by ring,exp_add] at he ⊢
  linarith only [mul_le_mul_of_nonneg_right he T_pos.le,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ (density y i:ℝ)*exp x by positivity)]

def Cost (x : ℝ) (s : Finset ℕ) (h b : ℕ) :=
  (∑ p ∈ s, clipped x h p)*(1000*T) ≤ (b:ℝ)*exp x

theorem grow (g : GRH) (hy : (y:ℝ) ≤ 128*x) (hs : ∀ p ∈ s, p.Prime)
    (hr : exp (-(i:ℝ)/128)*T ≤ r) (hc : Cost x s h b) (hh : h ≤ h')
    (hc' : ∀ p ∈ s, exp (x-i/128) ≤ (p:ℝ) → T*raw x p ≤ (h:ℝ)*log p) :
    Cost x s h' (b+(h'-h)*density y i*r) := by
  have he (p : ℕ) (hp : p ∈ s) :
      clipped x h' p ≤ clipped x h p +
        ((↑(h'-h:ℕ):ℝ)*(if (p:ℝ)<exp (x-i/128) then log p else 0)) := by
    unfold clipped
    split
    · rw [Nat.cast_sub hh]
      rcases le_total (T*raw x p) ((h:ℝ)*log p) with h₁|h₁
      · rw [min_eq_left h₁]
        have hd : (h:ℝ) ≤ h' := by exact_mod_cast hh
        exact (min_le_left _ _).trans (le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr hd) (log_natCast_nonneg p)))
      rw [min_eq_right h₁]
      exact (min_le_right _ _).trans_eq (by ring)
    rename_i hn
    rw [min_eq_left (hc' p hp (not_lt.mp hn)),mul_zero,add_zero]
    exact min_le_left _ _
  have hj := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← sum_filter] at hj
  unfold Cost at *
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  linarith only [hc,mul_le_mul_of_nonneg_right hj
    (by positivity : 0 ≤ 1000*(T:ℝ)),mul_le_mul_of_nonneg_left
    (theta_rem g hy hs hr) (Nat.cast_nonneg (α:=ℝ) (h'-h))]

theorem sound (g : GRH) (hy : (y:ℝ) ≤ 128*x) (hz : 0<z)
    (hs : ∀ p ∈ s, p.Prime ∧ (z:ℝ) ≤ 128*log p)
    (ha : exp ((i:ℝ)/256)*T ≤ a) (hr : exp (-(i:ℝ)/128)*T ≤ r)
    (hc : Cost x s h b)
    (hc' : ∀ p ∈ s, exp (x-i/128) ≤ (p:ℝ) → T*raw x p ≤ (h:ℝ)*log p)
    (hi : i+n = 2560) (he : run y z u i a r h b n = true) :
    ∃ l : ℕ, (∑ p ∈ s, clipped x l p) ≤ (u:ℝ)*exp x*T/10000 ∧
      ∀ p ∈ s, exp (x-20) ≤ (p:ℝ) → T*raw x p ≤ (l:ℝ)*log p := by
  induction n generalizing i a r h b with
  | zero =>
    simp only [run,decide_eq_true_eq] at he
    refine ⟨h,?_,?_⟩
    · have he' := (Nat.cast_le (α:=ℝ)).mpr he
      push_cast at he'
      unfold Cost at hc
      apply le_of_mul_le_mul_right _ T_pos
      linarith only [hc,mul_le_mul_of_nonneg_right he' (exp_pos x).le]
    have h₀ : i = 2560 := by omega
    subst i
    norm_num at hc'
    exact hc'
  | succ n ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at he
    exact ih (up_bound ha) (down_bound hr)
      (grow g hy (fun p hp => (hs p hp).1) hr hc he.1 hc')
      (fun p hp => fee_bound hz hy (up_bound ha) (hs p hp).1.pos (hs p hp).2)
      (by omega) he.2

end SpectralChen.Intervals.Rows.Ordered.ShortGrid
