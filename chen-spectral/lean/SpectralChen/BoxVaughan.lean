import SpectralChen.BoxShort

/-!
# The actual von Mangoldt convolution on the high conductors
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve ArithmeticFunction Vaughan
open scoped Classical ArithmeticFunction.Moebius

set_option maxRecDepth 4000
set_option maxHeartbeats 600000

variable {N h r m n : ℕ} {Z W : ℝ}

theorem mangoldt_size (p : Frame N Z W) {i : ℕ} (hi : i ∈ Icc 1 N) : Λ i ≤ Z := by
  obtain ⟨hp,hq⟩ := mem_Icc.mp hi
  exact vonMangoldt_le_log.trans ((log_le_log (by positivity) (Nat.cast_le.mpr hq)).trans
    (by linarith [p.log_one]))

theorem mu_short (u d : ℕ) : |short u μ d| ≤ 1 := by
  rw [short_apply]
  split
  · change |((μ d : ℤ):ℝ)| ≤ 1
    exact_mod_cast (abs_moebius_le_one (n:=d))
  · simp

theorem mu_mangoldt_bound (p : Frame N Z W) (u : ℕ) {d : ℕ} (hd : d ∈ Icc 1 N) :
    |(short u μ * short u Λ : ArithmeticFunction ℝ) d| ≤ W^2 := by
  rw [← convolve_eq, convolve]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ d.divisors, W := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (mu_short u i)).trans ?_
      have hv : d/i ∈ Icc 1 N :=
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hd).1
          (Nat.dvd_of_mem_divisors hi)) (Nat.pos_of_mem_divisors hi),
          (Nat.div_le_self _ _).trans (mem_Icc.mp hd).2⟩
      rw [short_apply]
      split
      · rw [abs_of_nonneg vonMangoldt_nonneg]
        exact (mangoldt_size p hv).trans p.zw
      · simpa using p.wpos.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (p.ht d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) p.wpos.le

theorem vaughan_window (u H m n : ℕ) (hu : u ≤ m) :
    window H m n Λ =
      window H m n (convolve (short u μ) ArithmeticFunction.log) -
      window H m n (convolve (short u μ * short u Λ : ArithmeticFunction ℝ) (zeta : ArithmeticFunction ℝ)) +
      window H m n (convolve (long u Λ) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ)) := by
  funext r χ
  simp only [Pi.add_apply,Pi.sub_apply,window_eq,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h₁ := hu.trans_lt (mem_Ioc.mp (mem_filter.mp hi).1).1
  have he := congrArg (fun f : ArithmeticFunction ℝ => f i) (vaughan u)
  simp only [add_apply,sub_apply,short_apply,not_le.mpr h₁,↓reduceIte,zero_add] at he
  rw [he,convolve_eq,convolve_eq,convolve_eq]
  push_cast
  ring

theorem vaughan_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n Λ) ≤ 3*cap N h Z := by
  let u := cut Z
  have hw := p.wone
  have hz := p.zpos
  have hc : 1 ≤ W^2 := one_le_pow₀ hw
  have h₁ := short_cost p ht hh hm hn (short u μ) ArithmeticFunction.log
    (fun i _ => (mu_short u i).trans hc) (by
      intro i hi
      have hh : ¬i ≤ u := by unfold u; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (cut Z)]
      rw [short_apply,ite_eq_right hh]) (Or.inl rfl)
  have h₂ := short_cost p ht hh hm hn (short u μ * short u Λ : ArithmeticFunction ℝ) (zeta : ArithmeticFunction ℝ)
    (fun _ hi => mu_mangoldt_bound p u hi)
    (fun _ hi => short_product_zero hi _ _) (Or.inr (by
      intro i hi
      simp [hi.ne']))
  have h₃ : blockCost T h (window (N*h) m n
      (convolve (long u Λ) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ))) ≤ cap N h Z := by
    refine balanced_cost p (ht.high p) (mem_Icc.mp hh).1 (N*h) _ _ hm hn ?_ ?_ ?_ ?_
    · intro i _ hv
      have hg : u < i := by
        by_contra hg
        exact hv (by rw [long_apply,ite_eq_right hg])
      exact (Nat.floor_lt (by positivity : 0 ≤ Z^80)).mp hg |>.le
    · intro i hi
      rw [long_apply]
      split
      · rw [abs_of_nonneg vonMangoldt_nonneg]
        exact mangoldt_size p hi
      · simpa using hz.le
    · intro i _ hv
      have hg : u < i := lt_of_not_ge (fun h => hv (long_product_zero h _ _))
      exact (Nat.floor_lt (by positivity : 0 ≤ Z^80)).mp hg |>.le
    · intro K hK
      refine le_trans ?_ ((p.tau_cut hK).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ p.zone (by decide : (2:ℕ) ≠ 0))
          (Nat.cast_nonneg K)))
      exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        ((coeff_bound (N*h) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) i).trans (abs_long_moebius_zeta u i)) _
  rw [vaughan_window u _ _ _ hu]
  exact (blockCost_add _ _ _ _).trans ((add_le_add
    ((blockCost_sub _ _ _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

end SpectralChen.Boxes