import SpectralChen.Prime.GlobalPrimeHits

/-! The margin at the first seven coordinates. Losing a factor v₇
when expanding in the monomial basis is permissible, since the scale
inequality leaves one full exponential factor at s ≥ 1. -/
noncomputable section
namespace SpectralChen.Resolvent
open Real

variable {N q m : ℕ} {L s : ℝ} {A : List ℕ}

theorem sum_log_prod (h : ∀ p ∈ A, Nat.Prime p) :
    (A.map (fun p => log p)).sum = log A.prod := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have hp := (h p List.mem_cons_self).pos
    have hr := fun r hr => h r (List.mem_cons_of_mem p hr)
    have hA := list_primes_pos hr
    have hh := ih hr
    rw [List.prod_cons,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    simp at hh ⊢
    rw [hh]

theorem logProduct_eq (D : Sample) (hq : 0 < D.Q) (h : ∀ p ∈ A, Nat.Prime p) :
    D.logProduct A = log ((D.Q*A.prod:ℕ):ℝ) := by
  have := list_primes_pos h
  rw [Sample.logProduct,sum_log_prod h,Nat.cast_mul,log_mul (by positivity) (by positivity)]

theorem prod_phi_le (h : ∀ p ∈ A, Nat.Prime p) :
    0 ≤ (A.map (fun p => (p:ℝ)-1)).prod ∧
      (A.map (fun p => (p:ℝ)-1)).prod ≤ (A.prod:ℝ) := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have hp : (1:ℝ) ≤ p := by exact_mod_cast (h p List.mem_cons_self).one_lt.le
    obtain ⟨ha,hb⟩ := ih fun r hr => h r (List.mem_cons_of_mem p hr)
    simp at ha hb ⊢
    exact ⟨mul_nonneg (sub_nonneg.mpr hp) ha,
      mul_le_mul (by linarith only [hp]) hb ha (by positivity)⟩

theorem factor_le (D : Sample) (hC : 0 < D.C * D.M) (h : ∀ p ∈ A, Nat.Prime p) :
    0 ≤ D.factor A ∧ D.factor A ≤ ((D.Q*A.prod:ℕ):ℝ) / (D.C * D.M) := by
  obtain ⟨ha,hb⟩ := prod_phi_le h
  have ht := Nat.totient_le D.Q
  rw [Sample.factor,Nat.cast_mul,div_mul_eq_mul_div]
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr ht) hb ha (by positivity)) hC.le⟩

theorem exp194 : (260000000:ℝ) ≤ exp 19.4 := by
  calc
    _ ≤ (2.718:ℝ)^19 * (1.1:ℝ)^4 := by norm_num
    _ ≤ (exp 1)^19 * (exp 0.1)^4 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 0.1]) _)
        (by norm_num) (by positivity)
    _ = _ := by rw [← exp_nat_mul,← exp_nat_mul,← exp_add]; norm_num

theorem prime_seven_margin (hl : 4600 ≤ L) (hs : 1 ≤ s) :
    128 * 1.001 * L ≤ 0.01 * (1.005 * v seven) * exp (0.004 * L + s) := by
  have hc := mul_le_mul_of_nonneg_left (add_one_le_exp (0.004*L+s-19.4))
    (by norm_num : (0:ℝ) ≤ 260000000)
  have hh := mul_le_mul_of_nonneg_right exp194 (exp_pos (0.004*L+s-19.4)).le
  rw [← exp_add,add_sub_cancel] at hh
  rw [v_seven]
  linarith only [hl,hs,hc,hh]

theorem prime_seven_scale (hn : 0 < N) (hm : 0 < m) (hl : 4600 ≤ log N)
    (hs : 1 ≤ s) (h : 3*s ≤ 0.496*log N - log m) :
    (m:ℝ) * (128 * 1.001 * (log N / √N)) / (1.005 * v seven) ≤ base s ∧
    (m:ℝ) * seven.prod ≤ √N := by
  have hn' : (0:ℝ) < N := by positivity
  have hm' : (0:ℝ) < m := by positivity
  have hpos : 0 < √N := by positivity
  have hv : 0 < v seven := by rw [v_seven]; norm_num
  have hx : (m:ℝ) * exp (0.004*log N+3*s) ≤ √N := by
    rw [← log_le_log_iff (by positivity) hpos,log_mul hm'.ne' (exp_pos _).ne',
      log_exp,log_sqrt hn'.le]
    linarith only [h]
  constructor
  · have hb := mul_le_mul_of_nonneg_left (prime_seven_margin hl hs) hm'.le
    have hc := mul_le_mul_of_nonneg_right hx
      (by positivity : 0 ≤ (1.005 * v seven) * 0.01 * exp (-2*s))
    have hd : exp (0.004*log N + 3*s) * exp (-2*s) = exp (0.004*log N + s) := by
      rw [← exp_add]; congr 1; ring
    rw [← hd] at hb
    unfold base
    rw [div_le_iff₀ (by positivity),← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hpos]
    linarith only [hb,hc]
  · have hu : (seven.prod:ℝ) ≤ exp (0.004*log N+3*s) :=
      le_trans (by norm_num [seven] : (seven.prod:ℝ) ≤ 260000000)
        (exp194.trans (exp_le_exp.mpr (by linarith only [hl,hs])))
    exact (mul_le_mul_of_nonneg_left hu hm'.le).trans hx

theorem seven_time (D : Sample) (A : List ℕ) (hk : 3 * v seven ≤ D.key)
    (hs : 1 ≤ (D.node [] A).1) : 3 * (D.node [] A).1 ≤ D.time A := by
  have hv : 0 < v seven := by rw [v_seven]; norm_num
  have hp : 0 < D.key := by linarith only [hk,hv]
  have ha : 3 ≤ D.key / v seven := (le_div_iff₀ hv).mpr hk
  have he : (D.node [] A).1 = D.time A / (D.key / v seven) := rfl
  exact (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ (D.node [] A).1)).trans_eq
    (by rw [he,mul_div_cancel₀ _ (div_pos hp hv).ne'])

#print axioms prime_seven_scale
end SpectralChen.Resolvent
