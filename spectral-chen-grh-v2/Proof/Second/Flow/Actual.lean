import Chen.GRH.TrueProgression

namespace Second.Flow

open Finset Real
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open scoped Classical

noncomputable section

/-- The deletion budget allows two extra prime bases, as needed at a product
of two distinct marked primes. -/
lemma double_star_budget_arithmetic {L a b v : ℝ} (hL : 42 ≤ L)
    (ha : a ≤ exp (L/10)+2*L+2) (hb : 0 ≤ b) (hb' : b ≤ L/2) (hv : v ≤ 1) :
    a*L/4 + (1/2+(b+70)*v) ≤ (1/1000:ℝ)*exp (L/2) := by
  have hm : (134000:ℝ) ≤ exp (3*L/10) := calc
    _ ≤ (2.7:ℝ)^12 := by norm_num
    _ ≤ (exp 1)^12 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(12:ℕ)*1) := (exp_nat_mul 1 12).symm
    _ ≤ exp (3*L/10) := exp_le_exp.mpr (by norm_num; linarith)
  have hmargin : 134*exp (L/5) ≤ (1/1000:ℝ)*exp (L/2) := by
    rw [show L/2 = 3*L/10+L/5 by ring, exp_add]
    linarith only [mul_le_mul_of_nonneg_right hm (exp_pos (L/5)).le]
  let z := exp (L/10)
  have hz : 1 ≤ z := one_le_exp_iff.mpr (by linarith)
  have hl : L ≤ 10*z := by unfold z; linarith only [add_one_le_exp (L/10)]
  have ha' : a ≤ 23*z := by change a ≤ z+2*L+2 at ha; linarith
  have hzz : z ≤ z*z := by nlinarith only [hz]
  apply le_trans _ hmargin
  rw [show L/5 = L/10+L/10 by ring, exp_add]
  change _ ≤ 134*(z*z)
  have hprod : a*L ≤ 23*z*(10*z) := mul_le_mul ha' hl (by linarith) (by linarith)
  have hextra : (b+70)*v ≤ (b+70)*1 := mul_le_mul_of_nonneg_left hv (by linarith)
  linarith only [hprod,hextra,hb',hl,hz,hzz]

lemma double_star_budget {N f : ℕ} [NeZero f] {E : Finset ℕ}
    (hL : 42 ≤ log N) (hE : ∀ p ∈ E, Nat.Prime p)
    (hcard : (E.card:ℝ) ≤ exp (log N/10)+2*log N+2) (hf : (f:ℝ) ≤ √N)
    (χ : DirichletCharacter ℂ f) {A : ℝ}
    (h : ‖Q N χ - centerTerm N f‖ ≤ √N*A + (1/2+(log f+70)*(N:ℝ)^(-(1/4:ℝ)))) :
    ‖starQ N E χ - centerTerm N f‖ ≤ √N*(A+0.001) := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hL
    norm_num at hL
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hf' := log_le_log (by exact_mod_cast NeZero.pos f : (0:ℝ) < f) hf
  rw [log_sqrt hn'.le] at hf'
  have hsq : √(N:ℝ) = exp (log N/2) := by
    rw [← log_sqrt hn'.le, exp_log (sqrt_pos.2 hn')]
  have hcost : E.card*log N/4 + (1/2+(log f+70)*(N:ℝ)^(-(1/4:ℝ))) ≤ 0.001*√N := by
    rw [hsq]
    rw [show (0.001:ℝ) = 1/1000 by norm_num]
    apply double_star_budget_arithmetic hL hcard (log_natCast_nonneg f) hf'
    rw [rpow_def_of_pos hn']
    exact exp_le_one_iff.mpr (by linarith only [hL])
  rw [← sub_add_sub_cancel _ (Q N χ) (centerTerm N f)]
  apply le_trans (norm_add_le _ _)
  linarith only [h,hcost,starQ_log hn hE χ]

/-- Every character at a fixed complete modulus has the stated starred error;
the underlying quantitative theorem is on its own primitive conductor. -/
lemma actual_star_modulus (G : GRH) {N d : ℕ} [NeZero d] {E : Finset ℕ}
    (hL : 42 ≤ log N) (hE : ∀ p ∈ E, Nat.Prime p)
    (hcard : (E.card:ℝ) ≤ exp (log N/10)+2*log N+2) (hd : (d:ℝ) ≤ √N)
    (hsupport : ∀ p, Nat.Prime p → p ∣ d → p ∈ E) (χ : DirichletCharacter ℂ d) :
    ‖transform N (starWeight N E) χ - centerTerm N χ.conductor‖ ≤ √N*(eta*log d+0.601) := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hL
    norm_num at hL
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans hd
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) : (0:ℝ) < χ.conductor)
    (Nat.cast_le.mpr hc)
  rw [induced_star hsupport]
  have h := double_star_budget hL hE hcard hf χ.primitiveCharacter
    (G.quadratic hn χ.primitiveCharacter_isPrimitive)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  unfold C eta delta
  split <;> linarith only [hlog]

/-- Absolute coefficient mass one suffices for the joint primitive block,
including the uniform average at the marked modulus. -/
lemma actual_star_packet (G : GRH) {N d : ℕ} [NeZero d] {E : Finset ℕ}
    (hL : 42 ≤ log N) (hE : ∀ p ∈ E, Nat.Prime p)
    (hcard : (E.card:ℝ) ≤ exp (log N/10)+2*log N+2) (hd : (d:ℝ) ≤ √N)
    (hsupport : ∀ p, Nat.Prime p → p ∣ d → p ∈ E)
    {κ : Type*} (J : Finset κ) (χ : κ → DirichletCharacter ℂ d) (a : κ → ℂ)
    (ha : ∑ j ∈ J, ‖a j‖ ≤ 1) :
    ‖∑ j ∈ J, a j*(transform N (starWeight N E) (χ j)-centerTerm N (χ j).conductor)‖ ≤
      √N*(eta*log d+0.601) := by
  have hP : 0 ≤ √N*(eta*log d+0.601) := by
    apply mul_nonneg (sqrt_nonneg _)
    unfold eta
    linarith [log_natCast_nonneg d]
  calc
    _ ≤ ∑ j ∈ J, ‖a j*(transform N (starWeight N E) (χ j)-centerTerm N (χ j).conductor)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ J, ‖a j‖*(√N*(eta*log d+0.601)) := by
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (actual_star_modulus G hL hE hcard hd hsupport (χ j)) (norm_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left hP ha

end
end Second.Flow
