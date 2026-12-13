import SpectralChen.MellinExhaust

/-! # Absolute domination at fixed N for the finite prime truncations -/
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory
open scoped Topology

def price (N : ℕ) (p : Nat.Primes) := 6*(p:ℝ)^(-(1/Real.log N)-1)

lemma price_sum {N : ℕ} (hn : 1 < N) : Summable (price N) := by
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  exact (Nat.Primes.summable_rpow.mpr
    (show -(1/Real.log N)-1 < -1 by linarith [one_div_pos.mpr hl])).mul_left 6

lemma price_pos (N : ℕ) (p : Nat.Primes) : 0 ≤ price N p := by unfold price; positivity

lemma price_eq (N : ℕ) (p : Nat.Primes) :
    price N p = 6*(p:ℝ)^(-(1/Real.log N))/(p:ℝ) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
  rw [price,Real.rpow_sub hp,Real.rpow_one,mul_div_assoc]

lemma Bp_norm {N : ℕ} (hn : 1 < N) (p : Nat.Primes) (s t : ℝ) :
    ‖Bp p (shift N s) (shift N t)‖ ≤ 3*(p:ℝ)^(-(1/Real.log N)) := by
  have hx := shift_phase_norm N p.prop.pos s
  have hy := shift_phase_norm N p.prop.pos t
  have h := phase_bound p (shift_pos hn s).le
  unfold Bp B
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (phase p (shift N t))) h]

lemma raw₀_bound {N : ℕ} (hn : 1 < N) (s t : ℝ) (p : Nat.Primes) :
    ‖raw₀ N (shift N s) (shift N t) p - 1‖ ≤ price N p := by
  rw [raw₀]
  split
  · rw [sub_self,norm_zero]; exact price_pos _ _
  rw [add_sub_cancel_left,norm_div,Complex.norm_natCast,price_eq]
  exact div_le_div_of_nonneg_right ((Bp_norm hn p s t).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (by positivity)

lemma price_phi {N : ℕ} (hn : 1 < N) (s t : ℝ) (p : Nat.Primes) :
    ‖Bp p (shift N s) (shift N t) / ((p:ℂ)-1)‖ ≤ price N p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hh : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  rw [price_eq,norm_div,hh]
  apply le_trans (div_le_div_of_nonneg_right (Bp_norm hn p s t) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h : 0 ≤ (p:ℝ)^(-(1/Real.log N)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hp h]

lemma raw₁_bound {N : ℕ} (hn : 1 < N) (s t : ℝ) (p : Nat.Primes) :
    ‖raw₁ N (shift N s) (shift N t) p - 1‖ ≤ price N p := by
  rw [raw₁]
  split
  · rw [sub_self,norm_zero]; exact price_pos _ _
  rw [add_sub_cancel_left]
  exact price_phi hn s t p

lemma raw₂_bound {N : ℕ} (hn : 1 < N) (s t a b : ℝ) (p : Nat.Primes) :
    ‖raw₂ N (shift N s) (shift N t) (shift N a) (shift N b) p - 1‖ ≤ price N p := by
  rw [raw₂]
  split
  · rw [sub_self,norm_zero]; exact price_pos _ _
  rw [add_sub_cancel_left,norm_div,Complex.norm_natCast,price_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_add_le _ _).trans (by linarith [Bp_norm hn p s t,Bp_norm hn p a b])

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {N : ℕ}

lemma local_limit (hn : 1 < N) (F : Nat.Primes → ℂ) (hb : ∀ p, ‖F p-1‖ ≤ price N p) :
    HasProd F (∏' p, F p) := by
  have hs := (price_sum hn).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hh : Multipliable F := by simpa using multipliable_one_add_of_summable hs
  exact hh.hasProd

lemma price_inc {p : Nat.Primes} {z : ℂ} (h : ‖z-1‖ ≤ price N p) : ‖z‖ ≤ 1+price N p := by
  have ht := (norm_sub_norm_le _ _).trans h
  rw [norm_one] at ht
  linarith

lemma net_limit (hn : 1 < N) (F : α → Nat.Primes → ℂ) (K : α → ℂ)
    (hF : ∀ x, HasProd (F x) (K x)) (hm : ∀ p, StronglyMeasurable (fun x => F x p))
    (hb : ∀ x p, ‖F x p‖ ≤ 1+price N p) (w : α → ℂ) (hw : Integrable w μ)
    (A : (α → ℂ) → ℂ) (d : ℂ)
    (hA : ∀ g, Integrable g μ → A g = (∫ p, g p ∂μ)/d) :
    Tendsto (fun S : Primes => A (fun x => w x * ∏ p ∈ S, F x p))
      atTop (𝓝 (A (fun x => w x * K x))) := by
  apply normalized_dct (hw.norm.mul_const (Real.exp (∑' p, price N p))) _ _ _ A d hA
  · intro S
    have h : StronglyMeasurable (fun x => ∏ p ∈ S, F x p) := by fun_prop
    exact hw.1.mul h.aestronglyMeasurable
  · filter_upwards with S
    intro x
    rw [norm_mul,norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hb x p)).trans
      ((Real.prod_one_add_le_exp_sum S (price_pos N)).trans
        (Real.exp_le_exp.mpr ((price_sum hn).sum_le_tsum S (fun p _ => price_pos _ p))))
  · exact fun x => Tendsto.const_mul (w x) (hF x)

end SpectralChen.Mellin
