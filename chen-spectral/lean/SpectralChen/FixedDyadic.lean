import SpectralChen.FixedPolynomial

/-!
# Dyadic fourth moments for short geometric Fourier coefficients

A coefficient bounded by X and by r/j enjoys both bounds
simultaneously. After the fourth power this permits a single estimate
on either side of the frequency r to the power one half.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

theorem finite_fourth {α : Type*} (s : Finset α) (b : α → ℂ) :
    ‖∑ i ∈ s, b i‖^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, ‖b i‖^4 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at h
  calc
    _ = (‖∑ i ∈ s, b i‖^2)^2 := by ring
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, ‖b i‖^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (finite_cauchy s b) 2
    _ ≤ _ := by
      rw [mul_pow, show (s.card:ℝ)^3 = (s.card:ℝ)^2*s.card by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem fourth_blocks {α β : Type*} (s : Finset α) (t : Finset β)
    (b : α → β → ℂ) {C : ℝ}
    (h : ∀ i ∈ s, (∑ j ∈ t, ‖b i j‖^4) ≤ C) :
    (∑ j ∈ t, ‖∑ i ∈ s, b i j‖^4) ≤ (s.card:ℝ)^4 * C := by
  refine (sum_le_sum (fun j (_ : j ∈ t) => finite_fourth s (fun i => b i j))).trans ?_
  rw [← mul_sum, sum_comm, pow_succ _ 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]))
    (by positivity)

theorem geometric_scale {r X T : ℝ} (hr : 0 < r) (hX : 0 < X)
    (hT : 0 < T) (hx : r ≤ X^2) :
    (r+(2*T)^2)*(2*T)^2*min X (r/T)^4 ≤ 20 * r^3 * X^2 := by
  let A := min X (r/T)
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : T*A ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hT).mp (min_le_right _ _)
  have hb : T*A^2 ≤ r*X := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul ht (min_le_left _ _) ha hr.le
  calc
    _ = 4*r*(T*A^2)^2 + 16*(T*A)^4 := by unfold A; ring
    _ ≤ 4*r*(r*X)^2 + 16*r^4 := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ r^3 by positivity)]

def frequencyLoss (r : ℕ) := (1+Real.log ((2*(r:ℝ))^2))^4

theorem dyadic_fourth (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) {T : ℕ} (hT : 0 < T) (ht : T ≤ r)
    (hs : s ⊆ Ico T (2*T)) (ha : ∀ j ∈ s, ‖a j‖ ≤ X ∧ ‖a j‖ ≤ (r:ℝ)/j) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    20*(r:ℝ)^3*X^2*frequencyLoss r := by
  have hs' : s ⊆ Icc 1 (2*T) := fun j h => mem_Icc.mpr
    ⟨hT.trans_le (mem_Ico.mp (hs h)).1, (mem_Ico.mp (hs h)).2.le⟩
  have ha' : ∀ j ∈ s, ‖a j‖ ≤ min X ((r:ℝ)/T) := by
    intro j hj
    exact le_min (ha _ hj).1 ((ha _ hj).2.trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (by exact_mod_cast (mem_Ico.mp (hs hj)).1)))
  have hdiv := fourpoly r s a hs' ha'
  push_cast at hdiv
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  have hlog : (1+Real.log ((2*(T:ℝ))^2))^4 ≤ frequencyLoss r := by
    have hu : 1 ≤ (T:ℝ) := by exact_mod_cast hT
    have hp : 0 ≤ Real.log ((2*(T:ℝ))^2) := log_nonneg (one_le_pow₀ (by linarith))
    unfold frequencyLoss
    gcongr
  refine hdiv.trans ?_
  rw [mul_right_comm _ ((1+Real.log ((2*(T:ℝ))^2))^4)]
  exact mul_le_mul (geometric_scale hr hX (by positivity) hx) hlog
    (by positivity) (by positivity)

def dyadicLoss (r : ℕ) := (((Nat.log 2 r : ℕ):ℝ)+1)^4 * frequencyLoss r

theorem four_geometric (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2)
    (hs : s ⊆ Icc 1 r) (ha : ∀ j ∈ s, ‖a j‖ ≤ X ∧ ‖a j‖ ≤ (r:ℝ)/j) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    20*(r:ℝ)^3*X^2*dyadicLoss r := by
  let L := range (Nat.log 2 r + 1)
  let B (k : ℕ) := s.filter (fun j => Nat.log 2 j = k)
  have hm : ∀ j ∈ s, Nat.log 2 j ∈ L := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (hs hj)).2))
  have hp (k : ℕ) (hk : k ∈ L) : 2^k ≤ r :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hk))).trans
      (Nat.pow_log_le_self 2 (NeZero.ne r))
  have hB (k : ℕ) : B k ⊆ Ico (2^k) (2*2^k) := by
    intro j hj
    obtain ⟨hj',rfl⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (Nat.ne_of_gt (mem_Icc.mp (hs hj')).1),
      by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _⟩
  have he (χ : DirichletCharacter ℂ r) :
      twisted s a χ = ∑ k ∈ L, twisted (B k) a χ :=
    (sum_fiberwise_of_maps_to (g:=Nat.log 2) hm (fun j => a j * χ j)).symm
  simp_rw [he]
  have h := fourth_blocks L (primitiveChars r) (fun k χ => twisted (B k) a χ)
    (fun k hk => dyadic_fourth r (B k) a hX hx (by positivity) (hp k hk) (hB k)
      (fun j hj => ha j (mem_filter.mp hj).1))
  exact h.trans_eq (by simp only [L, card_range, Nat.cast_add, Nat.cast_one, dyadicLoss]; ring)

end SpectralChen.LargeSieve