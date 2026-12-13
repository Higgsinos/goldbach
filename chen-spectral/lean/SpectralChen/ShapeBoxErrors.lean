import SpectralChen.ShapeBoxGain

/-!
# Weighted discrepancy of an arbitrary error

Each actual progression sum is estimated by interchanging its modulus
and row index. A row occurs once for each divisor of the reflected
integer. The principal and exceptional corrections use the same
harmonic divisor estimate.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes LargeSieve Finset Real
open scoped Classical ComplexConjugate

variable {N Q : ℕ}

theorem weighted_add (S : Star N Q) (f g : ℕ → ℝ) :
    weightedError S (fun m => f m + g m) 2 ≤ weightedError S f 2 + weightedError S g 2 := by
  have h := weighted_family S (fun m => f m + g m) (range 2)
    (fun j => if j = 0 then f else g) (by simp [sum_range_succ]) 2
  simpa [sum_range_succ] using h

theorem weighted_smul (S : Star N Q) (f : ℕ → ℝ) (c : ℝ) :
    weightedError S (fun m => c * f m) 2 = |c| * weightedError S f 2 := by
  have ha : amplitude S (fun m => c * f m) = c * amplitude S f := by
    simp only [amplitude,Complex.ofReal_mul,mul_assoc,← mul_sum]
    rw [mul_left_comm,Complex.re_ofReal_mul,mul_div_assoc]
  have he (q : ℕ) : residual S (fun m => c * f m) q = c * residual S f q := by
    unfold Boxes.residual
    simp only [ha,← mul_ite_zero,← mul_sum]
    split <;> ring
  rw [weightedError,weightedError,mul_sum]
  exact sum_congr rfl fun q _ => by rw [he,abs_mul,mul_left_comm]

def size (N : ℕ) (f : ℕ → ℝ) := ∑ m ∈ center N, |f m|

def shifted (N : ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ center N, |f m| * tau (N-m)^3

theorem residual_le (hN : 2 ≤ N) (S : Star N Q) (f : ℕ → ℝ) (q : ℕ) :
    |residual S f q| ≤
      (∑ m ∈ center N, if q ∣ N-m then |f m| else 0) + 2 * size N f / q.totient := by
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume
    positivity
  have ha := amplitude_bound S f (C:=size N f / volume N) hN
    (by rw [div_mul_cancel₀ _ hv.ne']; exact le_rfl)
  have hc : |if S.r ∣ q then volume N * amplitude S f else 0| ≤ size N f := by
    split
    · rw [abs_mul,abs_of_pos hv,mul_comm]
      exact (le_div_iff₀ hv).mp ha
    · simp only [abs_zero,size]; positivity
  rw [Boxes.residual]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · simpa only [apply_ite abs,abs_zero] using
      abs_sum_le_sum_abs (fun m => if q ∣ N-m then f m else 0) (center N)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg _)
  rw [two_mul]
  exact add_le_add (abs_sum_le_sum_abs _ _) hc

theorem progression_sum (f : ℕ → ℝ) (N : ℕ) :
    (∑ q ∈ moduli N, tau q^2 * ∑ m ∈ center N, if q ∣ N-m then |f m| else 0)
      ≤ shifted N f := by
  simp only [mul_sum,mul_ite_zero]
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hn : N-m ≠ 0 := by have := (mem_center.mp hm).1; omega
  rw [← sum_filter,← sum_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hs : (moduli N).filter (fun q => q ∣ N-m) ⊆ (N-m).divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (sum_le_sum (g:=fun _ => tau (N-m)^2) ?_).trans ?_
  · intro q hq
    have hd := (Nat.mem_divisors.mp hq).1
    apply pow_le_pow_left₀ (tau_nonneg _)
    unfold tau
    exact Nat.cast_le.mpr (card_le_card (fun d hd' => Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.mem_divisors.mp hd').1 hd,hn⟩))
  rw [sum_const,nsmul_eq_mul,tau]
  exact le_of_eq (by ring)

theorem harmonic_sum (N : ℕ) :
    (∑ q ∈ moduli N, tau q^2 / (q.totient:ℝ)) ≤ (1+log N)^8 := by
  refine le_trans ?_ (tau_harmonic N 3)
  have hmod : moduli N ⊆ Icc 1 N := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hmod
    (fun q _ _ => div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)))
  refine sum_le_sum fun q hq => ?_
  have hp : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have he : (q:ℝ) ≤ tau q * q.totient := by unfold tau; exact_mod_cast totient_card_lower q
  rw [div_le_div_iff₀ ht (by exact_mod_cast hp : (0:ℝ) < q)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (tau q))]

theorem weighted_le (hN : 2 ≤ N) (S : Star N Q) (f : ℕ → ℝ) :
    weightedError S f 2 ≤ shifted N f + 2 * size N f * (1+log N)^8 := by
  unfold weightedError
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (residual_le hN S f q) (sq_nonneg _)).trans ?_
  simp only [mul_add,sum_add_distrib]
  refine add_le_add (progression_sum _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_sum N)
    (show 0 ≤ 2 * size N f by unfold size; positivity))
  rw [mul_sum]
  exact sum_le_sum fun q _ => le_of_eq (by unfold tau; ring)

end SpectralChen.ShapeBox
