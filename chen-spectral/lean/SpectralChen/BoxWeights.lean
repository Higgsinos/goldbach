import SpectralChen.BoxFamily
import SpectralChen.FixedPolynomial

/-!
# Restoring divisor weights for signed boxes

A count of all integers in one residue class and a divisor moment
suffice. No sign condition is used on the coefficients.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical ComplexConjugate

variable {N Q q : ℕ} {δ B : ℝ} {f : ℕ → ℝ}

theorem rough_residual (S : Star N Q) (hN : 1 < N) (hq : q ∈ moduli N)
    (hb : 0 ≤ B) (hf : ∀ i ∈ center N, |f i| ≤ B) :
    |residual S f q| ≤ 4*B*N * (tau q / q) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  let _ : NeZero q := ⟨(show 0 < q from h₁).ne'⟩
  have hq' : 0 < (q:ℝ) := by positivity
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr h₁
  have ht : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume; positivity
  have ha : (∑ i ∈ center N, |f i|) ≤ (N:ℝ)*B := by
    refine (sum_le_sum hf).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_filter_le _ _).trans_eq (card_range N))) hb
  have he : |volume N * amplitude S f| ≤ N*B := by
    have h := amplitude_bound S f (C:= N*B/volume N) hN
      (by rw [div_mul_cancel₀ _ hv.ne']; exact ha)
    rw [abs_mul,abs_of_pos hv,mul_comm]
    exact (le_div_iff₀ hv).mp h
  have hc : |∑ i ∈ center N, if q ∣ N-i then f i else 0| ≤ 2*N*B / q.totient := by
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      hf i (mem_filter.mp hi).1).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hu : (center N).filter (fun i => q ∣ N-i) ⊆
        (Icc 1 N).filter (fun i => (i:ZMod q) = N) := by
      intro i hi
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      have h := (mem_center.mp hi).1.le
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (center_nonzero hi),h⟩,?_⟩
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub h,sub_eq_zero] at hd
      exact hd.symm
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hu)).trans
      (fixed_fiber N (N:ZMod q))) hb).trans ?_
    have h₃ : 1 ≤ (N:ℝ)/q := (one_le_div hq').mpr (by exact_mod_cast h₂)
    calc
      _ ≤ (2*((N:ℝ)/q))*B := mul_le_mul_of_nonneg_right (by linarith) hb
      _ = 2*N*B/q := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hp ht
  have hm : |(∑ i ∈ center N, f i) + if S.r ∣ q then volume N*amplitude S f else 0| ≤
      2*N*B := by
    refine (abs_add_le _ _).trans ?_
    have hu := (abs_sum_le_sum_abs _ _).trans ha
    split
    · linarith only [hu,he]
    · rw [abs_zero]
      linarith only [hu,show 0 ≤ N*B by positivity]
  rw [residual]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hp]
  refine (add_le_add hc (div_le_div_of_nonneg_right hm hp.le)).trans ?_
  have hw : 1/(q.totient:ℝ) ≤ tau q/q := by
    rw [div_le_div_iff₀ hp hq',one_mul,tau]
    exact_mod_cast totient_card_lower q
  exact (le_of_eq (by ring : 2*N*B/(q.totient:ℝ) + 2*N*B/q.totient =
    4*B*N*(1/q.totient))).trans (mul_le_mul_of_nonneg_left hw (by positivity))

theorem rough_moment (S : Star N Q) (hN : 1 < N) (j : ℕ)
    (hb : 0 ≤ B) (hf : ∀ i ∈ center N, |f i| ≤ B) :
    weightedError S f j ≤ 4*B*N*(1+log N)^(2^(j+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harmonic N (j+1))
    (by positivity : 0 ≤ 4*B*N))
  rw [mul_sum]
  refine sum_le_sum_of_subset_of_nonneg (s:=moduli N) ?_ ?_ |>.trans' ?_
  · exact filter_subset _ _
  · intro i _ _
    unfold tau; positivity
  · refine sum_le_sum fun q hq => ?_
    refine (mul_le_mul_of_nonneg_left (rough_residual S hN hq hb hf)
      (by positivity : 0 ≤ (q.divisors.card:ℝ)^j)).trans_eq ?_
    unfold tau
    ring

theorem weighted_cauchy (S : Star N Q) (f : ℕ → ℝ) (j : ℕ) :
    weightedError S f j ^ 2 ≤ (∑ q ∈ moduli N, |residual S f q|) *
      weightedError S f (2*j) := by
  let a (q : ℕ) := √|residual S f q|
  have h := sum_mul_sq_le_sq_mul_sq (moduli N) a (fun q => (q.divisors.card:ℝ)^j * a q)
  have he (q : ℕ) : a q * ((q.divisors.card:ℝ)^j * a q) =
      (q.divisors.card:ℝ)^j * |residual S f q| := by
    unfold a
    rw [mul_left_comm,← sq,Real.sq_sqrt (abs_nonneg _)]
  simp only [he,mul_pow,← pow_mul,mul_comm j 2] at h
  simpa only [a,Real.sq_sqrt (abs_nonneg _),weightedError] using h

end SpectralChen.Boxes