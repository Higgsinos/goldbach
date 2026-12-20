import Second.Flow.Rational
import Second.Flow.AnalyticBounds

namespace Second.Flow

open scoped BigOperators
open Second.Rows (lowF lowV low_zero low_large)
noncomputable section

lemma harmonicSum_nonneg (n : ℕ) : 0 ≤ harmonicSum n := Finset.sum_nonneg (fun _ _ => by positivity)

lemma harmonicSum_le_log (n : ℕ) (hn : 0 < n) : harmonicSum n ≤ 1+Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      simp [harmonicSum]
    · have hn' : 0 < n := Nat.pos_of_ne_zero hz
      have hnr : 0 < (n:ℝ) := by exact_mod_cast hn'
      have hn1 : 0 < (n:ℝ)+1 := by positivity
      have hh := Real.log_le_sub_one_of_pos (div_pos hnr hn1)
      rw [Real.log_div hnr.ne' hn1.ne'] at hh
      have heq : (n:ℝ)/((n:ℝ)+1)-1 = -(1/((n:ℝ)+1)) := by field_simp; ring
      rw [heq] at hh
      unfold harmonicSum at ⊢
      rw [Finset.sum_range_succ]
      push_cast
      change harmonicSum n+1/((n:ℝ)+1) ≤ 1+Real.log ((n:ℝ)+1)
      linarith only [ih hn',hh]

lemma harmonicSum_bound {n : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) (hn : (n:ℝ) ≤ Real.exp Z) : harmonicSum n ≤ 1+Z := by
  by_cases hz : n=0
  · subst n; simp [harmonicSum]; linarith
  · have hn' : 0 < n := Nat.pos_of_ne_zero hz
    exact (harmonicSum_le_log n hn').trans (by
      have h := Real.log_le_log (by exact_mod_cast hn' : (0:ℝ)<n) hn
      rw [Real.log_exp] at h
      linarith)

lemma forwardDiff_shift (f : ℕ → ℝ) (n k : ℕ) :
    forwardDiff (fun j => f (j+1)) n k = forwardDiff f n (k+1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [forwardDiff,ih]

lemma forwardDiff_zero_identity (f : ℕ → ℝ) (n : ℕ) :
    forwardDiff f n 0 = f 0-∑ j ∈ Finset.range n, forwardDiff (fun k => f (k+1)) j 0 := by
  induction n with
  | zero => simp [forwardDiff]
  | succ n ih => rw [forwardDiff, ih, Finset.sum_range_succ, forwardDiff_shift]; ring

lemma forwardDiff_zero_error (f : ℕ → ℝ) (h0 : f 0=1) (n : ℕ) :
    |forwardDiff f n 0-1| ≤ tailNorm n (fun k => f (k+1)) := by
  rw [forwardDiff_zero_identity,h0,show ∀ z : ℝ, 1-z-1 = -z by intro z; ring, abs_neg]
  exact Finset.abs_sum_le_sum_abs _ _

def analyticSymbol (b : Bool) (h : ℝ) (k : ℕ) : ℝ := if b then lowV (h*k) else lowF (h*k)

lemma analyticSymbol_zero (b : Bool) (h : ℝ) : analyticSymbol b h 0=1 := by cases b <;> simp [analyticSymbol,low_zero.1,low_zero.2]

lemma analyticSymbol_nonpos (b : Bool) (h : ℝ) (hh : 64 ≤ h) {k : ℕ} (hk : 0 < k) :
    analyticSymbol b h k ≤ 0 := by
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs : 64 ≤ h*k := hh.trans (le_mul_of_one_le_right (by linarith) hkr)
  have hF := (low_large hs).1
  have hV := (low_large hs).2.2
  cases b
  · simp only [analyticSymbol,Bool.false_eq_true,ite_false]
    have hsk : 0 < h*(k:ℝ) := by linarith
    exact hF.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  · simpa [analyticSymbol] using hV.le

lemma symbol_tail_eq (b : Bool) (h : ℝ) :
    (fun k : ℕ => analyticSymbol b h (k+1)) = fun k : ℕ => if b then lowV (h*(k+1)) else lowF (h*(k+1)) := by
  funext k
  simp [analyticSymbol]

lemma symbol_seminorm (b : Bool) {h α : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3/100) : W.value (fun k => analyticSymbol b h (k+1)) ≤ α^3/15 := by
  rw [symbol_tail_eq]
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    exact lowF_seminorm W hh hα hα'
  · simp only [ite_true]
    apply (lowV_seminorm W hh hα hα').trans
    have hp := mul_le_mul_of_nonneg_right hα' (pow_nonneg hα 3)
    nlinarith only [hp,pow_nonneg hα 3]

/-- Positive occupation derivative estimate, uniform over every finite order. -/
lemma symbol_diff_positive (b : Bool) (h : ℝ) (hh : 64 ≤ h) (n k : ℕ) (hk : 0 < k) :
    |forwardDiff (analyticSymbol b h) n k| ≤ 1/(15*h^3) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh' : 0 < h := by linarith
  have hα : 0 ≤ 1/h := by positivity
  have hα' : 1/h ≤ (3/100:ℝ) := by rw [div_le_iff₀ hh']; linarith
  have hnorm := symbol_seminorm b (pointLaw n j h hh') hh hα hα'
  change pointNorm n j (fun k => analyticSymbol b h (k+1)) ≤ (1/h)^3/15 at hnorm
  have hp := (pointNorm_ge n j n _ le_rfl).trans hnorm
  rw [forwardDiff_shift] at hp
  convert hp using 1 <;> ring

/-- Zero occupation error at the original common scale, from a finite harmonic
bound on the difference order. -/
lemma symbol_diff_zero (b : Bool) (h K : ℝ) (hh : 64 ≤ h) (hK : 0 ≤ K) (hK' : K/h ≤ 3/100)
    (n : ℕ) (hn : harmonicSum n ≤ K) :
    |forwardDiff (analyticSymbol b h) n 0-1| ≤ (K/h)^3/15 := by
  have hh' : 0 < h := by linarith
  let W := (tailLaw n h hh').widen (div_le_div_of_nonneg_right hn hh'.le)
  have he := symbol_seminorm b W hh (div_nonneg hK hh'.le) hK'
  change tailNorm n (fun k => analyticSymbol b h (k+1)) ≤ (K/h)^3/15 at he
  exact (forwardDiff_zero_error _ (analyticSymbol_zero b h) n).trans he

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All analytic inputs to the primitive support prices at the original scale. -/
theorem symbol_tensor_bounds (r : ι → ℝ) (hr : ∀ p, 0 < r p) (b : Bool)
    (h K v : ℝ) (hh : 64 ≤ h) (hK : 0 ≤ K) (hK' : K/h ≤ 3/100)
    (hv : 0 < v) (hv' : v ≤ vacant r ∅) (hcard : ∀ R : Finset ι, harmonicSum R.card ≤ K) :
    (∀ R : Finset ι, |analyticC r (analyticSymbol b h) R-1| ≤ (K/h)^3/15+1/(15*h^3*v)) ∧
    (∀ (R : Finset ι) (a : ι → ℝ), InAmplitude (fun _ => 1) a → ∀ s,
      -1/(15*h^3*v) ≤ observable r (analyticC r (analyticSymbol b h)) R a s) ∧
    1-1/(15*h^3*v) ≤ analyticC r (analyticSymbol b h) ∅ ∧
      analyticC r (analyticSymbol b h) ∅ ≤ 1 := by
  have hh' : 0 < h := by linarith
  have h0 : ∀ R : Finset ι, |forwardDiff (analyticSymbol b h) R.card 0-1| ≤ (K/h)^3/15 :=
    fun R => symbol_diff_zero b h K hh hK hK' R.card (hcard R)
  have h1 : ∀ (R : Finset ι) (k : ℕ), 0 < k → |forwardDiff (analyticSymbol b h) R.card k| ≤ 1/(15*h^3) :=
    fun R k hk => symbol_diff_positive b h hh R.card k hk
  have h0pos : 0 ≤ (K/h)^3/15 := by positivity
  have h0small : (K/h)^3/15 ≤ 1 := by
    have hp := pow_le_pow_left₀ (div_nonneg hK hh'.le) hK' 3
    norm_num at hp ⊢
    linarith
  have he1 : 0 ≤ 1/(15*h^3) := by positivity
  refine ⟨?_,?_,?_⟩
  · intro R
    have h := analytic_coeff_split r hr _ h0pos he1 hv hv' R (h0 R) (h1 R)
    convert h using 1 <;> ring
  · intro R a ha s
    have h := analytic_observable_split_lower r hr _ h0small he1 hv hv' R (h0 R) (h1 R) a ha s
    convert h using 1 <;> ring
  · have h := analytic_base_trace r hr (analyticSymbol b h) he1 hv hv' (analyticSymbol_zero b h)
      (by intro k hk; simpa [forwardDiff] using h1 (∅ : Finset ι) k hk)
      (fun k hk => analyticSymbol_nonpos b h hh hk)
    convert h using 2 <;> ring

end
end Second.Flow
