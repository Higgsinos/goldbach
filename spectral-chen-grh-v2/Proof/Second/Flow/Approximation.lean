import Second.Flow.Damping

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unoccupied (k : ℕ) : ℝ := if k=0 then 1 else 0

def analyticC (r : ι → ℝ) (f : ℕ → ℝ) : Finset ι → ℝ :=
  spectralCoeff r (fun s => f (occupation ∅ s)/vacant r ∅)

lemma weight_false_le_one (r : ι → ℝ) (p : ι) (hr : 0 < r p) : weight r p false ≤ 1 := by
  simp only [weight, Bool.false_eq_true, ite_false]
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma vacant_mono (r : ι → ℝ) (hr : ∀ p, 0 < r p) (R : Finset ι) :
    vacant r ∅ ≤ vacant r R := by
  unfold vacant
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · simp
  · exact fun p _ => (local_weight_pos r p (hr p) false).le
  · exact fun p _ _ => weight_false_le_one r p (hr p)

lemma occupation_zero_iff (R : Finset ι) (s : State ι) :
    occupation R s = 0 ↔ ∀ p : ι, p ∉ R → s p = false := by
  constructor
  · intro hz p hp
    by_cases h : s p = false
    · exact h
    · have htrue : s p = true := Bool.eq_true_of_not_eq_false h
      have h1 : (if s p then 1 else 0 : ℕ) ≤ occupation R s :=
        Finset.single_le_sum (f := fun q => if s q then (1:ℕ) else 0) (fun q _ => Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hp⟩)
      simp [htrue,hz] at h1
  · intro h
    unfold occupation
    apply Finset.sum_eq_zero
    intro p hp
    simp [h p (Finset.mem_sdiff.mp hp).2]

lemma unoccupied_product (R : Finset ι) (s : State ι) :
    unoccupied (occupation R s) = ∏ p : ι, if p ∈ R then 1 else if s p then 0 else 1 := by
  by_cases h : occupation R s = 0
  · simp only [unoccupied,h,ite_true]
    symm
    apply Finset.prod_eq_one
    intro p _
    by_cases hp : p ∈ R
    · simp [hp]
    · simp [hp,(occupation_zero_iff R s).mp h p hp]
  · simp only [unoccupied,h,ite_false]
    have hsome : ∃ p : ι, p ∉ R ∧ s p ≠ false := by
      by_contra! hn
      exact h ((occupation_zero_iff R s).mpr hn)
    obtain ⟨p,hp,hs⟩ := hsome
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    simp [hp,Bool.eq_true_of_not_eq_false hs]

lemma trace_unoccupied (r : ι → ℝ) (hr : ∀ p, 0 < r p) (R : Finset ι) :
    trace r (fun s => unoccupied (occupation R s)) = vacant r R := by
  simp_rw [unoccupied_product]
  rw [trace_factorized r (fun p b => if p ∈ R then 1 else if b then 0 else 1)]
  have heq : ∀ p : ι, (∑ b : Bool, weight r p b*(if p ∈ R then 1 else if b then 0 else 1)) =
      if p ∉ R then weight r p false else 1 := by
    intro p
    by_cases h : p ∈ R
    · simpa [h] using local_trace_one r p (hr p)
    · simp [h]
  rw [Finset.prod_congr rfl (fun p _ => heq p)]
  unfold vacant
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp

lemma forwardDiff_sub (f g : ℕ → ℝ) (n k : ℕ) :
    forwardDiff (fun j => f j-g j) n k = forwardDiff f n k-forwardDiff g n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [forwardDiff,ih]; ring

lemma forwardDiff_bound (f : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ k, |f k| ≤ ε) (n k : ℕ) :
    |forwardDiff f n k| ≤ (2:ℝ)^n*ε := by
  induction n generalizing k with
  | zero => simpa [forwardDiff] using hf k
  | succ n ih =>
    simp only [forwardDiff]
    calc
      _ ≤ |forwardDiff f n k|+|forwardDiff f n (k+1)| := abs_sub _ _
      _ ≤ (2:ℝ)^n*ε+(2:ℝ)^n*ε := add_le_add (ih k) (ih (k+1))
      _ = _ := by rw [pow_succ]; ring

lemma forwardDiff_unoccupied (n k : ℕ) : forwardDiff unoccupied n k = unoccupied k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [forwardDiff,ih,unoccupied]

/-- Uniform error of all vertex derivatives obtained by increasing the common
low-frequency scale; no dimension-dependent analytic series is needed. -/
lemma forwardDiff_near_unoccupied (f : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ k, |f k-unoccupied k| ≤ ε) (n k : ℕ) :
    |forwardDiff f n k-unoccupied k| ≤ (2:ℝ)^n*ε := by
  rw [← forwardDiff_unoccupied n k, ← forwardDiff_sub]
  exact forwardDiff_bound _ hε hf n k

lemma analytic_vertex_error (r : ι → ℝ) (hr : ∀ p, 0 < r p) (f : ℕ → ℝ)
    {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 < v) (hv' : v ≤ vacant r ∅)
    (hf : ∀ k, |f k-unoccupied k| ≤ ε) (R : Finset ι) (s : State ι) :
    |observable r (analyticC r f) R (fun _ => 1) s -
      unoccupied (occupation R s)/vacant r R| ≤ ((2:ℝ)^Fintype.card ι)*ε/v := by
  unfold analyticC
  rw [analytic_vertex r hr, ← sub_div, abs_div, abs_of_pos (vacant_pos r hr R)]
  have hdiff := forwardDiff_near_unoccupied f hε hf R.card (occupation R s)
  have hcard : R.card ≤ Fintype.card ι := Finset.card_le_univ R
  have hp : (2:ℝ)^R.card ≤ (2:ℝ)^Fintype.card ι := pow_le_pow_right₀ (by norm_num) hcard
  have hvR := hv'.trans (vacant_mono r hr R)
  exact div_le_div_of_nonneg_left (by positivity) hv hvR |>.trans' (div_le_div_of_nonneg_right (hdiff.trans (mul_le_mul_of_nonneg_right hp hε)) (vacant_pos r hr R).le)

/-- All primitive coefficients of the analytic multiplier are close to one. -/
lemma analytic_coeff_error (r : ι → ℝ) (hr : ∀ p, 0 < r p) (f : ℕ → ℝ)
    {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 < v) (hv' : v ≤ vacant r ∅)
    (hf : ∀ k, |f k-unoccupied k| ≤ ε) (R : Finset ι) :
    |analyticC r f R-1| ≤ ((2:ℝ)^Fintype.card ι)*ε/v := by
  have heq : trace r (fun s => unoccupied (occupation R s)/vacant r R) = 1 := by
    simp_rw [div_eq_mul_inv, mul_comm (unoccupied _) _]
    rw [trace_mul_const, trace_unoccupied r hr, inv_mul_cancel₀ (vacant_pos r hr R).ne']
  calc
    |analyticC r f R-1| =
        |trace r (observable r (analyticC r f) R (fun _ => 1)) -
          trace r (fun s => unoccupied (occupation R s)/vacant r R)| := by
        rw [trace_observable r hr, heq]
    _ = _ := by
      rw [← trace_sub]
    _ ≤ _ := abs_trace_le r hr _ (fun s => analytic_vertex_error r hr f hε hv hv' hf R s)

lemma analytic_observable_lower (r : ι → ℝ) (hr : ∀ p, 0 < r p) (f : ℕ → ℝ)
    {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 < v) (hv' : v ≤ vacant r ∅)
    (hf : ∀ k, |f k-unoccupied k| ≤ ε) (R : Finset ι) (a : ι → ℝ)
    (ha : InAmplitude (fun _ => 1) a) (s : State ι) :
    -((2:ℝ)^Fintype.card ι)*ε/v ≤ observable r (analyticC r f) R a s := by
  apply observable_vertex_lower r hr _ R a ha s
  intro t
  have he := (abs_le.mp (analytic_vertex_error r hr f hε hv hv' hf R t)).1
  have h0 : 0 ≤ unoccupied (occupation R t)/vacant r R := by
    apply div_nonneg _ (vacant_pos r hr R).le
    unfold unoccupied
    split <;> norm_num
  calc
    -((2:ℝ)^Fintype.card ι)*ε/v = -(((2:ℝ)^Fintype.card ι)*ε/v) := by ring
    _ ≤ _ := by linarith

end
end Second.Flow
