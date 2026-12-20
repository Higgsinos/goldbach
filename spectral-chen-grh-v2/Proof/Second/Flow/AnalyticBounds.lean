import Second.Flow.Approximation

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_add (r : ι → ℝ) (F G : State ι → ℝ) :
    trace r (fun s => F s+G s) = trace r F+trace r G := by
  simp only [trace,mul_add,Finset.sum_add_distrib]

lemma trace_abs_dominates (r : ι → ℝ) (hr : ∀ p, 0 < r p) (F : State ι → ℝ) :
    |trace r F| ≤ trace r (fun s => |F s|) := by
  unfold trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul,abs_of_nonneg (Finset.prod_nonneg (fun p _ => (local_weight_pos r p (hr p) (s p)).le))]

/-- The zero-occupation and occupied-vertex errors contribute independently
at every primitive coefficient. The collapsed zero vertex has exactly its
normalizing trace, so the zero error is not amplified by a small dimension. -/
lemma analytic_coeff_split (r : ι → ℝ) (hr : ∀ p, 0 < r p) (f : ℕ → ℝ)
    {e0 e1 v : ℝ} (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (hv : 0 < v) (hv' : v ≤ vacant r ∅)
    (R : Finset ι) (h0 : |forwardDiff f R.card 0-1| ≤ e0)
    (h1 : ∀ k, 0 < k → |forwardDiff f R.card k| ≤ e1) :
    |analyticC r f R-1| ≤ e0+e1/v := by
  let U := observable r (analyticC r f) R (fun _ => 1)
  let Z := fun s => unoccupied (occupation R s)/vacant r R
  have hZ : trace r Z = 1 := by
    unfold Z
    simp_rw [div_eq_mul_inv,mul_comm (unoccupied _) _]
    rw [trace_mul_const, trace_unoccupied r hr, inv_mul_cancel₀ (vacant_pos r hr R).ne']
  have hU : trace r U = analyticC r f R := trace_observable r hr _ R _
  have hvertex : ∀ s, |U s-Z s| ≤ e0*Z s+e1/v := by
    intro s
    have hVr := vacant_pos r hr R
    have hvR : v ≤ vacant r R := hv'.trans (vacant_mono r hr R)
    unfold U Z analyticC
    rw [analytic_vertex r hr, ← sub_div, abs_div, abs_of_pos hVr]
    by_cases hz : occupation R s = 0
    · rw [hz]
      simp only [unoccupied,ite_true]
      have h := div_le_div_of_nonneg_right h0 hVr.le
      rw [show e0*(1/vacant r R)=e0/vacant r R by ring]
      exact h.trans (le_add_of_nonneg_right (div_nonneg he1 hv.le))
    · have hk : 0 < occupation R s := Nat.pos_of_ne_zero hz
      simp only [unoccupied,hz,ite_false,zero_div,mul_zero,zero_add,sub_zero]
      exact (div_le_div_of_nonneg_right (h1 _ hk) hVr.le).trans (div_le_div_of_nonneg_left he1 hv hvR)
  calc
    _ = |trace r U-trace r Z| := by rw [hU,hZ]
    _ = |trace r (fun s => U s-Z s)| := by rw [trace_sub]
    _ ≤ trace r (fun s => |U s-Z s|) := trace_abs_dominates r hr _
    _ ≤ trace r (fun s => e0*Z s+e1/v) := trace_mono r hr _ _ hvertex
    _ = _ := by rw [trace_add,trace_mul_const,trace_const r hr,hZ,mul_one]

lemma analytic_vertex_split_lower (r : ι → ℝ) (hr : ∀ p, 0 < r p) (f : ℕ → ℝ)
    {e0 e1 v : ℝ} (he0 : e0 ≤ 1) (he1 : 0 ≤ e1) (hv : 0 < v) (hv' : v ≤ vacant r ∅)
    (R : Finset ι) (h0 : |forwardDiff f R.card 0-1| ≤ e0)
    (h1 : ∀ k, 0 < k → |forwardDiff f R.card k| ≤ e1) (s : State ι) :
    -e1/v ≤ observable r (analyticC r f) R (fun _ => 1) s := by
  unfold analyticC
  rw [analytic_vertex r hr]
  by_cases hz : occupation R s = 0
  · rw [hz]
    have h : 0 ≤ forwardDiff f R.card 0 := by linarith [(abs_le.mp h0).1]
    exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he1) hv.le).trans
      (div_nonneg h (vacant_pos r hr R).le)
  · have h := (abs_le.mp (h1 _ (Nat.pos_of_ne_zero hz))).1
    have hVr := vacant_pos r hr R
    have hvR : v ≤ vacant r R := hv'.trans (vacant_mono r hr R)
    have hneg := div_le_div_of_nonneg_left he1 hv hvR
    rw [neg_div]
    exact (neg_le_neg hneg).trans (by rw [← neg_div]; exact div_le_div_of_nonneg_right h hVr.le)

lemma analytic_observable_split_lower (r : ι → ℝ) (hr : ∀ p, 0 < r p) (f : ℕ → ℝ)
    {e0 e1 v : ℝ} (he0 : e0 ≤ 1) (he1 : 0 ≤ e1) (hv : 0 < v) (hv' : v ≤ vacant r ∅)
    (R : Finset ι) (h0 : |forwardDiff f R.card 0-1| ≤ e0)
    (h1 : ∀ k, 0 < k → |forwardDiff f R.card k| ≤ e1) (a : ι → ℝ)
    (ha : InAmplitude (fun _ => 1) a) (s : State ι) :
    -e1/v ≤ observable r (analyticC r f) R a s :=
  observable_vertex_lower r hr _ R a ha s
    (analytic_vertex_split_lower r hr f he0 he1 hv hv' R h0 h1)

/-- Signed trace control at the undifferentiated multiplier. -/
lemma analytic_base_trace (r : ι → ℝ) (hr : ∀ p, 0 < r p) (f : ℕ → ℝ)
    {e1 v : ℝ} (he1 : 0 ≤ e1) (hv : 0 < v) (hv' : v ≤ vacant r ∅)
    (h0 : f 0 = 1) (h1 : ∀ k, 0 < k → |f k| ≤ e1) (hsign : ∀ k, 0 < k → f k ≤ 0) :
    1-e1/v ≤ analyticC r f ∅ ∧ analyticC r f ∅ ≤ 1 := by
  have ha := analytic_coeff_split r hr f (e0 := 0) le_rfl he1 hv hv' (∅ : Finset ι)
    (by simp [forwardDiff,h0]) (by simpa [forwardDiff] using h1)
  have hbase : trace r (fun s => f (occupation ∅ s)/vacant r ∅) = analyticC r f ∅ := by
    simp [analyticC,spectralCoeff,trace,mode]
  have hZ : trace r (fun s => unoccupied (occupation ∅ s)/vacant r ∅) = 1 := by
    simp_rw [div_eq_mul_inv,mul_comm (unoccupied _) _]
    rw [trace_mul_const, trace_unoccupied r hr, inv_mul_cancel₀ (vacant_pos r hr ∅).ne']
  constructor
  · linarith [(abs_le.mp ha).1]
  · rw [← hbase,← hZ]
    apply trace_mono r hr
    intro s
    apply div_le_div_of_nonneg_right _ (vacant_pos r hr ∅).le
    by_cases hz : occupation ∅ s = 0
    · simp [hz,h0,unoccupied]
    · simp only [unoccupied,hz,ite_false]
      exact hsign _ (Nat.pos_of_ne_zero hz)

end
end Second.Flow
