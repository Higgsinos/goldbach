import Second.Flow.Interpolation

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mode_as_product (r : ι → ℝ) (A : Finset ι) (s : State ι) :
    mode r A s = ∏ p : ι, if p ∈ A then eig r p (s p) else 1 := by
  unfold mode
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp

lemma trace_mode (r : ι → ℝ) (hr : ∀ p, 0 < r p) (A : Finset ι) :
    trace r (mode r A) = if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst A
    rw [show mode r ∅ = (fun _ => 1) by funext s; simp [mode]]
    simp [trace_one r hr]
  · rw [if_neg hA]
    have hF : mode r A = fun s => ∏ p : ι, if p ∈ A then eig r p (s p) else 1 := by
      funext s
      exact mode_as_product r A s
    rw [hF,trace_factorized r (fun p b => if p ∈ A then eig r p b else 1)]
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    simpa only [hp,ite_true] using local_trace_eig r p (hr p)

/-- Every mixed polynomial has trace equal to its constant block. -/
lemma trace_observable (r : ι → ℝ) (hr : ∀ p, 0 < r p) (C : Finset ι → ℝ)
    (R : Finset ι) (a : ι → ℝ) : trace r (observable r C R a) = C R := by
  have heq : observable r C R a = fun s => ∑ B ∈ (Finset.univ : Finset ι).powerset,
      if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*mode r B s else 0 := by
    funext s
    exact observable_expansion r C R a s
  rw [heq, trace_sum]
  rw [Finset.sum_eq_single (∅ : Finset ι)]
  · simp only [Finset.disjoint_empty_right, ite_true, Finset.union_empty, Finset.prod_empty,mul_one]
    rw [trace_mul_const,trace_mode r hr]
    simp
  · intro B _ hB
    by_cases h : Disjoint R B
    · simp only [h,ite_true]
      rw [trace_mul_const,trace_mode r hr B, if_neg hB, mul_zero]
    · simp only [h,ite_false]
      exact trace_const r hr 0
  · simp

/-- A product of local amplitude-transition kernels transports full vertex values. -/
def transition (r a : ι → ℝ) (s : State ι) (p : ι) (b : Bool) : ℝ :=
  a p*(if b=s p then 1 else 0)+(1-a p)*weight r p b

def damp (r a : ι → ℝ) (s t : State ι) : ℝ := ∏ p, transition r a s p (t p)

lemma transition_nonneg (r a : ι → ℝ) (s : State ι) (p : ι) (hr : 0 < r p)
    (ha : InAmplitude (fun _ => 1) a) (b : Bool) : 0 ≤ transition r a s p b := by
  unfold transition
  have h1 := (ha p).1
  have h2 : 0 ≤ 1-a p := sub_nonneg.mpr (ha p).2
  have h3 := (local_weight_pos r p hr b).le
  split <;> positivity

lemma transition_one (r a : ι → ℝ) (s : State ι) (p : ι) (hr : 0 < r p) :
    (∑ b : Bool, transition r a s p b) = 1 := by
  unfold transition
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,local_trace_one r p hr]
  simp

lemma transition_eig (r a : ι → ℝ) (s : State ι) (p : ι) (hr : 0 < r p) :
    (∑ b : Bool, transition r a s p b*eig r p b) = a p*eig r p (s p) := by
  unfold transition
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum,← Finset.mul_sum,local_trace_eig r p hr, mul_zero, add_zero]
  simp

lemma damp_one (r a : ι → ℝ) (hr : ∀ p, 0 < r p) (s : State ι) :
    (∑ t : State ι, damp r a s t) = 1 := by
  unfold damp
  rw [← Fintype.prod_sum]
  simp only [transition_one r a s _ (hr _),Finset.prod_const_one]

lemma damp_nonneg (r a : ι → ℝ) (hr : ∀ p, 0 < r p) (ha : InAmplitude (fun _ => 1) a)
    (s t : State ι) : 0 ≤ damp r a s t :=
  Finset.prod_nonneg (fun p _ => transition_nonneg r a s p (hr p) ha (t p))

lemma damp_mode (r a : ι → ℝ) (hr : ∀ p, 0 < r p) (s : State ι) (B : Finset ι) :
    (∑ t : State ι, damp r a s t * mode r B t) = (∏ p ∈ B, a p)*mode r B s := by
  simp only [damp,mode_as_product]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun p b => transition r a s p b*(if p ∈ B then eig r p b else 1))]
  have heq : ∀ p : ι, (∑ b : Bool, transition r a s p b*(if p ∈ B then eig r p b else 1)) =
      if p ∈ B then a p*eig r p (s p) else 1 := by
    intro p
    by_cases h : p ∈ B
    · simpa only [h,ite_true] using transition_eig r a s p (hr p)
    · simpa only [h,ite_false,mul_one] using transition_one r a s p (hr p)
  rw [Finset.prod_congr rfl (fun p _ => heq p)]
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have he : (Finset.univ : Finset ι).filter (fun p => p ∈ B) = B := by ext p; simp
  rw [he,Finset.prod_mul_distrib]

/-- Primitive amplitude damping is a convex combination of complete joint vertices. -/
lemma observable_damped (r : ι → ℝ) (hr : ∀ p, 0 < r p) (C : Finset ι → ℝ)
    (R : Finset ι) (a : ι → ℝ) (s : State ι) :
    observable r C R a s = ∑ t : State ι, damp r a s t * observable r C R (fun _ => 1) t := by
  simp_rw [observable_expansion]
  symm
  calc
    _ = ∑ B ∈ (Finset.univ : Finset ι).powerset, ∑ t : State ι,
        damp r a s t * (if Disjoint R B then (C (R∪B)*∏ q ∈ B, (1:ℝ))*mode r B t else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases hdis : Disjoint R B
      · simp only [hdis,ite_true,Finset.prod_const_one,mul_one]
        calc
          _ = C (R∪B)*(∑ t : State ι, damp r a s t * mode r B t) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
          _ = _ := by rw [damp_mode r a hr s B]; ring
      · simp [hdis]

lemma observable_vertex_lower (r : ι → ℝ) (hr : ∀ p, 0 < r p) (C : Finset ι → ℝ)
    (R : Finset ι) (a : ι → ℝ) (ha : InAmplitude (fun _ => 1) a) (s : State ι) {K : ℝ}
    (hvertex : ∀ t, K ≤ observable r C R (fun _ => 1) t) : K ≤ observable r C R a s := by
  rw [observable_damped r hr]
  calc
    K = ∑ t : State ι, damp r a s t*K := by rw [← Finset.sum_mul,damp_one r a hr s,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hvertex t) (damp_nonneg r a hr ha s t))

end
end Second.Flow
