import SpectralChen.CubatureSimplex

/-!
# Monomial formula on the standard simplex in any dimension
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

def monomial {n : ℕ} (p : Fin (n+1) → ℕ) (r : Stream) :=
  ∏ i, (r i.val)^(p i)

theorem measurable_monomial {n : ℕ} (p : Fin (n+1) → ℕ) :
    Measurable (monomial p) := by
  unfold monomial
  fun_prop

private theorem factor_step {X A B D C : ℝ} (h : D ≠ 0) :
    X * (A * D) / C * (B / D) = X * (A * B / C) := by
  field_simp

theorem flat_monomial (n : ℕ) (p : Fin (n+1) → ℕ) {z : ℝ} (hz : 0 < z) :
    (∫⁻ r, ENNReal.ofReal (monomial p r) ∂flat n z) =
    ENNReal.ofReal (z^(n + ∑ i, p i) *
      ((∏ i, ((p i).factorial : ℝ)) / (n + ∑ i, p i).factorial)) := by
  induction n generalizing z with
  | zero =>
    rw [flat, lintegral_dirac' _ (measurable_monomial p).ennreal_ofReal]
    simp [monomial, pad, push, Nat.factorial_ne_zero]
  | succ n ih =>
    let q := fun i : Fin (n+1) => p i.succ
    let d := n + ∑ i, q i
    let c := (∏ i, ((q i).factorial : ℝ)) / d.factorial
    have hc : 0 ≤ c := by unfold c; positivity
    rw [flat_step _ _ (measurable_monomial p).ennreal_ofReal]
    trans ∫⁻ x, ENNReal.ofReal (x^(p 0)) * ENNReal.ofReal ((z-x)^d * c) ∂seg z
    · apply lintegral_congr_ae
      filter_upwards [ae_interior z] with x hx
      have he (r : Stream) : monomial p (push (x,r)) = x^(p 0) * monomial q r := by
        rw [monomial, Fin.prod_univ_succ]
        rfl
      simp_rw [he, ENNReal.ofReal_mul (pow_nonneg hx.1.le _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih q (sub_pos.mpr hx.2)]
    · rw [integrated_power _ _ hz hc, Fin.sum_univ_succ, Fin.prod_univ_succ,
        show n.succ + (p 0 + ∑ i : Fin (n+1), p i.succ) = p 0 + d + 1 by unfold d q; omega]
      exact congrArg ENNReal.ofReal (factor_step (D := (d.factorial : ℝ)) (by positivity))

def inside (n : ℕ) (z : ℝ) : Set Stream :=
  {r | (∀ i : Fin (n+1), 0 < r i.val) ∧ (∑ i : Fin (n+1), r i.val) = z}

theorem measurable_inside (n : ℕ) (z : ℝ) : MeasurableSet (inside n z) := by
  rw [inside, ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (measurable_pi_apply _)
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

theorem flat_inside (n : ℕ) {z : ℝ} (hz : 0 < z) : ∀ᵐ r ∂flat n z, r ∈ inside n z := by
  induction n generalizing z with
  | zero =>
    rw [flat]
    exact (ae_dirac_iff (measurable_inside 0 z)).mpr (by simp [pad, push, hz])
  | succ n ih =>
    rw [ae_iff]
    change flat (n+1) z (inside (n+1) z)ᶜ = 0
    have hm := (measurable_inside (n+1) z).compl
    rw [← lintegral_indicator_one hm, flat_step _ _ (measurable_one.indicator hm)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_interior z] with x hx
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ih (sub_pos.mpr hx.2)] with r hr
    apply indicator_of_notMem
    rw [mem_compl_iff, not_not]
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact hx.1
      | succ i => exact hr.1 i
    · rw [Fin.sum_univ_succ]
      change x + (∑ i : Fin (n+1), r i.val) = z
      rw [hr.2]
      ring

def uniform (n : ℕ) := (n.factorial : ℝ≥0∞) • flat n 1

theorem uniform_inside (n : ℕ) : ∀ᵐ r ∂uniform n, r ∈ inside n 1 :=
  Measure.ae_smul_measure (flat_inside n zero_lt_one) _

theorem uniform_monomial {n : ℕ} (p : Fin (n+1) → ℕ) :
    (∫ r, monomial p r ∂uniform n) =
    n.factorial * ((∏ i, ((p i).factorial : ℝ)) / (n + ∑ i, p i).factorial) := by
  have hn : 0 ≤ᵐ[uniform n] monomial p := by
    filter_upwards [uniform_inside n] with r hr
    exact Finset.prod_nonneg fun i _ => pow_nonneg (hr.1 i).le _
  rw [integral_eq_lintegral_of_nonneg_ae hn (measurable_monomial p).aestronglyMeasurable,
    uniform, lintegral_smul_measure, flat_monomial n p zero_lt_one, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem uniform_monomial_integrable {n : ℕ} (p : Fin (n+1) → ℕ) :
    Integrable (monomial p) (uniform n) := by
  by_contra h
  have he := uniform_monomial p
  rw [integral_undef h] at he
  exact (ne_of_lt (by positivity : (0 : ℝ) < n.factorial *
    ((∏ i, ((p i).factorial : ℝ)) / (n + ∑ i, p i).factorial))) he

instance (n : ℕ) : IsProbabilityMeasure (uniform n) := by
  have h := uniform_monomial (n := n) (fun _ => 0)
  simp [monomial, Nat.factorial_ne_zero] at h
  rw [measureReal_def] at h
  have hn : uniform n univ ≠ ∞ := by
    intro e
    rw [e, ENNReal.toReal_top] at h
    exact zero_ne_one h
  exact ⟨by rw [← ENNReal.ofReal_toReal hn,h,ENNReal.ofReal_one]⟩

def coord (n : ℕ) (r : Stream) (i : Fin (n+1)) := r i.val

theorem coord_barycentric (n : ℕ) : ∀ᵐ r ∂uniform n, Barycentric (coord n r) := by
  filter_upwards [uniform_inside n] with r hr
  exact ⟨fun i => (hr.1 i).le,hr.2⟩

def pairP {n : ℕ} (i j k : Fin (n+1)) : ℕ := (if k = i then 1 else 0) +
  (if k = j then 1 else 0)

theorem pair_eq {n : ℕ} (i j : Fin (n+1)) :
    (fun r => coord n r i * coord n r j) = monomial (pairP i j) := by
  ext r
  simp only [coord, monomial, pairP, pow_add, Finset.prod_mul_distrib]
  simp

theorem pair_product {n : ℕ} (i j : Fin (n+1)) :
    (∏ k, ((pairP i j k).factorial : ℝ)) = (1 + if i = j then 1 else 0) := by
  have he (k) : ((pairP i j k).factorial : ℝ) =
      if k = i then 1 + (if i = j then 1 else 0) else 1 := by
    unfold pairP
    by_cases h : k = i
    · subst k
      split_ifs <;> norm_num [Nat.factorial]
    · simp only [ite_eq_right h, zero_add]
      split <;> norm_num
  simp_rw [he]
  simp

theorem simplex_moments (n : ℕ) :
    Moments (uniform n) (coord n) (((n:ℝ)+1)*(n+2)) := by
  refine ⟨coord_barycentric n, ?_, ?_⟩
  · intro i j
    rw [pair_eq]
    exact uniform_monomial_integrable _
  · intro i j
    have he : (∑ k, pairP i j k) = 2 := by simp [pairP, Finset.sum_add_distrib]
    rw [pair_eq, uniform_monomial, he, pair_product, Nat.factorial_succ (n+1),
      Nat.factorial_succ n]
    push_cast
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    field_simp

theorem tetrahedron_moments : Moments (uniform 3) (coord 3) 20 := by
  convert simplex_moments 3 using 1
  norm_num

end SpectralChen.Cubature
