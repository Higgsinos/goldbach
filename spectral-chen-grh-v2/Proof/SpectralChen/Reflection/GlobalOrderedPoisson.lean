import SpectralChen.Reflection.GlobalOrderedShift

/-! The translated mass at a finite cutoff as a difference of two Euler
series minus the contribution of trivial zeros. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open DirichletPoisson SmoothingLimit Real MeasureTheory Set
open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s R A : ℝ}

theorem explicit (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh)
    (hs : 1 < s) (hr : s ≤ R) (t : ℝ) :
    (∑' z, zeroTerm χ s R t z) =
      euler χ R t - euler χ s t - ∑' j, trivialTerm χ s R t j := by
  have hz (z : ℂ) (h : smoothlimit_gm_multiplicity χ z ≠ 0) : (atHeight t z).re ≤ 1 := by
    rw [height_re]
    by_cases h₀ : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact h₀.2.1.le
    exact (h (by simp [smoothlimit_gm_multiplicity,h₀])).elim
  have ht (j : ℕ) : (atHeight t (GoldbachR581.dirichletTrivialZero χ j)).re ≤ 1 := by
    rw [height_re]
    exact (GoldbachR581.dirichletTrivialZero_re_nonpos χ j).trans zero_le_one
  have hf := poisson_explicit_of_compact (x := fun n : ℕ => log n) (c := weighted χ t)
    hs hr hz ht (term_sum χ hs t) (zero_sum hp hs hr t) (trivial_sum χ hs hr t)
  have he := hf (by
    intro w hw a b ha hsupp hsum
    let f : ℝ → ℂ := fun x => phase t x * w x
    have hcont : Continuous f := by unfold f phase; fun_prop
    have hsup : tsupport f ⊆ Icc a b := by
      refine (closure_mono ?_).trans hsupp
      intro x hx hwx
      exact hx (by simp [f,hwx])
    have hwave (z : ℂ) : smoothlimit_laplace f z = poisson_laplace w (atHeight t z) := by
      unfold smoothlimit_laplace poisson_laplace
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [f,phase,atHeight]
      rw [mul_comm _ (w x:ℂ),mul_assoc,← Complex.exp_add]
      ring_nf
    have ha' : Summable (fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ
        (smoothlimit_laplace f) z‖) := by
      simp_rw [← smoothlimit_gm_term_eq,hwave]
      exact hsum
    have h := smoothlimit_gm_continuous_formula grh hp hcont ha hsup ha'
    rw [smoothlimit_primeSum,ite_eq_right hq,zero_sub] at h
    simp_rw [← smoothlimit_gm_term_eq,hwave] at h
    simpa only [weighted,f,mul_assoc] using h)
  have hterm (n : ℕ) : weighted χ t n * (poisson_base s R 0 (log n):ℂ) =
      term χ s t n - term χ R t n := by
    simp only [poisson_base,sub_zero,max_eq_right (log_natCast_nonneg _),
      Complex.ofReal_sub,mul_sub,term]
  simp_rw [hterm] at he
  rw [(term_sum χ hs t).of_norm.tsum_sub (term_sum χ (hs.trans_le hr) t).of_norm] at he
  unfold zeroTerm euler trivialTerm
  linear_combination he

def K (A t : ℝ) (z : ℂ) := A / (A^2+(z.im-t)^2)

def density (χ : DirichletCharacter ℂ q) (A t : ℝ) (z : ℂ) :=
  ‖smoothlimit_gm_multiplicity χ z‖ * K A t z

def mass (χ : DirichletCharacter ℂ q) (A t : ℝ) := ∑' z, density χ A t z

theorem density_sum (hp : χ.IsPrimitive) (hA : 0 < A) (t : ℝ) :
    Summable (density χ A t) := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℝ) * K A t z
  have h : Summable (S.indicator G) := (summable_subtype_iff_indicator (s:=S)).mp
    (sphere hp t hA hA)
  apply h.congr
  intro z
  simp only [density,smoothlimit_gm_multiplicity,Set.indicator,G,S,Set.mem_ofPred_eq]
  split <;> simp

theorem mass_center (χ : DirichletCharacter ℂ q) (A : ℝ) :
    mass χ A 0 = poissonlimit_sum χ A := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℝ) * K A 0 z
  have h : density χ A 0 = S.indicator G := by
    funext z
    simp only [density,smoothlimit_gm_multiplicity,Set.indicator,G,S,Set.mem_ofPred_eq]
    split <;> simp
  rw [mass,h,← tsum_subtype]
  simp only [G,K,sub_zero]
  rfl

theorem mass_difference (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh)
    (hs : 1 < s) (hr : s ≤ R) (t : ℝ) :
    mass χ (s-1/2) t - mass χ (R-1/2) t =
      (euler χ R t).re - (euler χ s t).re - ∑' j, (trivialTerm χ s R t j).re := by
  have he := congrArg Complex.re (explicit hq hp grh hs hr t)
  rw [Complex.re_tsum (zero_sum hp hs hr t).of_norm,Complex.sub_re,Complex.sub_re,
    Complex.re_tsum (trivial_sum χ hs hr t).of_norm] at he
  rw [← he,mass,mass,← (density_sum hp (by linarith : 0 < s-1/2) t).tsum_sub
    (density_sum hp (by linarith : 0 < R-1/2) t)]
  refine tsum_congr fun z => ?_
  by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
  · have hr' := smoothlimit_gm_line grh hp hz
    simp only [density,K,zeroTerm,smoothlimit_gm_multiplicity,ite_eq_left hz]
    simp only [Complex.norm_natCast,poisson_kernel,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,Complex.sub_re,Complex.inv_re,Complex.normSq_apply,
      Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,height_re,height_im,hr',div_eq_mul_inv]
    ring
  simp [density,zeroTerm,smoothlimit_gm_multiplicity,hz]

end SpectralChen.Intervals.Rows.Ordered.Shift
