import BetaSharp

/-! Translation of the compact explicit formula in the imaginary direction.
The two exponential cutoffs have the same shift. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open DirichletPoisson SmoothingLimit Real MeasureTheory Set
open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s R A C : ℝ}

def atHeight (t : ℝ) (z : ℂ) := z - (t:ℂ)*Complex.I
def phase (t x : ℝ) := Complex.exp (-((t:ℂ)*Complex.I) * x)
def weighted (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  smoothlimit_gm_coefficient χ n * phase t (log n)
def term (χ : DirichletCharacter ℂ q) (s t : ℝ) (n : ℕ) :=
  weighted χ t n * (exp (-s*log n):ℂ)
def euler (χ : DirichletCharacter ℂ q) (s t : ℝ) := ∑' n, term χ s t n

theorem height_re (t : ℝ) (z : ℂ) : (atHeight t z).re = z.re := by simp [atHeight]
theorem height_im (t : ℝ) (z : ℂ) : (atHeight t z).im = z.im - t := by simp [atHeight]
theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := by simp [phase,Complex.norm_exp]

omit [NeZero q] in
theorem euler_norm (χ : DirichletCharacter ℂ q) (s t : ℝ) (n : ℕ) :
    ‖term χ s t n‖ =
      ‖LSeries.term (smoothlimit_gm_coefficient χ) (s:ℂ) n‖ := by
  have he : LSeries.term (smoothlimit_gm_coefficient χ) (s:ℂ) n =
      smoothlimit_gm_coefficient χ n * (exp (-s*log n):ℂ) := by
    have hf : smoothlimit_gm_coefficient χ 0 = 0 := by simp [smoothlimit_gm_coefficient]
    rcases eq_or_ne n 0 with rfl|hn
    · simp [hf]
    have hlog : Complex.log (n:ℂ) = (log (n:ℝ):ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    rw [LSeries.term_def₀ hf, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), hlog,
      Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [he,term,weighted,norm_mul,norm_mul,phase_norm,mul_one,norm_mul]

omit [NeZero q] in
theorem term_sum (χ : DirichletCharacter ℂ q) (hs : 1 < s) (t : ℝ) :
    Summable (fun n => ‖term χ s t n‖) := by
  have h : LSeriesSummable (smoothlimit_gm_coefficient χ) (s:ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (s := (s : ℂ)) (by simpa using hs)
  simp_rw [euler_norm]
  exact h.norm

theorem sphere (hp : χ.IsPrimitive) (t : ℝ) (hA : 0 < A) (hC : 0 < C) :
    Summable (fun z : spectrum_zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ) *
      (C / (A^2 + (z.val.im-t)^2))) := by
  let K (x : ℝ) := C/(A^2+x^2)
  have h₀ : 0 < C/A^2 := by positivity
  have h₁ : 0 < C/A := by positivity
  have h := (spectrum_weighted_tsum_le χ hp t K h₀ h₁ hC
    (fun x _ => by unfold K; positivity)
    (fun x _ => div_le_div_of_nonneg_left hC.le (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
    (fun x hx => by
      rw [div_div]
      exact div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith [sq_nonneg (A-x)]))
    (fun x hx => div_le_div_of_nonneg_left hC.le (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _)))).1
  simpa only [K,sq_abs] using h

theorem kernel_norm {z : ℂ} (hA : 0 < A) (h₁ : A ≤ s-z.re) (h₂ : A ≤ R-z.re) :
    ‖poisson_kernel s R z‖ ≤ |R-s|/(A^2+z.im^2) := by
  have hf {x : ℝ} (hx : A ≤ x-z.re) : A^2 + z.im^2 ≤ ‖(x:ℂ)-z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,zero_sub]
    nlinarith [pow_le_pow_left₀ hA.le hx 2]
  have hn {x : ℝ} (hx : A ≤ x-z.re) : (x:ℂ)-z ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have he : poisson_kernel s R z = ((R:ℂ)-s)/(((s:ℂ)-z)*((R:ℂ)-z)) := by
    unfold poisson_kernel
    field_simp [hn h₁,hn h₂]
    ring
  rw [he,norm_div,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  rcases le_total ‖(s:ℂ)-z‖ ‖(R:ℂ)-z‖ with h|h
  · exact (hf h₁).trans (by rw [sq]; gcongr)
  exact (hf h₂).trans (by rw [sq]; gcongr)

def zeroTerm (χ : DirichletCharacter ℂ q) (s R t : ℝ) (z : ℂ) :=
  smoothlimit_gm_multiplicity χ z * poisson_kernel s R (atHeight t z)
def trivialTerm (χ : DirichletCharacter ℂ q) (s R t : ℝ) (j : ℕ) :=
  poisson_kernel s R (atHeight t (GoldbachR581.dirichletTrivialZero χ j))

theorem zero_sum (hp : χ.IsPrimitive) (hs : 1 < s) (hr : s ≤ R) (t : ℝ) :
    Summable (fun z => ‖zeroTerm χ s R t z‖) := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℝ) *
    ((|R-s|+1)/((s-1)^2+(z.im-t)^2))
  have hu : Summable (S.indicator G) := (summable_subtype_iff_indicator (s:=S)).mp
    (sphere hp t (by linarith : 0 < s-1) (by positivity : 0 < |R-s|+1))
  refine hu.of_nonneg_of_le (fun z => norm_nonneg _) fun z => ?_
  by_cases hz : z ∈ S
  · have h : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := hz
    rw [zeroTerm,smoothlimit_gm_multiplicity,ite_eq_left h,norm_mul,Complex.norm_natCast,
      indicator_of_mem hz]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have he := kernel_norm (s:=s) (R:=R) (z:=atHeight t z) (by linarith : 0 < s-1)
      (by rw [height_re]; linarith [h.2.1]) (by rw [height_re]; linarith [h.2.1])
    rw [height_im] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have h : ¬(0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) := hz
  simp [zeroTerm,smoothlimit_gm_multiplicity,h,indicator_of_notMem hz]

omit [NeZero q] in
theorem trivial_sum (χ : DirichletCharacter ℂ q) (hs : 1 < s) (hr : s ≤ R) (t : ℝ) :
    Summable (fun j => ‖trivialTerm χ s R t j‖) := by
  have hm : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    have h : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 h
  refine (hm.mul_left |R-s|).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hz : (GoldbachR581.dirichletTrivialZero χ n).re ≤ -(2*(n:ℝ)) := by
    unfold GoldbachR581.dirichletTrivialZero
    split_ifs <;> simp [Complex.mul_re]
  unfold trivialTerm
  refine (kernel_norm (by positivity : 0 < (n:ℝ)+1)
    (by rw [height_re]; linarith [Nat.cast_nonneg (α:=ℝ) n])
    (by rw [height_re]; linarith [Nat.cast_nonneg (α:=ℝ) n])).trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

end SpectralChen.Intervals.Rows.Ordered.Shift
