import Second.Operators.PolarSpectrum
import Second.Operators.Pencil
import Second.Rows.Traces
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Strict positivity of the coupled real pencil follows from the full
orthogonal decomposition of the star matrix. -/

open scoped BigOperators Matrix

namespace Second.Operators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem real_dot_nonneg (x : Option ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem real_dot_pos {x : Option ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (real_dot_nonneg x) (Ne.symm (fun h => hx (dotProduct_self_eq_zero.mp h)))

theorem pencil_mulVec (w : ι → ℝ) (a t : ℝ) (x : Option ι → ℝ) :
    pencil a t (star w) *ᵥ x = a • x + t • (star w *ᵥ x) := by
  rw [pencil, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem pencil_star_symm (w : ι → ℝ) (a t : ℝ) : (pencil a t (star w)).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have h₁ := (Matrix.isSymm_one (n:=Option ι) (α:=ℝ)).apply i j
  have h₂ := (star_symm w).apply i j
  simp only [pencil, Matrix.add_apply, Matrix.smul_apply, h₁, h₂]

/-- The three eigenvalues of the pencil are positive. On each perpendicular
summand they multiply the squared norm by a strictly positive factor. -/
theorem pencil_star_quadratic_pos (w : ι → ℝ) {a t : ℝ}
    (ha : 0 < a) (hcap : t^2*powerMass w < a^2)
    {x : Option ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (pencil a t (star w) *ᵥ x) := by
  rcases eq_or_lt_of_le (powerMass_nonneg w) with hD | hD
  · rw [star_zero_of_mass_zero w hD.symm]
    simp only [pencil, smul_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    exact mul_pos ha (real_dot_pos hx)
  let ρ := Real.sqrt (powerMass w)
  let u := polarEigen w ρ
  let v := polarEigen w (-ρ)
  obtain ⟨r,s,z,hrz,huz,hvz,hz⟩ := star_orthogonal_decomposition w hD x
  change x = r • u + s • v + z at hrz
  change u ⬝ᵥ z = 0 at huz
  change v ⬝ᵥ z = 0 at hvz
  let p := r • u
  let q := s • v
  have hd : x = p + q + z := hrz
  have hpq : p ⬝ᵥ q = 0 := by
    have hh : u ⬝ᵥ v = 0 := polar_dot_opposite w
    simp [p,q,hh]
  have hqp : q ⬝ᵥ p = 0 := by rw [dotProduct_comm,hpq]
  have hpz : p ⬝ᵥ z = 0 := by simp [p,huz]
  have hzp : z ⬝ᵥ p = 0 := by rw [dotProduct_comm,hpz]
  have hqz : q ⬝ᵥ z = 0 := by simp [q,hvz]
  have hzq : z ⬝ᵥ q = 0 := by rw [dotProduct_comm,hqz]
  have hsp : star w *ᵥ p = ρ • p := by
    have he : star w *ᵥ u = ρ • u := (star_positive_eigen w hD).2
    rw [show p = r • u by rfl, Matrix.mulVec_smul, he, smul_comm]
  have hsq : star w *ᵥ q = (-ρ) • q := by
    have he : star w *ᵥ v = (-ρ) • v := (star_negative_eigen w hD).2
    rw [show q = s • v by rfl, Matrix.mulVec_smul, he, smul_comm]
  have hcalc : pencil a t (star w) *ᵥ x =
      (a+t*ρ) • p + (a-t*ρ) • q + a • z := by
    rw [pencil_mulVec, hd, Matrix.mulVec_add, Matrix.mulVec_add, hsp, hsq, hz]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hnorm : x ⬝ᵥ x = p ⬝ᵥ p + q ⬝ᵥ q + z ⬝ᵥ z := by
    rw [hd]
    simp only [add_dotProduct,dotProduct_add,hpq,hqp,hpz,hzp,hqz,hzq,add_zero,zero_add]
  have hquad : x ⬝ᵥ (pencil a t (star w) *ᵥ x) =
      (a+t*ρ)*(p ⬝ᵥ p) + (a-t*ρ)*(q ⬝ᵥ q) + a*(z ⬝ᵥ z) := by
    rw [hcalc, hd]
    simp only [add_dotProduct,dotProduct_add,dotProduct_smul,hpq,hqp,hpz,hzp,hqz,hzq,
      smul_eq_mul,mul_zero,add_zero,zero_add]
  have hsqcap : (t*ρ)^2 < a^2 := by
    rw [mul_pow, show ρ^2=powerMass w from Real.sq_sqrt hD.le]
    exact hcap
  have habs : |t*ρ| < a := abs_lt_of_sq_lt_sq hsqcap ha.le
  let γ := a-|t*ρ|
  have hγ : 0 < γ := sub_pos.2 habs
  have hγp : γ ≤ a+t*ρ := by dsimp [γ]; linarith [neg_abs_le (t*ρ)]
  have hγq : γ ≤ a-t*ρ := by dsimp [γ]; linarith [le_abs_self (t*ρ)]
  have hγz : γ ≤ a := by dsimp [γ]; linarith [abs_nonneg (t*ρ)]
  have hlow : γ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (pencil a t (star w) *ᵥ x) := by
    rw [hquad, hnorm, mul_add, mul_add]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hγp (real_dot_nonneg p))
        (mul_le_mul_of_nonneg_right hγq (real_dot_nonneg q)))
      (mul_le_mul_of_nonneg_right hγz (real_dot_nonneg z))
  exact (mul_pos hγ (real_dot_pos hx)).trans_le hlow

/-- The same result in mathlib's positive-definite matrix interface. -/
theorem pencil_star_posDef (w : ι → ℝ) {a t : ℝ}
    (ha : 0 < a) (hcap : t^2*powerMass w < a^2) :
    (pencil a t (star w)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.isHermitian_iff_isSymm.mpr (pencil_star_symm w a t)
  · intro x hx
    simpa only [star_trivial] using pencil_star_quadratic_pos w ha hcap hx

open Second.Rows

/-- Strict positivity in the twice-shifted C block at the actual delta scale. -/
theorem delta_pencil_posDef (w : ι → ℝ) {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hcap : deltaSq θ * powerMass w ≤ 896/1000) :
    (pencil 2 (Real.sqrt (deltaSq θ)) (star w)).PosDef := by
  apply pencil_star_posDef w (by norm_num)
  rw [Real.sq_sqrt (parameter_bounds ht hu).2.2.1]
  linarith

/-- Strict positivity in the once-shifted B block at the actual epsilon scale. -/
theorem epsilon_pencil_posDef (w : ι → ℝ) {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hcap : epsilonSq θ * powerMass w ≤ 55/10000) :
    (pencil 1 (Real.sqrt (epsilonSq θ)) (star w)).PosDef := by
  apply pencil_star_posDef w (by norm_num)
  rw [Real.sq_sqrt (parameter_bounds ht hu).2.2.2.1]
  linarith

/-- Each C block is positive when its channel masses obey the total cap. -/
theorem delta_pencil_posDef_of_pair {κ : Type*} {θ : ℝ} {s : Finset κ} {m : κ → ℝ}
    (w : ι → ℝ) (j : κ) (hj : j ∈ s) (hm : powerMass w = m j)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hnonneg : ∀ k ∈ s, 0 ≤ m k)
    (hcap : deltaSq θ * pairMass s m ≤ 896/1000) :
    (pencil 2 (Real.sqrt (deltaSq θ)) (star w)).PosDef := by
  apply delta_pencil_posDef w ht hu
  rw [hm]
  exact delta_mass ht hu hnonneg hcap j hj

end
end Second.Operators

