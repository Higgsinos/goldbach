import Second.Operators.Polar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The explicit real orthogonal spectral decomposition of the star matrix. -/

open scoped BigOperators Matrix

namespace Second.Operators
noncomputable section

variable {ι : Type*} [Fintype ι] (w : ι → ℝ)

theorem powerMass_nonneg : 0 ≤ powerMass w := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem star_zero_of_mass_zero (h : powerMass w = 0) : star w = 0 := by
  have hw (i : ι) : w i = 0 := by
    have hs : w i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w j)).mp h i (Finset.mem_univ i)
    nlinarith
  ext i j
  cases i <;> cases j <;> simp [hw]

@[simp] theorem star_mulVec_none (x : Option ι → ℝ) :
    (star w *ᵥ x) none = ∑ i, w i * x (some i) := by
  simp [Matrix.mulVec_apply_eq_sum, Fintype.sum_option]

@[simp] theorem star_mulVec_some (x : Option ι → ℝ) (i : ι) :
    (star w *ᵥ x) (some i) = w i * x none := by
  simp [Matrix.mulVec_apply_eq_sum, Fintype.sum_option]

/-- A candidate eigenvector has distinguished coordinate `r` and leaves `w`. -/
def polarEigen (r : ℝ) : Option ι → ℝ
  | none => r
  | some i => w i

@[simp] theorem polarEigen_none (r : ℝ) : polarEigen w r none = r := rfl
@[simp] theorem polarEigen_some (r : ℝ) (i : ι) : polarEigen w r (some i) = w i := rfl

theorem polarEigen_ne_zero {r : ℝ} (hr : r ≠ 0) : polarEigen w r ≠ 0 := by
  intro he
  apply hr
  simpa using congrFun he none

theorem star_eigen_mulVec {r : ℝ} (hr : r^2 = powerMass w) :
    star w *ᵥ polarEigen w r = r • polarEigen w r := by
  ext i
  cases i with
  | none => simpa [powerMass, pow_two] using hr.symm
  | some j => simp [mul_comm]

theorem polar_dot (r : ℝ) (x : Option ι → ℝ) :
    polarEigen w r ⬝ᵥ x = r*x none + ∑ i, w i*x (some i) := by
  simp [dotProduct, Fintype.sum_option]

theorem polar_dot_eigen (r s : ℝ) :
    polarEigen w r ⬝ᵥ polarEigen w s = r*s + powerMass w := by
  simp [polar_dot, powerMass, pow_two]

/-- The two eigenvectors for positive mass are perpendicular. -/
theorem polar_dot_opposite :
    polarEigen w (Real.sqrt (powerMass w)) ⬝ᵥ
      polarEigen w (-Real.sqrt (powerMass w)) = 0 := by
  rw [polar_dot_eigen]
  nlinarith [Real.sq_sqrt (powerMass_nonneg w)]

theorem polar_dot_self (σ : ℝ) (hσ : σ^2=1) :
    polarEigen w (σ*Real.sqrt (powerMass w)) ⬝ᵥ
      polarEigen w (σ*Real.sqrt (powerMass w)) = 2*powerMass w := by
  rw [polar_dot_eigen]
  calc
    σ*Real.sqrt (powerMass w)*(σ*Real.sqrt (powerMass w)) + powerMass w =
        σ^2*(Real.sqrt (powerMass w))^2 + powerMass w := by ring
    _ = _ := by rw [hσ, Real.sq_sqrt (powerMass_nonneg w)]; ring

theorem star_positive_eigen (h : 0 < powerMass w) :
    polarEigen w (Real.sqrt (powerMass w)) ≠ 0 ∧
      star w *ᵥ polarEigen w (Real.sqrt (powerMass w)) =
        Real.sqrt (powerMass w) • polarEigen w (Real.sqrt (powerMass w)) := by
  exact ⟨polarEigen_ne_zero w (Real.sqrt_pos.2 h).ne',
    star_eigen_mulVec w (Real.sq_sqrt h.le)⟩

theorem star_negative_eigen (h : 0 < powerMass w) :
    polarEigen w (-Real.sqrt (powerMass w)) ≠ 0 ∧
      star w *ᵥ polarEigen w (-Real.sqrt (powerMass w)) =
        (-Real.sqrt (powerMass w)) • polarEigen w (-Real.sqrt (powerMass w)) := by
  refine ⟨polarEigen_ne_zero w (neg_ne_zero.2 (Real.sqrt_pos.2 h).ne'), ?_⟩
  apply star_eigen_mulVec
  simpa using Real.sq_sqrt h.le

/-- A vector perpendicular to both nonzero eigendirections is killed by the star. -/
theorem star_annihilates_orthogonal (h : 0 < powerMass w) (x : Option ι → ℝ)
    (hpos : polarEigen w (Real.sqrt (powerMass w)) ⬝ᵥ x = 0)
    (hneg : polarEigen w (-Real.sqrt (powerMass w)) ⬝ᵥ x = 0) :
    star w *ᵥ x = 0 := by
  rw [polar_dot] at hpos hneg
  have hsum : (∑ i, w i*x (some i)) = 0 := by linarith
  have hxmul : Real.sqrt (powerMass w)*x none = 0 := by linarith
  have hx : x none = 0 := (mul_eq_zero.mp hxmul).resolve_left (Real.sqrt_pos.2 h).ne'
  ext i
  cases i <;> simp [hsum, hx]

/-- Every vector decomposes into the two eigendirections and their orthogonal kernel. -/
theorem star_orthogonal_decomposition (h : 0 < powerMass w) (x : Option ι → ℝ) :
    let u := polarEigen w (Real.sqrt (powerMass w))
    let v := polarEigen w (-Real.sqrt (powerMass w))
    ∃ a b : ℝ, ∃ z : Option ι → ℝ,
      x = a • u + b • v + z ∧ u ⬝ᵥ z = 0 ∧ v ⬝ᵥ z = 0 ∧ star w *ᵥ z = 0 := by
  let u := polarEigen w (Real.sqrt (powerMass w))
  let v := polarEigen w (-Real.sqrt (powerMass w))
  let a := (u ⬝ᵥ x)/(2*powerMass w)
  let b := (v ⬝ᵥ x)/(2*powerMass w)
  let z := x - (a • u + b • v)
  have hD : 2 * powerMass w ≠ 0 := by positivity
  have hu : u ⬝ᵥ u = 2*powerMass w := by
    simpa [u] using polar_dot_self w 1 (by norm_num)
  have hv : v ⬝ᵥ v = 2*powerMass w := by
    simpa [v] using polar_dot_self w (-1) (by norm_num)
  have huv : u ⬝ᵥ v = 0 := polar_dot_opposite w
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  have ha : a * (2*powerMass w) = u ⬝ᵥ x := div_mul_cancel₀ _ hD
  have hb : b * (2*powerMass w) = v ⬝ᵥ x := div_mul_cancel₀ _ hD
  have hzpos : u ⬝ᵥ z = 0 := by
    simp [z, hu, huv, ha]
  have hzneg : v ⬝ᵥ z = 0 := by
    simp [z, hv, hvu, hb]
  refine ⟨a,b,z,?_,hzpos,hzneg,star_annihilates_orthogonal w h z hzpos hzneg⟩
  change x = a • u + b • v + z
  dsimp only [z]
  abel

end
end Second.Operators

