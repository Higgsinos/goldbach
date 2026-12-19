import SpectralChen.Reflection.GlobalOrderedProgression

/-! The uniform parity correction after moving both lines vertically. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Finset Filter DirichletPoisson
open scoped Topology Classical

variable {s A : ℝ} {q : ℕ}

def parity (χ : DirichletCharacter ℂ q) : ℝ := if χ.Even then 0 else 1

theorem trivial_lower (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (hA : 0 < A) (t : ℝ) (j : ℕ) :
    (s+parity χ+2*j)/((s+parity χ+2*j)^2+|t|^2) - 1/(A+2*j+2) ≤
      (trivialTerm χ s (A+2) t j).re := by
  have hκ : 0 ≤ parity χ := by unfold parity; split <;> norm_num
  have he : GoldbachR581.dirichletTrivialZero χ j = -((parity χ + 2*(j:ℝ):ℝ):ℂ) := by
    by_cases h : χ.Even <;> simp [GoldbachR581.dirichletTrivialZero,hq,h,parity,add_comm]
  have hi (p : ℝ) :
      (((p:ℂ)-atHeight t (GoldbachR581.dirichletTrivialZero χ j))⁻¹).re =
      (p+parity χ+2*j)/((p+parity χ+2*j)^2+|t|^2) := by
    rw [Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,height_re,height_im,he]
    simp [pow_two,div_eq_mul_inv]
    ring
  rw [trivialTerm,poisson_kernel,Complex.sub_re,hi,hi]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hκ (show 0 ≤ A + 2 + parity χ + 2*j by positivity),sq_nonneg |t|]

theorem correction (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (hs : 2 ≤ s)
    (hA : s ≤ A) (t : ℝ) :
    log A / 2 - log (s+2+|t|)/2 ≤ ∑' j, (trivialTerm χ s (A+2) t j).re := by
  have hs0 : 0 < s := by linarith
  have hA0 : 0 < A := by linarith
  have hκ : 0 ≤ parity χ ∧ parity χ ≤ 1 := by unfold parity; split <;> norm_num
  let a := s+parity χ
  have ha : 2 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  have ht' : Summable (fun j => (trivialTerm χ s (A+2) t j).re) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      (trivial_sum χ (by linarith : 1 < s) (by linarith : s ≤ A+2) t)
  have ht := ht'.hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun n : ℕ => (A-a)/(a+2*n)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => a+2*n) atTop atTop :=
      tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop htop
  have bound (n : ℕ) : log A/2 - log (s+2+|t|)/2 ≤
      (∑ j ∈ range n, (trivialTerm χ s (A+2) t j).re) + (A-a)/(a+2*n)/2 := by
    have h₀ := smooth_lower ha (abs_nonneg t) n
    have h₁ := harmonic_upper hA0 n
    have h₂ := sum_le_sum (s:=range n) (fun j _ => trivial_lower (s:=s) hq χ hA0 t j)
    rw [sum_sub_distrib] at h₂
    have h₃ := log_le_log (by positivity : 0 < a+1+|t|)
      (show a+1+|t| ≤ s+2+|t| by unfold a; linarith)
    have h₄ := log_le_sub_one_of_pos (by positivity : 0 < (A+2*n)/(a+2*n))
    rw [log_div (by positivity) (by positivity),show (A+2*n)/(a+2*n)-1 = (A-a)/(a+2*n)
      by field_simp; ring] at h₄
    change (∑ j ∈ range n, (a+2*j)/((a+2*j)^2+|t|^2)) - _ ≤ _ at h₂
    linarith only [h₀,h₁,h₂,h₃,h₄]
  simpa using ge_of_tendsto (ht.add (hlim.div_const 2)) (Eventually.of_forall bound)

end SpectralChen.Intervals.Rows.Ordered.Shift
