import SpectralChen.Reflection.GlobalOrderedEndpoint
import Mathlib.Analysis.MellinInversion

/-! Mellin inversion of the real polynomial window. We keep the two scalar
integrability hypotheses separate from all finite arithmetic identities. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory

variable (c : Cell) {N n : ℕ}

def scaled (N : ℕ) (x : ℝ) : ℂ := c.W (x/N)

theorem scaled_continuous (N : ℕ) : Continuous (c.scaled N) := by
  have he : w = fun x => max 0 (x*(1-x)) := by
    funext x
    unfold w
    split
    · rename_i h
      exact (max_eq_right (mul_nonneg h.1 (sub_nonneg.mpr h.2))).symm
    · rename_i h
      apply (max_eq_left _).symm
      by_cases h0 : 0 ≤ x
      · exact mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr
          (not_le.mp fun h1 => h ⟨h0,h1⟩).le)
      exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp h0).le (by linarith)
  unfold scaled W correction
  rw [he]
  fun_prop

def line (τ : ℝ) : ℂ := ((1/2 : ℝ) : ℂ) + τ * Complex.I

def transform (N : ℕ) (τ : ℝ) := mellin (c.scaled N) (line τ)

def wave (N n : ℕ) (τ : ℝ) := Fourier.mellin τ n * c.transform N τ

theorem mellin_eq (τ : ℝ) (n : ℕ) :
    Fourier.mellin τ n = (n:ℂ) ^ (-(line τ)) := by
  rw [Complex.cpow_neg]
  simp [Fourier.mellin, line, one_div, mul_comm]

theorem mellin_mul (τ : ℝ) (a b : ℕ) :
    Fourier.mellin τ (a*b) = Fourier.mellin τ a * Fourier.mellin τ b := by
  simp only [mellin_eq,Nat.cast_mul]
  simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) (-(line τ))

structure Convergence (N : ℕ) : Prop where
  direct : MellinConvergent (c.scaled N) ((1/2:ℝ):ℂ)
  vertical : Complex.VerticalIntegrable (mellin (c.scaled N)) (1/2)

theorem wave_integrable (h : c.Convergence N) (hn : 0 < n) :
    Integrable (c.wave N n) := by
  have hf : Continuous (fun τ => Fourier.mellin τ n) := by
    simp only [mellin_eq, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),line]
    fun_prop
  have hi := h.vertical
  unfold Complex.VerticalIntegrable at hi
  have hi' : Integrable (c.transform N) volume := by
    unfold transform line
    convert hi using 1
  exact Integrable.bdd_mul hi'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun τ => (Fourier.mellin_norm τ n).le))

theorem inversion (h : c.Convergence N) (hn : 0 < n) :
    (1 / (2*π) : ℝ) • (∫ τ, c.wave N n τ) = (c.W ((n:ℝ)/N) : ℂ) := by
  have he := mellinInv_mellin_eq (1/2) (c.scaled N) (Nat.cast_pos.mpr hn)
    h.direct h.vertical (c.scaled_continuous N).continuousAt
  simpa [wave,transform,mellin_eq,line,mellinInv,scaled,smul_eq_mul]
    using he

def rectangle (N : ℕ) (τ : ℝ) : Fourier.Rectangle where
  short := c.short N
  long := c.long
  u := Fourier.mellin τ
  v p := c.G (log p) * Fourier.mellin τ p

def multiplier (i : Triple) (F : ℕ → ℝ) : ℂ :=
  ↑(c.G (log i.2.1) * c.G (log i.2.2) * F (prod i))

def integrand (N : ℕ) (F : ℕ → ℝ) (τ : ℝ) : ℂ :=
  ∑ i ∈ c.sample N, c.multiplier i F * c.wave N (prod i) τ

theorem L_mellin (h : c.Convergence N) (F : ℕ → ℝ) :
    (c.L N F : ℂ) =
      ((c.b / 4:ℝ):ℂ) * ((1 / (2*π) : ℝ) • (∫ τ, c.integrand N F τ)) := by
  have hp (i : Triple) (hi : i ∈ c.sample N) : 0 < prod i := by
    obtain ⟨hq,h'⟩ := mem_product.mp hi
    obtain ⟨hr,hs⟩ := mem_product.mp h'
    exact Nat.mul_pos (Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp hr).2.1.pos)
      (mem_filter.mp hs).2.1.pos
  unfold L integrand
  rw [Complex.ofReal_sum,integral_finsetSum _ (fun i hi =>
    (c.wave_integrable h (hp i hi)).const_mul (c.multiplier i F)),smul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, ← mul_smul_comm, c.inversion h (hp i hi)]
  unfold density multiplier
  push_cast
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
