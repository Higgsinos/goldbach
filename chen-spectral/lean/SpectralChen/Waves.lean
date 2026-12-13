import SpectralChen.Differences
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# The four profiles

All rational constants are defined in the real field, including the inward
shift. Each operator below takes a list of *distinct* prime lengths. The length
of the unmodified list remains the arithmetic factor count.
-/

noncomputable section

namespace SpectralChen.Wave

def gap : ℝ := 1 / 10 ^ 16
def a : ℝ := 1/10
def b : ℝ := 2/5 - gap
def c : ℝ := 3/20
def e : ℝ := 7/20 - gap
def j : ℝ := 1/5
def beta : ℝ := 14/5
def alpha : ℝ := 1 + j + beta * c / 2
def d₀ : ℝ := e + (e-c) * (j - beta * e / 2)
def ratio : ℝ := d₀ / c

lemma a_pos : 0 < a := by norm_num [a]
lemma b_pos : 0 < b := by norm_num [b, gap]
lemma b_le : b ≤ 2/5 := by norm_num [b, gap]
lemma c_pos : 0 < c := by norm_num [c]
lemma c_le_e : c ≤ e := by norm_num [e, gap, c]
lemma ratio_ge : 1 ≤ ratio := by norm_num [ratio, d₀, j, beta, e, gap, c]

theorem supports :
    a+b = 1/2-gap ∧ c+e = 1/2-gap ∧ 2*a < 1/2 ∧ 2*c < 1/2 ∧
    2*b < 1 ∧ 2*e < 1 ∧ 0 < gap := by
  norm_num [a,b,c,e,gap]

def A (l : List ℝ) : ℝ := X l a / Real.sqrt a
def B (l : List ℝ) : ℝ := X l b / Real.sqrt a
def U (l : List ℝ) : ℝ := X l c / Real.sqrt c
def rawV (l : List ℝ) : ℝ :=
  (alpha - beta*e) * X l e + (beta/2) * Y l e - j * X l c
def V (l : List ℝ) : ℝ := rawV l / Real.sqrt c

lemma AB (l : List ℝ) : A l * B l = X l a * X l b / a := by
  rw [A, B, div_mul_div_comm, Real.mul_self_sqrt a_pos.le]

lemma UV (l : List ℝ) : U l * V l = X l c * rawV l / c := by
  rw [U, V, div_mul_div_comm, Real.mul_self_sqrt c_pos.le]

lemma low_nonneg {l : List ℝ} (h : Low l c e) : 0 ≤ U l * V l := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₄ : 0 ≤ (alpha - beta*e) * X l e :=
    mul_nonneg (by norm_num [alpha, j, beta, c, e, gap]) h₂
  have h₅ : 0 ≤ (beta*c/2-j)*X l c :=
    mul_nonneg (by norm_num [beta,c,j]) h₁
  rw [UV]
  refine div_nonneg (mul_nonneg h₁ ?_) c_pos.le
  unfold rawV
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ beta/2 by norm_num [beta])]

lemma V_primitive : (alpha - beta * e) * e + beta / 2 * e ^ 2 - j * c = d₀ := by
  unfold alpha d₀
  ring

theorem prime_values {x : ℝ} (hx : 4 / 5 ≤ x) :
    U [x]^2 = c ∧ U [x] * V [x] = c * ratio ∧ A [x] * B [x] = b := by
  have he : e ≤ x := le_trans (by norm_num [e,gap] : e ≤ 4/5) hx
  have hc := c_le_e.trans he
  have ha : a ≤ x := le_trans (by norm_num [a] : a ≤ 4/5) hx
  have hb : b ≤ x := le_trans (by norm_num [b,gap] : b ≤ 4/5) hx
  have hnil : ∀ u ∈ ([] : List ℝ), 0 ≤ u := by simp
  have hx₀ : X [x] c = c := (X_inert hnil hc).trans (ramp_pos c_pos.le)
  have hx₁ : X [x] e = e := (X_inert hnil he).trans (ramp_pos (c_pos.le.trans c_le_e))
  have hy : Y [x] e = e ^ 2 :=
    (Y_inert hnil he).trans (congrArg (· ^ 2) (ramp_pos (c_pos.le.trans c_le_e)))
  have hA : X [x] a = a := (X_inert hnil ha).trans (ramp_pos a_pos.le)
  have hB : X [x] b = b := (X_inert hnil hb).trans (ramp_pos b_pos.le)
  rw [UV, AB, rawV, hx₀, hx₁, hy, V_primitive, hA, hB, U, hx₀, div_pow,
      Real.sq_sqrt c_pos.le, ratio]
  have hca := c_pos.ne'
  have haa := a_pos.ne'
  constructor
  · field_simp
  constructor <;> field_simp

lemma AB_range {l : List ℝ} (hx : 0 ≤ X l a) (hA : X l a ≤ a)
    (hy : 0 ≤ X l b) (hB : X l b ≤ b) : 0 ≤ A l * B l ∧ A l * B l ≤ b := by
  rw [AB]
  refine ⟨div_nonneg (mul_nonneg hx hy) a_pos.le, (div_le_iff₀ a_pos).mpr ?_⟩
  rw [mul_comm b a]
  exact mul_le_mul hA hB hy a_pos.le

theorem legal_one {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A [x] * B [x] ∧ A [x] * B [x] ≤ b := by
  obtain ⟨h₀, h₁, _⟩ := X_one a_pos.le hx
  obtain ⟨h₂, h₃, _⟩ := X_one b_pos.le hx
  exact AB_range h₀ h₁ h₂ h₃

theorem legal_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ A [x,y] * B [x,y] ∧ A [x,y] * B [x,y] ≤ b := by
  obtain ⟨h₀, _, _, h₁⟩ := X_two a_pos.le hx hy
  obtain ⟨h₂, _, _, h₃⟩ := X_two b_pos.le hx hy
  exact AB_range h₀ h₁ h₂ h₃

/-- The part of the two-factor layer that a prime-only comparison would lose. -/
theorem two_factor_reading {x y : ℝ} (h₁ : a ≤ x) (h₂ : x ≤ b) (h₃ : b ≤ y) :
    A [x,y] ^ 2 = a ∧ A [x,y] * B [x,y] = x := by
  have h₀ := a_pos.le.trans h₁
  have hz : ∀ u ∈ [x], 0 ≤ u := by simp [h₀]
  have hs (s : ℝ) : X [x,y] s = X [y,x] s := diff_perm ramp (List.Perm.swap y x []) s
  have hA : X [x,y] a = a := by
    rw [hs, X_inert hz ((h₁.trans h₂).trans h₃), X_inert (by simp) h₁]
    exact ramp_pos a_pos.le
  have hB : X [x,y] b = x := by
    rw [hs, X_inert hz h₃]
    simp only [X, diff, ramp_pos b_pos.le, ramp_pos (sub_nonneg.mpr h₂)]
    ring
  rw [AB, A, hA, hB, div_pow, Real.sq_sqrt a_pos.le]
  have ha := a_pos.ne'
  constructor <;> field_simp

theorem second_layer_exceeds : c < c / d₀ * (b - a) := by
  norm_num [a,b,c,d₀,e,gap,j,beta]

end SpectralChen.Wave
