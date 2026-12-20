import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Finite frame inequalities on a nonnegative real measure. The dual estimate
applies to an arbitrary physical signal on the rows. -/

open scoped BigOperators
open Finset

namespace Second.Frames
noncomputable section

variable {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (w : ι → ℝ) (u : κ → ι → ℝ)

def synth (v : κ → ℝ) (x : ι) : ℝ := ∑ j ∈ cols, v j * u j x

def moment (s : ι → ℝ) (j : κ) : ℝ := ∑ x ∈ rows, w x * s x * u j x

def energy (s : ι → ℝ) : ℝ := ∑ x ∈ rows, w x * (s x)^2

def gram (j k : κ) : ℝ := ∑ x ∈ rows, w x * u j x * u k x

theorem gram_symm (j k : κ) :
    gram rows w u j k = gram rows w u k j := by
  unfold gram
  apply sum_congr rfl
  intro x _
  ring

theorem energy_synth (v : κ → ℝ) :
    energy rows w (synth cols u v) =
      ∑ j ∈ cols, ∑ k ∈ cols, gram rows w u j k * v j * v k := by
  unfold energy synth gram
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro x hx
  ring

theorem inner_synth (s : ι → ℝ) (v : κ → ℝ) :
    (∑ x ∈ rows, w x * s x * synth cols u v x) =
      ∑ j ∈ cols, moment rows w u s j * v j := by
  unfold synth moment
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro x hx
  ring

def rowPrice (A : κ → κ → ℝ) (h : κ → ℝ) (j : κ) : ℝ :=
  (∑ k ∈ cols, A j k * h k) / h j

theorem rowPrice_nonneg (A : κ → κ → ℝ) (h : κ → ℝ)
    (hA : ∀ j k, j ∈ cols → k ∈ cols → 0 ≤ A j k)
    (hh : ∀ j ∈ cols, 0 < h j) {j : κ} (hj : j ∈ cols) :
    0 ≤ rowPrice cols A h j := by
  exact div_nonneg (sum_nonneg fun k hk => mul_nonneg (hA j k hj hk) (hh k hk).le)
    (hh j hj).le

theorem weighted_pair_bound {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |x * y| ≤ (b/a*x^2 + a/b*y^2)/2 := by
  rw [abs_mul]
  have hr : 0 < a*b := mul_pos ha hb
  have hs : 0 ≤ (b * |x| - a * |y|)^2 := sq_nonneg _
  rw [show (b * |x| - a * |y|)^2 = b^2*x^2 + a^2*y^2 -
      2*(a*b)*(|x| * |y|) by rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs]; ring] at hs
  have he : (a*b)*((b/a*x^2+a/b*y^2)/2) =
      (b^2*x^2 + a^2*y^2)/2 := by field_simp
  apply le_of_mul_le_mul_left _ hr
  rw [he]
  linarith

/-- A symmetric entrywise error majorant gives a diagonal quadratic-form bound. -/
theorem diagonal_gram [DecidableEq κ] (A : κ → κ → ℝ) (h P : κ → ℝ) (M : ℝ)
    (hA : ∀ j k, j ∈ cols → k ∈ cols → 0 ≤ A j k)
    (hAs : ∀ j k, A j k = A k j)
    (hh : ∀ j ∈ cols, 0 < h j)
    (hP : ∀ j ∈ cols, P j ≤ M)
    (herr : ∀ j k, j ∈ cols → k ∈ cols →
      |gram rows w u j k - (if j = k then P j else 0)| ≤ A j k)
    (v : κ → ℝ) :
    energy rows w (synth cols u v) ≤
      ∑ j ∈ cols, (M + rowPrice cols A h j) * (v j)^2 := by
  rw [energy_synth]
  have hsingle (j k : κ) (hj : j ∈ cols) (hk : k ∈ cols) :
      gram rows w u j k * v j * v k ≤
        (if j = k then M else 0) * v j * v k +
          (A j k * (h k / h j * (v j)^2) +
           A j k * (h j / h k * (v k)^2))/2 := by
    let c := gram rows w u j k - (if j = k then P j else 0)
    have hc : c * (v j * v k) ≤ A j k * |v j * v k| := by
      calc
        _ ≤ |c * (v j * v k)| := le_abs_self _
        _ = |c| * |v j * v k| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (herr j k hj hk) (abs_nonneg _)
    have hp := mul_le_mul_of_nonneg_left (weighted_pair_bound (x := v j) (y := v k)
      (hh j hj) (hh k hk)) (hA j k hj hk)
    have hd : (if j = k then P j else 0) * v j * v k ≤
        (if j = k then M else 0) * v j * v k := by
      split_ifs with h
      · subst k
        simpa only [pow_two, ← mul_assoc] using
          mul_le_mul_of_nonneg_right (hP j hj) (sq_nonneg (v j))
      · rfl
    dsimp [c] at hc
    linarith only [hc, hp, hd]
  refine (sum_le_sum fun j hj => sum_le_sum fun k hk => hsingle j k hj hk).trans_eq ?_
  simp only [sum_add_distrib]
  simp only [← sum_div, sum_add_distrib]
  have hd (j : κ) (hj : j ∈ cols) :
      (∑ k ∈ cols, (if j = k then M else 0)*v j*v k) = M * (v j)^2 := by
    classical
    rw [sum_eq_single j]
    · simp [pow_two, mul_assoc]
    · intro k hk hkj
      simp [Ne.symm hkj]
    · simp [hj]
  have hs (j : κ) :
      (∑ k ∈ cols, A j k * (h k / h j * (v j)^2)) =
        rowPrice cols A h j * (v j)^2 := by
    unfold rowPrice
    rw [sum_div, sum_mul]
    apply sum_congr rfl
    intro k hk
    ring
  have ht : (∑ j ∈ cols, ∑ k ∈ cols, A j k * (h j / h k * (v k)^2)) =
      ∑ j ∈ cols, rowPrice cols A h j * (v j)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← hs]
    apply sum_congr rfl
    intro k hk
    rw [hAs k j]
  rw [show (∑ j ∈ cols, ∑ k ∈ cols, (if j = k then M else 0) * v j * v k) =
    ∑ j ∈ cols, M * (v j)^2 from sum_congr rfl hd]
  rw [show (∑ j ∈ cols, ∑ k ∈ cols, A j k * (h k / h j * (v j)^2)) =
    ∑ j ∈ cols, rowPrice cols A h j * (v j)^2 from sum_congr rfl (fun j _ => hs j)]
  rw [ht]
  simp [add_mul, sum_add_distrib]

/-- A diagonal bound on the entire synthesis space implies a dual Bessel
inequality for the true row signal. -/
theorem bessel_diagonal (D : κ → ℝ)
    (hw : ∀ x ∈ rows, 0 ≤ w x)
    (hD : ∀ j ∈ cols, 0 < D j)
    (hgram : ∀ v : κ → ℝ, energy rows w (synth cols u v) ≤
      ∑ j ∈ cols, D j * (v j)^2)
    (s : ι → ℝ) :
    (∑ j ∈ cols, (moment rows w u s j)^2 / D j) ≤ energy rows w s := by
  let v j := moment rows w u s j / D j
  have hp : ∀ j ∈ cols, D j * (v j)^2 = (moment rows w u s j)^2 / D j := by
    intro j hj
    dsimp [v]
    field_simp [(hD j hj).ne']
  have hm : ∀ j ∈ cols, moment rows w u s j * v j =
      (moment rows w u s j)^2 / D j := by
    intro j hj
    dsimp [v]
    ring
  have h1 := hgram v
  rw [sum_congr rfl hp] at h1
  have h2 : 0 ≤ ∑ x ∈ rows, w x * (s x - synth cols u v x)^2 :=
    sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have h3 : (∑ x ∈ rows, w x * (s x - synth cols u v x)^2) =
      energy rows w s - 2*(∑ x ∈ rows, w x * s x * synth cols u v x) +
        energy rows w (synth cols u v) := by
    unfold energy
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    ring
  rw [h3, inner_synth, sum_congr rfl hm] at h2
  linarith

end
end Second.Frames



