import Second.Frames.Gram

/-! The inverse diagonal retains a nonnegative variance. Applying this
identity to the actual moments of an indicator gives its mass bound. -/

open scoped BigOperators
open Finset

namespace Second.Frames
noncomputable section

variable {κ : Type*} (cols : Finset κ)

/-- The finite weighted inverse-diagonal identity. -/
theorem inverse_diagonal (p B : κ → ℝ) (M b : ℝ)
    (hp : ∑ j ∈ cols, p j = 1)
    (hb : ∑ j ∈ cols, p j * B j = b)
    (hM : M + b ≠ 0)
    (hD : ∀ j ∈ cols, M + B j ≠ 0) :
    (∑ j ∈ cols, p j / (M+B j)) =
      1/(M+b) + ∑ j ∈ cols, p j * (B j-b)^2 / ((M+b)^2*(M+B j)) := by
  have he (j : κ) (hj : j ∈ cols) :
      p j / (M+B j) = p j/(M+b) -
        p j*(B j-b)/(M+b)^2 + p j*(B j-b)^2/((M+b)^2*(M+B j)) := by
    field_simp [hM, hD j hj]
    ring
  rw [sum_congr rfl he, sum_add_distrib, sum_sub_distrib, ← sum_div, hp]
  have hzero : (∑ j ∈ cols, p j*(B j-b)/(M+b)^2) = 0 := by
    rw [← sum_div]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, hb, one_mul, sub_self, zero_div]
  rw [hzero, sub_zero]

def columnMass (h : κ → ℝ) : ℝ := ∑ j ∈ cols, (h j)^2

def meanPrice (h B : κ → ℝ) : ℝ :=
    (∑ j ∈ cols, (h j)^2 * B j) / columnMass cols h

theorem meanPrice_nonneg (h B : κ → ℝ)
    (hB : ∀ j ∈ cols, 0 ≤ B j) :
    0 ≤ meanPrice cols h B := by
  exact div_nonneg (sum_nonneg fun j hj => mul_nonneg (sq_nonneg _) (hB j hj))
    (sum_nonneg fun j _ => sq_nonneg _)

theorem inverse_mass_lower (h B : κ → ℝ) (M : ℝ)
    (hM : 0 < M) (hB : ∀ j ∈ cols, 0 ≤ B j)
    (hG : 0 < columnMass cols h) :
    columnMass cols h / (M + meanPrice cols h B) ≤
      ∑ j ∈ cols, (h j)^2 / (M + B j) := by
  set G := columnMass cols h
  set b := meanPrice cols h B
  have hb : 0 ≤ b := meanPrice_nonneg cols h B hB
  have hD (j : κ) (hj : j ∈ cols) : 0 < M+B j := by linarith [hB j hj]
  have hMb : 0 < M+b := by linarith
  have hweight : ∑ j ∈ cols, (h j)^2 / G = 1 := by
    rw [← sum_div]
    exact div_self hG.ne'
  have hmean : ∑ j ∈ cols, ((h j)^2 / G) * B j = b := by
    dsimp only [b, meanPrice]
    rw [sum_div]
    apply sum_congr rfl
    intro j hj
    ring
  have eq := inverse_diagonal cols (fun j => (h j)^2/G) B M b hweight hmean
    hMb.ne' (fun j hj => (hD j hj).ne')
  have hv : 0 ≤ ∑ j ∈ cols, ((h j)^2/G)*(B j-b)^2/((M+b)^2*(M+B j)) := by
    apply sum_nonneg
    intro j hj
    exact div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hG.le) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (hD j hj).le)
  have hineq : 1/(M+b) ≤ ∑ j ∈ cols, ((h j)^2/G)/(M+B j) := by
    linarith only [eq, hv]
  have hh := mul_le_mul_of_nonneg_left hineq hG.le
  rw [mul_div, mul_one, mul_sum] at hh
  refine hh.trans_eq (sum_congr rfl ?_)
  intro j hj
  field_simp [hG.ne']

/-- The true column loss on a reflected prime is allowed to vary by column. -/
theorem indicator_bound (h B θ : κ → ℝ) (M Y ε : ℝ)
    (hM : 0 < M) (hB : ∀ j ∈ cols, 0 ≤ B j)
    (hG : 0 < columnMass cols h) (hY : 0 ≤ Y)
    (hθ : ∀ j ∈ cols, 0 ≤ θ j)
    (hloss : (∑ j ∈ cols, (h j)^2 * θ j) ≤ columnMass cols h * ε)
    (hden : 0 < 1-2*ε*(1+meanPrice cols h B/M))
    (hBessel : (∑ j ∈ cols, (Y*h j*(1-θ j))^2/(M+B j)) ≤ Y) :
    Y ≤ (M+meanPrice cols h B)/(columnMass cols h *
      (1-2*ε*(1+meanPrice cols h B/M))) := by
  set G := columnMass cols h
  set b := meanPrice cols h B
  have hb : 0 ≤ b := meanPrice_nonneg cols h B hB
  have hMb : 0 < M+b := by linarith
  have hD (j : κ) (hj : j ∈ cols) : 0 < M+B j := by linarith [hB j hj]
  have hinv := inverse_mass_lower cols h B M hM hB hG
  have hprice : (∑ j ∈ cols, (h j)^2 * θ j / (M+B j)) ≤ G*ε/M := by
    refine (sum_le_sum fun j hj => div_le_div_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (hθ j hj)) hM (by linarith [hB j hj])).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right hloss hM.le
  have hquad : (∑ j ∈ cols, (h j)^2 / (M+B j)) -
        2*(∑ j ∈ cols, (h j)^2 * θ j / (M+B j)) ≤
      ∑ j ∈ cols, (h j*(1-θ j))^2 / (M+B j) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro j hj
    have hsame : ((h j)^2 / (M+B j)) - 2*((h j)^2*θ j/(M+B j)) =
        ((h j)^2*(1-2*θ j))/(M+B j) := by ring
    rw [hsame]
    apply div_le_div_of_nonneg_right _ (hD j hj).le
    have hh := mul_nonneg (sq_nonneg (h j)) (sq_nonneg (θ j))
    nlinarith only [hh]
  have hs : G/(M+b)-2*(G*ε/M) ≤
      ∑ j ∈ cols, (h j*(1-θ j))^2/(M+B j) := by
    linarith only [hinv, hprice, hquad]
  have heq : G/(M+b)-2*(G*ε/M) =
     (G*(1-2*ε*(1+b/M)))/(M+b) := by
    field_simp [hMb.ne', hM.ne']
  rw [heq] at hs
  have hB' : Y^2*(∑ j ∈ cols, (h j*(1-θ j))^2/(M+B j)) ≤ Y := by
    rw [mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hBessel
    intro j hj
    ring
  have hc := (mul_le_mul_of_nonneg_left hs (sq_nonneg Y)).trans hB'
  have hnonneg : 0 ≤ (M+b)/(G*(1-2*ε*(1+b/M))) := by positivity
  rcases eq_or_lt_of_le hY with h0 | hy
  · simpa [← h0] using hnonneg
  · have hh : 0 < G*(1-2*ε*(1+b/M)) := mul_pos hG hden
    apply (le_div_iff₀ hh).2
    have hc' : Y * (Y * (G*(1-2*ε*(1+b/M))/(M+b))) ≤ Y*1 := by
      convert hc using 1 <;> ring
    have hz := le_of_mul_le_mul_left hc' hy
    rw [← mul_div_assoc] at hz
    have hf := (div_le_iff₀ hMb).1 hz
    simpa using hf

end
end Second.Frames

