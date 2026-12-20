import Second.Frames.Physical

/-! Uniform Bessel bound with the true mass-weighted omissions. The
weighted Jensen step retains the square of the fraction of retained columns. -/

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

theorem uniform_indicator_bound {κ : Type*} (cols : Finset κ) (h θ : κ → ℝ)
    (D Y ε : ℝ) (hD : 0 < D) (hY : 0 ≤ Y) (hε : ε < 1)
    (hG : 0 < columnMass cols h)
    (hloss : (∑ j ∈ cols, (h j)^2*θ j) ≤ columnMass cols h*ε)
    (hb : (∑ j ∈ cols, (Y*h j*(1-θ j))^2) ≤ D*Y) :
    Y ≤ D/(columnMass cols h*(1-ε)^2) := by
  set G := columnMass cols h
  have hJ := sum_mul_sq_le_sq_mul_sq cols h (fun j => h j*(1-θ j))
  have hl : G*(1-ε) ≤ ∑ j ∈ cols, h j*(h j*(1-θ j)) := by
    have he : (∑ j ∈ cols, h j*(h j*(1-θ j))) = G -
        ∑ j ∈ cols, (h j)^2*θ j := by
      unfold G columnMass
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      ring
    rw [he]
    linarith only [hloss]
  have hGη : 0 < G*(1-ε) := mul_pos hG (sub_pos.2 hε)
  have hl' := (pow_le_pow_left₀ hGη.le hl 2).trans hJ
  have hJ' : G*(1-ε)^2 ≤ ∑ j ∈ cols, (h j*(1-θ j))^2 := by
    apply le_of_mul_le_mul_left _ hG
    convert hl' using 1 <;> simp [G, columnMass] <;> ring
  have hfactor : Y^2*(∑ j ∈ cols, (h j*(1-θ j))^2) ≤ D*Y := by
    rw [mul_sum]
    exact (le_of_eq (sum_congr rfl (fun j _ => by ring))).trans hb
  have hy' := (mul_le_mul_of_nonneg_left hJ' (sq_nonneg Y)).trans hfactor
  have hden : 0 < G*(1-ε)^2 := mul_pos hG (sq_pos_of_pos (sub_pos.2 hε))
  rcases eq_or_lt_of_le hY with h0 | hpos
  · rw [← h0]
    exact div_nonneg hD.le hden.le
  · apply (le_div_iff₀ hden).mpr
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hy']

variable {ι : Type*} [DecidableEq ι] (rows sel : Finset ι)
    (w : ι → ℝ) (n : ι → ℕ) (N K U : ℕ)

theorem physical_uniform_bound (hsel : sel ⊆ rows) (hw : ∀ x ∈ rows, 0 ≤ w x)
    (htrue : ∀ x ∈ sel, (N-n x).Prime ∧ U < N-n x)
    (D ε : ℝ) (hD : 0 < D) (hε : ε < 1) (hU : 1 ≤ U)
    (hrow : ∀ x ∈ sel, (∑ d ∈ (labels K N U).filter
        (fun d => lost d (n x)), (colH d)^2) ≤ columnMass (labels K N U) colH * ε)
    (hgram : ∀ v : Finset ℕ → ℝ,
      energy rows w (synth (labels K N U) (fun d x => column N d (n x)) v) ≤
         D*(∑ d ∈ labels K N U, (v d)^2)) :
    trueMass sel w ≤ D/(columnMass (labels K N U) colH*(1-ε)^2) := by
  let J := labels K N U
  let Y := trueMass sel w
  have hY : 0 ≤ Y := sum_nonneg fun x hx => hw x (hsel hx)
  have hG := columnMass_pos K N hU
  rcases eq_or_lt_of_le hY with hzero | hy
  · change Y ≤ _
    rw [← hzero]
    positivity
  let θ := omittedFraction sel w n
  have hloss : (∑ d ∈ J, (colH d)^2 * θ d) ≤ columnMass J colH * ε := by
    have hh := sum_badMass sel w n N K U (fun x hx => hw x (hsel hx)) ε hrow
    change (∑ d ∈ J, (colH d)^2 * (badMass sel w n d / Y)) ≤ _
    simp_rw [← mul_div_assoc]
    rw [← sum_div, div_le_iff₀ hy]
    exact hh.trans_eq (by ring)
  have hb := bessel_uniform rows J w (fun d x => column N d (n x))
    D hw hD hgram (actualSignal sel)
  rw [energy_signal rows sel w hsel] at hb
  have he (d : Finset ℕ) (hd : d ∈ J) :
      moment rows w (fun d x => column N d (n x)) (actualSignal sel) d =
        Y*colH d*(1-θ d) := by
    rw [moment_signal rows sel w n N K U hsel htrue hd]
    change colH d*(Y-badMass sel w n d) =
      Y*colH d*(1-badMass sel w n d/Y)
    field_simp [hy.ne']
  have hh : (∑ d ∈ J, (Y*colH d*(1-θ d))^2) ≤ D*Y :=
    (le_of_eq (sum_congr rfl (fun d hd => by rw [he d hd]))).trans hb
  exact uniform_indicator_bound J colH θ D Y ε hD hY hε hG hloss hh

end
end Second.Frames

