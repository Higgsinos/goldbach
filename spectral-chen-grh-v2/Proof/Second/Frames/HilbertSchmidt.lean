import Second.Frames.Gram

/-! The Hilbert–Schmidt upper bound on the nonprincipal Gram matrix and
its dual consequence for the analysis of a row signal. -/

open scoped BigOperators
open Finset

namespace Second.Frames
noncomputable section

variable {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (w : ι → ℝ) (u : κ → ι → ℝ)

theorem hilbertSchmidt_gram [DecidableEq κ] (A : κ → κ → ℝ)
    (P : κ → ℝ) (M δ : ℝ)
    (hA : ∀ j k, j ∈ cols → k ∈ cols → 0 ≤ A j k)
    (hP : ∀ j ∈ cols, P j ≤ M)
    (herr : ∀ j k, j ∈ cols → k ∈ cols →
      |gram rows w u j k - (if j = k then P j else 0)| ≤ A j k)
    (hδ : 0 ≤ δ)
    (hsq : (∑ j ∈ cols, ∑ k ∈ cols, (A j k)^2) ≤ δ^2)
    (v : κ → ℝ) :
    energy rows w (synth cols u v) ≤
      (M+δ) * (∑ j ∈ cols, (v j)^2) := by
  rw [energy_synth]
  have hentry (j k : κ) (hj : j ∈ cols) (hk : k ∈ cols) :
      gram rows w u j k * v j * v k ≤
        (if j = k then M else 0) * v j * v k + A j k * |v j * v k| := by
    let c := gram rows w u j k - (if j = k then P j else 0)
    have hc : c * (v j * v k) ≤ A j k * |v j * v k| := by
      calc
        _ ≤ |c * (v j * v k)| := le_abs_self _
        _ = |c| * |v j * v k| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (herr j k hj hk) (abs_nonneg _)
    have hd : (if j = k then P j else 0) * v j * v k ≤
        (if j = k then M else 0) * v j * v k := by
      split_ifs with h
      · subst k
        simpa only [pow_two, ← mul_assoc] using
          mul_le_mul_of_nonneg_right (hP j hj) (sq_nonneg (v j))
      · rfl
    dsimp [c] at hc
    linarith only [hc, hd]
  refine (sum_le_sum fun j hj => sum_le_sum fun k hk => hentry j k hj hk).trans ?_
  simp only [sum_add_distrib]
  have hd (j : κ) (hj : j ∈ cols) :
      (∑ k ∈ cols, (if j = k then M else 0)*v j*v k) = M * (v j)^2 := by
    rw [sum_eq_single j]
    · simp [pow_two, mul_assoc]
    · intro k hk hkj
      simp [Ne.symm hkj]
    · simp [hj]
  rw [sum_congr rfl hd, ← mul_sum, add_mul]
  gcongr
  have hc := sum_mul_sq_le_sq_mul_sq (cols ×ˢ cols)
    (fun p => A p.1 p.2) (fun p => |v p.1 * v p.2|)
  simp only [sum_product, sq_abs, mul_pow] at hc
  have hvv : (∑ j ∈ cols, ∑ k ∈ cols, (v j)^2 * (v k)^2) =
      (∑ j ∈ cols, (v j)^2)^2 := by
    simp_rw [← mul_sum, ← sum_mul, pow_two]
  rw [hvv] at hc
  have hsqv := mul_le_mul_of_nonneg_right hsq (sq_nonneg (∑ j ∈ cols, (v j)^2))
  have h2 := hc.trans hsqv
  rw [← mul_pow] at h2
  have hn : 0 ≤ δ * ∑ j ∈ cols, (v j)^2 :=
    mul_nonneg hδ (sum_nonneg fun j _ => sq_nonneg (v j))
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hn h2

theorem bessel_uniform (D : ℝ)
    (hw : ∀ x ∈ rows, 0 ≤ w x)
    (hD : 0 < D)
    (hgram : ∀ v : κ → ℝ, energy rows w (synth cols u v) ≤
      D * (∑ j ∈ cols, (v j)^2)) (s : ι → ℝ) :
    (∑ j ∈ cols, (moment rows w u s j)^2) ≤ D * energy rows w s := by
  have h := bessel_diagonal rows cols w u (fun _ => D) hw (fun _ _ => hD)
    (fun v => by rw [← mul_sum]; exact hgram v) s
  rw [← sum_div] at h
  exact (div_le_iff₀ hD).1 h |>.trans_eq (mul_comm _ _)

end
end Second.Frames
