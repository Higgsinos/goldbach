import SpectralChen.MellinRaw
import SpectralChen.MellinVertical

/-! # Pointwise limits for the raw two- and four-frequency kernels -/

noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def line (s : ℝ) : ℂ := 1+s*Complex.I
def shift (N : ℕ) (s : ℝ) := line s / (Real.log N : ℂ)
def form (s t : ℝ) := line s*line t/(line s+line t)

lemma line_ne (s : ℝ) : line s ≠ 0 := by
  intro h
  simpa [line] using congrArg Complex.re h

lemma line_add_ne (s t : ℝ) : line s+line t ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num [line] at hh

lemma shift_pos {N : ℕ} (hN : 1 < N) (s : ℝ) : 0 < (shift N s).re := by
  have hn := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  rw [shift,Complex.div_ofReal_re]
  simp [line,hn]

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}

lemma shift_small (h : Tendsto N l atTop) (s : ℝ) :
    ∀ᶠ i in l, Central (Real.log (N i)) (shift (N i) s) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (|s|^2))] with i hi hs
  exact center_line hi ((Real.le_sqrt (abs_nonneg _) (Real.log_natCast_nonneg _)).mpr hs)

theorem shift_Z (h : Tendsto N l atTop) (s t : ℝ) :
    Tendsto (fun i => (Real.log (N i) : ℂ)*Z (shift (N i) s) (shift (N i) t)) l
      (𝓝 (form s t)) :=
  center (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h))
    (line_ne s) (line_ne t) (line_add_ne s t)

lemma series_ne (n : ℕ) : (singularSeries n : ℂ) ≠ 0 := by
  exact_mod_cast (singularSeries_pos n).ne'

theorem K₁_limit (h : Tendsto N l atTop) (he : ∀ᶠ i in l, 2 ∣ N i) (s t : ℝ) :
    Tendsto (fun i => (Real.log (N i) : ℂ)*K₁ (N i) (shift (N i) s) (shift (N i) t) /
      singularSeries (N i)) l (𝓝 (form s t)) := by
  have hr := Kernel.residue_limit (K := fun i => .single (shift (N i) s) (shift (N i) t))
    h ((shift_small h s).and (shift_small h t))
  have ht := hr.mul (shift_Z h s t)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [he,h.eventually (eventually_gt_atTop 1)] with i hi hn
  rw [K₁_eq (by omega) hi (shift_pos hn s) (shift_pos hn t),← mul_assoc _ _ (singularSeries _ : ℂ),
    mul_div_cancel_right₀ _ (series_ne _)]
  ring

theorem K₂_limit (h : Tendsto N l atTop) (he : ∀ᶠ i in l, 2 ∣ N i) (s t a b : ℝ) :
    Tendsto (fun i => (Real.log (N i) : ℂ)^2 *
      K₂ (N i) (shift (N i) s) (shift (N i) t) (shift (N i) a) (shift (N i) b) /
      singularSeries (N i)) l (𝓝 (form s t * form a b)) := by
  have hr := Kernel.residue_limit (K := fun i => .double (shift (N i) s) (shift (N i) t)
    (shift (N i) a) (shift (N i) b)) h ((shift_small h s).and ((shift_small h t).and
    ((shift_small h a).and (shift_small h b))))
  have ht := hr.mul ((shift_Z h s t).mul (shift_Z h a b))
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [he,h.eventually (eventually_gt_atTop 1)] with i hi hn
  rw [K₂_eq (by omega) hi (shift_pos hn s) (shift_pos hn t) (shift_pos hn a) (shift_pos hn b),
    ← mul_assoc _ _ (singularSeries _ : ℂ),mul_div_cancel_right₀ _ (series_ne _)]
  ring

end SpectralChen.Mellin
