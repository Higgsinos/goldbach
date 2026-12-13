import SpectralChen.CubatureTriangle

/-!
# Lower sums for the second and third column layers

The affine minorant of a square divided by a positive denominator works
also on cells touching a coordinate plane. Only almost-everywhere positivity
is used. The quotient itself need not be known integrable to use the lemma.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem minorant {f : Ω → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hn : 0 ≤ᵐ[μ] (fun x => max (f x) 0) := Eventually.of_forall fun _ => le_max_right _ _
  have he := integral_mono hf hf.pos_part (fun x => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part hn]
  exact lintegral_congr fun x => by simp

theorem lower_cell {f q : Ω → ℝ} (hf : Integrable f μ) (hq : Integrable q μ)
    (hp : ∀ᵐ x ∂μ, 0 < q x) :
    ENNReal.ofReal ((∫ x, f x ∂μ)^2 / ∫ x, q x ∂μ) ≤
    ∫⁻ x, ENNReal.ofReal ((f x)^2 / q x) ∂μ := by
  let k := (∫ x, f x ∂μ) / ∫ x, q x ∂μ
  let F := fun x => (2*k)*f x - k^2*q x
  have h₁ := hf.const_mul (2*k)
  have h₂ := hq.const_mul (k^2)
  have hi : Integrable F μ := h₁.sub h₂
  have he : (∫ x, F x ∂μ) = (∫ x, f x ∂μ)^2 / ∫ x, q x ∂μ := by
    unfold F
    rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul]
    have hx := plane_exact 0 (∫ x, f x ∂μ) (∫ x, q x ∂μ)
    unfold plane gram at hx
    unfold k
    linarith only [hx]
  rw [← he]
  refine (minorant hi).trans (lintegral_mono_ae ?_)
  filter_upwards [hp] with x hx
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hx]
  unfold F
  nlinarith only [sq_nonneg (f x - k * q x)]

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Shape Wave Cubature

def columnDensity (l : List ℝ) := weighted (fun q => ENNReal.ofReal (V₀ q ^ 2)) l

theorem weighted_eq {l : List ℝ} (h : ∀ x ∈ l, 0 < x) (f : ℝ) :
    (l.map (fun x => (ENNReal.ofReal x)⁻¹)).prod * ENNReal.ofReal f =
      ENNReal.ofReal (f/l.prod) := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have hp : 0 < x := h _ (by simp)
    rw [List.map_cons,List.prod_cons,List.prod_cons,mul_assoc,
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht)), ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_mul (inv_pos.mpr hp).le]
    congr 1
    ring

theorem column_eq {l : List ℝ} (h : ∀ x ∈ l, 0 < x) :
    columnDensity l = ENNReal.ofReal ((V₀ l)^2 / l.prod) :=
  weighted_eq h _

theorem column_cell {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → List ℝ}
    (hp : ∀ᵐ x ∂μ, ∀ t ∈ L x, 0 < t)
    (hf : Integrable (fun x => V₀ (L x)) μ) (hq : Integrable (fun x => (L x).prod) μ) :
    ENNReal.ofReal ((∫ x, V₀ (L x) ∂μ)^2 / ∫ x, (L x).prod ∂μ) ≤
      ∫⁻ x, columnDensity (L x) ∂μ := by
  refine (lower_cell hf hq (hp.mono fun _ h => List.prod_pos h)).trans_eq ?_
  exact lintegral_congr_ae (hp.mono fun _ h => (column_eq h).symm)

end SpectralChen.Endpoint
