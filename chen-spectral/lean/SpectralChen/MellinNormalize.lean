import SpectralChen.MellinLocal
import SpectralChen.SingularSeries

/-! # Exact primewise removal of the two zeta quotients -/

noncomputable section
namespace SpectralChen.Mellin

def base (t : ℝ) : ℂ := (1-2*(t:ℂ))/(1-(t:ℂ))^2

variable {t : ℝ} {x y z w : ℂ}

lemma Local.one_sub_ne (h : Local t x y) : 1-(t:ℂ) ≠ 0 := by
  have hh : (1:ℝ)-t ≠ 0 := by linarith [h.small]
  exact_mod_cast hh

theorem Local.A_cancel (h : Local t x y) :
    A t x y * Zp t x y = 1-(t:ℂ) := div_mul_cancel₀ _ h.Zp_ne

theorem Local.R₁_cancel (h : Local t x y) (ht : t ≤ 1/3) :
    R₁ t x y * Zp t x y * base t = 1+(t:ℂ)*B x y/(1-(t:ℂ)) := by
  have hn : 1-2*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [odd_lower ht])
  rw [R₁,mul_assoc _ (A t x y),h.A_cancel,base,one_add_div hn]
  field_simp [hn,h.one_sub_ne]
  unfold B S
  ring

theorem Local.R₂_cancel (h : Local t x y) (g : Local t z w) (ht : t ≤ 1/3) :
    R₂ t x y z w * Zp t x y * Zp t z w * base t =
      1+(t:ℂ)*(B x y+B z w) := by
  have hn : 1-2*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [odd_lower ht])
  rw [R₂,mul_right_comm _ (A t z w),mul_assoc _ (A t x y),h.A_cancel,
    mul_assoc _ (A t z w),g.A_cancel,base,one_add_div hn]
  field_simp [hn,h.one_sub_ne]
  unfold B S
  ring

theorem Local.star_cancel (h : Local t x y) (ht : t ≤ 1/3) :
    star t x y * Zp t x y * base t = (t:ℂ)*B x y/(1-(t:ℂ)) := by
  have hn : 1-2*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [odd_lower ht])
  rw [star,mul_assoc _ (A t x y),h.A_cancel,base]
  field_simp [hn,h.one_sub_ne]
  exact mul_div_cancel_right₀ _ (by simpa only [mul_comm] using hn)

theorem base_value {p : ℕ} (hp : 2 < p) :
    base (1/p) = 1-1/((p:ℂ)-1)^2 := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hn : (p:ℂ)-1 ≠ 0 := by exact_mod_cast (show (p:ℝ)-1 ≠ 0 by linarith)
  have h0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  unfold base
  push_cast
  rw [show 1-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp]
  field_simp
  ring

theorem base_index (i : ℕ) (hi : (i+3).Prime) :
    base (1/((i:ℝ)+3)) = (baseFactor i : ℂ) := by
  have h := base_value (p := i+3) (by omega)
  simp only [baseFactor,ite_eq_left hi]
  push_cast at *
  rw [h,show (i:ℂ)+3-1=(i:ℂ)+2 by ring]

end SpectralChen.Mellin
