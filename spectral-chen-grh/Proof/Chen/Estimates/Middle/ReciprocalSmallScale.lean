import Chen.Estimates.Middle.ReciprocalSmallCell

noncomputable section
namespace SignedReflection.Reciprocal
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered Targets Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Window.Fast.Core
open SpectralChen.Resolvent.Finite (lower prec prec_pos lower_le)
variable {h z y e N : ℕ} {d : Cell} (g : Core h z y) (f : Fits d h z y)
include g f

lemma price_scale (hlw : 0 < lower (y-2) 256) :
    3*d.b/2 * (factor d * ((priceθ h z y e:ℝ)/D) + Small.cost (radius y)*((priceS h z y e:ℝ)/D)) ≤
      (priceM h z y e:ℝ)/D := by
  have hd := D_pos
  have hh : (h:ℝ) > 0 := by have := g.hb; positivity
  have hy : (y:ℝ) > 2 := by exact_mod_cast (show 2 < y by have := g.hy; omega)
  have hyy := sub_pos.mpr hy
  have h₁ : 896 ≤ 10*h := by have := g.hb; omega
  have h₂ : 2 ≤ y := by have := g.hy; omega
  rw [mul_add,priceM,Nat.cast_add,add_div]
  apply add_le_add
  · apply le_trans _ (up_scale (show 0 < ((5120:ℕ):ℝ) by norm_num))
    rw [factor,f.hb,Nat.cast_mul,Nat.cast_sub h₁]
    push_cast
    exact le_of_eq (by field_simp; ring)
  · have hlw' : 0 < (lower (y-2) 256:ℝ) := by exact_mod_cast hlw
    have h₀ : 0 < (↑(2*10000*(y-2)*lower (y-2) 256:ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h₂]
      push_cast
      positivity
    apply le_trans _ (up_scale h₀)
    have h₃ := lower_le (y-2) (by norm_num : 0 < 256)
    have h₄ := prec_pos
    have he : radius y = ((y:ℝ)-2)/128 := by
      rw [radius,A,Nat.cast_mul,Nat.cast_sub h₂]; push_cast;ring
    rw [f.hb,Small.cost,loss,he,sqrt_exp]
    simp only [Nat.cast_mul,Nat.cast_sub h₂] at h₃ ⊢
    push_cast at h₃ ⊢
    rw [show ((y:ℝ)-2)/128/2=((y:ℝ)-2)/256 by ring]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α:=ℝ) (priceS h z y e))]

theorem principal (de : debitAt z e = true) (hlw : 0 < lower (y-2) 256) (G : GRH) (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * ((priceM h z y e:ℝ)/D) := by
  have := d.bpos
  apply (finite_main d G f.hh (g.r_eq f) (by linarith only [g.r_low f])
    (by linarith only [g.hi f]) hn).trans
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (g.weighted_sum f de G hl)
    (by positivity : 0 ≤ 3*d.b/2)).trans (g.price_scale f hlw)) (by positivity)

end Window.Fast.Core

end SignedReflection.Reciprocal
