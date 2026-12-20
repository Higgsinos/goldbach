import Chen.Estimates.Upper.ReciprocalFastCell
import Chen.Estimates.Upper.ReciprocalFastRows

noncomputable section
namespace SignedReflection.Reciprocal
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered Targets Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Window.Fast.Geometry
variable {h z y N : ℕ} {d : Cell} (g : Geometry h z y) (f : Fits d h z y)
include g f

lemma price_scale :
    3*d.b/2 * (factor d * ((θ h z y:ℝ)/D) + deltaCost (radius y)*((S h z y:ℝ)/D)) ≤
      (M h z y:ℝ)/D := by
  have hd := D_pos
  have hh : (h:ℝ) > 0 := by have := g.hb; positivity
  have hy : (y:ℝ) > 2 := by exact_mod_cast (show 2 < y by have := g.hy; omega)
  have hyy := sub_pos.mpr hy
  have h₁ : 896 ≤ 10*h := by have := g.hb; omega
  have h₂ : 2 ≤ y := by have := g.hy; omega
  rw [mul_add,M,Nat.cast_add,add_div]
  apply add_le_add
  · apply le_trans _ (up_scale (show 0 < ((5120:ℕ):ℝ) by norm_num))
    rw [factor,f.hb,Nat.cast_mul,Nat.cast_sub h₁]
    push_cast
    exact le_of_eq (by field_simp; ring)
  · have h₀ : 0 < (↑(2*27*(y-2)*1000000:ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h₂]
      push_cast
      positivity
    apply le_trans _ (up_scale h₀)
    rw [f.hb,deltaCost,delta,radius,A]
    simp only [Nat.cast_mul,Nat.cast_sub h₂]
    push_cast
    exact le_of_eq (by field_simp; ring)

theorem principal (G : GRH) (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * ((M h z y:ℝ)/D) := by
  have := d.bpos
  apply (finite_main d G f.hh (g.r_eq f) (by linarith only [g.r_low f])
    (by linarith only [g.hi f]) hn).trans
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (g.weighted_sum f G hl)
    (by positivity : 0 ≤ 3*d.b/2)).trans (g.price_scale f)) (by positivity)

end Window.Fast.Geometry
namespace S09
open Window.Fast

theorem row_bound (G : GRH) {r : Row} (hr : r ∈ rows) {d : Cell}
    (f : Fits d r.hi r.iz r.iy) {N : ℕ} (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * ((r.m:ℝ)/2^52) ∧
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (r.s:ℝ)/2^52 := by
  obtain ⟨g,hm,hs⟩ := row_sound hr
  rw [←hm,←hs,←show ((Window.Fast.D:ℕ):ℝ) = 2^52 by norm_num [Window.Fast.D]]
  exact ⟨g.principal f G hn hl,g.short_mass f G N⟩

end S09
end SignedReflection.Reciprocal
