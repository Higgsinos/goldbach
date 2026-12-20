import Chen.Estimates.Upper.ReciprocalFastPanels
import Chen.Estimates.Upper.ReciprocalS09Main

noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered Targets Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {h z y N : ℕ} {d : Cell}

structure Fits (d : Cell) (h z y : ℕ) : Prop where
  hh : d.h = 1/64
  hb : d.b = h/128
  hz : d.Z = z/128
  hy : d.Y = y/128

namespace Geometry
variable (g : Geometry h z y) (f : Fits d h z y)
include g f

lemma hi : 106 ≤ d.b := by
  rw [f.hb]
  have h₁ : (13568:ℝ) ≤ h := by exact_mod_cast g.hb
  linarith

lemma low : 9.875 ≤ d.Z := by
  rw [f.hz]
  have h₁ : (1264:ℝ) ≤ z := by exact_mod_cast g.hz
  linarith

lemma r_eq : radius y = d.Y-d.h := by
  rw [f.hy,f.hh,radius,A,Nat.cast_mul,Nat.cast_sub (by have := g.hy; omega)]
  push_cast
  ring

lemma r_low : 35.8 ≤ radius y := by
  rw [g.r_eq f,f.hy,f.hh]
  have h₁ : (4585:ℝ) ≤ y := by exact_mod_cast g.hy
  linarith

lemma top : d.b-d.Z-2*radius y ≤ radius y := by
  have h₁ : (h:ℝ)+6 ≤ (z:ℝ)+3*y := by exact_mod_cast g.hu
  rw [g.r_eq f,f.hy,f.hh,f.hb,f.hz]
  linarith

lemma edge_eq : edgeX h z y 0 = d.Z := by
  rw [f.hz,edgeX,show x h z y 0 = 80*z by simp [x,Z]]
  push_cast
  ring

lemma upper_eq : upper h y = w₀ d := by
  have hh : 2*y ≤ h := by have := g.hw; omega
  rw [w₀,f.hb,f.hy,upper,W,Nat.cast_sub hh]
  push_cast
  ring

lemma zw : d.Z ≤ w₀ d := by
  rw [←g.edge_eq f,←g.upper_eq f]
  exact (g.xedge 8).trans g.xlast

lemma env_eq : E h y = envelope d (radius y) := by
  have hh : 2*y ≤ h := by have := g.hw; omega
  ext t
  unfold E envelope
  congr 2
  rw [U,W,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hh,g.r_eq f,f.hy,f.hh,f.hb]
  push_cast
  ring

lemma cdf (G : GRH) :
    Cumulative (d.short N) d.Z (w₀ d) 0.002 :=
  short_cumulative d (by linarith only [g.low f])
    (fun _ ht s hs => Grid.T15 G (g.low f) ht.1 s hs)

lemma short_mass (G : GRH) (N : ℕ) :
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (S h z y:ℝ)/D := by
  apply ((g.cdf f G (N := N)).total (g.zw f)).trans
  have he : w₀ d / d.Z = (W h y:ℝ)/z := by
    rw [←g.upper_eq f,f.hz,upper]
    ring
  rw [he]
  exact g.short

lemma θ_mass (G : GRH) (N : ℕ) :
    (∑ q ∈ d.short N, envelope d (radius y) (log q)/q) ≤ (θ h z y:ℝ)/D := by
  have he := g.θ_bound
  rw [g.edge_eq f,g.upper_eq f,g.env_eq f] at he
  have hcont := g.cont
  rw [g.env_eq f] at hcont
  exact (transfer (g.cdf f G) (g.zw f) hcont
    (env_anti d (g.r_eq f) g.radius_pos (g.top f)) (K_pos g.radius_pos _)).trans he

lemma weighted_sum (G : GRH) (hl : log N ≤ d.b) :
    (∑ q ∈ d.short N, price d (radius y) (log N-log q-2*radius y)/q) ≤
      factor d * ((θ h z y:ℝ)/D) + deltaCost (radius y)*((S h z y:ℝ)/D) := by
  calc
    _ ≤ ∑ q ∈ d.short N, (factor d * (envelope d (radius y) (log q)/q) +
        deltaCost (radius y) * (1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      have hq' := (short_log d hq).2.2
      have h₁ := price35 d (g.hi f) (g.r_low f)
        (by linarith : log N-log q-2*radius y ≤ d.b-log q-2*radius y)
        (by linarith only [g.top f,hq'.1])
      apply (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg q)).trans
      unfold envelope
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (g.θ_mass f G N) (factor_pos d))
        (mul_le_mul_of_nonneg_left (g.short_mass f G N) (deltaCost_pos g.radius_pos))

end Geometry
end SignedReflection.Reciprocal.Window.Fast
