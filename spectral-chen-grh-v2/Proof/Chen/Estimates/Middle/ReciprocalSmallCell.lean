import Chen.Estimates.Upper.ReciprocalFastCell
import Chen.Estimates.Middle.ReciprocalSmallPrice
import Chen.Estimates.Middle.ReciprocalSmallPanels
import Chen.Estimates.Middle.ReciprocalSmallCapData

noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered Targets Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {h z y e N : ℕ} {d : Cell}

open SignedReflection.Reciprocal.Small (marks cap_mark)
def debitAt (z e : ℕ) : Bool :=
  if 1264 ≤ z then decide (e=20000000)
  else marks.any (fun t => decide (4*t.i=z ∧ t.e=e))

lemma debit_cap (G : GRH) (he : debitAt z e = true) {x : ℝ}
    (hx : (z:ℝ)/128 ≤ x) : Grid.Cap (z/128) x (e/10000000000) := by
  unfold debitAt at he
  split at he
  · rename_i h
    have hz : (1264:ℝ) ≤ z := by exact_mod_cast h
    have he' := of_decide_eq_true he
    subst e
    rw [show ((20000000:ℕ):ℝ)/10000000000 = 0.002 by norm_num]
    exact Grid.cap G (by linarith only [hz,Grid.base_bounds.2]) hx
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp he
  obtain ⟨hz,hr⟩ := of_decide_eq_true h
  subst z
  subst e
  have hz : (↑(4*t.i:ℕ):ℝ)/128 = (t.i:ℝ)/32 := by push_cast;ring
  rw [hz] at hx ⊢
  simpa only [Grid.scale,Nat.cast_ofNat] using cap_mark G ht x hx

namespace Core
variable (g : Core h z y) (f : Fits d h z y)
include g f

lemma hi : 42 ≤ d.b := by
  rw [f.hb]
  have h₁ : (5376:ℝ) ≤ h := by exact_mod_cast g.hb
  linarith

lemma low : 4 ≤ d.Z := by
  rw [f.hz]
  have h₁ : (512:ℝ) ≤ z := by exact_mod_cast g.hz
  linarith

lemma r_eq : radius y = d.Y-d.h := by
  rw [f.hy,f.hh,radius,A,Nat.cast_mul,Nat.cast_sub (by have := g.hy; omega)]
  push_cast
  ring

lemma r_low : 15.16 ≤ radius y := by
  rw [g.r_eq f,f.hy,f.hh]
  have h₁ : (1943:ℝ) ≤ y := by exact_mod_cast g.hy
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

variable (de : debitAt z e = true)
include de

lemma cdf (G : GRH) :
    Cumulative (d.short N) d.Z (w₀ d) (e/10000000000) := by
  have hz : 0 < d.Z := by linarith only [g.low f]
  refine ⟨hz,fun _ hq => (short_log d hq).2.2.1,fun _ hq => (short_log d hq).2.2.2,?_⟩
  intro t ht
  have h₁ := debit_cap G de (show (z:ℝ)/128 ≤ t by rw [←f.hz];exact ht.1)
  rw [← f.hz] at h₁
  rw [log_div (hz.trans_le ht.1).ne' hz.ne']
  apply h₁
  intro q hq
  obtain ⟨h₀,hq⟩ := mem_filter.mp hq
  obtain ⟨hp,hp',_⟩ := short_log d h₀
  exact ⟨hp,hp',(log_le_iff_le_exp (by exact_mod_cast hp.pos : 0 < (q:ℝ))).mp hq⟩

lemma short_mass (G : GRH) (N : ℕ) :
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (priceS h z y e:ℝ)/D := by
  apply ((g.cdf f de G (N := N)).total (g.zw f)).trans
  have he : w₀ d / d.Z = (W h y:ℝ)/z := by
    rw [←g.upper_eq f,f.hz,upper]
    ring
  rw [he]
  exact g.short

lemma θ_mass (G : GRH) (N : ℕ) :
    (∑ q ∈ d.short N, envelope d (radius y) (log q)/q) ≤ (priceθ h z y e:ℝ)/D := by
  have he := g.θ_bound (e := e)
  rw [g.edge_eq f,g.upper_eq f,g.env_eq f] at he
  have hcont := g.cont
  rw [g.env_eq f] at hcont
  exact (transfer (g.cdf f de G) (g.zw f) hcont
    (env_anti d (g.r_eq f) g.radius_pos (g.top f)) (K_pos g.radius_pos _)).trans he

lemma weighted_sum (G : GRH) (hl : log N ≤ d.b) :
    (∑ q ∈ d.short N, price d (radius y) (log N-log q-2*radius y)/q) ≤
      factor d * ((priceθ h z y e:ℝ)/D) + Small.cost (radius y)*((priceS h z y e:ℝ)/D) := by
  calc
    _ ≤ ∑ q ∈ d.short N, (factor d * (envelope d (radius y) (log q)/q) +
        Small.cost (radius y) * (1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      have hq' := (short_log d hq).2.2
      have h₁ := Small.price15 d (g.hi f) (g.r_low f)
        (by linarith : log N-log q-2*radius y ≤ d.b-log q-2*radius y)
        (by linarith only [g.top f,hq'.1])
      apply (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg q)).trans
      unfold envelope
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (g.θ_mass f de G N) (factor_pos d))
        (mul_le_mul_of_nonneg_left (g.short_mass f de G N) (Small.cost_pos g.radius_pos))

end Core
end SignedReflection.Reciprocal.Window.Fast
