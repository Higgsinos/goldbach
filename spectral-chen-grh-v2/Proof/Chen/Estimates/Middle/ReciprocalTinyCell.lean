import Chen.Estimates.Middle.ReciprocalTinyPrice
noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered Targets Finset
open SignedReflection.Reciprocal.Small (bill bins bins_ok)
open SpectralChen.Resolvent.Finite (lower prec)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {h z y N : ℕ} {d : Cell}

namespace Tiny
variable (g : Tiny h z y) (f : Fits d h z y)
include g f

lemma cdf (G : GRH) : Cumulative (late (d.short N)) 9.875 (w₀ d) 0.002 := by
  refine ⟨by norm_num,?_,fun _ hq => (short_log d (mem_filter.mp hq).1).2.2.2,?_⟩
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have h : 0 < (p:ℝ) := by exact_mod_cast (short_log d hp).1.pos
    exact (lt_log_iff_exp_lt h).mpr (not_le.mp he)
  intro t ht
  apply Grid.T15 G (by norm_num) ht.1
  intro q hq
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hq
  obtain ⟨h₀,h₂⟩ := mem_filter.mp h₀
  have hp := (short_log d h₀).1
  exact ⟨hp,not_le.mp h₂,(log_le_iff_le_exp (by exact_mod_cast hp.pos : 0 < (q:ℝ))).mp h₁⟩

lemma short_mass (G : GRH) (N : ℕ) :
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (tinyS h z y:ℝ)/D := by
  have he := g.early_bound f (N:=N) (fun _ => 1) (fun _ => D)
    (fun _ _ _ _ _ _ => by rw [div_self D_pos.ne'])
  have ht := (g.cdf f G (N:=N)).total (g.extent f).2
  have hh := logval_bound (show 0 < 1264 by norm_num) g.tail.raw.2.2.2.2.2.2.1
  have hx : w₀ d / 9.875 = (W h y:ℝ)/↑(1264:ℕ) := by
    rw [←g.toCore.upper_eq f,upper]
    push_cast
    ring
  rw [hx] at ht
  have hd := up_scale (a:=D) (show 0 < ((500:ℕ):ℝ) by norm_num)
  rw [show (D:ℝ)/↑(500:ℕ)/D = 0.002 by have := D_pos;norm_num;field_simp] at hd
  rw [tinyS,Nat.cast_add,Nat.cast_add,add_div,add_div,
    ←sum_filter_add_sum_filter_not (d.short N) (fun p : ℕ => (p:ℝ) ≤ exp 9.875)]
  apply add_le_add he
  exact ht.trans (by linarith only [hh,hd])

lemma θ_mass (G : GRH) (N : ℕ) :
    (∑ q ∈ d.short N, envelope d (radius y) (log q)/q) ≤ (tinyθ h z y:ℝ)/D := by
  have he := g.early_bound f (N:=N) (envelope d (radius y)) (kernelAt h y) (g.binK f)
  have h₀ : edgeX h 1264 y 0 = 9.875 := by norm_num [edgeX,x,Z]
  have h₁ := g.tail.θ_bound (e:=20000000)
  have h₂ : (↑(20000000:ℕ):ℝ)/10000000000 = 0.002 := by norm_num
  rw [h₀,h₂,g.toCore.upper_eq f,g.toCore.env_eq f] at h₁
  have hcont := g.toCore.cont
  rw [g.toCore.env_eq f] at hcont
  have ht := transfer (g.cdf f G (N:=N)) (g.extent f).2 hcont
    ((env_anti d (g.toCore.r_eq f) g.toCore.radius_pos (g.toCore.top f)).mono
      (Set.Icc_subset_Icc (g.extent f).1 le_rfl)) (K_pos g.toCore.radius_pos _)
  rw [tinyθ,Nat.cast_add,add_div,←sum_filter_add_sum_filter_not (d.short N)
    (fun p : ℕ => (p:ℝ) ≤ exp 9.875)]
  exact add_le_add he (ht.trans h₁)

lemma weighted_sum (G : GRH) (hl : log N ≤ d.b) :
    (∑ q ∈ d.short N, price d (radius y) (log N-log q-2*radius y)/q) ≤
      factor d * ((tinyθ h z y:ℝ)/D) + Small.cost (radius y)*((tinyS h z y:ℝ)/D) := by
  calc
    _ ≤ ∑ q ∈ d.short N, (factor d * (envelope d (radius y) (log q)/q) +
        Small.cost (radius y) * (1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      have hq' := (short_log d hq).2.2
      have h₁ := Small.price15 d (g.toCore.hi f) (g.toCore.r_low f)
        (by linarith : log N-log q-2*radius y ≤ d.b-log q-2*radius y)
        (by linarith only [g.toCore.top f,hq'.1])
      apply (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg q)).trans
      unfold envelope
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (g.θ_mass f G N) (factor_pos d))
        (mul_le_mul_of_nonneg_left (g.short_mass f G N) (Small.cost_pos g.toCore.radius_pos))


end Tiny
end SignedReflection.Reciprocal.Window.Fast
