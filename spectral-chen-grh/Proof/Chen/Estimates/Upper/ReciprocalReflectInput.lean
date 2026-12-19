import Chen.Estimates.Upper.ReciprocalReflectShape

noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets
set_option maxHeartbeats 1000000

variable {r : Row} {z : OpeningGroup} {N : ℕ}

def scale (N : ℕ) (c : Cell) := 1.001*V N c.z/v (P c.Z ++ seven)

lemma cut_big {u : ℝ} (hu : 9.875 ≤ u) : 2 ≤ exp u := by
  linarith only [hu,add_one_le_exp u]

lemma vpos (G : GRH) {u : ℝ} (hu : 9.875 ≤ u) : 0 < v (P u ++ seven) :=
  lt_of_lt_of_le (div_pos (by norm_num) (by linarith : 0 < u)) (Grid.v_lower G hu)

lemma scale_pos (G : GRH) (c : Cell) (hc : 9.875 ≤ c.Z) (N : ℕ) :
    1 ≤ scale N c := by
  rw [scale,le_div_iff₀ (vpos G hc),one_mul]
  have hh : v (P c.Z ++ seven) ≤ V N c.z := Grid.v_le_V hc N
  exact hh.trans (le_mul_of_one_le_left (V_pos N c.z).le (by norm_num))

lemma ξ_mem (hr : r ∈ rows) (hk : 0 < z.K) :
    9.875 ≤ r.ξ z ∧ (r.cell hr).Z ≤ r.ξ z ∧ r.ξ z ≤ (r.cell hr).Y-(r.cell hr).h := by
  have h := (row_sound hr).1.low (r.fits hr)
  obtain ⟨hx,hx'⟩ := r.ξ_fit hk hr
  exact ⟨h.trans hx,hx,hx'.trans (r.shape hr).long⟩

lemma input (G : GRH) (hr : r ∈ rows) (hk : 0 < z.K)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ReflectInput (r.cell hr) N (P (r.ξ z)) (scale N (r.cell hr)) (val r.m) := by
  let c := r.cell hr
  have h₀ := r.shape hr
  have hz := (row_sound hr).1.low (r.fits hr)
  have hcut : 2 ≤ c.z := cut_big hz
  obtain ⟨hξ,hm,hw⟩ := ξ_mem hr hk
  have he := P_seven_nodup (r.ξ z)
  have ht := hm.trans hw
  have hpr : ∀ p, p ∈ P (r.ξ z) ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (r.ξ z) :=
    fun _ => Grid.mem_P_seven hξ
  have hmass := (row_bound G hr (r.fits hr) hn hu).1
  rw [← Row.val_eq,mul_comm] at hmass
  have h₁ : c.b ≤ 1.05 * log N :=
    h₀.height.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  refine ⟨hn,by linarith only [hl,h₀.small],h₁,h₀.mass,hcut,ht,he,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,scale_pos G c hz N,hmass,?_⟩
  · have h₃ := (r.ξ_fit hk hr).2
    have h₄ : 0 < r.ξ z := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ h₄]
    linarith only [h₃,hl,h₀.small]
  · exact reflected_survival hu hz h₀.survival hm hw hcut ht he
      (P_seven_nodup c.Z) hpr (fun _ => Grid.mem_P_seven hz)

end SignedReflection.Reciprocal.S09
