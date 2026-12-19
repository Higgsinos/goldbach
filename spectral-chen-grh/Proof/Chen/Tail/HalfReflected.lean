import Chen.Tail.HalfReflectedSpectrum
import Chen.Estimates.Common.ReciprocalMain
import Chen.Estimates.Common.ReciprocalRatio
import SpectralChen.Transfer.GlobalResolventReflectRoot
import SpectralChen.Transfer.GlobalResolventSurvival

/-! From the reflected prime product to its actual cost. The reference
measure is conditional on the three factors in each row. -/
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open High Real

variable {N : ℕ}

def referenceScale (N : ℕ) : ℝ :=
  1.001 * V N (halfZ N) / v (P (rad N) ++ seven)

theorem reflect_inputs (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) :
    ReflectInput (Cell.infinite (log N) hL) N (P (spanR N)) (referenceScale N) := by
  let c := Cell.infinite (log N) hL
  have hy : c.Z ≤ c.Y - c.h := by
    change 0.089 * log N ≤ log N / 3 - 1
    linarith only [hL]
  have hr : 15 ≤ spanR N := by linarith only [spanR_ge hL]
  have hs : 15 ≤ rad N := by linarith only [rad_ge hL]
  have hbig (p : ℕ) := (mem_P_seven (p:=p) hr)
  have hsmall (p : ℕ) := (mem_P_seven (p:=p) hs)
  have h₁ : 3 ≤ log N * v (P (spanR N) ++ seven) := by
    have hv := v_lower G hr
    rw [div_le_iff₀ (by linarith only [hr] : 0 < spanR N)] at hv
    unfold spanR at hv ⊢
    linarith only [hv]
  have h₂ : 1 ≤ referenceScale N := by
    have hv := v_pos (p_odd (r:=rad N))
    have hu : v (P (rad N) ++ seven) ≤ V N (halfZ N) := v_le_V hs N
    exact (one_le_div hv).mpr (by linarith only [hu,hv])
  refine ⟨by omega, by linarith only [hL],rfl,Cell.infinite_z _ hL,hy,P_seven_nodup _,
    ?_,?_,h₁,h₂,?_,?_⟩
  · intro p hp
    obtain ⟨hp',h₀,_⟩ := (hbig p).mp hp
    exact ⟨hp',h₀⟩
  · exact fun p hp => le_trans (by decide) (mem_P.mp hp).2.1
  · rw [mul_comm]
    exact Reciprocal.Main.infinite_main G hL
  · exact reflected_survival hL rfl (Cell.infinite_z _ hL) hy
      (P_seven_nodup _) (P_seven_nodup _) hbig hsmall

theorem product_estimates (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) :
    (productData N hL (referenceScale N)).Estimates := by
  have hr := spanR_ge hL
  have h := reflect_inputs G hn hL
  constructor
  · exact lt_trans (by norm_num) (P_base G hr)
  · exact p_odd
  · exact P_scale G hr
  · intro J I A hIJ ha hact _
    exact h.lattice hIJ ha hact
  · intro A ha _ hs
    exact product_spectrum G hn hL h.scale ha hs

theorem reflected_rows (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) :
    tripleWeight .first N (halfZ N) (halfY N) ≤ 0.192449 * B .first N (halfZ N) := by
  have h := reflect_inputs G hn hL
  have hr := spanR_ge hL
  have hs := product_estimates G hn hL
  refine h.triple_bound hL rfl ?_ hs (key_root hr p_odd).le ?_
  · exact fun p hp => ((mem_P_seven (by linarith only [hr] : 15 ≤ spanR N)).mp hp).2.2
  · have hv := v_pos (p_odd (r:=rad N))
    have hV := V_pos N (halfZ N)
    have hq : 1.001 * 0.2814 * v (P (spanR N) ++ seven) ≤
        0.134 * v (P (rad N) ++ seven) := v_ratio G hL
    change 0.2814 * (1.001 * V N (halfZ N) / v (P (rad N) ++ seven)) *
      v (P (spanR N) ++ seven) ≤ 0.134 * V N (halfZ N)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hv]
    linarith only [mul_le_mul_of_nonneg_right hq hV.le]

#print axioms reflect_inputs
#print axioms product_estimates
#print axioms reflected_rows
end SignedReflection.Packets.HalfLine
