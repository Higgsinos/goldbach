import Second.Frames.PrincipalMean
import Chen.Estimates.Middle.ReciprocalSmallPrice
import Chen.Estimates.Upper.ReciprocalS09

/-! The sharper principal price with explicit short-variable geometry.
Its shift is monotone, so the closed cell uses its upper log endpoint. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SignedReflection.Reciprocal.Window
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered.Cell

lemma meanChords_lipschitz {v u : ℝ} (h : v≤ u) : meanChords u≤ meanChords v+(u-v) := by
  unfold meanChords
  rcases le_total (0.758*v/1.5) (min (0.687+(0.142/3)*v) 0.829) with h1|h1
  · rw [min_eq_left h1]
    refine (min_le_left _ _).trans ?_
    have hh:=mul_le_of_le_one_left (sub_nonneg.mpr h) (by norm_num : (0.758:ℝ)/1.5≤1)
    calc
      _ = 0.758*v/1.5+(0.758/1.5)*(u-v) := by ring
      _ ≤ _ := add_le_add_right hh _
  · rw [min_eq_right h1]
    rcases le_total (0.687+(0.142/3)*v) (0.829:ℝ) with h2|h2
    · rw [min_eq_left h2]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · rw [min_eq_right h2]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

theorem shiftedArg_mono {b v u : ℝ} (hb : 42≤ b) (hvu : v≤ u) : shiftedArg b v≤ shiftedArg b u := by
  obtain ⟨h1,h2⟩:=shrink_bounds hb
  have hm:=mul_le_mul_of_nonneg_left (meanChords_lipschitz hvu) h1
  have hh:=mul_le_of_le_one_left (sub_nonneg.mpr hvu) h2
  unfold shiftedArg
  nlinarith only [hm,hh]

theorem middle_price_upper (d : Cell) {A v u : ℝ} (hb : 42≤ d.b) (hA : 15.16≤ A)
    (hu : 0≤ u) (hvu : v≤ u) (huA : u≤ A) :
    price d A v≤ windowMass d.b*K A (shiftedArg d.b u)+Small.cost A := by
  have ha : 0< A := by linarith
  have hm : 0≤ windowMass d.b := by unfold windowMass; have hh : 79/(630*d.b)≤1/6 := (div_le_iff₀ (by positivity)).mpr (by linarith); linarith
  unfold price
  split
  · rename_i hv
    have hk := shiftedArg_bounds hb hu
    have hk' := shiftedArg_bounds hb hv
    have h := K_mono ha hk'.1 (shiftedArg_mono hb hvu) (hk.2.trans huA)
    exact add_le_add ((middle_principal_shift d hb ha hv (hvu.trans huA)).trans (mul_le_mul_of_nonneg_left h hm))
      (Small.allowance15 hA hv (hvu.trans huA))
  · exact add_nonneg (mul_nonneg hm (K_pos ha _)) (Small.cost_pos ha)

def sharperKernel (d : Cell) (A t : ℝ) := K A (shiftedArg d.b (d.b-2*A-t))

theorem sharperKernel_antitone (d : Cell) {A t u : ℝ} (hb : 42≤ d.b) (hA : 0< A)
    (htu : t≤ u) (hleft : d.b-2*A-t≤ A) (hright : 0≤ d.b-2*A-u) :
    sharperKernel d A u≤ sharperKernel d A t := by
  unfold sharperKernel
  have hv : d.b-2*A-u≤ d.b-2*A-t := by linarith
  exact K_mono hA (shiftedArg_bounds hb hright).1 (shiftedArg_mono hb hv)
    ((shiftedArg_bounds hb (hright.trans hv)).2.trans hleft)

theorem middle_principal_mass (d : Cell) (g : GRH) {N : ℕ} (hN : 0< N)
    (hb : 42≤ d.b) (hh : d.h=1/64) {A : ℝ} (hA : A=d.Y-d.h) (hA0 : 15.16≤ A)
    (hL : log N≤ d.b) (htop : d.b-2*A-d.Z≤ A) {M σ : ℝ}
    (hM : (∑ q∈d.short N,sharperKernel d A (log q)/q)≤ M)
    (hσ : (∑ q∈d.short N,1/(q:ℝ))≤σ) :
    d.L N (fun _=>1)≤(N:ℝ)/6*(3*d.b/2*(windowMass d.b*M+Small.cost A*σ)) := by
  have hm : 0≤ windowMass d.b := by unfold windowMass; have hh : 79/(630*d.b)≤1/6 := (div_le_iff₀ (by positivity)).mpr (by linarith); linarith
  apply (finite_main d g hh hA hA0 hb hN).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by have:=d.bpos; positivity)
  calc
    _ ≤ ∑ q∈d.short N,(windowMass d.b*(sharperKernel d A (log q)/q)+Small.cost A*(1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      have hq' := (SignedReflection.Reciprocal.Window.short_log d hq).2.2
      have hvu : log N-log q-2*A≤ d.b-2*A-log q := by linarith
      have hu0 : 0≤ d.b-2*A-log q := by rw [SignedReflection.Reciprocal.Window.w₀] at hq'; linarith [hq'.2,d.hpos]
      have huA : d.b-2*A-log q≤ A := by linarith [hq'.1]
      exact (div_le_div_of_nonneg_right (middle_price_upper d hb hA0 hu0 hvu huA) (Nat.cast_nonneg q)).trans_eq (by unfold sharperKernel; ring)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hM hm) (mul_le_mul_of_nonneg_left hσ (Small.cost_pos (by linarith)))

end
end Second.Frames


