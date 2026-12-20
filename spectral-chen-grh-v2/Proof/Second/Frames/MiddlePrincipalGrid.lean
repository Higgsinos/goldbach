import Second.Frames.MiddlePrincipal
import Chen.Estimates.Middle.ReciprocalTinyCell

/-! Reuse the independently certified short prime bins and the positive
reciprocal tail integral with the new kernel. The quadrature has 256 equal
panels; only their decreasing left endpoint values are used. -/
open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames
noncomputable section
open SignedReflection.Reciprocal.Window
open SignedReflection.Reciprocal.Window.Fast
open SignedReflection.Reciprocal.Window.Fast.Core
open SignedReflection.Reciprocal
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Targets

theorem sharperKernel_cont (d : Cell) {A : ℝ} (hA : 0< A) : Continuous (sharperKernel d A) := by
  have he : sharperKernel d A=fun t=>2*log (1+max 0 (shiftedArg d.b (d.b-2*A-t))/A)/(2*A+max 0 (shiftedArg d.b (d.b-2*A-t))) := by
    funext t
    unfold sharperKernel
    rw [K_max,K,ite_eq_left (le_max_left _ _)]
  rw [he]
  unfold shiftedArg meanChords
  have hval : Continuous (fun t:ℝ=>max 0 (d.b-2*A-t-shrink d.b*min (0.758*(d.b-2*A-t)/1.5)
      (min (0.687+0.142/3*(d.b-2*A-t)) 0.829))) := by fun_prop
  apply Continuous.div
  · apply Continuous.mul continuous_const
    apply Continuous.log
    · exact continuous_const.add (hval.div_const _)
    · intro x
      have h : 0≤ max 0 (d.b-2*A-x-shrink d.b*min (0.758*(d.b-2*A-x)/1.5) (min (0.687+0.142/3*(d.b-2*A-x)) 0.829)) := le_max_left _ _
      positivity
  · exact continuous_const.add hval
  · intro x
    have h : 0≤ max 0 (d.b-2*A-x-shrink d.b*min (0.758*(d.b-2*A-x)/1.5) (min (0.687+0.142/3*(d.b-2*A-x)) 0.829)) := le_max_left _ _
    exact (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ)<2) hA) h).ne'

def principalPanel (w : ℝ) (i : ℕ) : ℝ := 9.875+(w-9.875)*i/256

theorem principalPanel_mono {w : ℝ} (hw : 9.875≤ w) {i j : ℕ} (h : i≤ j) : principalPanel w i≤ principalPanel w j := by
  unfold principalPanel
  gcongr

theorem principalPanel_low {w : ℝ} (hw : 9.875≤ w) (i : ℕ) : 9.875≤ principalPanel w i := by
  unfold principalPanel
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hw) (Nat.cast_nonneg _)) (by norm_num))

theorem principalPanel_high {w : ℝ} (hw : 9.875≤ w) {i : ℕ} (hi : i≤256) : principalPanel w i≤ w := by
  unfold principalPanel
  have h : (i:ℝ)≤256 := by exact_mod_cast hi
  nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hw)]

theorem principalPanel_sum {F : ℝ→ℝ} (hF : Continuous F) {w : ℝ} (hw : 9.875≤ w)
    (hm : AntitoneOn F (Set.Icc 9.875 w)) (u : ℕ→ℝ) (hu : ∀ i<256,F (principalPanel w i)≤ u i)
    (hi : i≤256) :
    (∫ t in Set.Ioc 9.875 (principalPanel w i),F t/t)≤
      ∑ j∈range i,u j*log (principalPanel w (j+1)/principalPanel w j) := by
  induction i with
  | zero => simp [principalPanel]
  | succ i ih =>
    have ha:=principalPanel_low hw i
    have hab:=principalPanel_mono hw (Nat.le_succ i)
    have hb:=principalPanel_high hw hi
    have ht : (∫ t in Set.Ioc (principalPanel w i) (principalPanel w (i+1)),F t/t)≤
        u i*log (principalPanel w (i+1)/principalPanel w i) := by
      have hp : 0< principalPanel w i := by linarith
      rw [←int_const_div hp hab]
      apply setIntegral_mono_on (int_div hp hF) (int_div hp continuous_const) measurableSet_Ioc
      intro t ht
      exact div_le_div_of_nonneg_right ((hm ⟨ha,hab.trans hb⟩ ⟨ha.trans ht.1.le,ht.2.trans hb⟩ ht.1.le).trans (hu i (by omega))) (by linarith [ht.1])
    rw [int_split hF (by norm_num) ha hab,sum_range_succ]
    exact add_le_add (ih (by omega)) ht

theorem middleKernel_price (d : Cell) (G : GRH) {h z y N : ℕ} (g : Tiny h z y) (f : Fits d h z y)
    {A : ℝ} (hA : A=d.Y-d.h) (u : ℕ→ℕ) (v : ℕ→ℝ)
    (hu : ∀ j,z≤4*j→j<316→sharperKernel d A ((j:ℝ)/32)≤(u j:ℝ)/Fast.D)
    (hv : ∀ j<256,sharperKernel d A (principalPanel (w₀ d) j)≤ v j) :
    (∑ q∈d.short N,sharperKernel d A (log q)/q)≤
      (SignedReflection.Reciprocal.Small.bill z u 128 SignedReflection.Reciprocal.Small.bins:ℝ)/Fast.D+
      0.002*sharperKernel d A 9.875+
      ∑ j∈range 256,v j*log (principalPanel (w₀ d) (j+1)/principalPanel (w₀ d) j) := by
  have hAe : A=radius y := hA.trans (g.toCore.r_eq f).symm
  have hA0 : 0< A := by rw [hAe]; exact g.toCore.radius_pos
  have hb:=g.toCore.hi f
  have htop : d.b-2*A-d.Z≤ A := by rw [hAe]; linarith only [g.toCore.top f]
  have h : d.Z≤9.875 ∧ 9.875≤ w₀ d := g.extent f
  have hmono : AntitoneOn (sharperKernel d A) (Set.Icc d.Z (w₀ d)) := by
    intro t ht u hu htu
    apply sharperKernel_antitone d hb hA0 htu (by linarith [ht.1,htop])
    unfold w₀ at hu
    linarith [hu.2,d.hpos]
  have he := g.early_bound f (N:=N) (sharperKernel d A) u (fun j hz hj t ht ht' =>by
    have hZ : d.Z≤(j:ℝ)/32 := by
      rw [f.hz]
      have h:(z:ℝ)≤4*j:=by exact_mod_cast hz
      linarith
    exact (hmono ⟨hZ,ht.trans (ht'.trans h.2)⟩ ⟨hZ.trans ht,ht'.trans h.2⟩ ht).trans (hu j hz hj))
  have hcont:=sharperKernel_cont d hA0
  have hlate := transfer (g.cdf f G (N:=N)) h.2 hcont (hmono.mono (Set.Icc_subset_Icc h.1 le_rfl)) (K_pos hA0 _)
  have hpan := principalPanel_sum hcont h.2 (hmono.mono (Set.Icc_subset_Icc h.1 le_rfl)) v hv (i:=256) le_rfl
  have hlast : principalPanel (w₀ d) 256=w₀ d := by unfold principalPanel; norm_num
  rw [hlast] at hpan
  rw [←sum_filter_add_sum_filter_not (d.short N) (fun p : ℕ=>(p:ℝ)≤ exp 9.875)]
  exact (add_le_add he hlate).trans (by linarith only [hpan])

end
end Second.Frames




