import SpectralChen.AbsoluteTests

/-!
# Integrability of the two clipping tests

The comparison uses squares of existing waves on the full ordered
measure, including paths for which the auxiliary wave vanishes.
-/

noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Absolute
open Shape Wave

theorem regular_U : regularReal U :=
  fun {_} _ {_} hl => (regular_wave hl measurable_const).div_const _

theorem regular_D : regularReal D := by
  intro α _ L hl
  exact (((measurable_const.mul (regular_wave hl measurable_const)).add
    (regular_wave hl measurable_const)).add
    (measurable_const.mul (regular_wave hl measurable_const))).div_const _

theorem regular_diff {F : List ℝ → ℝ} (hF : regularReal F) :
    regularReal (fun l => Q (U l) (F l) - R (U l) (F l)) := by
  intro α _ L hl
  have hu := regular_U hl
  have hv := hF hl
  have hd := hv.sub hu
  have hp := hu.sub ((measurable_const (a := (10:ℝ))).mul hd)
  have hq := hu.add ((measurable_const (a := (4:ℝ))).mul hd)
  have hn := hu.neg.add ((measurable_const (a := (10:ℝ))).mul hd)
  have ht := hu.neg.sub ((measurable_const (a := (4:ℝ))).mul hd)
  exact (((measurable_const.mul hu).add (measurable_const.mul hv)).pow_const 2).sub
    ((((hp.min hq).max measurable_const).pow_const 2).add
      (((hn.min ht).max measurable_const).pow_const 2))

theorem regular_Phi {F : List ℝ → ℝ} (hF : regularReal F) {s : ℝ} (hs : 1 ≤ s) :
    regularReal (fun l => Phi s (A l) (F l) (D l)) := by
  intro α _ L hl
  have ha : Measurable fun x => A (L x) := (regular_wave hl measurable_const).div_const _
  have hm := (firstMass_continuous hs continuous_fst continuous_snd).measurable.comp
    (ha.prodMk (hF hl))
  simp only [Function.comp_def] at hm
  have hd := (regular_D hl).pow_const 2
  have hg := hm.min (hd.div_const 2)
  exact hg.sub ((hg.pow_const 2).div hd)

theorem regular_J₀ : regularReal J₀ := regular_diff Endpoint.regular_V₀

theorem regular_Phi₀ : regularReal Phi₀ :=
  regular_Phi (F := Endpoint.B₀) (fun {_} _ {_} hl =>
    (regular_wave hl measurable_const).div_const _) limitRatio_ge

theorem symmetric_J₀ : symmetricReal J₀ := by
  intro l k h
  simp only [J₀,U,Endpoint.V₀,columnAt,numeratorAt,X,Y,diff_perm _ h]

theorem symmetric_Phi₀ : symmetricReal Phi₀ := by
  intro l k h
  simp only [Phi₀,A,Endpoint.B₀,D,X,diff_perm _ h]

theorem qr_bound (u v : ℝ) : Q u v - R u v ≤ u^2 + v^2 := by
  have hr : 0 ≤ R u v := by unfold R; positivity
  unfold Q
  linarith only [hr,sq_nonneg u,sq_nonneg v,sq_nonneg (u-v)]

theorem phi_bounds {s : ℝ} (hs : 1 ≤ s) (x y d : ℝ) :
    0 ≤ Phi s x y d ∧ Phi s x y d ≤ firstMass s x y := by
  let g := min (firstMass s x y) (d^2/2)
  have hg := (masses_bound hs x y).1
  have hp : 0 ≤ g := le_min hg (by positivity)
  have hu : g ≤ d^2/2 := min_le_right _ _
  change 0 ≤ g - g^2/d^2 ∧ g - g^2/d^2 ≤ firstMass s x y
  refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ (by positivity)).trans (min_le_left _ _)⟩
  by_cases hd : d = 0
  · simpa [hd] using hp
  apply (div_le_iff₀ (by positivity : 0 < d^2)).mpr
  rw [sq g]
  exact mul_le_mul_of_nonneg_left (by linarith) hp

theorem Phi₀_nonneg (l : List ℝ) : 0 ≤ Phi₀ l := (phi_bounds limitRatio_ge _ _ _).1
theorem J₀_nonneg (l : List ℝ) : 0 ≤ J₀ l := QR_nonneg _ _

theorem measurable_lift {F : List ℝ → ℝ} (hr : regularReal F) :
    Measurable (liftShape 1 F) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (residual_measurable n measurable_const measurable_id).inv.mul
    (hr (lengths_coords n measurable_const measurable_id))

theorem dominated_lift {F U V : List ℝ → ℝ} (hr : regularReal F)
    (hu : MemLp (wave U) 2 law) (hv : MemLp (wave V) 2 law)
    (hc : ∀ l, 0 ≤ F l ∧ F l ≤ U l ^ 2 + V l ^ 2) :
    Integrable (liftShape 1 F) law := by
  have h₁ := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have h₂ := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  simp only [sq,wave_product] at h₁ h₂
  refine (h₁.add h₂).mono' (measurable_lift hr).aestronglyMeasurable ?_
  filter_upwards with w
  have hp := inv_nonneg.mpr (residual_nonneg zero_lt_one w)
  simp only [Pi.add_apply,liftShape,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hp (hc _).1),← mul_add,← sq]
  exact mul_le_mul_of_nonneg_left (hc _).2 hp

lemma mass_upper {s : ℝ} (hs : 1 ≤ s) (x y : ℝ) : firstMass s x y ≤ x^2 + y^2 := by
  obtain ⟨_,h₁,h₂⟩ := masses_bound hs x y
  rw [charge_eq] at h₂
  rcases le_total 0 (x*y) with h|h
  · rw [abs_of_nonneg h] at h₂
    linarith only [h₁,h₂,sq_nonneg x,sq_nonneg y,sq_nonneg (x-y)]
  · rw [abs_of_nonpos h] at h₂
    linarith only [h₁,h₂,sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)]

theorem Phi₀_integrable : Integrable (liftShape 1 Phi₀) law :=
  dominated_lift regular_Phi₀ mem_A Endpoint.mem_B₀ fun _ =>
    ⟨Phi₀_nonneg _,(phi_bounds limitRatio_ge _ _ _).2.trans (mass_upper limitRatio_ge _ _)⟩

theorem J₀_integrable : Integrable (liftShape 1 J₀) law :=
  dominated_lift regular_J₀ mem_U Endpoint.mem_V₀ fun l => ⟨J₀_nonneg l,qr_bound _ _⟩

end SpectralChen.Absolute
