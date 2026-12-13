import SpectralChen.IsometryProfile

/-!
# Compact shape sections of row and column integrals

The depth bound is j because depth n represents n+1 factors. All factors,
including the terminal residual, must have length at least 1/(j+2).
The deleted diagonals are null sets on every finite layer.
-/

noncomputable section
open MeasureTheory Set Filter Topology
namespace SpectralChen.Shape

variable {α : Type} [MeasurableSpace α] {L : α → List ℝ}

private theorem coords_all (hl : Coordinates L) {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) :
    MeasurableSet {a | ∀ x ∈ L a, p x} := by
  induction hl with
  | nil => simp
  | cons hx _ ih =>
    simp only [List.forall_mem_cons]
    exact (hx hp).inter ih

private theorem coords_notmem (hl : Coordinates L) {y : α → ℝ} (hy : Measurable y) :
    MeasurableSet {a | y a ∉ L a} := by
  induction hl with
  | nil => simp
  | cons hx _ ih =>
    simp only [List.mem_cons, not_or]
    exact (measurableSet_eq_fun hy hx).compl.inter ih

private theorem coords_nodup (hl : Coordinates L) : MeasurableSet {a | (L a).Nodup} := by
  induction hl with
  | nil => simp
  | cons hx hl ih =>
    simp only [List.nodup_cons]
    exact (coords_notmem hl hx).inter ih

private theorem layer_coords (n : ℕ) (z : ℝ) :
    Coordinates (fun r : Stream => lengths n r z) :=
  lengths_coords n measurable_const measurable_id

private theorem next_ae {z : ℝ} {p : List ℝ → Prop} (n : ℕ)
    (hm : MeasurableSet {r : Stream | p (lengths (n+1) r z)})
    (ha : ∀ᵐ u ∂seg 1, ∀ᵐ r ∂cube n, p (z*u :: lengths n r (z-z*u))) :
    ∀ᵐ r ∂cube (n+1), p (lengths (n+1) r z) := by
  rw [cube, ae_map_iff measurable_push.aemeasurable hm, Measure.ae_prod_iff_ae_ae (p := fun x => p (lengths (n+1) (push x) z)) (measurable_push hm)]
  filter_upwards [ha, ae_interior 1] with u hu hv
  simpa only [lengths, push, clip, max_eq_left hv.1.le, min_eq_left hv.2.le] using hu

private theorem ae_not (x : ℝ) : ∀ᵐ u ∂seg 1, u ≠ x := by rw [ae_iff]; simp

theorem avoid (n : ℕ) {z : ℝ} (hz : 0 < z) (a : ℝ) (ha : n = 0 → a ≠ z) :
    ∀ᵐ r ∂cube n, a ∉ lengths n r z := by
  induction n generalizing a z with
  | zero => simp [lengths, ha rfl]
  | succ n ih =>
    apply next_ae (p := fun l => a ∉ l) n (coords_notmem (layer_coords _ _) measurable_const)
    filter_upwards [ae_interior 1, ae_not (a/z), ae_not ((z-a)/z)] with u hu h₁ h₂
    have h : 0 < z-z*u := sub_pos.mpr (mul_lt_of_lt_one_right hz hu.2)
    have h' : a ≠ z-z*u := fun he => h₂ ((eq_div_iff hz.ne').mpr (by linarith))
    filter_upwards [ih h a (fun _ => h')] with r hr
    simpa [hr] using (show a ≠ z*u from fun he => h₁ ((eq_div_iff hz.ne').mpr (by linarith)))

theorem ae_good (n : ℕ) {z : ℝ} (hz : 0 < z) :
    ∀ᵐ r ∂cube n, (lengths n r z).Nodup ∧ ∀ x ∈ lengths n r z, 0 < x := by
  induction n generalizing z with
  | zero => simp [lengths, hz]
  | succ n ih =>
    apply next_ae (p := fun l => l.Nodup ∧ ∀ x ∈ l, 0 < x) n
      ((coords_nodup (layer_coords _ _)).inter (coords_all (layer_coords _ _) measurableSet_Ioi))
    filter_upwards [ae_interior 1, ae_not (1/2)] with u hu hn
    have h : 0 < z-z*u := sub_pos.mpr (mul_lt_of_lt_one_right hz hu.2)
    have h' : z*u ≠ z-z*u := by
      intro he
      apply hn
      apply mul_left_cancel₀ hz.ne'
      linarith
    filter_upwards [ih h, avoid n h (z*u) (fun _ => h')] with r hr hnr
    exact ⟨List.nodup_cons.mpr ⟨hnr,hr.1⟩, List.forall_mem_cons.mpr ⟨mul_pos hz hu.1,hr.2⟩⟩

def compactSet (j : ℕ) := {w : Sample | (lengths w.1 w.2 1).Nodup ∧ w.1 ≤ j ∧
  ∀ x ∈ lengths w.1 w.2 1, 1 / ((j:ℝ)+2) ≤ x}

theorem compactSet_mono : Monotone compactSet := by
  intro i j hij w hw
  refine ⟨hw.1,hw.2.1.trans hij, fun x hx => le_trans ?_ (hw.2.2 x hx)⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem measurable_parts {S : Set Sample}
    (h : ∀ n : ℕ, MeasurableSet {r : Stream | (n,r) ∈ S}) : MeasurableSet S := by
  have he : S = ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ {r : Stream | (n,r) ∈ S} := by
    ext ⟨n,r⟩
    simp
  rw [he]
  exact MeasurableSet.iUnion fun n => (measurableSet_singleton n).prod (h n)

theorem measurable_compactSet (j : ℕ) : MeasurableSet (compactSet j) := by
  apply measurable_parts
  intro n
  exact (coords_nodup (layer_coords n 1)).inter ((measurableSet_le (measurable_const (a := n))
    (measurable_const (a := j))).inter (coords_all (layer_coords n 1) (measurableSet_Ici
      (a := 1 / ((j:ℝ)+2)))))

private theorem minimum_bound (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) :
    ∃ j : ℕ, ∀ x ∈ l, 1 / ((j:ℝ)+2) ≤ x := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨j,hj⟩ := ih hl
    obtain ⟨k,hk⟩ := exists_nat_gt (1/y)
    refine ⟨max j k, List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hy]
      have h : (k:ℝ) ≤ (max j k : ℕ) := by exact_mod_cast le_max_right j k
      linarith
    · intro x hx
      exact (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr (le_max_left j k)) _)).trans (hj x hx)

theorem compact_exhaustion : ∀ᵐ w ∂law, w ∈ ⋃ j, compactSet j := by
  rw [law, Measure.ae_sum_iff]
  intro n
  have hm : Measurable (Prod.mk n : Stream → Sample) := measurable_const.prodMk measurable_id
  rw [ae_map_iff (p := fun w => w ∈ ⋃ j, compactSet j) hm.aemeasurable (MeasurableSet.iUnion measurable_compactSet)]
  filter_upwards [ae_good n zero_lt_one] with r hr
  obtain ⟨j,hj⟩ := minimum_bound _ hr.2
  apply mem_iUnion.mpr
  refine ⟨max j n, hr.1, le_max_right j n, ?_⟩
  intro x hx
  exact (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (le_max_left j n)) _)).trans (hj x hx)

def sectionMean (j : ℕ) (f : Sample → ℝ) := ∫ w in compactSet j, f w ∂law

theorem sectionMean_tendsto {f : Sample → ℝ} (hf : Integrable f law) :
    Tendsto (fun j => sectionMean j f) atTop (𝓝 (∫ w, f w ∂law)) := by
  have he : (⋃ j, compactSet j) =ᵐ[law] univ := by
    filter_upwards [compact_exhaustion] with w hw
    exact ⟨fun _ => trivial, fun _ => hw⟩
  have h := tendsto_setIntegral_of_monotone measurable_compactSet compactSet_mono hf.integrableOn
  rw [setIntegral_congr_set he, setIntegral_univ] at h
  exact h

theorem sectionMean_mono {f : Sample → ℝ} (hf : Integrable f law) (hnonneg : ∀ w, 0 ≤ f w) :
    Monotone (fun j => sectionMean j f) := by
  intro i j hij
  exact setIntegral_mono_set hf.integrableOn (Eventually.of_forall hnonneg)
    (Eventually.of_forall fun _ => @compactSet_mono i j hij _)
theorem section_product {f g : Sample → ℝ} (hf : MemLp f 2 law) (hg : MemLp g 2 law) :
    Tendsto (fun j => sectionMean j (fun w => f w * g w)) atTop (𝓝 (∫ w, f w * g w ∂law)) :=
  sectionMean_tendsto (hf.integrable_mul hg)

theorem section_square {f : Sample → ℝ} (hf : MemLp f 2 law) :
    Tendsto (fun j => sectionMean j (fun w => f w ^ 2)) atTop (𝓝 (∫ w, f w ^ 2 ∂law)) :=
  sectionMean_tendsto ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)

theorem section_square_mono {f : Sample → ℝ} (hf : MemLp f 2 law) :
    Monotone (fun j => sectionMean j (fun w => f w ^ 2)) :=
  sectionMean_mono ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
    (fun _ => sq_nonneg _)

theorem measurable_wave {F : List ℝ → ℝ} (h : regularReal F) : Measurable (wave F) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (h (layer_coords n 1)).div (residual_measurable n measurable_const measurable_id).sqrt

theorem measurable_A : Measurable (wave Wave.A) :=
  measurable_wave fun {_} _ {_} h => (regular_wave h measurable_const).div_const _

theorem measurable_B : Measurable (wave Wave.B) :=
  measurable_wave fun {_} _ {_} h => (regular_wave h measurable_const).div_const _

def rowCost (w : Sample) :=
  if 2 ≤ w.1 then charge Wave.ratio (wave Wave.A w) (wave Wave.B w) else 0

def longCost (w : Sample) :=
  if 3 ≤ w.1 then wave Wave.V w ^ 2 else 0

private theorem integrate_tail (n : ℕ) {f : Sample → ℝ} (hf : Integrable f law) :
    Integrable (fun w => if n ≤ w.1 then f w else 0) law := by
  have hm : MeasurableSet {w : Sample | n ≤ w.1} :=
    measurableSet_le measurable_const measurable_fst
  apply (hf.indicator hm).congr
  filter_upwards with w
  by_cases hw : n ≤ w.1 <;> simp [Set.indicator, hw]

theorem rowCost_integrable : Integrable rowCost law := by
  have hc := charge_integrable (μ := law) Wave.ratio_ge measurable_A measurable_B
    ((memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A)
    ((memLp_two_iff_integrable_sq mem_B.aestronglyMeasurable).mp mem_B)
  exact integrate_tail 2 hc

theorem longCost_integrable : Integrable longCost law :=
  integrate_tail 3 ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V)

theorem rowCost_nonneg (w : Sample) : 0 ≤ rowCost w := by
  unfold rowCost
  split
  · have h := masses_bound Wave.ratio_ge (wave Wave.A w) (wave Wave.B w)
    rw [charge_eq]
    exact add_nonneg h.1 h.2.1
  · exact le_rfl

theorem longCost_nonneg (w : Sample) : 0 ≤ longCost w := by
  unfold longCost
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem rowCost_mono : Monotone (fun j => sectionMean j rowCost) :=
  sectionMean_mono rowCost_integrable rowCost_nonneg

theorem longCost_mono : Monotone (fun j => sectionMean j longCost) :=
  sectionMean_mono longCost_integrable longCost_nonneg

theorem rowCost_tendsto :
    Tendsto (fun j => sectionMean j rowCost) atTop (𝓝 (∫ w, rowCost w ∂law)) :=
  sectionMean_tendsto rowCost_integrable

theorem longCost_tendsto :
    Tendsto (fun j => sectionMean j longCost) atTop (𝓝 (∫ w, longCost w ∂law)) :=
  sectionMean_tendsto longCost_integrable

theorem lengths_count (n : ℕ) (r : Stream) (s : ℝ) : (lengths n r s).length = n+1 := by
  induction n generalizing r s with
  | zero => simp [lengths]
  | succ n ih => simp [lengths, ih]

def rowShape (l : List ℝ) :=
  if 3 ≤ l.length then charge Wave.ratio (Wave.A l) (Wave.B l) else 0

def longShape (l : List ℝ) :=
  if 4 ≤ l.length then Wave.V l ^ 2 else 0

theorem charge_scale (s x y d : ℝ) :
    charge s (x/d) (y/d) = (d^2)⁻¹ * charge s x y := by
  by_cases hd : d = 0
  · simp [hd, charge]
  rw [charge, div_div_div_cancel_right₀ hd, div_pow, charge, div_eq_mul_inv]
  ring

theorem rowCost_eq : rowCost = liftShape 1 rowShape := by
  ext w
  rw [rowCost, liftShape, rowShape, lengths_count]
  have he : 3 ≤ w.1+1 ↔ 2 ≤ w.1 := by omega
  simp only [he]
  split
  · rw [wave, wave, charge_scale, Real.sq_sqrt (residual_nonneg zero_lt_one w)]
  · rw [mul_zero]

theorem longCost_eq : longCost = liftShape 1 longShape := by
  ext w
  rw [longCost, liftShape, longShape, lengths_count]
  have he : 4 ≤ w.1+1 ↔ 3 ≤ w.1 := by omega
  simp only [he]
  split
  · rw [wave, div_pow, Real.sq_sqrt (residual_nonneg zero_lt_one w), div_eq_inv_mul]
  · rw [mul_zero]

private theorem length_measurable (hl : Coordinates L) : Measurable (fun a => (L a).length) := by
  induction hl with
  | nil => exact measurable_const
  | cons _ _ ih => exact ih.add_const 1

theorem regular_Y (hl : Coordinates L) {u : α → ℝ} (hu : Measurable u) :
    Measurable fun a => Wave.Y (L a) (u a) := by
  unfold Wave.Y
  induction hl generalizing u with
  | nil => exact (hu.max measurable_const).pow_const 2
  | cons hx _ ih =>
    simp only [Wave.diff]
    exact (ih hu).sub (ih (hu.sub hx))

theorem regular_V : regularReal Wave.V := by
  intro α _ L hl
  exact (((measurable_const.mul (regular_wave hl measurable_const)).add
    (measurable_const.mul (regular_Y hl measurable_const))).sub
      (measurable_const.mul (regular_wave hl measurable_const))).div_const _

private theorem regular_cut (n : ℕ) {F : List ℝ → ℝ} (hf : regularReal F) :
    regularReal (fun l => if n ≤ l.length then F l else 0) := by
  intro β _ L hL
  exact Measurable.ite (measurableSet_le (measurable_const (a := n)) (length_measurable hL))
    (hf hL) measurable_const

theorem measurable_charge_fn {s : ℝ} (hs : 1 ≤ s) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => charge s (f x) (g x)) := by
  have hc : Continuous fun p : ℝ × ℝ => charge s p.1 p.2 := by
    simp_rw [charge_eq]
    exact (firstMass_continuous hs continuous_fst continuous_snd).add
      (secondMass_continuous hs continuous_fst continuous_snd)
  have hm := hc.measurable.comp (hf.prodMk hg)
  simp only [Function.comp_def] at hm
  exact hm

theorem row_shape_integral : shapeIntegral 1 rowShape = ∫ w, rowCost w ∂law := by
  have hr : regularReal rowShape := by
    apply regular_cut 3 (F := fun l => charge Wave.ratio (Wave.A l) (Wave.B l))
    intro α _ L hl
    have hA : Measurable fun x => Wave.A (L x) := (regular_wave hl measurable_const).div_const _
    have hB : Measurable fun x => Wave.B (L x) := (regular_wave hl measurable_const).div_const _
    exact measurable_charge_fn Wave.ratio_ge hA hB
  have hp : symmetricReal rowShape := by
    intro l k h
    simp only [rowShape, h.length_eq, Wave.A, Wave.B, Wave.X, Wave.diff_perm _ h]
  rw [rowCost_eq]
  exact (symmetrization_signed zero_lt_one hr hp (rowCost_eq ▸ rowCost_integrable)).2

theorem long_shape_integral : shapeIntegral 1 longShape = ∫ w, longCost w ∂law := by
  have hr : regularReal longShape :=
    regular_cut 4 (F := fun l => Wave.V l ^ 2) fun {_} _ {_} hl => (regular_V hl).pow_const 2
  have hp : symmetricReal longShape := by
    intro l k h
    simp only [longShape, h.length_eq, Wave.V, Wave.rawV, Wave.X, Wave.Y, Wave.diff_perm _ h]
  rw [longCost_eq]
  exact (symmetrization_signed zero_lt_one hr hp (longCost_eq ▸ longCost_integrable)).2

end SpectralChen.Shape
