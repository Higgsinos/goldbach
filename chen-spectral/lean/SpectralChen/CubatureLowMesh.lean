import SpectralChen.CubatureLower

/-!
# The low-layer cubature interface in unordered normalization

The maps into the simplex use exactly n+1 lengths. The measure of a
cell is specified in the first n coordinates, before division by (n+1)!.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

def listing : ℕ → Shape.Stream → List ℝ
  | 0, _ => []
  | n+1, r => r 0 :: listing n (fun i => r (i+1))

theorem listing_coords (n : ℕ) {α : Type} [MeasurableSpace α] {r : α → Shape.Stream}
    (hr : Measurable r) : Coordinates (fun a => listing n (r a)) := by
  induction n generalizing r with
  | zero => exact .nil
  | succ n ih =>
    exact .cons ((measurable_pi_apply _).comp hr)
      (ih (r := fun a i => r a (i+1)) (Measurable.of_eval fun i => (measurable_pi_apply _).comp hr))

theorem listing_pad (l : List ℝ) : listing l.length (pad l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x :: listing l.length (pad l) = x :: l
    rw [ih]

theorem simplex_congr (n : ℕ) (z : ℝ) {F G : List ℝ → ℝ≥0∞}
    (h : ∀ l, l.length = n+1 → F l = G l) :
    simplex n z F = simplex n z G := by
  induction n generalizing z F G with
  | zero => exact h [z] rfl
  | succ n ih =>
    rw [simplex,simplex]
    refine lintegral_congr fun x => ih _ ?_
    exact fun l hl => h _ (by simp [hl])

theorem flat_listing (n : ℕ) {F : List ℝ → ℝ≥0∞} (h : Regular F) :
    (∫⁻ r, F (listing (n+1) r) ∂flat n 1) = simplex n 1 F := by
  have hm : Measurable (fun r => F (listing (n+1) r)) := h (listing_coords _ measurable_id)
  rw [flat_eq _ _ hm]
  refine simplex_congr _ _ fun l hl => ?_
  rw [← hl,listing_pad]

theorem finite_layer (n : ℕ) {F : List ℝ → ℝ}
    (hm : regularReal F) (hs : symmetricReal F) (hn : ∀ l, 0 ≤ F l)
    (hi : Integrable (liftShape 1 F) law) :
    unordered n 1 (fun l => ENNReal.ofReal (F l)) < ∞ := by
  have ht := (symmetrization_signed zero_lt_one hm hs hi).1
  simp only [fun l => abs_of_nonneg (hn l)] at ht
  unfold allLayers at ht
  have he := (sum_le_tsum ({n} : Finset ℕ)).trans_lt ht
  simpa using he

def LowCover {ι : Type} [Fintype ι] (n : ℕ) (T : ι → Shape.Stream → Shape.Stream) (vol : ι → ℝ) :=
  flat n 1 = ∑ i, ENNReal.ofReal (vol i) • (uniform n).map (T i)

theorem LowCover.expand {ι : Type} [Fintype ι] {n : ℕ} {T : ι → Shape.Stream → Shape.Stream}
    {vol : ι → ℝ} (hc : LowCover n T vol) (ht : ∀ i, Measurable (T i))
    {F : List ℝ → ℝ≥0∞} (h : Regular F) :
    simplex n 1 F =
    ∑ i, ENNReal.ofReal (vol i) * ∫⁻ r, F (listing (n+1) (T i r)) ∂uniform n := by
  have hm : Measurable (fun r => F (listing (n+1) r)) := h (listing_coords _ measurable_id)
  rw [← flat_listing n h, show flat n 1 = _ from hc, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure, smul_eq_mul,lintegral_map hm (ht i)]

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Shape Wave Cubature

theorem regular_V₀ : regularReal V₀ := by
  intro α _ L hl
  exact (((measurable_const.mul (regular_wave hl measurable_const)).add
    (measurable_const.mul (regular_Y hl measurable_const))).sub
    (measurable_const.mul (regular_wave hl measurable_const))).div_const _

theorem regular_column : Regular columnDensity :=
  regular_weighted (fun {_} _ {_} hl => ((regular_V₀ hl).pow_const 2).ennreal_ofReal)

theorem massV_finite (n : ℕ) :
    unordered n 1 (fun l => ENNReal.ofReal (V₀ l ^ 2)) < ∞ := by
  have hs : symmetricReal (fun l => V₀ l ^ 2) := by
    intro l k h
    simp only [V₀,columnAt,numeratorAt,X,Y,diff_perm _ h]
  have hi := (memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀
  have he : (fun w => wave V₀ w ^ 2) = liftShape 1 (fun l => V₀ l ^ 2) := by
    simp only [sq,wave_product]
  rw [he] at hi
  exact finite_layer n (fun {_} _ {_} hl => (regular_V₀ hl).pow_const 2)
    hs (fun _ => sq_nonneg _) hi

def rowDensity := weighted (fun l => ENNReal.ofReal (endpointDensity l))

theorem regular_row : Regular rowDensity := by
  apply regular_weighted
  intro α _ L hl
  have ha : Measurable fun x => A (L x) := (regular_wave hl measurable_const).div_const _
  have hb : Measurable fun x => B₀ (L x) := (regular_wave hl measurable_const).div_const _
  exact (measurable_charge_fn limitRatio_ge ha hb).ennreal_ofReal

variable {ι : Type} [Fintype ι] {n : ℕ} {T : ι → Shape.Stream → Shape.Stream}
  {vol b : ι → ℝ}

theorem column_mesh (hm : LowCover n T vol) (ht : ∀ i, Measurable (T i))
    (hv : ∀ i, 0 ≤ vol i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, ENNReal.ofReal (b i) ≤
      ∫⁻ r, columnDensity (listing (n+1) (T i r)) ∂uniform n) :
    (∑ i, vol i * b i) / (n+1).factorial ≤ massV n := by
  have hn (i) : 0 ≤ vol i * b i := mul_nonneg (hv i) (hb i)
  have hs : ENNReal.ofReal (∑ i, vol i * b i) ≤ simplex n 1 columnDensity := by
    rw [hm.expand ht regular_column, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul (hv i)]
    exact mul_le_mul_of_nonneg_left (hc i) bot_le
  have he := ENNReal.toReal_mono (massV_finite n).ne
    (ENNReal.div_le_div_right hs ((n+1).factorial : ℝ≥0∞))
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hn i)),
    ENNReal.toReal_natCast] at he
  exact he

theorem third_mesh (hm : LowCover 2 T vol) (ht : ∀ i, Measurable (T i))
    (hv : ∀ i, 0 ≤ vol i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, (∫⁻ r, rowDensity (listing 3 (T i r)) ∂uniform 2) ≤ ENNReal.ofReal (b i)) :
    third ≤ (∑ i, vol i * b i) / 6 := by
  have hn (i) : 0 ≤ vol i * b i := mul_nonneg (hv i) (hb i)
  have hs : simplex 2 1 rowDensity ≤ ENNReal.ofReal (∑ i, vol i * b i) := by
    rw [hm.expand ht regular_row, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul (hv i)]
    exact mul_le_mul_of_nonneg_left (hc i) bot_le
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hn i))] at he
  rw [third,simplexMass,unordered,ENNReal.toReal_div,ENNReal.toReal_natCast]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right he (by norm_num)

end SpectralChen.Endpoint
