import SpectralChen.CubatureLowMesh

/-!
# Tiling a right triangle by unit triangles

The two orientations are obtained from the lower and upper pieces of each
unit square. Interval endpoints are handled by the Ioc convention and the
nullity of singletons under Lebesgue measure.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature.Grid
open Shape

theorem segment_add {G : ℝ → ℝ≥0∞} (h : Measurable G) (a b : ℝ) :
    (∫⁻ y in Ioc a (a+b), G y) = ∫⁻ y, G (a+y) ∂seg b := by
  have hp := measurePreserving_add_left (volume : Measure ℝ) a
  have he := Measure.restrict_map (μ := (volume : Measure ℝ)) hp.measurable
    (measurableSet_Ioc (a := a) (b := a+b))
  have hm : (fun y => a+y) ⁻¹' Ioc a (a+b) = Ioc 0 b := by
    ext y
    simp only [mem_preimage,mem_Ioc]
    constructor <;> intro hy <;> constructor <;> linarith
  rw [hm,hp.map_eq] at he
  rw [he,lintegral_map h hp.measurable]

theorem segment_reverse {G : ℝ → ℝ≥0∞} (h : Measurable G) (x : ℝ) :
    (∫⁻ y in Ioc (1-x) 1, G y) = ∫⁻ y, G (1-y) ∂seg x := by
  have hp := (volume : Measure ℝ).measurePreserving_sub_left 1
  have he := Measure.restrict_map (μ := (volume : Measure ℝ)) hp.measurable
    (measurableSet_Ioc (a := 1-x) (b := 1))
  have hm : (fun y => 1-y) ⁻¹' Ioc (1-x) 1 = Ico 0 x := by
    ext y
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> intro hy <;> constructor <;> linarith
  rw [hm,hp.map_eq,restrict_Ico_eq_restrict_Ioc] at he
  rw [he,lintegral_map h hp.measurable]

theorem split_at {G : ℝ → ℝ≥0∞} (h : Measurable G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ y, G y ∂seg (a+b)) = (∫⁻ y, G y ∂seg a) + ∫⁻ y, G (a+y) ∂seg b := by
  rw [← segment_add h, seg, ← Ioc_union_Ioc_eq_Ioc ha (le_add_of_nonneg_right hb),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem segment_units {G : ℝ → ℝ≥0∞} (h : Measurable G) (n : ℕ) :
    (∫⁻ y, G y ∂seg n) = ∑ j : Fin n, ∫⁻ y, G (j.val+y) ∂seg 1 := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    rw [Nat.cast_succ,split_at h (by positivity) zero_le_one,ih,Fin.sum_univ_castSucc]
    simp

theorem square_slice {G : ℝ → ℝ≥0∞} (h : Measurable G) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (∫⁻ y, G y ∂seg 1) =
      (∫⁻ y, G y ∂seg (1-x)) + ∫⁻ y, G (1-y) ∂seg x := by
  rw [← segment_reverse h, seg, ← Ioc_union_Ioc_eq_Ioc (sub_nonneg.mpr hx.2.le)
    (sub_le_self _ hx.1.le),lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem row_slice {G : ℝ → ℝ≥0∞} (h : Measurable G) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    (∫⁻ y, G y ∂seg (n + (1-x))) =
      (∑ j : Fin (n+1), ∫⁻ y, G (j.val + y) ∂seg (1-x)) +
      (∑ j : Fin n, ∫⁻ y, G (j.val + (1-y)) ∂seg x) := by
  rw [split_at h (by positivity) (sub_nonneg.mpr hx.2.le), segment_units h n]
  have he (j : Fin n) : (∫⁻ y, G (j.val + y) ∂seg 1) =
      (∫⁻ y, G (j.val+y) ∂seg (1-x)) + ∫⁻ y, G (j.val+(1-y)) ∂seg x :=
    square_slice (h.comp (measurable_const.add measurable_id)) hx
  simp_rw [he]
  rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]
  ac_rfl

def tri (z : ℝ) (F : ℝ × ℝ → ℝ≥0∞) := ∫⁻ x, ∫⁻ y, F (x,y) ∂seg (z-x) ∂seg z

theorem section_measurable {F : ℝ × ℝ → ℝ≥0∞} (h : Measurable F)
    {s : ℝ → ℝ} (hs : Measurable s) :
    Measurable (fun x => ∫⁻ y, F (x,y) ∂seg (s x)) := by
  let S := {p : ℝ × ℝ | p.2 ∈ Ioc 0 (s p.1)}
  have hm : MeasurableSet S :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd (hs.comp measurable_fst))
  have he (x : ℝ) : (∫⁻ y, F (x,y) ∂seg (s x)) =
      ∫⁻ y, S.indicator F (x,y) := by
    change _ = ∫⁻ y, (Ioc 0 (s x)).indicator (fun t => F (x,t)) y
    rw [lintegral_indicator measurableSet_Ioc]
  simp_rw [he]
  exact (h.indicator hm).lintegral_prod_right'

def plus (i j : ℕ) (p : ℝ × ℝ) := (i + p.1,j + p.2)
def minus (i j : ℕ) (p : ℝ × ℝ) := (i + (1-p.1),j + (1-p.2))

theorem row {F : ℝ × ℝ → ℝ≥0∞} (h : Measurable F) (i n : ℕ) :
    (∫⁻ x, ∫⁻ y, F (i+x,y) ∂seg (n + (1-x)) ∂seg 1) =
      (∑ j : Fin (n+1), tri 1 (F ∘ plus i j.val)) +
      (∑ j : Fin n, tri 1 (F ∘ minus i j.val)) := by
  let A := fun (j : Fin (n+1)) x => ∫⁻ y, F (i+x,j.val+y) ∂seg (1-x)
  let B := fun (j : Fin n) x => ∫⁻ y, F (i+x,j.val+(1-y)) ∂seg x
  have ha (j) : Measurable (A j) :=
    section_measurable (F := F ∘ plus i j.val) (h.comp (by unfold plus; fun_prop))
      (measurable_const.sub measurable_id)
  have hb (j) : Measurable (B j) :=
    section_measurable (F := fun p => F (i+p.1,j.val+(1-p.2))) (by fun_prop) measurable_id
  trans ∫⁻ x, (∑ j, A j x) + ∑ j, B j x ∂seg 1
  · apply lintegral_congr_ae
    filter_upwards [ae_interior 1] with x hx
    exact row_slice (G := fun y => F (i+x,y)) (by fun_prop) n hx
  rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ (fun j _ => ha j),
    lintegral_finsetSum _ (fun j _ => hb j)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (reversing 1).lintegral_comp (hb j)]
    unfold tri B minus
    simp only [Function.comp_apply]

abbrev Tile (d : ℕ) := Σ i : Fin d, Fin (d - i.val - 1 + 1) ⊕ Fin (d - i.val - 1)

def placement {d : ℕ} (k : Tile d) : ℝ × ℝ → ℝ × ℝ :=
  Sum.elim (fun j => plus k.1.val j.val) (fun j => minus k.1.val j.val) k.2

theorem tiling {F : ℝ × ℝ → ℝ≥0∞} (h : Measurable F) (d : ℕ) :
    tri d F = ∑ k : Tile d, tri 1 (F ∘ placement k) := by
  rw [tri, segment_units (section_measurable (s := fun x => d-x) h (by fun_prop)) d,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  have he (x : ℝ) : (d : ℝ) - (i.val+x) = ((d - i.val - 1 : ℕ) : ℝ) + (1-x) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d-i.val), Nat.cast_sub i.isLt.le]
    push_cast
    ring
  simp_rw [he]
  exact row h i.val (d-i.val-1)

theorem dilate {G : ℝ → ℝ≥0∞} (h : Measurable G) (s : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫⁻ x, G x ∂seg s) =
      (ENNReal.ofReal d)⁻¹ * ∫⁻ y, G (y/d) ∂seg (d*s) := by
  have hm : Measurable (fun x => d*x) := by fun_prop
  have he : (fun x => d*x) ⁻¹' Ioc 0 (d*s) = Ioc 0 s := by
    ext x
    simp only [mem_preimage,mem_Ioc,mul_pos_iff_of_pos_left hd,
      mul_le_mul_iff_right₀ hd]
  have hp := Measure.restrict_map (μ := (volume : Measure ℝ)) hm
    (measurableSet_Ioc (a := 0) (b := d*s))
  rw [he, Real.map_volume_mul_left hd.ne', Measure.restrict_smul, abs_of_pos (inv_pos.mpr hd),
    ENNReal.ofReal_inv_of_pos hd] at hp
  have hs : Measurable (fun y => G (y/d)) := by fun_prop
  have ha := lintegral_map (μ := seg s) hs hm
  rw [seg,← hp,lintegral_smul_measure,smul_eq_mul] at ha
  simp only [mul_div_cancel_left₀ _ hd.ne'] at ha
  exact ha.symm

def scaled (d : ℝ) (p : ℝ × ℝ) := (p.1/d,p.2/d)

theorem scaled_tri {F : ℝ × ℝ → ℝ≥0∞} (h : Measurable F) {d : ℝ} (hd : 0 < d) :
    tri 1 F = ((ENNReal.ofReal d)⁻¹)^2 * tri d (F ∘ scaled d) := by
  have hm := section_measurable (s := fun x => 1-x) h (by fun_prop)
  rw [tri, dilate hm 1 hd, mul_one, sq,mul_assoc]
  congr 1
  rw [tri, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne')]
  apply lintegral_congr
  intro x
  rw [dilate (G := fun y => F (x/d,y)) (by fun_prop) _ hd, mul_sub, mul_one,
    mul_div_cancel₀ _ hd.ne']
  rfl

def lengths (p : ℝ × ℝ) := pad [p.1,p.2,1-p.1-p.2]

def transform {d : ℕ} (k : Tile d) (r : Shape.Stream) :=
  lengths (scaled d (placement k (r 0,r 1)))

theorem measurable_lengths : Measurable lengths :=
  measurable_pad (.cons measurable_fst (.cons measurable_snd
    (.cons ((measurable_const.sub measurable_fst).sub measurable_snd) .nil)))

theorem measurable_placement {d : ℕ} (k : Tile d) : Measurable (placement k) := by
  rcases k with ⟨i,j|j⟩
  · change Measurable (plus i.val j.val)
    unfold plus
    fun_prop
  · change Measurable (minus i.val j.val)
    unfold minus
    fun_prop

theorem measurable_transform {d : ℕ} (k : Tile d) : Measurable (transform k) := by
  have h : Measurable (scaled d) := by unfold scaled; fun_prop
  exact measurable_lengths.comp (h.comp ((measurable_placement k).comp
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))))

theorem tri_flat {G : Shape.Stream → ℝ≥0∞} (h : Measurable G) :
    (∫⁻ r, G r ∂flat 2 1) = tri 1 (G ∘ lengths) := by
  rw [flat_eq _ _ h]
  simp only [simplex,tri,lengths,Function.comp_apply]

def area (d : ℕ) := 1 / (2*(d:ℝ)^2)

theorem area_nonneg (d : ℕ) : 0 ≤ area d := by unfold area; positivity

theorem area_scale {d : ℕ} (hd : 0 < d) :
    ENNReal.ofReal (area d) * (Nat.factorial 2 : ℝ≥0∞) =
      ((ENNReal.ofReal (d:ℝ))⁻¹)^2 := by
  have he : area d * ((Nat.factorial 2 : ℕ) : ℝ) = ((d:ℝ)⁻¹)^2 := by
    norm_num [area,Nat.factorial]
    field_simp
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (d:ℝ)),
    ← ENNReal.ofReal_pow (by positivity),← he,
    ENNReal.ofReal_mul (area_nonneg d),ENNReal.ofReal_natCast]

theorem cover {d : ℕ} (hd : 0 < d) : LowCover 2 (@transform d) (fun _ => area d) := by
  have hm : Measurable (scaled d) := by unfold scaled; fun_prop
  ext S hs
  let F := S.indicator (1 : Shape.Stream → ℝ≥0∞)
  have hf : Measurable F := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ r, F r ∂flat 2 1) = _
  rw [tri_flat hf,scaled_tri (hf.comp measurable_lengths) (by positivity : 0 < (d:ℝ)),
    tiling ((hf.comp measurable_lengths).comp hm) d, Finset.mul_sum, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : Measurable (fun r => F (transform k r)) := hf.comp (measurable_transform k)
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map (measurable_one.indicator hs)
    (measurable_transform k),uniform,lintegral_smul_measure,smul_eq_mul,← mul_assoc,area_scale hd]
  congr 1
  exact (tri_flat hk).symm

end SpectralChen.Cubature.Grid
