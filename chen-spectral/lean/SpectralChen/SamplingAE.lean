import SpectralChen.ShapeBoxExtra

/-!
# Generic paths in the enlarged sampling cube

Forgetting the extra draw preserves the distribution of all earlier
lengths. The deleted exceptional sets include ties, endpoint draws,
and the exact compactness threshold for any one coordinate.
-/

noncomputable section
namespace SpectralChen.Sampling
open Shape Filter MeasureTheory Set
open scoped Topology ENNReal

def eraseDraw : ℕ → Stream → Stream
  | 0, r => fun i => r (i+1)
  | n+1, r => push (r 0,eraseDraw n (fun i => r (i+1)))

theorem measurable_eraseDraw (n : ℕ) : Measurable (eraseDraw n) := by
  induction n with
  | zero =>
    change Measurable (fun r : Stream => fun i : ℕ => r (i+1))
    fun_prop
  | succ n ih =>
    have ht : Measurable (fun r : Stream => fun i : ℕ => r (i+1)) := by fun_prop
    exact measurable_push.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

theorem erase_attach (n : ℕ) : eraseDraw n ∘ attach n = Prod.fst := by
  funext p
  rcases p with ⟨r,x⟩
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h : eraseDraw n (attach n (fun i => r (i+1),x)) = fun i => r (i+1) := ih _
    simp only [Function.comp_apply,attach,eraseDraw,push,h]
    ext i
    cases i <;> rfl

theorem erase_mp (n : ℕ) : MeasurePreserving (eraseDraw n) (cube (n+1)) (cube n) := by
  refine ⟨measurable_eraseDraw n,?_⟩
  rw [← (attach_mp n).map_eq,Measure.map_map (measurable_eraseDraw _) (measurable_attach _),
    erase_attach]
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    show Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) from by ext; simp,Measure.prod_prod]
  simp [seg]

theorem erase_lengths (n : ℕ) (r : Stream) (z : ℝ) :
    lengths n (eraseDraw n r) z = lengths n r z := by
  induction n generalizing r z with
  | zero => rfl
  | succ n ih => simp only [eraseDraw,lengths,push,ih]

theorem ae_coordinate (n i : ℕ) (hi : i < n) :
    ∀ᵐ r ∂cube n, r i ∈ Ioo (0:ℝ) 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hs : MeasurableSet {r : Stream | r i ∈ Ioo (0:ℝ) 1} :=
      measurable_pi_apply i measurableSet_Ioo
    rw [cube,ae_map_iff (p:=fun r => r i ∈ Ioo (0:ℝ) 1) measurable_push.aemeasurable hs,
      Measure.ae_prod_iff_ae_ae (p:=fun p => push p i ∈ Ioo (0:ℝ) 1) (measurable_push hs)]
    cases i with
    | zero =>
      filter_upwards [ae_interior 1] with x hx
      exact Eventually.of_forall fun _ => hx
    | succ i => exact Eventually.of_forall fun _ => ih i (by omega)

theorem ae_paths (n j : ℕ) :
    ∀ᵐ r ∂Shape.cube (n+1), (∀ i : ℕ, i ≤ n → r i ∈ Set.Ioo (0:ℝ) 1) ∧
      (Shape.lengths n r 1).Nodup ∧ (1/((j:ℝ)+2)) ∉ Shape.lengths n r 1 := by
  have hs : 1/((j:ℝ)+2) ≠ 1 := by
    apply ne_of_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have he := erase_mp n
  have hp := he.quasiMeasurePreserving.ae (ae_good n zero_lt_one)
  have ha := he.quasiMeasurePreserving.ae
    (avoid n zero_lt_one (1/((j:ℝ)+2)) (fun _ => hs))
  have hu : ∀ᵐ r ∂cube (n+1), ∀ i : ℕ, i ≤ n → r i ∈ Ioo (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    by_cases h : i ≤ n
    · exact (ae_coordinate _ _ (Nat.lt_succ_of_le h)).mono fun _ hr _ => hr
    exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [hu,hp,ha] with r hi ht hv
  rw [erase_lengths] at ht hv
  exact ⟨hi,ht.1,hv⟩

end SpectralChen.Sampling
