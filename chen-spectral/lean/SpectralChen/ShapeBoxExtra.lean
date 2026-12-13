import SpectralChen.SamplingSections

/-!
# Removing the last sampling coordinate

Inserting one independent uniform fraction after the n marks sends
the product law to the next cube. The first n marks, the residual,
and all compactness conditions are unchanged. This argument also
transfers integrability when the profile is only known to be integrable
under the enlarged law.
-/

noncomputable section
namespace SpectralChen.Sampling
open Filter Shape ShapeBox MeasureTheory
open scoped Classical Topology ENNReal

def attach : ℕ → Stream × ℝ → Stream
  | 0, p => push (p.2,p.1)
  | n+1, p => push (p.1 0,attach n (fun i => p.1 (i+1),p.2))

theorem measurable_attach (n : ℕ) : Measurable (attach n) := by
  induction n with
  | zero => exact measurable_push.comp measurable_swap
  | succ n ih =>
    have ht : Measurable (fun p : Stream × ℝ => fun i : ℕ => p.1 (i+1)) := by fun_prop
    exact measurable_push.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk
      (ih.comp (ht.prodMk measurable_snd)))

theorem push_mp (n : ℕ) : MeasurePreserving push ((seg 1).prod (cube n)) (cube (n+1)) :=
  ⟨measurable_push,(cube.eq_2 n).symm⟩

theorem attach_mp (n : ℕ) :
    MeasurePreserving (attach n) ((cube n).prod (seg 1)) (cube (n+1)) := by
  induction n with
  | zero =>
    exact (push_mp 0).comp Measure.measurePreserving_swap
  | succ n ih =>
    have h₁ := (push_mp n).prod (MeasurePreserving.id (seg 1))
    have h₂ := (push_mp (n+1)).comp (((MeasurePreserving.id (seg 1)).prod ih).comp
      (measurePreserving_prodAssoc (seg 1) (cube n) (seg 1)))
    refine ⟨measurable_attach _,?_⟩
    rw [← h₁.map_eq,Measure.map_map (measurable_attach _) h₁.measurable]
    exact h₂.map_eq

theorem attach_lengths (n : ℕ) (r : Stream) (x z : ℝ) :
    lengths n (attach n (r,x)) z = lengths n r z ∧
    Shape.residual n (attach n (r,x)) z = Shape.residual n r z := by
  induction n generalizing r z with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    specialize ih (fun i => r (i+1)) (z-z*clip (r 0))
    simp only [attach,push,lengths,Shape.residual,ih.1,ih.2,and_self]

theorem attach_fixed (F : Form) (j n : ℕ) (r : Stream) (x : ℝ) :
    layerFunction F j n (attach n (r,x)) = layerFunction F j n r := by
  obtain ⟨hl,hr⟩ := attach_lengths n r x 1
  simp only [layerFunction,compactSet,Set.mem_ofPred,liftShape,hl,hr]

theorem drop_extra {F : Form} {j n : ℕ}
    (h : Integrable (layerFunction F j n) (cube (n+1))) :
    Integrable (layerFunction F j n) (cube n) ∧
    (∫ r, layerFunction F j n r ∂cube (n+1)) = ∫ r, layerFunction F j n r ∂cube n := by
  have hp := attach_mp n
  rw [← hp.map_eq] at h ⊢
  have hs := (integrable_map_measure h.aestronglyMeasurable hp.measurable.aemeasurable).mp h
  have hv : seg 1 Set.univ = 1 := by simp [seg]
  have hne : NeZero (seg 1) := ⟨fun e => by simp [e] at hv⟩
  obtain ⟨x,hx⟩ := hs.prod_left_ae.exists
  constructor
  · simpa only [Function.comp_apply,attach_fixed] using hx
  rw [integral_map hp.measurable.aemeasurable h.aestronglyMeasurable]
  refine (integral_prod _ hs).trans ?_
  simp only [Function.comp_apply,attach_fixed,integral_const,Measure.real,hv,
    ENNReal.toReal_one,one_smul]

theorem layers_of_extra (h : ExtraLayerLaw) : LayerLaw := by
  intro F hf j n hn
  obtain ⟨hi,ht⟩ := h F hf j n hn
  obtain ⟨hi',he⟩ := drop_extra hi
  exact ⟨hi',he ▸ ht⟩

end SpectralChen.Sampling
