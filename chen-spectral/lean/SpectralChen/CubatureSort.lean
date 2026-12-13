import SpectralChen.EndpointHigh

/-!
# Sorting the three marked lengths

Integration below uses the first three coordinates of the full simplex.
Strict ordering discards only the null tie planes. The six densities are
added on the ordered chamber with no further factorial.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

abbrev Triple := ℝ × ℝ × ℝ
def marks (r : Shape.Stream) : Triple := (r 0,r 1,r 2)
theorem marks_measurable : Measurable marks := by unfold marks; fun_prop

def simplex3 := (flat 3 1).map marks

def ab (p : Triple) : Triple := (p.2.1,p.1,p.2.2)
def bc (p : Triple) : Triple := (p.1,p.2.2,p.2.1)

@[fun_prop] theorem measurable_ab : Measurable ab := by unfold ab; fun_prop
@[fun_prop] theorem measurable_bc : Measurable bc := by unfold bc; fun_prop

theorem simplex3_eq {F : Triple → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ p, F p ∂simplex3) = simplex 3 1 (fun l => F (marks (pad l))) := by
  rw [simplex3, lintegral_map h marks_measurable]
  exact flat_eq 3 1 (h.comp marks_measurable)

theorem simplex3_swaps {F : Triple → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ p, F p ∂simplex3) = (∫⁻ p, F (ab p) ∂simplex3) ∧
    (∫⁻ p, F p ∂simplex3) = (∫⁻ p, F (bc p) ∂simplex3) := by
  let H := fun l => F (marks (pad l))
  have hr : Regular H := fun {_} _ {_} hl => h.comp (marks_measurable.comp (measurable_pad hl))
  rw [simplex3_eq h]
  constructor
  · rw [simplex3_eq (F := fun p => F (ab p)) (h.comp measurable_ab)]
    refine (simplex_adjacent 3 0 1 hr).trans ?_
    simp only [simplex, H, swapAt, swapFirst, pad, marks, push, ab]
  · rw [simplex3_eq (F := fun p => F (bc p)) (h.comp measurable_bc)]
    refine (simplex_adjacent 3 1 1 hr).trans ?_
    simp only [simplex, H, swapAt, swapFirst, pad, marks, push, bc]

def distinct (p : Triple) := p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

private theorem ne_ae (s t : ℝ) : ∀ᵐ x ∂seg s, t ≠ x := by
  rw [ae_iff]
  simp

theorem distinct_ae : ∀ᵐ p ∂simplex3, distinct p := by
  have hd : MeasurableSet {p : Triple | ¬ distinct p} := by
    change MeasurableSet {p : Triple | distinct p}ᶜ
    apply MeasurableSet.compl
    exact (measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)).compl.inter
      ((measurableSet_eq_fun measurable_fst (measurable_snd.comp measurable_snd)).compl.inter
        (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_snd)).compl)
  rw [ae_iff, ← lintegral_indicator_one hd, simplex3_eq (measurable_one.indicator hd)]
  simp only [simplex, pad, marks, push]
  refine (lintegral_congr ?_).trans lintegral_zero
  intro x
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ne_ae (1-x) x] with y hy
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ne_ae (1-x-y) x, ne_ae (1-x-y) y] with z hz hz'
  apply indicator_of_notMem
  intro h
  exact h ⟨hy,hz,hz'⟩

def chamber : Set Triple := {p | p.1 < p.2.1 ∧ p.2.1 < p.2.2}

theorem measurable_chamber : MeasurableSet chamber :=
  (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))

def six {R : Type} [Add R] (F : Triple → R) (p : Triple) :=
  F p + F (ab p) + F (bc p) + F (ab (bc p)) + F (bc (ab p)) + F (ab (bc (ab p)))

theorem six_ab {R : Type} [AddCommMonoid R] (F : Triple → R) (p : Triple) :
    six F (ab p) = six F p := by
  rcases p with ⟨x,y,z⟩
  simp only [six,ab,bc]
  ac_rfl

theorem six_bc {R : Type} [AddCommMonoid R] (F : Triple → R) (p : Triple) :
    six F (bc p) = six F p := by
  rcases p with ⟨x,y,z⟩
  simp only [six,ab,bc]
  ac_rfl

theorem measurable_six {F : Triple → ℝ≥0∞} (h : Measurable F) :
    Measurable (six F) := by unfold six; fun_prop

theorem sum_six {F : Triple → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ p, six F p ∂simplex3) = 6 * ∫⁻ p, F p ∂simplex3 := by
  have ha : Measurable (fun p => F (ab p)) := h.comp measurable_ab
  have hb : Measurable (fun p => F (bc p)) := h.comp measurable_bc
  have hab : Measurable (fun p => F (ab (bc p))) := ha.comp measurable_bc
  have hba : Measurable (fun p => F (bc (ab p))) := hb.comp measurable_ab
  have haba : Measurable (fun p => F (ab (bc (ab p)))) := hab.comp measurable_ab
  unfold six
  rw [lintegral_add_right _ haba, lintegral_add_right _ hba, lintegral_add_right _ hab,
    lintegral_add_right _ hb, lintegral_add_right _ ha, ← (simplex3_swaps hab).1,
    ← (simplex3_swaps hb).1, ← (simplex3_swaps ha).2,
    ← (simplex3_swaps h).1, ← (simplex3_swaps h).2]
  ring

private theorem sorted_value (F : Triple → ℝ≥0∞) {p : Triple} (h : distinct p) :
    six (chamber.indicator (six F)) p = six F p := by
  rw [six]
  simp only [indicator, six_ab, six_bc]
  simp only [chamber, mem_ofPred_eq, ab, bc]
  obtain ⟨hxy,hxz,hyz⟩ := h
  rcases hxy.lt_or_gt with h₁|h₁ <;> rcases hxz.lt_or_gt with h₂|h₂ <;>
    rcases hyz.lt_or_gt with h₃|h₃
  all_goals first | linarith | simp [h₁,h₂,h₃,h₁.not_gt,h₂.not_gt,h₃.not_gt]

theorem sorted_integral {F : Triple → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ p, F p ∂simplex3) = ∫⁻ p in chamber, six F p ∂simplex3 := by
  rw [← lintegral_indicator measurable_chamber]
  have e : (6:ℝ≥0∞) * (∫⁻ p, F p ∂simplex3) =
      6 * (∫⁻ p, chamber.indicator (six F) p ∂simplex3) := by
    rw [← sum_six h, ← sum_six ((measurable_six h).indicator measurable_chamber)]
    exact lintegral_congr_ae (distinct_ae.mono fun _ hi => (sorted_value F hi).symm)
  have he := congrArg (fun t => (6:ℝ≥0∞)⁻¹ * t) e
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (6:ℝ≥0∞) ≠ 0)
    (by norm_num), one_mul] using he

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Shape Cubature

def orderedCharge (p : Triple) := six (fun q => ENNReal.ofReal (raw q.1 q.2.1 q.2.2)) p

theorem measurable_ordered : Measurable orderedCharge := by
  apply measurable_six
  exact (((show Measurable (fun p : Triple => 1 / ((1-p.1)*(1-p.1-p.2.1))) by fun_prop).mul
    (measurable_mean measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))).ennreal_ofReal)

theorem high_sorted :
    ENNReal.ofReal high = ∫⁻ p in chamber, orderedCharge p ∂simplex3 := by
  let F := fun p : Triple => ENNReal.ofReal (raw p.1 p.2.1 p.2.2)
  have hm : Measurable F := (((show Measurable
    (fun p : Triple => 1 / ((1-p.1)*(1-p.1-p.2.1))) by fun_prop).mul
      (measurable_mean measurable_fst (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd))).ennreal_ofReal)
  refine Eq.trans ?_ (sorted_integral hm)
  rw [simplex3, lintegral_map hm marks_measurable]
  exact high_flat_positive

end SpectralChen.Endpoint
