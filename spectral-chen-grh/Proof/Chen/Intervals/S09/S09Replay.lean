import Chen.Intervals.S09.S09Run
import SpectralChen.Clocks.GlobalLaneReplay

/-! Bounded-memory proof of a group certificate. Subintervals use
the same starting pair as the uninterrupted stream. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)

def job (z : OpeningGroup) (ref : Bool) : Job :=
  ⟨z.n,OpeningGroup.capInt ref,depth z,z.K,z.initial ref⟩

def reading (r : Row) (z : OpeningGroup) (x y : Pair) :=
  r.indices z && pays (extra z.K (r.lower z)) &&
  pays (extra z.K (r.refl z)) && antiCheck z.n x &&
  decide (fetch x.u (r.k z-r.upper z) ≤ 3*S) &&
  fitsBudget (fetch x.d (r.k z)) (charge z.K x.u (r.k z) (r.lower z) (r.upper z))
    (fetch y.u (r.k z)) r.m r.iz z.K (r.refl z)

def recheck (z : OpeningGroup) (i : ℕ) (x : Pair) (j : ℕ) (y : Pair) (a b : ℕ) :=
  rows.all fun r => !decide (a ≤ r.lo ∧ r.lo < b) ||
    (decide (i ≤ (job z false).len (r.lower z) ∧ j ≤ (job z true).len (r.refl z)) &&
      reading r z ((job z false).resume i x (r.lower z)) ((job z true).resume j y (r.refl z)))

def Part (z : OpeningGroup) (a b : ℕ) := ∀ r ∈ rows, a ≤ r.lo → r.lo < b → r.check z = true

variable {z : OpeningGroup} {i j a b c : ℕ} {x y : Pair}

theorem restarted (hp : (job z false).Point i x) (hq : (job z true).Point j y)
    (hv : recheck z i x j y a b = true) : Part z a b := by
  intro r hr ha hb
  have h := List.all_eq_true.mp hv r hr
  simp only [decide_eq_true (And.intro ha hb),Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hi,hj⟩,h⟩ := h
  rw [hp.finish hi,hq.finish hj] at h
  exact h

theorem Part.join (h : Part z a b) (h' : Part z b c) : Part z a c := by
  intro r hr ha hc
  exact (lt_or_ge r.lo b).elim (h r hr ha) (fun hb => h' r hr hb hc)

theorem Part.whole (h : Part z (128*z.lo) (128*z.H))
    (hp : (job z false).Point ((job z false).len (lastPrime z)) x)
    (hq : (job z true).Point ((job z true).len (lastProduct z)) y)
    (hk : z.K ∣ 32) : verify z = true := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true hk,hp.guard⟩,hq.guard⟩,List.all_eq_true.mpr ?_⟩
  intro r hr
  by_cases ht : 128*z.lo ≤ r.lo ∧ r.lo < 128*z.H
  · simp [h r hr ht.1 ht.2]
  · simp [applies,ht]

#print axioms restarted
#print axioms Part.whole
end SignedReflection.Reciprocal.S09
