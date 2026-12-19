import Chen.Intervals.S678.S678Bounds
import Chen.Intervals.S678.S678Middle
import Chen.Intervals.S678.S678Earlier

/-! Read both guard chains at the chosen row, then convert the final
integer comparison to the normalization of the weighted count. -/
noncomputable section
namespace SignedReflection.Reciprocal.Lower
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open S09 (Row)
set_option maxHeartbeats 1600000

variable {h : Bool} {t : Quote} {z : OpeningGroup} {r : Row} {b D X A U W : ℕ}

structure Notes (h : Bool) (r : Row) (z : OpeningGroup) (t : Quote) : Prop extends Place r z t where
  spec_ok : spec h r z t = true
  valid : Middle.valid z = true
  cert : (if h then Middle.certificate z else Earlier.certificate z) = true
  prime : acceptAt h z false (r.lower z) = true
  product : acceptAt h z true t.j = true
  first : pays (extra z.K (r.lower z)) = true
  last : pays (extra z.K t.j) = true
  anti : antiCheck z.n (root h z r) = true
  money : budget h t r.hi (negative z r (root h z r)) (marked z r (root h z r))
    (atTriple h z r t) (plus z r (root h z r) (if h then r.upper z else r.upper z-160))
    (plus z r (root h z r) (r.upper z+96)) = true

theorem checked_at {i : ℕ} (hi : i < (if h then 7 else 8)) :
    validAt h i = true ∧ Middle.valid (group h i) = true ∧
    (if h then Middle.certificate (group h i) else Earlier.certificate (group h i)) = true := by
  cases h
  · exact ⟨earlier_complete i hi,Earlier.all_valid i hi,Earlier.all_checked i hi⟩
  · exact ⟨middle_complete i hi,Middle.all_valid i hi,Middle.all_checked i hi⟩

theorem notes (hr : r ∈ region) : Notes (high r) r (group (high r) (idx r)) (ticket r) := by
  obtain ⟨hi,hh,hs⟩ := certified hr
  obtain ⟨h₀,h₁,h₂⟩ := checked_at hi
  have hp := List.all_eq_true.mp h₀ r hr
  simp only [beq_self_eq_true,Bool.and_self,Bool.not_true,Bool.false_or] at hp
  unfold checkAt at hp
  simp only [Bool.and_eq_true] at hp
  exact ⟨hh,hs,h₁,h₂,hp.1.1.1.1.1,hp.1.1.1.1.2,hp.1.1.1.2,hp.1.1.2,hp.1.2,hp.2⟩

theorem cap (p : budget h t b D X A U W = true) :
    norm t.r * (1+val A) ≤ 0.4 := by
  unfold budget at p
  have h' : (5:ℝ)*t.r*(S+(A:ℝ)) ≤ 2*S*C := by exact_mod_cast (of_decide_eq_true p).1
  have hS := SpectralChen.Lanes.positive
  have hC := scale_pos
  unfold norm val
  field_simp
  linarith only [h']

theorem ticket_budget (hp : 0 < t.v) (p : budget h t b D X A U W = true) :
    val D + units X / 2 + (1+val U)*((if h then 0.18 else 0.23)*norm t.e) +
    (1+val W)*(0.16*norm t.g) + 1.5*((b:ℝ)/128)/norm t.v*(0.1*norm t.f)
    + norm t.r*(1+val A) ≤ 0.999 := by
  have hC := scale_pos
  have hS := SpectralChen.Lanes.positive
  have hV : 0 < (t.v:ℝ) := by positivity
  unfold budget at p
  have h' := (of_decide_eq_true p).2
  have hc : (1000:ℝ)*((2*D*S+X)*(50*128*t.v*C) +
      128*t.v*S*((if h then 18 else 23)*(S+(U:ℝ))*t.e + 16*(S+(W:ℝ))*t.g + 100*t.r*(S+(A:ℝ))) +
      15*b*t.f*(S:ℝ)^2*C) ≤ 999*(100*128*t.v*C*(S:ℝ)^2) := by
    cases h <;> exact_mod_cast h'
  unfold val units norm
  field_simp
  cases h <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hc ⊢ <;> linarith only [hc]

theorem middle_ok (p : Notes true r z t) :
    800 ≤ r.iz ∧ 2816 ≤ r.iy ∧ z.m ≤ r.m ∧ r.s ≤ z.W ∧ t.g = 0 ∧
    C*prec ≤ t.f*lower r.iy 256 ∧
    (r.iz*C + (r.hi+2*r.iz)*t.e)*t.w*r.m ≤ t.r*r.iz*t.v*S :=
  of_decide_eq_true p.spec_ok

theorem earlier_ok (p : Notes false r z t) :
    r.hi ≤ 67*128 ∧ 1265*z.m ≤ 1000*r.m ∧ 741*r.s ≤ 1000*z.W ∧
    160 ≤ r.upper z ∧ r.upper z+96 ≤ r.k z ∧
    2*r.iz+640 ≤ r.iy ∧ 2816 ≤ r.iy+384 ∧ 640 ≤ r.iy ∧
    C*prec ≤ t.f*lower (r.iy+384) 256 ∧ C*prec ≤ t.g*lower (r.iy-640) 256 ∧
    (10*C+11*t.e)*t.w*r.m ≤ 10*t.r*t.v*S :=
  of_decide_eq_true p.spec_ok

#print axioms notes
#print axioms ticket_budget
end SignedReflection.Reciprocal.Lower
