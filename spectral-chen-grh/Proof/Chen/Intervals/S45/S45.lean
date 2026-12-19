import Chen.Intervals.S678.S678
import Chen.Intervals.S45.S45Ordinary
import Chen.Intervals.S45.S45Reflection

/-! The lower clock. At the reflected and the marked readings the
opposite coefficients of the same inactive-prime sum cancel exactly. -/
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SignedReflection.Reciprocal.Lower (norm Quote)
open Real
open SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos representationWeight comparison correction
  cutoffs_of_log V debit tripleWeight)
open SpectralChen.Lanes (val)
open SignedReflection.Packets.Quantitative
open SignedReflection.Targets (GRH RangeBound)
open S09 (Row)
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
variable {N : ℕ} {r : Row} {t : Quote} {z : OpeningGroup} {a : ℕ}


theorem retained (G : GRH) (p : Notes r z a t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hr : r ∈ S45.rows) :
    0.0009 * B .first N (exp (r.iz/128)) ≤ representationWeight .first N (exp (r.iz/128)) := by
  have b := B_pos hn .first (exp (r.iz/128))
  have hg := p.toPlace.shape_of G hn ha hb
  have hx := p.minimum G hn he ha hb
  have hcut : 1 ≤ exp (r.iz/128) ∧ exp (r.iz/128) ≤ exp (r.iy/128) ∧
      (N:ℝ) ≤ exp (r.iz/128)*exp (r.iy/128)^3 := by
    apply cutoffs_of_log hn (by positivity)
    · linarith only [hg.zmax,hg.low,hg.ymin]
    · have ht : (r.hi:ℝ) ≤ r.iz+3*r.iy := by exact_mod_cast p.cover
      linarith only [ht,hb]
  have hu := comparison (w:=.first) hcut
  simp only [correction,reduceCtorEq,ite_false,add_zero] at hu

  have hp := mul_le_mul_of_nonneg_right (ticket_budget p.pos p.money) b.le
  have hD := charge G p hn he ha hb
  have hT := reflect G hr p hn ha hb
  rw [div_le_iff₀ b] at hT
  unfold cost at hD
  linarith only [hu,hx,hD,hT,hp,b]

theorem lower_card (G : GRH) (p : Notes r z a t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hr : r ∈ S45.rows) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hg := p.toPlace.shape_of G hn ha hb
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < log N := by linarith only [hg.low]
  have hw := (retained G p hn he ha hb hr).trans (weight_card N _)
  rw [B] at hw
  apply (div_lt_iff₀ (by positivity : 0 < 1000*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hg.unit hn'.le,mul_le_mul_of_nonneg_right hw hL.le,hn']


theorem s04 : RangeBound 42.28 50 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S04.cover ha hb.le
  have hh : r ∈ S45.rows := List.mem_append_left _ hr
  exact lower_card G (notes hh) hn he h₁ h₂ hh

theorem s05 : RangeBound 50 56 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S05.cover ha hb.le
  have hh : r ∈ S45.rows := List.mem_append_right _ hr
  exact lower_card G (notes hh) hn he h₁ h₂ hh

theorem above42_28 (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (hL : 42.28 ≤ log N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases lt_or_ge (log N) 50 with h|h
  · exact s04 G N hn he hL h
  rcases lt_or_ge (log N) 56 with h'|h'
  · exact s05 G N hn he h h'
  exact SignedReflection.Reciprocal.Lower.above56 G N hn he h'

theorem chen_above_42_28 (G : GRH) (N : ℕ) (he : Even N) (hL : 42.28 ≤ log N) :
    SignedReflection.solution N := by
  have hn : 4 ≤ N := by
    by_contra! h
    have hu : log N ≤ N := by linarith only [Real.log_le_self (Nat.cast_nonneg (α:=ℝ) N)]
    have h' : (N:ℝ) < 4 := by exact_mod_cast h
    linarith
  exact solution_of_count (by positivity) (above42_28 G N hn he hL)


#print axioms s04
#print axioms s05
#print axioms above42_28
#print axioms chen_above_42_28
end SignedReflection.Reciprocal.Tiny
