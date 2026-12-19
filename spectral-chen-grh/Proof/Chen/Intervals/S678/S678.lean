import Chen.Intervals.S09.S09
import Chen.Intervals.S678.S678Ordinary
import Chen.Intervals.S678.S678Reflection

/-! Joint estimate on the complete middle band. Both sides of the
reflection use the same N. In the earlier cells the two half-rebates
cancel before the final strict comparison. -/
noncomputable section
namespace SignedReflection.Reciprocal.Lower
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
variable {N : ℕ} {r : Row} {t : Quote} {z : OpeningGroup} {h : Bool}

theorem cell_budget (p : Notes h r z t) :
    val (negative z r (root h z r)) + cost h r z t + charge3 r t z h ≤ 0.999 := by
  have hl := ticket_budget p.pos p.money
  unfold cost charge3
  linarith only [hl]

theorem retained (G : GRH) (p : Notes h r z t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hr : if h then r ∈ S08.rows else r ∈ S67.rows) :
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
  have hp := mul_le_mul_of_nonneg_right (cell_budget p) b.le
  cases h
  · have hD := early_ordinary G hr p hn he ha hb
    have hT := early_reflect G hr p hn ha hb
    rw [div_le_iff₀ b] at hT
    linarith only [hu,hx,hD,hT,hp,b]
  · have hD := mid_ordinary G p hn he ha hb
    have hT := mid_reflect G hr p hn ha hb
    rw [div_le_iff₀ b] at hT
    linarith only [hu,hx,hD,hT,hp,b]

theorem count (G : GRH) (p : Notes h r z t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hr : if h then r ∈ S08.rows else r ∈ S67.rows) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hg := p.toPlace.shape_of G hn ha hb
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < log N := by linarith only [hg.low]
  have hw := (retained G p hn he ha hb hr).trans (weight_card N _)
  rw [B] at hw
  apply (div_lt_iff₀ (by positivity : 0 < 1000*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hg.unit hn'.le,mul_le_mul_of_nonneg_right hw hL.le,hn']

theorem middle (G : GRH) (hr : r ∈ S08.rows) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hv : S08.rows.all high = true := by decide +kernel
  have hh := List.all_eq_true.mp hv r hr
  apply count G (notes (r:=r) (List.mem_append_right _ hr)) hn he ha hb
  rwa [hh,ite_eq_left rfl]

theorem earlier (G : GRH) (hr : r ∈ S67.rows) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hv : S67.rows.all (fun t => !(high t)) = true := by decide +kernel
  have hh := List.all_eq_true.mp hv r hr
  have h' : high r = false := by simpa using hh
  apply count G (notes (r:=r) (List.mem_append_left _ hr)) hn he ha hb
  rwa [h',ite_eq_right (by decide : false ≠ true)]

theorem s06 : RangeBound 56 62 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S06.cover ha hb.le
  exact earlier G (r:=r) (List.mem_append_left _ hr) hn he h₁ h₂

theorem s07 : RangeBound 62 67 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S07.cover ha hb.le
  exact earlier G (r:=r) (List.mem_append_right _ hr) hn he h₁ h₂

theorem s08 : RangeBound 67 106 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := S08.cover ha hb.le
  exact middle G hr hn he h₁ h₂

theorem above56 (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (hL : 56 ≤ log N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases lt_or_ge (log N) 62 with h|h
  · exact s06 G N hn he hL h
  rcases lt_or_ge (log N) 67 with h'|h'
  · exact s07 G N hn he h h'
  rcases lt_or_ge (log N) 106 with h|h
  · exact s08 G N hn he h' h
  exact S09.above106 G N hn he h

theorem chen_above_56 (G : GRH) (N : ℕ) (he : Even N) (hL : 56 ≤ log N) :
    SignedReflection.solution N := by
  have hn : 4 ≤ N := by
    by_contra! h
    have hu : log N ≤ N := by linarith only [Real.log_le_self (Nat.cast_nonneg (α:=ℝ) N)]
    have h' : (N:ℝ) < 4 := by exact_mod_cast h
    linarith
  exact solution_of_count (by positivity) (above56 G N hn he hL)

#print axioms s06
#print axioms s07
#print axioms s08
#print axioms above56
#print axioms chen_above_56
end SignedReflection.Reciprocal.Lower
