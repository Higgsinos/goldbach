import Chen.Intervals.S09.S09Amount
import Chen.Estimates.Upper.ReciprocalReflectFact

/-! A positive amount on the actual rows, with all three estimates
normalized by B. No selection of a prime-factor window is made in
the conclusion. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos representationWeight comparison correction
  cutoffs_of_log V)
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Packets.Quantitative SignedReflection.Targets
open Real

variable {N : ℕ} {r : Row}

theorem shape (hn : 4 ≤ N) (hr : r ∈ rows)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (f : Fact r (s09Group (groupIndex r))) :
    1 ≤ exp (r.iz/128) ∧ exp (r.iz/128) ≤ exp (r.iy/128) ∧
      (N:ℝ) ≤ exp (r.iz/128) * exp (r.iy/128)^3 := by
  have h := (row_entry hr).2
  apply cutoffs_of_log hn (by positivity)
  · linarith only [h.zmax,h.low,h.ymin,ha,hb]
  · have ht : (r.hi:ℝ) ≤ r.iz+3*r.iy := by exact_mod_cast f.cover
    linarith only [ht,hb]

theorem retained (G : GRH) (hr : r ∈ rows) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (f : Fact r (s09Group (groupIndex r))) :
    0.002 * B .first N (exp (r.iz/128)) ≤ representationWeight .first N (exp (r.iz/128)) := by
  have b := B_pos hn .first (exp (r.iz/128))
  have hr' := (row_entry hr).2
  have hT := reflected G hr hn ha hb f
  rw [div_le_iff₀ b] at hT
  obtain ⟨hS,hD⟩ := ordinary_book G he hn hr ha hb f
  have hp := booked hr'.hk f.positive f.budget
  have hu := comparison (w:=.first) (shape hn hr ha hb f)
  simp only [correction,reduceCtorEq,ite_false,add_zero] at hu
  linarith only [hu,hS,hD,hT,mul_le_mul_of_nonneg_right hp b.le,b]

theorem quantitative (G : GRH) (hr : r ∈ rows) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (f : Fact r (s09Group (groupIndex r))) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have h := (row_entry hr).2
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < log N := by linarith only [h.low,ha]
  have hZ : 0 < (r.iz:ℝ)/128 := by linarith only [h.zmin]
  have hv : 0.738 / (log N/10) ≤ V N (exp (r.iz/128)) :=
    (div_le_div_of_nonneg_left (by norm_num) hZ
      (by linarith only [ha,h.zmax])).trans ((Grid.v_lower G h.zmin).trans (Grid.v_le_V h.zmin N))
  rw [div_le_iff₀ (by positivity)] at hv
  have hw := (retained G hr hn he ha hb f).trans (weight_card N _)
  rw [B] at hw
  apply (div_lt_iff₀ (by positivity : 0 < 1000*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv hn'.le,mul_le_mul_of_nonneg_right hw hL.le,hn']

theorem complete (G : GRH) (hr : r ∈ rows) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (v : Verify (groupIndex r) = true) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N :=
  quantitative G hr hn he ha hb (verify_row v hr (home _ hr))

#print axioms complete
end SignedReflection.Reciprocal.S09
