import Chen.Intervals.S03.S03Upper
import Chen.Estimates.Early.ReciprocalHighFact
import Chen.Estimates.Early.ReciprocalMicroFact
import Chen.Count.IntervalAssembly

/-! Select a single cell for all three readings. The two certificates
for the reflected cost meet at log N = 11650 / 400. -/
namespace SignedReflection.Reciprocal.Micro
open SignedReflection.Targets Real
open SpectralChen.Intervals.Rows (B tripleWeight)
set_option maxHeartbeats 1100000

theorem reflected_cost {r : Row} {N : ℕ} (G : GRH) (hr : r ∈ testRows)
    (h : r.Scene N) :
    tripleWeight .first N (exp r.Z) (exp r.Y) ≤ B .first N (exp r.Z)*r.refund := by
  have hN : 0 < N := by have := h.hn; omega
  rcases lookup hr with hlow|⟨p,hp,hacc⟩
  · exact reflected G hlow N hN h.ha h.hb
  apply upper_price G h hp hacc
  intro c hc
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at hacc
  obtain ⟨⟨⟨⟨⟨⟨hlo,hhi⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hacc
  have hu := high_cost G hp hc N hN (by rw [←hlo]; exact h.ha) (by rw [←hhi]; exact h.hb)
  simpa only [SpectralChen.Lanes.S,Nat.cast_pow,Nat.cast_ofNat] using hu

theorem s03 : RangeBound 21 42.28 := by
  intro G N hn he ha hb
  obtain ⟨r,hr,h1,h2⟩ := span ha hb
  have h : r.Scene N := ⟨Row.decode (List.all_eq_true.mp testRows_paid r hr),hn,he,h1,h2⟩
  exact h.result G (reflected_cost G hr h)

#print axioms reflected_cost
#print axioms s03
end SignedReflection.Reciprocal.Micro
