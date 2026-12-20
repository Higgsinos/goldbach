import Second.Flow.PackedMonotone
import Second.Flow.StreamCertificate

namespace Second.Flow.Compact
open Finset

lemma packedPrice_lowerEnvelope (P : BlockGrid) {n K k i : ℕ} (h : P.fit n)
    (b : Bool) (hi : i*k/K < n) :
    packedPriceAt (BlockGrid.lowerEnvelope n P) K k b i ≤ packedPriceAt P K k b i := by
  unfold packedPriceAt BlockGrid.lowerEnvelope
  exact BlockGrid.prefixSteps_major h _ b hi le_rfl (by simp)

lemma packedTag_lowerEnvelope (P : BlockGrid) {n K k i z e : ℕ} (h : P.fit n)
    (hi : i*k/K < n) :
    packedTagNum (BlockGrid.lowerEnvelope n P) K k i z e ≤ packedTagNum P K k i z e := by
  unfold packedTagNum
  have hh : ∀ j,packedPriceAt (BlockGrid.lowerEnvelope n P) K k false (i-j) ≤ packedPriceAt P K k false (i-j) := by
    intro j
    exact packedPrice_lowerEnvelope P h false ((Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_lt hi)
  exact Nat.add_le_add (sum_le_sum (fun j _=>Nat.mul_le_mul_left _ (Nat.add_le_add_left (hh j) S)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hh e) S))

def requestInside (n K k : ℕ) (r : EndpointRequest) : Bool :=
  r.prices.all (fun a=>a.index*k/K < n) && r.tags.all (fun a=>a.index*k/K < n)

lemma raw_request_lowerEnvelope (P : BlockGrid) {n K k e : ℕ} (h : P.fit n) (r : EndpointRequest)
    (hi : requestInside n K k r=true) (hr : requestTest K k e P r=true) :
    requestTest K k e (BlockGrid.lowerEnvelope n P) r=true := by
  simp only [requestInside,requestTest,Bool.and_eq_true] at hi hr ⊢
  refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro a ha
    apply decide_eq_true
    exact (packedPrice_lowerEnvelope P h a.negative (of_decide_eq_true (List.all_eq_true.mp hi.1 a ha))).trans
      (of_decide_eq_true (List.all_eq_true.mp hr.1 a ha))
  · intro a ha
    apply decide_eq_true
    exact (packedTag_lowerEnvelope P h (of_decide_eq_true (List.all_eq_true.mp hi.2 a ha))).trans
      (of_decide_eq_true (List.all_eq_true.mp hr.2 a ha))

/-- The envelope only decreases every inspected lane. It is thus enough
for the terminal requests to have certified upper prices on the raw grid. -/
lemma terminalCheck_raw (n K k e : ℕ) (P Q : BlockGrid) (reqs : List EndpointRequest)
    (hslot : packedSlot n K k P e (terminalData K e).mass true=(true,Q))
    (hfit : Q.ok n=true) (hi : reqs.all (requestInside n K k)=true)
    (hreq : reqs.all (requestTest K k e Q)=true) : terminalCheck n K k e P reqs=true := by
  simp only [terminalCheck,hslot,hfit,Bool.true_and]
  apply List.all_eq_true.mpr
  intro r hr
  exact raw_request_lowerEnvelope Q (BlockGrid.fit_of_ok hfit) r (List.all_eq_true.mp hi r hr) (List.all_eq_true.mp hreq r hr)

end Second.Flow.Compact

