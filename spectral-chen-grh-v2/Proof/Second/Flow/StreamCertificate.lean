import Second.Flow.StreamCheck
import Second.Early.PackedCertificate

namespace Second.Flow.Compact

open Second.Early

deriving instance DecidableEq for BlockGrid

/-- A prefix of the common regular stream, including all requested
terminal reads before its final regular endpoint. -/
def scanSegment (n K k : ℕ) (P : BlockGrid) (requests : List EndpointRequest) (j : ℕ) : ℕ→Bool×BlockGrid
  | 0 => (true,P)
  | t+1 =>
    let rs := matchingRequests requests j
    let q := packedSlot n K k P (j+1) (regularData K (j+1)).mass false
    let rest := scanSegment n K k q.2 requests (j+1) t
    (P.ok n && (rs.isEmpty || terminalCheck n K k j P rs) && q.1 && rest.1,rest.2)

lemma scanRegular_split (n K k : ℕ) (P : BlockGrid) (requests : List EndpointRequest) (j t u : ℕ) :
    scanRegular n K k P requests j (t+u) =
      ((scanSegment n K k P requests j t).1 &&
        scanRegular n K k (scanSegment n K k P requests j t).2 requests (j+t) u) := by
  induction t generalizing j P with
  | zero => simp [scanSegment]
  | succ t ih =>
    rw [Nat.succ_add]
    simp only [scanRegular,scanSegment]
    rw [ih]
    simp only [Bool.and_assoc,show j+(t+1)=j+1+t by omega]

/-- Independent integer identities for successive packed endpoints. -/
inductive ScanVerified (n K k : ℕ) (requests : List EndpointRequest) : ℕ→ℕ→BlockGrid→Prop
  | last (j : ℕ) (P : BlockGrid) (h : scanRegular n K k P requests j 0=true) : ScanVerified n K k requests j 0 P
  | step (j t u : ℕ) (P Q : BlockGrid)
      (h : scanSegment n K k P requests j t=(true,Q))
      (rest : ScanVerified n K k requests (j+t) u Q) : ScanVerified n K k requests j (t+u) P

lemma ScanVerified.sound {n K k : ℕ} {requests : List EndpointRequest} {j t : ℕ} {P : BlockGrid}
    (h : ScanVerified n K k requests j t P) : scanRegular n K k P requests j t=true := by
  induction h with
  | last j P h=>exact h
  | step j t u P Q h hs ih => rw [scanRegular_split,h,ih]; rfl

theorem compactGroup_of_segments (H K k emax : ℕ) (requests : List EndpointRequest) (P : PackedGrid)
    (hh : headChecked H k 29=(true,P)) (hf : fastCheck H k=true)
    (hs : ScanVerified (H*k/2+1) K k requests (SpectralChen.Lanes.firstBin K)
      (emax-SpectralChen.Lanes.firstBin K) ⟨P.up,P.down⟩) :
    compactGroupCheck H K k 29 emax requests=true := by
  simp only [compactGroupCheck,headPacked,hh,hf,Prod.fst,Prod.snd,show ¬(29:ℕ)<29 by decide,
    ite_false,Bool.true_and]
  exact hs.sound

/-- An empty request list shares the regular update. -/
lemma scanSegment_no_request (n K k : ℕ) (P : BlockGrid) (requests : List EndpointRequest) (j t : ℕ)
    (h : ∀ u, j≤u → u<j+t → (matchingRequests requests u).isEmpty=true) :
    scanSegment n K k P requests j t=scanSegment n K k P [] j t := by
  induction t generalizing P j with
  | zero => rfl
  | succ t ih =>
    simp only [scanSegment,h j le_rfl (by omega),Bool.true_or,show matchingRequests [] j=[] from rfl,List.isEmpty_nil]
    have hh := ih (packedSlot n K k P (j+1) (regularData K (j+1)).mass false).2 (j+1)
      (fun u hu htop=>h u (by omega) (by omega))
    rw [hh]

lemma scanSegment_first_request (n K k : ℕ) (P : BlockGrid) (requests : List EndpointRequest) (j t : ℕ)
    (hfirst : ((matchingRequests requests j).isEmpty || terminalCheck n K k j P (matchingRequests requests j))=true)
    (h : ∀ u, j<u → u<j+t → (matchingRequests requests u).isEmpty=true) :
    scanSegment n K k P requests j t=scanSegment n K k P [] j t := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [scanSegment,hfirst,show matchingRequests [] j=[] from rfl,List.isEmpty_nil,Bool.true_or]
    rw [scanSegment_no_request n K k _ requests (j+1) t (fun u hu htop=>h u (by omega) (by omega))]

/-- The terminal box is checked once and each requested output is read
independently from the same verified lower envelope. -/
lemma terminalCheck_parts (n K k e : ℕ) (P Q V : BlockGrid) (reqs : List EndpointRequest)
    (hslot : packedSlot n K k P e (terminalData K e).mass true=(true,Q))
    (hfit : Q.ok n=true) (henv : BlockGrid.lowerEnvelope n Q=V)
    (hreq : reqs.all (requestTest K k e V)=true) : terminalCheck n K k e P reqs=true := by
  simp [terminalCheck,hslot,hfit,show BlockGrid.lowerEnvelope n Q=V from henv,hreq]

lemma scanSegment_checked (n K k : ℕ) (P Q : BlockGrid) (requests : List EndpointRequest) (j t : ℕ)
    (hregular : scanSegment n K k P [] j t=(true,Q))
    (hfirst : ((matchingRequests requests j).isEmpty || terminalCheck n K k j P (matchingRequests requests j))=true)
    (h : ∀ u, j<u → u<j+t → (matchingRequests requests u).isEmpty=true) :
    scanSegment n K k P requests j t=(true,Q) := by
  rw [scanSegment_first_request n K k P requests j t hfirst h,hregular]

lemma matching_empty_of_outside (requests : List EndpointRequest) (j t : ℕ)
    (h : requests.all (fun r=> decide (r.endpoint≤j ∨ j+t≤r.endpoint))=true) :
    ∀ u, j<u → u<j+t → (matchingRequests requests u).isEmpty=true := by
  intro u hu htop
  apply List.isEmpty_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨hr,he⟩:=List.mem_filter.mp hr
  have h' := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [decide_eq_true_eq] at he
  omega

/-- The checked terminal output consists of its checked fit bit and
its lower envelope. Its intermediate packed row need not be serialized. -/
def terminalRead (n K k e : ℕ) (P : BlockGrid) : Bool×BlockGrid :=
  let t := packedSlot n K k P e (terminalData K e).mass true
  (t.1 && t.2.ok n,BlockGrid.lowerEnvelope n t.2)

lemma terminalCheck_from_read (n K k e : ℕ) (P V : BlockGrid) (reqs : List EndpointRequest)
    (h : terminalRead n K k e P=(true,V))
    (hreq : reqs.all (requestTest K k e V)=true) : terminalCheck n K k e P reqs=true := by
  unfold terminalRead at h
  obtain ⟨hfit,henv⟩:=Prod.mk.inj h
  simp [terminalCheck,hfit,henv,hreq]

end Second.Flow.Compact




