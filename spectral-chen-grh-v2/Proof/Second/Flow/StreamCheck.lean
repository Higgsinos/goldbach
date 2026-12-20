import Second.Flow.CompactProfile

namespace Second.Flow.Compact

open Finset
open scoped Classical

structure PriceRequest where
  index : ℕ
  negative : Bool
  upper : ℕ
  deriving DecidableEq

structure TagRequest where
  index : ℕ
  stop : ℕ
  upper : ℕ
  deriving DecidableEq

structure EndpointRequest where
  endpoint : ℕ
  prices : List PriceRequest
  tags : List TagRequest
  deriving DecidableEq

def requestTest (K k e : ℕ) (P : BlockGrid) (r : EndpointRequest) : Bool :=
  r.prices.all (fun a => packedPriceAt P K k a.negative a.index ≤ a.upper) &&
  r.tags.all (fun a => packedTagNum P K k a.index e a.stop ≤ a.upper)

def terminalCheck (n K k e : ℕ) (P : BlockGrid) (requests : List EndpointRequest) : Bool :=
  let t := packedSlot n K k P e (terminalData K e).mass true
  let q := BlockGrid.lowerEnvelope n t.2
  t.1 && t.2.ok n && requests.all (requestTest K k e q)

def matchingRequests (requests : List EndpointRequest) (e : ℕ) : List EndpointRequest :=
  requests.filter (fun r => r.endpoint=e)

def scanRegular (n K k : ℕ) (P : BlockGrid) (requests : List EndpointRequest) (j : ℕ) : ℕ→Bool
  | 0 =>
    let rs := matchingRequests requests j
    P.ok n && (rs.isEmpty || terminalCheck n K k j P rs)
  | t+1 =>
    let rs := matchingRequests requests j
    let q := packedSlot n K k P (j+1) (regularData K (j+1)).mass false
    P.ok n && (rs.isEmpty || terminalCheck n K k j P rs) &&
      q.1 && scanRegular n K k q.2 requests (j+1) t

def compactGroupCheck (H K k count emax : ℕ) (requests : List EndpointRequest) : Bool :=
  let n := H*k/2+1
  let P := headPacked H k count
  (headChecked H k count).1 && fastCheck H k &&
    if count < 29 then
      P.ok n && requests.all (fun r => requestTest K k r.endpoint (BlockGrid.lowerEnvelope n P) r)
    else
      scanRegular n K k P requests (SpectralChen.Lanes.firstBin K)
        (emax-SpectralChen.Lanes.firstBin K)

lemma replay_cons_spec (n K k : ℕ) (P : BlockGrid) (v : SlotData) (vs : List SlotData) :
    (replay n K k P (v::vs)).2 =
      (replay n K k (packedSlot n K k P v.j v.mass v.terminal).2 vs).2 := rfl

lemma replay_snoc (n K k : ℕ) (P : BlockGrid) (V : List SlotData) (v : SlotData) :
    (replay n K k P (V++[v])).2 =
      (packedSlot n K k (replay n K k P V).2 v.j v.mass v.terminal).2 := by
  induction V generalizing P with
  | nil => rfl
  | cons a V ih => exact ih _

lemma replay_snoc_check (n K k : ℕ) (P : BlockGrid) (V : List SlotData) (v : SlotData)
    (hV : (replay n K k P V).1=true)
    (hstep : (packedSlot n K k (replay n K k P V).2 v.j v.mass v.terminal).1=true)
    (hfit : ((packedSlot n K k (replay n K k P V).2 v.j v.mass v.terminal).2).ok n=true) :
    (replay n K k P (V++[v])).1=true := by
  induction V generalizing P with
  | nil => simp [replay,hstep,hfit] at *
  | cons a V ih =>
    simp only [List.cons_append,replay,Bool.and_eq_true] at hV ⊢
    exact ⟨hV.1,ih _ hV.2 hstep hfit⟩

lemma regularPlan_succ (K j : ℕ) (hj : SpectralChen.Lanes.firstBin K ≤ j) :
    regularPlan K (j+1)=regularPlan K j++[regularData K (j+1)] := by
  unfold regularPlan
  rw [show j+1-SpectralChen.Lanes.firstBin K = j-SpectralChen.Lanes.firstBin K+1 by omega,
    List.range_succ,List.map_append,List.map_singleton,Nat.add_sub_of_le hj]

lemma requestTest_prices (K k e : ℕ) (P : BlockGrid) (r : EndpointRequest)
    (h : requestTest K k e P r=true) (a : PriceRequest) (ha : a∈r.prices) :
    packedPriceAt P K k a.negative a.index ≤ a.upper := by
  simp only [requestTest,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1 a ha)

lemma requestTest_tags (K k e : ℕ) (P : BlockGrid) (r : EndpointRequest)
    (h : requestTest K k e P r=true) (a : TagRequest) (ha : a∈r.tags) :
    packedTagNum P K k a.index e a.stop ≤ a.upper := by
  simp only [requestTest,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.2 a ha)

lemma scanRegular_first_ok (n K k : ℕ) (P : BlockGrid) (requests : List EndpointRequest) (j t : ℕ) :
    scanRegular n K k P requests j t=true → P.ok n=true := by
  cases t <;> simp [scanRegular] <;> tauto

lemma terminal_scan_sound (n K k : ℕ) (P0 P : BlockGrid) (requests : List EndpointRequest)
    (r : EndpointRequest) (hr : r∈requests)
    (hP : P=(replay n K k P0 (regularPlan K r.endpoint)).2)
    (hprev : (replay n K k P0 (regularPlan K r.endpoint)).1=true)
    (hscan : ((matchingRequests requests r.endpoint).isEmpty ||
      terminalCheck n K k r.endpoint P (matchingRequests requests r.endpoint))=true) :
    (replay n K k P0 (fullPlan K r.endpoint)).1=true ∧
      requestTest K k r.endpoint (BlockGrid.lowerEnvelope n (replay n K k P0 (fullPlan K r.endpoint)).2) r=true := by
  have hrm : r∈matchingRequests requests r.endpoint := by simp [matchingRequests,hr]
  have hnonempty : ¬(matchingRequests requests r.endpoint).isEmpty=true := by
    intro hh
    have he := List.isEmpty_iff.mp hh
    rw [he] at hrm
    simp at hrm
  simp only [Bool.or_eq_true] at hscan
  have hterm := hscan.resolve_left hnonempty
  let v := terminalData K r.endpoint
  simp only [terminalCheck,Bool.and_eq_true] at hterm
  have hstep : (packedSlot n K k P v.j v.mass v.terminal).1=true := hterm.1.1
  have hfit : ((packedSlot n K k P v.j v.mass v.terminal).2).ok n=true := hterm.1.2
  unfold fullPlan
  rw [replay_snoc,←hP]
  refine ⟨replay_snoc_check _ _ _ _ _ _ hprev (hP ▸ hstep) (hP ▸ hfit),?_⟩
  exact List.all_eq_true.mp hterm.2 r hrm

/-- This implication follows the incremental scan, so each endpoint
certificate uses the exact corresponding regular prefix. -/
lemma scanRegular_sound (n K k : ℕ) (P0 P : BlockGrid) (requests : List EndpointRequest)
    (j t : ℕ) (hj : SpectralChen.Lanes.firstBin K ≤ j)
    (hP : P=(replay n K k P0 (regularPlan K j)).2)
    (hprev : (replay n K k P0 (regularPlan K j)).1=true)
    (hscan : scanRegular n K k P requests j t=true)
    (r : EndpointRequest) (hr : r∈requests)
    (hrj : j ≤ r.endpoint) (hrt : r.endpoint ≤ j+t) :
    (replay n K k P0 (fullPlan K r.endpoint)).1=true ∧
      requestTest K k r.endpoint (BlockGrid.lowerEnvelope n (replay n K k P0 (fullPlan K r.endpoint)).2) r=true := by
  induction t generalizing j P with
  | zero =>
    have he : r.endpoint=j := by omega
    subst j
    simp only [scanRegular,Bool.and_eq_true] at hscan
    exact terminal_scan_sound n K k P0 P requests r hr hP hprev hscan.2
  | succ t ih =>
    by_cases he : r.endpoint=j
    · subst j
      simp only [scanRegular,Bool.and_eq_true] at hscan
      exact terminal_scan_sound n K k P0 P requests r hr hP hprev hscan.1.1.2
    · let v := regularData K (j+1)
      let q := packedSlot n K k P v.j v.mass v.terminal
      simp only [scanRegular,Bool.and_eq_true] at hscan
      obtain ⟨⟨_,hstep⟩,hscan⟩ := hscan
      have hqfit := scanRegular_first_ok n K k q.2 requests (j+1) t hscan
      have hq : q.2=(replay n K k P0 (regularPlan K (j+1))).2 := by
        rw [regularPlan_succ K j hj,replay_snoc,←hP]
      have hprev' : (replay n K k P0 (regularPlan K (j+1))).1=true := by
        rw [regularPlan_succ K j hj]
        exact replay_snoc_check _ _ _ _ _ _ hprev (hP ▸ hstep) (hP ▸ hqfit)
      exact ih q.2 (j+1) (by omega) hq hprev' hscan (by omega) (by omega)

theorem compactGroup_sound (H K k count emax : ℕ) (requests : List EndpointRequest)
    (h : compactGroupCheck H K k count emax requests=true)
    (r : EndpointRequest) (hr : r∈requests)
    (hlo : SpectralChen.Lanes.firstBin K ≤ r.endpoint) (hhi : r.endpoint ≤ emax) :
    (packedProfile H K k count r.endpoint).1=true ∧
      requestTest K k r.endpoint (packedProfile H K k count r.endpoint).2 r=true := by
  simp only [compactGroupCheck,Bool.and_eq_true] at h
  obtain ⟨⟨hhead,hfast⟩,hcheck⟩ := h
  by_cases hsmall : count < 29
  · simp only [hsmall,ite_true,Bool.and_eq_true] at hcheck
    have hrow := List.all_eq_true.mp hcheck.2 r hr
    exact ⟨by simp [packedProfile,rawPackedProfile,hsmall,hhead,hfast,hcheck.1],by simpa [packedProfile,rawPackedProfile,hsmall] using hrow⟩
  · simp only [hsmall,ite_false] at hcheck
    have hfit := scanRegular_first_ok _ _ _ _ _ _ _ hcheck
    have hinit : (headPacked H k count)=(replay (H*k/2+1) K k (headPacked H k count) (regularPlan K (SpectralChen.Lanes.firstBin K))).2 := by
      simp [regularPlan,replay]
    have hprev : (replay (H*k/2+1) K k (headPacked H k count) (regularPlan K (SpectralChen.Lanes.firstBin K))).1=true := by
      simpa [regularPlan,replay] using hfit
    have hh := scanRegular_sound (H*k/2+1) K k (headPacked H k count) (headPacked H k count) requests
      (SpectralChen.Lanes.firstBin K) (emax-SpectralChen.Lanes.firstBin K) le_rfl hinit hprev hcheck r hr hlo (by omega)
    exact ⟨by simp [packedProfile,rawPackedProfile,hsmall,hhead,hfast,hh.1],
      by simpa [packedProfile,rawPackedProfile,hsmall] using hh.2⟩

end Second.Flow.Compact
