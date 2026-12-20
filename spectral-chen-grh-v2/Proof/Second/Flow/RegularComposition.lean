import Second.Flow.StreamCertificate

namespace Second.Flow.Compact

/-- A stream segment can be replayed from independently checked regular
slot identities. Each intermediate grid is a literal witness and no
previous computation is repeated by the kernel. -/
inductive RegularVerified (n K k : ℕ) : ℕ→ℕ→BlockGrid→BlockGrid→Prop
  | done (j : ℕ) (P : BlockGrid) : RegularVerified n K k j 0 P P
  | next (j t : ℕ) (P Q R : BlockGrid) (hp : P.ok n=true)
      (hslot : packedSlot n K k P (j+1) (regularData K (j+1)).mass false=(true,Q))
      (rest : RegularVerified n K k (j+1) t Q R) : RegularVerified n K k j (t+1) P R

lemma RegularVerified.sound {n K k j t : ℕ} {P Q : BlockGrid} (h : RegularVerified n K k j t P Q) :
    scanSegment n K k P [] j t=(true,Q) := by
  induction h with
  | done j P=>rfl
  | next j t P Q R hp hslot rest ih=>
    simp [scanSegment,matchingRequests,hp,hslot,ih]

end Second.Flow.Compact
