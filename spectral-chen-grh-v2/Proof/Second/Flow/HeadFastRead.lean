import Second.Flow.HeadCertificate
import SpectralChen.Clocks.GlobalLaneCharge

namespace Second.Flow.Compact
open Second.Early SpectralChen.Lanes

/-- The source reads the same fixed power lane using a shift and mask.
The change affects integer evaluation only. -/
def fastSourceNumerator (c : Config) (n gate i : ℕ) : ℕ :=
  let q := 50000*(2*max c.cutoff (c.H-i)+gate)
  let w := 193*c.centerMilli*2*c.k
  100001*6*priceScale*2^n*(if c.marked then q-w else q+w)*fetch c.fast i

def fastSourceLane (c : Config) (n gate i : ℕ) : ℕ :=
  if i ≤ c.H then ceilNat (fastSourceNumerator c n gate i) (100000*193000*2*c.k*SpectralChen.Resolvent.Finite.expUnit) else 0

lemma fastSourceLane_eq (c : Config) (n gate i : ℕ) :
    fastSourceLane c n gate i=c.sourceLane n gate i := by
  unfold fastSourceLane fastSourceNumerator Config.sourceLane Config.sourcePrice Config.sourceNumerator
  rw [fetch_lane]

def fastSourcePack (c : Config) (n gate : ℕ) : Pack := ⟨0,build (c.H+1) (fastSourceLane c n gate)⟩

lemma fastSourcePack_eq (c : Config) (n gate : ℕ) : fastSourcePack c n gate=c.sourcePack n gate := by
  unfold fastSourcePack Config.sourcePack
  rw [show fastSourceLane c n gate=c.sourceLane n gate from funext (fastSourceLane_eq c n gate)]

def fastInitial (c : Config) : PackedGrid :=
  let p:=fastSourcePack c 0 0
  ⟨p,Pack.choose (c.H+1) p (Pack.const (c.H+1) Config.cap)⟩

lemma fastInitial_eq (c : Config) : fastInitial c=c.packedInitial := by
  unfold fastInitial Config.packedInitial
  rw [fastSourcePack_eq]

def fastOffer (c : Config) (n gate : ℕ) (g : PackedGrid) : PackedGrid :=
  if n ≤ c.limit then
    let p:=fastSourcePack c n gate
    ⟨Pack.splice gate g.up (Pack.choose (c.H+1) g.up p),Pack.splice gate g.down (Pack.choose (c.H+1) g.down p)⟩
  else g

lemma fastOffer_eq (c : Config) (n gate : ℕ) (g : PackedGrid) : fastOffer c n gate g=c.packedOffer n gate g := by
  unfold fastOffer Config.packedOffer
  rw [fastSourcePack_eq]

def fastHeadSegment (c : Config) (n : ℕ) (G : PackedGrid) : List Tick→Bool×PackedGrid
  | []=>(true,G)
  | t::ts=>
    let M:=G.advance (c.H+1) t.shift t.alpha (t.beta c.k) Config.cap
    let P:=fastOffer c (n+1) t.gate M
    let tail:=fastHeadSegment c (n+1) P ts
    (G.ok (c.H+1) && M.ok (c.H+1) && tail.1,tail.2)

lemma fastHeadSegment_eq (c : Config) (n : ℕ) (G : PackedGrid) (xs : List Tick) :
    fastHeadSegment c n G xs=headSegment c n G xs := by
  induction xs generalizing n G with
  | nil=>rfl
  | cons t ts ih=>simp [fastHeadSegment,headSegment,fastOffer_eq,ih]

end Second.Flow.Compact

