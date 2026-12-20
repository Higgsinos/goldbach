import Second.Early.PackedSource

/-! A replay certificate can be divided at every checked stage. This
allows the kernel to check local packed identities independently. -/
namespace Second.Early
open Second.Flow

deriving instance DecidableEq for Pack
deriving instance DecidableEq for PackedGrid

inductive PackedVerified (c : Config) : ℕ → List Tick → PackedGrid → PackedGrid → Prop
  | nil (n : ℕ) (g : PackedGrid) (hg : g.ok (c.H+1)=true) : PackedVerified c n [] g g
  | cons (n : ℕ) (t : Tick) (ts : List Tick) (g mid next last : PackedGrid)
      (hg : g.ok (c.H+1)=true)
      (ha : g.advance (c.H+1) t.shift t.alpha (t.beta c.k) Config.cap=mid)
      (hm : mid.ok (c.H+1)=true)
      (ho : c.packedOffer (n+1) t.gate mid=next)
      (hrest : PackedVerified c (n+1) ts next last) :
      PackedVerified c n (t::ts) g last

theorem PackedVerified.replay {c : Config} {n : ℕ} {ts : List Tick} {g last : PackedGrid}
    (h : PackedVerified c n ts g last) : c.packedReplay n ts g=(true,last) := by
  induction h with
  | nil n g hg => simp [Config.packedReplay,hg]
  | cons n t ts g mid next last hg ha hm ho hrest ih =>
    simp only [Config.packedReplay,ha,ho,ih,hg,hm,Bool.and_true]

theorem packedProfile_of_certificate {c : Config} {ts : List Tick} {initial last : PackedGrid}
    (hi : c.packedInitial=initial) (h : PackedVerified c 0 ts initial last) :
    c.packedProfile ts=(true,last) := by
  unfold Config.packedProfile
  rw [hi,h.replay]

end Second.Early
