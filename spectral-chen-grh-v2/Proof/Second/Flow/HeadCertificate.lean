import Second.Flow.StreamCertificate

namespace Second.Flow.Compact
open Second.Early

/-- Prefix of a singleton clock. Its last grid is carried to the next
segment without re-evaluating any preceding source offers. -/
def headSegment (c : Config) (n : ℕ) (G : PackedGrid) : List Tick→Bool×PackedGrid
  | [] => (true,G)
  | t::ts =>
    let M := G.advance (c.H+1) t.shift t.alpha (t.beta c.k) Config.cap
    let P := c.packedOffer (n+1) t.gate M
    let tail := headSegment c (n+1) P ts
    (G.ok (c.H+1) && M.ok (c.H+1) && tail.1,tail.2)

lemma headReplay_split (c : Config) (n : ℕ) (G : PackedGrid) (xs ys : List Tick) :
    c.packedReplay n (xs++ys) G =
      let head := headSegment c n G xs
      let tail := c.packedReplay (n+xs.length) ys head.2
      (head.1 && tail.1,tail.2) := by
  induction xs generalizing n G with
  | nil => simp [headSegment]
  | cons t ts ih =>
    simp only [List.cons_append,Config.packedReplay,headSegment,List.length_cons]
    rw [ih]
    simp only [Bool.and_assoc,show n+(ts.length+1)=n+1+ts.length by omega]

inductive HeadVerified (c : Config) : ℕ→List Tick→PackedGrid→PackedGrid→Prop
  | last (n : ℕ) (G : PackedGrid) (h : G.ok (c.H+1)=true) : HeadVerified c n [] G G
  | step (n : ℕ) (xs ys : List Tick) (G Q R : PackedGrid)
      (h : headSegment c n G xs=(true,Q))
      (rest : HeadVerified c (n+xs.length) ys Q R) : HeadVerified c n (xs++ys) G R

lemma HeadVerified.sound {c : Config} {n : ℕ} {xs : List Tick} {G R : PackedGrid}
    (h : HeadVerified c n xs G R) : c.packedReplay n xs G=(true,R) := by
  induction h with
  | last n G h => simp [Config.packedReplay,h]
  | step n xs ys G Q R h hv ih => simp only [headReplay_split,h,ih,Prod.fst,Prod.snd,Bool.true_and]

theorem headChecked_of_segments (H k : ℕ) (P R : PackedGrid)
    (h0 : (config H k).packedInitial=P)
    (h : HeadVerified (config H k) 0 (headTicks k 29) P R) : headChecked H k 29=(true,R) := by
  unfold headChecked Config.packedProfile
  rw [h0,h.sound]

end Second.Flow.Compact
