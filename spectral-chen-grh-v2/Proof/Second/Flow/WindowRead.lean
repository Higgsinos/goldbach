import Second.Flow.StreamCertificate

namespace Second.Flow.Compact
open Finset

/-- Each native-height lane is decoded once. The tagged coefficient sums
then use the same checked window of ordinary integer prices. -/
def priceWindow (P : BlockGrid) (start len : ℕ) : Array ℕ :=
  ((List.range len).map (fun j=>(P.read false (start+j)).total)).toArray

lemma priceWindow_read (P : BlockGrid) {start len j : ℕ} (h1 : start ≤ j) (h2 : j < start+len) :
    (priceWindow P start len)[j-start]?.getD 0=(P.read false j).total := by
  have h : j-start < len := by omega
  simp [priceWindow,show start+(j-start)=j by omega,h]

def windowTagPartial (Q : Array ℕ) (K k i z e start : ℕ) : ℕ :=
  ∑ j∈Ioc z e,SpectralChen.Intervals.Rows.Ordered.Grid.tick K j * (S+Q[((i-j)*k/K)-start]?.getD 0)

def windowTagNum (Q : Array ℕ) (K k i z e start : ℕ) : ℕ :=
  windowTagPartial Q K k i z e start +
    SpectralChen.Intervals.Rows.Ordered.Grid.extra K e * (S+Q[((i-e)*k/K)-start]?.getD 0)

def windowCovers (K k z start len : ℕ) (a : TagRequest) : Prop :=
  z < a.stop  ∧  start ≤ (a.index-a.stop)*k/K  ∧  (a.index-(z+1))*k/K < start+len

instance (K k z start len : ℕ) (a : TagRequest) : Decidable (windowCovers K k z start len a) := by unfold windowCovers; infer_instance

lemma windowTag_eq (P : BlockGrid) {K k z start len : ℕ} (a : TagRequest)
    (h : windowCovers K k z start len a) :
    windowTagNum (priceWindow P start len) K k a.index z a.stop start=packedTagNum P K k a.index z a.stop := by
  obtain ⟨he,hl,hr⟩ := h
  have hread : ∀ j∈Ioc z a.stop,
      (priceWindow P start len)[((a.index-j)*k/K)-start]?.getD 0=packedPriceAt P K k false (a.index-j) := by
    intro j hj
    obtain ⟨hj1,hj2⟩:=mem_Ioc.mp hj
    have hleft : (a.index-a.stop)*k/K ≤ (a.index-j)*k/K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hj2 _))
    have hright : (a.index-j)*k/K ≤ (a.index-(z+1))*k/K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega) _))
    exact priceWindow_read P (hl.trans hleft) (hright.trans_lt hr)
  unfold windowTagNum windowTagPartial packedTagNum
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [hread j hj]
  · rw [hread a.stop (mem_Ioc.mpr ⟨he,le_rfl⟩)]

def windowRequestTest (P : BlockGrid) (Q : Array ℕ) (K k z start len : ℕ) (r : EndpointRequest) : Bool :=
  r.prices.all (fun a=>packedPriceAt P K k a.negative a.index ≤ a.upper) &&
  r.tags.all (fun a=>decide (windowCovers K k z start len a) && windowTagNum Q K k a.index z a.stop start ≤ a.upper)

lemma windowRequest_sound (P : BlockGrid) (Q : Array ℕ) (K k z start len : ℕ) (r : EndpointRequest)
    (hQ : priceWindow P start len=Q) (h : windowRequestTest P Q K k z start len r=true) :
    requestTest K k z P r=true := by
  simp only [windowRequestTest,requestTest,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,List.all_eq_true.mpr ?_⟩
  intro a ha
  have hh := List.all_eq_true.mp h.2 a ha
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  apply decide_eq_true
  rw [←windowTag_eq P a hh.1,hQ]
  exact hh.2

lemma priceWindow_append (P : BlockGrid) (start m n : ℕ) :
    priceWindow P start (m+n) = priceWindow P start m ++ priceWindow P (start+m) n := by
  unfold priceWindow
  rw [List.range_add,List.map_append,List.append_toArray,List.map_map]
  simp [Function.comp_def,Nat.add_assoc]

lemma windowTagPartial_add (Q : Array ℕ) (K k i a b c start : ℕ) (hab : a≤b) (hbc : b≤c) :
    windowTagPartial Q K k i a b start+windowTagPartial Q K k i b c start=
      windowTagPartial Q K k i a c start := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := by
    apply disjoint_left.mpr
    intro j hj h'
    have h1 := (mem_Ioc.mp hj).2
    have h2 := (mem_Ioc.mp h').1
    omega
  have hu : Ioc a b∪Ioc b c=Ioc a c := by
    ext j
    simp only [mem_union,mem_Ioc]
    omega
  unfold windowTagPartial
  rw [←sum_union hd,hu]

lemma windowRequest_sound_parts (P : BlockGrid) (Q : Array ℕ) (K k z start len : ℕ) (r : EndpointRequest)
    (hQ : priceWindow P start len=Q)
    (hp : r.prices.all (fun a=>packedPriceAt P K k a.negative a.index≤a.upper)=true)
    (ht : ∀ a∈r.tags,windowCovers K k z start len a ∧ windowTagNum Q K k a.index z a.stop start≤a.upper) :
    requestTest K k z P r=true := by
  simp only [requestTest,Bool.and_eq_true]
  refine ⟨hp,List.all_eq_true.mpr ?_⟩
  intro a ha
  obtain ⟨hc,hb⟩:=ht a ha
  apply decide_eq_true
  rwa [←windowTag_eq P a hc,hQ]

end Second.Flow.Compact




