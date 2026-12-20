import Second.Flow.PackedDotFast

namespace Second.Flow.Compact
open Finset SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)

/-- The packed weight word of all native ticks, grouped by the rounded
height shift. The residue fixes the translation of the coarse grid. -/
def coarseShift (d r q : ℕ) : ℕ := (q+(d-1-r))/d

def tickTotal (K n : ℕ) : ℕ := ∑ q∈Ioc 0 n,tick K q

def commonTickWord (K d r n : ℕ) : ℕ := ∑ q∈Ioc 0 n,tick K q <<< (width*coarseShift d r q)

lemma commonTickWord_eq (K d r n : ℕ) :
    commonTickWord K d r n=∑ q∈Ioc 0 n,tick K q*B^(coarseShift d r q) := by
  unfold commonTickWord
  apply sum_congr rfl
  intro q hq
  rw [Nat.shiftLeft_eq,Nat.pow_mul]; rfl

lemma coarseShift_iff {d r q s : ℕ} (hd : d=2 ∨ d=4) (hr : r<d) :
    coarseShift d r q ≤ s ↔ q ≤ d*s+r := by
  rcases hd with rfl|rfl <;> unfold coarseShift <;> omega

lemma coarseShift_index {d i q : ℕ} (hd : d=2 ∨ d=4) (hq : q ≤ i) :
    i/d-(i-q)/d=coarseShift d (i%d) q := by
  rcases hd with rfl|rfl <;> unfold coarseShift <;> omega

lemma coarseShift_native {K k d i q : ℕ} (hk : 0<k) (hK : K=d*k)
    (hd : d=2 ∨ d=4) (hq : q ≤ i) : i*k/K-(i-q)*k/K=coarseShift d (i%d) q := by
  rw [hK,Nat.mul_div_mul_right _ _ hk,Nat.mul_div_mul_right _ _ hk,coarseShift_index hd hq]

lemma ioc_split_sum {f : ℕ→ℕ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ q∈Ioc a c,f q)=(∑ q∈Ioc a b,f q)+∑ q∈Ioc b c,f q := by
  have hdisj : Disjoint (Ioc a b) (Ioc b c) := by
    apply disjoint_left.mpr
    intro q h1 h2
    exact (not_lt_of_ge (mem_Ioc.mp h1).2) (mem_Ioc.mp h2).1
  have he : Ioc a b∪Ioc b c=Ioc a c := by
    ext q; simp only [mem_Ioc,mem_union]; omega
  rw [←he,sum_union hdisj]

lemma tickTotal_mono (K : ℕ) {m n : ℕ} (hmn : m ≤ n) : tickTotal K m ≤ tickTotal K n := by
  unfold tickTotal
  exact sum_le_sum_of_subset (fun q hq=>mem_Ioc.mpr ⟨(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2.trans hmn⟩)

/-- Clipping the shared word retains exactly the complete native ticks
in the first rounded height lanes. The real total mass bounds all carries. -/
lemma clip_commonTickWord {K d r n s : ℕ} (hd : d=2 ∨ d=4) (hr : r<d)
    (hT : tickTotal K n < B) :
    clip (s+1) (commonTickWord K d r n)=
      ∑ q∈Ioc 0 (min n (d*s+r)),tick K q*B^(coarseShift d r q) := by
  let m:=min n (d*s+r)
  let f:=fun q=>tick K q*B^(coarseShift d r q)
  have hmn : m ≤ n := min_le_left _ _
  have hmb : m ≤ d*s+r := min_le_right _ _
  have hm0 : 0 ≤ m := Nat.zero_le _
  have hsh : ∀ q∈Ioc 0 m,coarseShift d r q ≤ s := by
    intro q hq
    exact (coarseShift_iff hd hr).mpr ((mem_Ioc.mp hq).2.trans hmb)
  have hbound : (∑ q∈Ioc 0 m,f q) < B^(s+1) := by
    calc
      _ ≤ ∑ q∈Ioc 0 m,tick K q*B^s := by
        apply sum_le_sum
        intro q hq
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (hsh q hq))
      _ = tickTotal K m*B^s := by unfold tickTotal; rw [sum_mul]
      _ < B*B^s := Nat.mul_lt_mul_of_pos_right ((tickTotal_mono K hmn).trans_lt hT) (bn s)
      _ = _ := by rw [pow_succ,Nat.mul_comm]
  have hdiv : B^(s+1) ∣ ∑ q∈Ioc m n,f q := by
    apply dvd_sum
    intro q hq
    have hqm := (mem_Ioc.mp hq).1
    have hqn := (mem_Ioc.mp hq).2
    have hgt : d*s+r<q := by unfold m at hqm; omega
    have hshift : s<coarseShift d r q := by
      apply Nat.lt_of_not_ge
      intro hle
      exact (not_le_of_gt hgt) ((coarseShift_iff hd hr).mp hle)
    exact dvd_mul_of_dvd_right (pow_dvd_pow B (Nat.succ_le_of_lt hshift)) _
  rw [commonTickWord_eq,ioc_split_sum hm0 hmn,clip_eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt hbound

/-- A prefix ending inside one coarse lane requires only its last few
native ticks to be removed from the common clipped word. -/
def commonPrefix (K d r n e W : ℕ) : ℕ :=
  let s:=coarseShift d r e
  clip (s+1) W - ∑ q∈Ioc e (min n (d*s+r)),tick K q <<< (width*coarseShift d r q)

lemma commonPrefix_eq {K d r n e : ℕ} (hd : d=2 ∨ d=4) (hr : r<d) (hen : e ≤ n)
    (hT : tickTotal K n < B) :
    commonPrefix K d r n e (commonTickWord K d r n)=
      ∑ q∈Ioc 0 e,tick K q*B^(coarseShift d r q) := by
  dsimp only [commonPrefix]
  rw [clip_commonTickWord hd hr hT]
  have hmb : e ≤ min n (d*coarseShift d r e+r) :=
    le_min hen ((coarseShift_iff hd hr).mp le_rfl)
  have htail : (∑ q∈Ioc e (min n (d*coarseShift d r e+r)),tick K q <<< (width*coarseShift d r q))=
      ∑ q∈Ioc e (min n (d*coarseShift d r e+r)),tick K q*B^(coarseShift d r q) := by
    apply sum_congr rfl
    intro q hq
    rw [Nat.shiftLeft_eq,Nat.pow_mul]; rfl
  rw [htail,ioc_split_sum (Nat.zero_le _) hmb,Nat.add_sub_cancel]

/-- Every requested weighted tag is recovered from the same checked
common word using two clipped prefixes and the exact endpoint extra. -/
theorem tagMassWord_common {K k d i z e n W : ℕ} (hk : 0<k) (hK : K=d*k)
    (hd : d=2 ∨ d=4) (hze : z<e) (hei : e ≤ i) (hen : e ≤ n)
    (hT : tickTotal K n < B) (hW : commonTickWord K d (i%d) n=W) :
    tagMassWord K k i z e =
      commonPrefix K d (i%d) n e W-commonPrefix K d (i%d) n z W+
        extra K e*B^(coarseShift d (i%d) e) := by
  have hd0 : 0<d := by rcases hd with rfl|rfl <;> decide
  have hr := Nat.mod_lt i hd0
  rw [←hW,commonPrefix_eq hd hr hen hT,commonPrefix_eq hd hr (hze.le.trans hen) hT]
  unfold tagMassWord
  have hshift : ∀ q∈Ioc z e,i*k/K-(i-q)*k/K=coarseShift d (i%d) q :=
    fun q hq=>coarseShift_native hk hK hd ((mem_Ioc.mp hq).2.trans hei)
  have hs : (∑ q∈Ioc z e,tagWeight K e q*B^(i*k/K-(i-q)*k/K))=
      ∑ q∈Ioc z e,tagWeight K e q*B^(coarseShift d (i%d) q) := by
    apply sum_congr rfl
    intro q hq
    rw [hshift q hq]
  rw [hs]
  unfold tagWeight
  simp only [Nat.add_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [sum_ite_eq',if_pos (mem_Ioc.mpr ⟨hze,le_rfl⟩),ioc_split_sum (Nat.zero_le _) hze.le,Nat.add_sub_cancel_left]

end Second.Flow.Compact
