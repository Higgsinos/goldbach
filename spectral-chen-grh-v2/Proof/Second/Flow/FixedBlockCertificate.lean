import Second.Flow.StreamCertificate

namespace Second.Flow.Compact.BlockGrid
open Second.Early SpectralChen.Lanes

/-- The two coupled causal recurrences, applied to a supplied final
word. No recursive sweep is needed to test this integer identity. -/
def simultaneous (n j m b : ℕ) (cap : AffineNat) (old new : BlockGrid) : BlockGrid :=
  let c := Pack.const n cap
  ⟨Pack.move n m b old.up (new.down.slide j cap),
    Pack.splice j c (Pack.choose n (Pack.move n m b old.down (new.up.slide j cap)) c)⟩

lemma simultaneous_read_up {n j m b : ℕ} {cap : AffineNat} {old new : BlockGrid}
    (ho : old.fit n) (hn : new.fit n) (hm : m ≤ 2*S) (hb : b ≤ S) (hc0 : cap.c0 < lim) (hc1 : cap.c1 < lim)
    {i : ℕ} (hi : i < n) :
    (simultaneous n j m b cap old new).read false i =
      Pack.roundedMove (old.read false i) (if i < j then cap else new.read true (i-j)) m b := by
  unfold simultaneous read
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [Pack.move_read ho.1 (Pack.slide_fit hn.2 hc0 hc1) hm hb hi,
    Pack.slide_read _ (hc0.trans lB) (hc1.trans lB)]

lemma simultaneous_read_down {n j m b : ℕ} {cap : AffineNat} {old new : BlockGrid}
    (ho : old.fit n) (hn : new.fit n) (hm : m ≤ 2*S) (hb : b ≤ S) (hc0 : cap.c0 < lim) (hc1 : cap.c1 < lim)
    {i : ℕ} (hi : i < n) :
    (simultaneous n j m b cap old new).read true i =
      if i < j then cap else
        let q := Pack.roundedMove (old.read true i) (new.read false (i-j)) m b
        if cap.total ≤ q.total then cap else q := by
  unfold simultaneous read
  simp only [ite_true,Bool.false_eq_true,ite_false]
  rw [Pack.splice_read]
  by_cases hij : j ≤ i
  · rw [if_pos hij,if_neg (not_lt.mpr hij),
      Pack.choose_read (Pack.move_wide ho.2 (Pack.slide_fit hn.1 hc0 hc1) hm hb)
        (Pack.fit_wide (Pack.const_fit hc0 hc1)) hi,
      Pack.const_read hi (hc0.trans lB) (hc1.trans lB),
      Pack.move_read ho.2 (Pack.slide_fit hn.1 hc0 hc1) hm hb hi,
      Pack.slide_read _ (hc0.trans lB) (hc1.trans lB),if_neg (not_lt.mpr hij)]
  · rw [if_neg hij,if_pos (not_le.mp hij),Pack.const_read hi (hc0.trans lB) (hc1.trans lB)]

def WordBound (n : ℕ) (g : BlockGrid) : Prop :=
  g.up.c₀<B^n  ∧  g.up.c₁<B^n  ∧  g.down.c₀<B^n  ∧  g.down.c₁<B^n

lemma trim_bound (g : BlockGrid) (n : ℕ) : WordBound n (g.trim n) :=
  ⟨clip_lt _ _,clip_lt _ _,clip_lt _ _,clip_lt _ _⟩

lemma word_ext {n x y : ℕ} (hx : x < B^n) (hy : y < B^n) (h : ∀ i < n,lane x i=lane y i) : x=y :=
  Nat.le_antisymm (lanes_le hx (fun i hi=>(h i hi).le)) (lanes_le hy (fun i hi=>(h i hi).symm.le))

lemma grid_ext {n : ℕ} {g q : BlockGrid} (hg : WordBound n g) (hq : WordBound n q)
    (h : ∀ (b : Bool) (i : ℕ), i < n → g.read b i = q.read b i) : g=q := by
  have hu0 := word_ext hg.1 hq.1 (fun i hi=>congrArg AffineNat.c0 (h false i hi))
  have hu1 := word_ext hg.2.1 hq.2.1 (fun i hi=>congrArg AffineNat.c1 (h false i hi))
  have hd0 := word_ext hg.2.2.1 hq.2.2.1 (fun i hi=>congrArg AffineNat.c0 (h true i hi))
  have hd1 := word_ext hg.2.2.2 hq.2.2.2 (fun i hi=>congrArg AffineNat.c1 (h true i hi))
  cases g with
  | mk gu gd=>
    cases q with
    | mk qu qd=>
      cases gu; cases gd; cases qu; cases qd
      simp_all

lemma ok_bound_word {n x : ℕ} (h : SpectralChen.Lanes.ok n x=true) : x < B^n := by
  have he : x&&&fill n (lim-1)=x := beq_iff_eq.mp h
  rw [←he]
  exact (Nat.and_le_right ..).trans_lt (fill_lt n (by decide))

lemma ok_of_bound_fit {n x : ℕ} (hx : x < B^n) (h : Fits n x) : SpectralChen.Lanes.ok n x=true := by
  apply beq_iff_eq.mpr
  apply word_ext (Nat.and_le_left .. |>.trans_lt hx) hx
  intro i hi
  rw [lane_and,lane_fill hi (by decide : lim-1 < B),lim,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (h i hi)

lemma ok_bound_grid {n : ℕ} {g : BlockGrid} (h : g.ok n=true) : WordBound n g := by
  simp only [ok,Pack.ok,Bool.and_eq_true] at h
  exact ⟨ok_bound_word h.1.1,ok_bound_word h.1.2,ok_bound_word h.2.1,ok_bound_word h.2.2⟩

lemma trim_fit {g : BlockGrid} {n m : ℕ} (h : g.fit n) (hm : m ≤ n) : (g.trim m).fit m := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro i hi <;> simp only [trim,trimPack,lane_clip hi]
  · exact h.1.1 i (hi.trans_le hm)
  · exact h.1.2 i (hi.trans_le hm)
  · exact h.2.1 i (hi.trans_le hm)
  · exact h.2.2 i (hi.trans_le hm)

lemma trim_ok {g : BlockGrid} {n m : ℕ} (h : g.ok n=true) (hm : m ≤ n) : (g.trim m).ok m=true := by
  have hf := trim_fit (fit_of_ok h) hm
  have hb := trim_bound g m
  simp only [ok,Pack.ok,Bool.and_eq_true]
  exact ⟨⟨ok_of_bound_fit hb.1 hf.1.1,ok_of_bound_fit hb.2.1 hf.1.2⟩,
    ⟨ok_of_bound_fit hb.2.2.1 hf.2.1,ok_of_bound_fit hb.2.2.2 hf.2.2⟩⟩

lemma trim_full {g : BlockGrid} {n : ℕ} (h : g.ok n=true) : g.trim n=g := by
  exact grid_ext (trim_bound g n) (ok_bound_grid h) (fun b i hi=>trim_read g hi b)

lemma append_word_bound (x y off len : ℕ) (hy : y < B^len) : clip off x+B^off*y < B^(off+len) := by
  calc
    _ < B^off+B^off*y := Nat.add_lt_add_right (clip_lt _ _) _
    _ = B^off*(y+1) := by ring
    _  ≤  B^off*B^len := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hy)
    _ = _ := by rw [pow_add]

lemma append_trim_bound (g q : BlockGrid) (off len : ℕ) : WordBound (off+len) (g.append (q.trim len) off) := by
  exact ⟨append_word_bound _ _ _ _ (clip_lt ..),append_word_bound _ _ _ _ (clip_lt ..),
    append_word_bound _ _ _ _ (clip_lt ..),append_word_bound _ _ _ _ (clip_lt ..)⟩

/-- A verified full-word recurrence yields the actual next checked
prefix at every block. No numerical intermediate prefix is assumed. -/
lemma step_trim_simultaneous {n j m b t : ℕ} {cap : AffineNat} {old new : BlockGrid}
    (hj : 0 < j) (ht : t < ceilNat n j) (ho : old.fit n) (hn : new.fit n)
    (hm : m ≤ 2*S) (hb : b ≤ S) (hc0 : cap.c0 < lim) (hc1 : cap.c1 < lim)
    (hfix : simultaneous n j m b cap old new=new) :
    step n j m b cap old (new.trim (min n (t*j))) t=new.trim (min n ((t+1)*j)) := by
  let off := t*j
  let len := min j (n-off)
  let acc := new.trim off
  let o := old.slice off
  let p := acc.slice (off-j)
  let f := decide (t=0)
  have hoff : off < n := by
    unfold ceilNat at ht
    have h: t*j < (n+j-1)-(j-1) := (Nat.lt_div_iff_mul_lt hj).mp ht
    unfold off; omega
  have hlen : off+len=min n ((t+1)*j) := by unfold len off; rw [Nat.succ_mul]; omega
  have hmoff : min n (t*j)=off := min_eq_right hoff.le
  rw [hmoff]
  change acc.append (trim (chunk len m b cap f o p) len) off=new.trim (min n ((t+1)*j))
  rw [←hlen]
  apply grid_ext (append_trim_bound _ _ _ _) (trim_bound _ _)
  intro sign i hi
  rw [append_read,trim_read _ hi]
  by_cases hbefore : i < off
  · rw [if_pos hbefore]; exact trim_read new hbefore sign
  · rw [if_neg hbefore]
    have hio : off ≤ i := Nat.le_of_not_gt hbefore
    have hil : i-off < len := by omega
    have hin : i < n := by rw [hlen] at hi; exact hi.trans_le (min_le_left _ _)
    rw [trim_read _ hil]
    have hofit : o.fit len := slice_fit ho (by rw [hlen]; exact min_le_left ..)
    have hreadOld : ∀ s,o.read s (i-off)=old.read s i := by intro s; rw [slice_read,Nat.add_sub_of_le hio]
    have hfirst : t=0 ↔ i < j := by
      constructor
      · intro ht0
        have he:off=0 := by unfold off; simp [ht0]
        unfold len at hi
        omega
      · intro hsmall; by_contra! ht0
        have hge : j ≤ off := Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero ht0)
        omega
    by_cases hsmall : i < j
    · have ht0 := hfirst.mpr hsmall
      have hf : f=true := by simp [f,ht0]
      cases sign
      · have hleft : (chunk len m b cap f o p).read false (i-off)=Pack.roundedMove (old.read false i) cap m b := by
          unfold chunk read
          simp only [hf,ite_true,Bool.false_eq_true,ite_false]
          rw [Pack.move_read hofit.1 (Pack.const_fit hc0 hc1) hm hb hil,Pack.const_read hil (hc0.trans lB) (hc1.trans lB)]
          exact congrArg (fun v=>Pack.roundedMove v cap m b) (hreadOld false)
        rw [hleft,←hfix,simultaneous_read_up ho hn hm hb hc0 hc1 hin,if_pos hsmall]
      · have hleft : (chunk len m b cap f o p).read true (i-off)=cap := by
          unfold chunk read; simp only [hf,ite_true]; exact Pack.const_read hil (hc0.trans lB) (hc1.trans lB)
        rw [hleft,←hfix,simultaneous_read_down ho hn hm hb hc0 hc1 hin,if_pos hsmall]
    · have hij : j ≤ i := Nat.le_of_not_gt hsmall
      have ht0 : t≠0 := fun ht0=>hsmall (hfirst.mp ht0)
      have hge : j ≤ off := Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero ht0)
      have hf : f=false := by simp [f,ht0]
      have hpf : p.fit len := slice_fit (trim_fit hn hoff.le) (by unfold len; omega)
      have hbelow : i-j < off := by unfold len at hi; omega
      have hreadPrev : ∀ s,p.read s (i-off)=new.read s (i-j) := by
        intro s
        rw [slice_read,show off-j+(i-off)=i-j by omega,trim_read _ hbelow]
      cases sign
      · rw [chunk_read_pos hofit hpf hm hb hc0 hc1 hil,hf,if_neg Bool.false_ne_true,hreadOld,hreadPrev]
        conv_rhs => rw [←hfix,simultaneous_read_up ho hn hm hb hc0 hc1 hin,if_neg hsmall]
      · rw [chunk_read_neg hofit hpf hm hb hc0 hc1 hil,hf,if_neg Bool.false_ne_true,hreadOld,hreadPrev]
        conv_rhs => rw [←hfix,simultaneous_read_down ho hn hm hb hc0 hc1 hin,if_neg hsmall]

/-- The supplied fixed word produces the exact checked recursive sweep. -/
theorem checkedRun_simultaneous {n j m b : ℕ} {cap : AffineNat} {old new : BlockGrid}
    (hj : 0 < j) (ho : old.ok n=true) (hn : new.ok n=true)
    (hm : m ≤ 2*S) (hb : b ≤ S) (hc0 : cap.c0 < lim) (hc1 : cap.c1 < lim)
    (hfix : simultaneous n j m b cap old new=new) :
    checkedRun n j m b cap old=(true,new) := by
  have hstep : ∀ t ≤ ceilNat n j,checkedBlocks n j m b cap old t=(true,new.trim (min n (t*j))) := by
    intro t ht
    induction t with
    | zero=>simp [checkedBlocks,trim,trimPack,clip_eq,Nat.mod_one]
    | succ t ih=>
      rw [checkedBlocks,ih (by omega)]
      simp only [Prod.fst,Prod.snd,Bool.true_and]
      rw [step_trim_simultaneous hj (by omega) (fit_of_ok ho) (fit_of_ok hn) hm hb hc0 hc1 hfix]
      rw [trim_ok hn (min_le_left ..)]
  unfold checkedRun
  rw [hstep _ le_rfl,min_eq_left (le_ceilNat_mul n j hj),trim_full hn]

end Second.Flow.Compact.BlockGrid

namespace Second.Flow.Compact
open Second.Early SpectralChen.Lanes

/-- A fixed-point certificate proves the exact existing packed slot
using a constant number of full-word operations. -/
theorem packedSlot_simultaneous (n K k : ℕ) (old Q : BlockGrid) (j0 M : ℕ) (terminal : Bool)
    (hM : M≠0) (hOld : old.ok n=true) (hQ : Q.ok n=true)
    (hNum : 2*S*coarseMass M+(alphaPrice M)^2 ≤ 2*S*alphaPrice M  ∧  alphaPrice M ≤ 2*S)
    (hj : 0 < ceilNat (j0*k) K)
    (hfix : BlockGrid.simultaneous n (ceilNat (j0*k) K) (alphaPrice M)
      (slotAttenuation j0 K (ceilNat (j0*k) K) k M terminal) cap old Q=Q) :
    packedSlot n K k old j0 M terminal=(true,Q) := by
  unfold packedSlot
  rw [if_neg hM]
  dsimp only
  have hb : slotAttenuation j0 K (ceilNat (j0*k) K) k M terminal ≤ S := min_le_left ..
  have he := BlockGrid.checkedRun_simultaneous hj hOld hQ hNum.2 hb
    (by decide : cap.c0 < lim) (by decide : cap.c1 < lim) hfix
  rw [he]
  simp [hOld,hNum]

end Second.Flow.Compact


