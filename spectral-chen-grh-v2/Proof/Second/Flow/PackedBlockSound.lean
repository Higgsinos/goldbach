import Second.Flow.PackedBlock
import Second.Flow.SlotPrice

namespace Second.Flow.Compact.BlockGrid

open Second.Early SpectralChen.Lanes Finset Real
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Valid (g : BlockGrid) (n : ℕ) (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ)
    (a : ι → ℝ) (k : ℕ) : Prop :=
  ∀ s i, i < n → AffineValid r H η c D C a k s i (g.read s i)

lemma chunk_read_pos {n m b : ℕ} {cap : AffineNat} {old prev : BlockGrid} {first : Bool}
    (ho : old.fit n) (hp : prev.fit n) (hm : m ≤ 2*S) (hb : b ≤ S)
    (hc0 : cap.c0 < lim) (hc1 : cap.c1 < lim) {i : ℕ} (hi : i < n) :
    (chunk n m b cap first old prev).read false i =
      Pack.roundedMove (old.read false i) (if first then cap else prev.read true i) m b := by
  have hcf := Pack.const_fit (n:=n) hc0 hc1
  unfold chunk read
  simp only [Bool.false_eq_true,ite_false,ite_true]
  cases first
  · exact Pack.move_read ho.1 hp.2 hm hb hi
  · simp only [ite_true]
    rw [Pack.move_read ho.1 hcf hm hb hi,Pack.const_read hi (hc0.trans lB) (hc1.trans lB)]

lemma chunk_read_neg {n m b : ℕ} {cap : AffineNat} {old prev : BlockGrid} {first : Bool}
    (ho : old.fit n) (hp : prev.fit n) (hm : m ≤ 2*S) (hb : b ≤ S)
    (hc0 : cap.c0 < lim) (hc1 : cap.c1 < lim) {i : ℕ} (hi : i < n) :
    (chunk n m b cap first old prev).read true i =
      if first then cap else
        let q := Pack.roundedMove (old.read true i) (prev.read false i) m b
        if cap.total ≤ q.total then cap else q := by
  have hcf := Pack.const_fit (n:=n) hc0 hc1
  unfold chunk read
  cases first
  · simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [Pack.choose_read (Pack.move_wide ho.2 hp.1 hm hb) (Pack.fit_wide hcf) hi,
      Pack.const_read hi (hc0.trans lB) (hc1.trans lB),Pack.move_read ho.2 hp.1 hm hb hi]
  · simp only [ite_true]
    exact Pack.const_read hi (hc0.trans lB) (hc1.trans lB)

lemma fit_zero (n : ℕ) : (BlockGrid.const n ⟨0,0⟩ ⟨0,0⟩).fit n :=
  ⟨Pack.const_fit (by decide) (by decide),Pack.const_fit (by decide) (by decide)⟩

theorem packed_block_support (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ) (a w : ι → ℝ)
    (n k j m1 b1 : ℕ) (cap : AffineNat) (old : BlockGrid) {u m : ℝ}
    (hk : 0 < k) (hj : 0 < j) (hr : ∀ p, 1 ≤ r p) (hu : 0 < u) (hu' : u < 1)
    (hη : 0 ≤ η) (hD : 0 ≤ D) (ha : ∀ p, 0 ≤ a p) (hw : ∀ p, 0 ≤ w p) (ha1 : ∀ p, a p+w p ≤ 1)
    (hshift : ∀ p, 0 < w p → log (r p+2) ≤ (j:ℝ)/k)
    (hm : 0 ≤ m) (hα : exp m - 1 ≤ m1/(priceScale:ℝ))
    (hmass : (∑ p, influence r u w p) ≤ m)
    (hweighted : (∑ p, influence r u w p * attenuation r p u ((j:ℝ)/k)) ≤ m*(b1/(priceScale:ℝ)))
    (hm1 : m1 ≤ 2*S) (hb1 : b1 ≤ S) (hc0 : cap.c0 < lim) (hc1 : cap.c1 < lim)
    (hfit : old.fit n) (hguard : guarded n j m1 b1 cap old (ceilNat n j)=true)
    (hold : old.Valid n r H η c D C a k)
    (hcap : ∀ x β, 0 < β → β ≤ 1 → SupportBound r H η c D x β (-1) C (fun p => a p+w p) (cap.eval β)) :
    (run n j m1 b1 cap old).Valid n r H η c D C (fun p => a p+w p) k := by
  have hr' : ∀ p, 0 < r p := fun p => zero_lt_one.trans_le (hr p)
  have hβshift : ∀ p β, 0 < w p → 0 < β → β ≤ 1 →
      0 < β*attenuation r p u ((j:ℝ)/k) ∧ β*attenuation r p u ((j:ℝ)/k) ≤ 1 := by
    intro p β hp hβ hb
    exact ⟨mul_pos hβ (attenuation_pos r p (hr' p) hu.le),
      mul_le_one₀ hb (attenuation_pos r p (hr' p) hu.le).le (attenuation_lt_one r p (hr' p) hu' (hshift p hp)).le⟩
  have hfinite : ∀ t ≤ ceilNat n j,
      (blocks n j m1 b1 cap old t).Valid (min n (t*j)) r H η c D C (fun p => a p+w p) k := by
    intro t ht
    induction t with
    | zero => intro b i hi; simp at hi
    | succ t ih =>
      let acc := blocks n j m1 b1 cap old t
      let off := t*j
      let len := min j (n-off)
      let o := old.slice off
      let p := acc.slice (off-j)
      let f := decide (t=0)
      have hprev := ih (by omega)
      have hfitprev := guarded_prefix hguard t (by omega)
      intro b i hi
      rw [blocks]
      change AffineValid r H η c D C (fun p => a p+w p) k b i
        ((acc.append (trim (chunk len m1 b1 cap f o p) len) off).read b i)
      rw [append_read]
      by_cases hbefore : i < off
      · simpa [hbefore] using hprev b i (by omega)
      · rw [if_neg hbefore]
        have hoff : off ≤ i := by omega
        have hin : i < n := (lt_of_lt_of_le hi (min_le_left _ _))
        have hie : i < off+j := by
          have hh := hi.trans_le (min_le_right _ _)
          simpa [off,Nat.succ_mul] using hh
        have hil : i-off < len := by unfold len; omega
        rw [trim_read _ hil]
        have hofit : o.fit len := slice_fit hfit (by unfold len; omega)
        have hfirst : t=0 ↔ i < j := by
          constructor
          · intro he
            have ho : off=0 := by unfold off; simp [he]
            omega
          · intro hh
            by_contra! hne
            have hge : j ≤ off := by unfold off; exact Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hne)
            omega
        have hpf : p.fit len ∨ t=0 := by
          by_cases he : t=0
          · exact Or.inr he
          · left
            have hge : j ≤ off := by unfold off; exact Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero he)
            exact slice_fit hfitprev (by unfold len; omega)
        intro β hβ hβ'
        have hindex : off+(i-off)=i := Nat.add_sub_of_le hoff
        have hbase := hold b i hin β hβ hβ'
        by_cases hsmall : i < j
        · have he := hfirst.mpr hsmall
          have hfp : f=true := by simp [f,he]
          have hreadp : (chunk len m1 b1 cap f o p).read false (i-off) =
              Pack.roundedMove (old.read false i) cap m1 b1 := by
            unfold chunk read
            simp only [Bool.false_eq_true,ite_false,hfp,ite_true]
            rw [Pack.move_read hofit.1 (Pack.const_fit hc0 hc1) hm1 hb1 hil,
              Pack.const_read hil (hc0.trans lB) (hc1.trans lB)]
            rw [show (o.up).read (i-off)=old.read false i by
              change o.read false (i-off)=_
              rw [slice_read,hindex]]
            rfl
          have hreadd : (chunk len m1 b1 cap f o p).read true (i-off) = cap := by
            unfold chunk read
            simp only [ite_true,hfp]
            exact Pack.const_read hil (hc0.trans lB) (hc1.trans lB)
          cases b
          · rw [hreadp]
            have hopp : ∀ p, 0 < w p → SupportBound r H η c D ((i:ℝ)/k-(j:ℝ)/k)
                (β*attenuation r p u ((j:ℝ)/k)) (-signValue false) C (fun p => a p+w p)
                (cap.eval (β*attenuation r p u ((j:ℝ)/k))) := by
              intro q hq
              exact hcap _ _ (hβshift q β hq hβ hβ').1 (hβshift q β hq hβ hβ').2
            have h := affine_move_support r H η c D ((i:ℝ)/k) β (signValue false) C a w
              (old.read false i) cap m1 b1 hr hu hu' hη hβ (by simp [signValue]) hD ha hw ha1 hshift
              hm hα hmass hweighted hbase hopp
            intro T hT R lam hlam
            exact (h T hT R lam hlam).trans (Pack.roundedMove_eval _ _ _ _ hβ.le)
          · rw [hreadd]
            exact hcap _ _ hβ hβ'
        · have hij : j ≤ i := by omega
          have ht0 : t≠0 := fun h => hsmall (hfirst.mp h)
          have hfp : f=false := by simp [f,ht0]
          have hprevfit := hpf.resolve_right ht0
          have hge : j ≤ off := by unfold off; exact Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero ht0)
          have hi0 : off-j+(i-off)=i-j := by omega
          have hbelow : i-j < min n (t*j) := by unfold off at hie hoff hge; omega
          have hreadOld : ∀ b, o.read b (i-off)=old.read b i := by intro b; rw [slice_read,hindex]
          have hreadPrev : ∀ b, p.read b (i-off)=acc.read b (i-j) := by intro b; rw [slice_read,hi0]
          have hopp : ∀ p, 0 < w p → SupportBound r H η c D ((i:ℝ)/k-(j:ℝ)/k)
              (β*attenuation r p u ((j:ℝ)/k)) (-signValue b) C (fun p => a p+w p)
              ((acc.read (!b) (i-j)).eval (β*attenuation r p u ((j:ℝ)/k))) := by
            intro p hp
            rw [show (i:ℝ)/k-(j:ℝ)/k=((i-j:ℕ):ℝ)/k by rw [Nat.cast_sub hij]; ring,←signValue_flip]
            exact hprev (!b) (i-j) hbelow _ (hβshift p β hp hβ hβ').1 (hβshift p β hp hβ hβ').2
          have hmove := affine_move_support r H η c D ((i:ℝ)/k) β (signValue b) C a w (old.read b i)
            (acc.read (!b) (i-j)) m1 b1 hr hu hu' hη hβ (by simp [signValue_abs]) hD ha hw ha1 hshift
            hm hα hmass hweighted hbase hopp
          have hround : SupportBound r H η c D ((i:ℝ)/k) β (signValue b) C (fun p => a p+w p)
              ((Pack.roundedMove (old.read b i) (acc.read (!b) (i-j)) m1 b1).eval β) :=
            fun T hT R lam hlam => (hmove T hT R lam hlam).trans (Pack.roundedMove_eval _ _ _ _ hβ.le)
          cases b
          · rw [chunk_read_pos hofit hprevfit hm1 hb1 hc0 hc1 hil,hfp]
            simpa [hreadOld,hreadPrev] using hround
          · rw [chunk_read_neg hofit hprevfit hm1 hb1 hc0 hc1 hil,hfp]
            simp only [Bool.false_eq_true,ite_false,hreadOld,hreadPrev]
            split
            · exact hcap _ _ hβ hβ'
            · exact hround
  have hn := le_ceilNat_mul n j hj
  have he : min n (ceilNat n j*j)=n := min_eq_left hn
  have h := hfinite (ceilNat n j) le_rfl
  rw [he] at h
  exact h

end
end Second.Flow.Compact.BlockGrid
