import Second.Early.PackedGrid
import Second.Early.Schedule

/-! The full supported-source offers and replay of the packed primitive
clock. The integer lane bound is checked before each move. -/
namespace Second.Early
open SpectralChen.Lanes Second.Flow

def Config.sourceLane (c : Config) (n gate : ℕ) (i : ℕ) : ℕ :=
  if i ≤ c.H then (c.sourcePrice n gate i).c1 else 0

def Config.sourcePack (c : Config) (n gate : ℕ) : Pack :=
  ⟨0,build (c.H+1) (c.sourceLane n gate)⟩

def Config.geometryOK (c : Config) : Prop :=
  c.H ≤ 1000000 ∧ 0 < c.k ∧ c.k ≤ 128 ∧ c.centerMilli ≤ 1000 ∧
    c.cutoff ≤ 1000000 ∧ c.limit ≤ 16

theorem sourceLane_lim (c : Config) (hc : c.geometryOK)
    (hf : ∀ i ≤ c.H,lane c.fast i ≤ E) {n gate : ℕ}
    (hn : n ≤ c.limit) (hg : gate ≤ 1000000) (i : ℕ) :
    c.sourceLane n gate i < lim := by
  unfold Config.sourceLane
  split
  swap
  · decide
  rename_i hi
  rcases hc with ⟨hH,hk,hK,hC,hcut,hlim⟩
  have hd : max c.cutoff (c.H-i) ≤ 1000000 := max_le hcut (Nat.sub_le _ _ |>.trans hH)
  have hq : 50000*(2*max c.cutoff (c.H-i)+gate) ≤ 150000000000 := by omega
  have hw : 193*c.centerMilli*2*c.k ≤ 49408000 := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 193 hC)) hK
  have htop : (if c.marked then 50000*(2*max c.cutoff (c.H-i)+gate)-193*c.centerMilli*2*c.k
      else 50000*(2*max c.cutoff (c.H-i)+gate)+193*c.centerMilli*2*c.k) ≤ 150050000000 := by
    split <;> omega
  have hpow : 2^n ≤ 2^16 := Nat.pow_le_pow_right (by decide) (hn.trans hlim)
  have hnum : c.sourceNumerator n gate i ≤
      (100001*6*priceScale*2^16*150050000000*E) := by
    unfold Config.sourceNumerator
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) htop) (hf i hi)
  have hden : 100000*193000*2*E ≤ 100000*193000*2*c.k*SpectralChen.Resolvent.Finite.expUnit := by
    change 100000*193000*2*E ≤ 100000*193000*2*c.k*E
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hk)
  have hbig : (100001*6*priceScale*2^16*150050000000*E) ≤
      (lim-1)*(100000*193000*2*E) := by decide
  apply Nat.lt_of_le_of_lt _ (by decide : lim-1<lim)
  unfold Config.sourcePrice
  apply Pack.ceil_le
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hk) (by decide)
  · exact hnum.trans (hbig.trans (Nat.mul_le_mul_left _ hden))

theorem sourcePack_read (c : Config) (hc : c.geometryOK) (hf : ∀ i≤c.H,lane c.fast i≤E)
    {n gate i : ℕ} (hn : n ≤ c.limit) (hg : gate ≤ 1000000) (hi : i≤c.H) :
    (c.sourcePack n gate).read i = c.sourcePrice n gate i := by
  unfold Config.sourcePack Pack.read
  rw [show lane 0 i=0 by simp [lane],build_read _ (fun j => (sourceLane_lim c hc hf hn hg j).trans lB) (by omega)]
  simp [Config.sourceLane,hi,Config.sourcePrice]

theorem sourcePack_fit (c : Config) (hc : c.geometryOK) (hf : ∀ i≤c.H,lane c.fast i≤E)
    {n gate : ℕ} (hn : n ≤ c.limit) (hg : gate ≤ 1000000) :
    (c.sourcePack n gate).fit (c.H+1) := by
  constructor
  · intro i hi
    simp [Config.sourcePack,lane,show 0<lim by decide]
  · intro i hi
    have hh := sourceLane_lim c hc hf hn hg
    unfold Config.sourcePack
    rw [build_read _ (fun j => (hh j).trans lB) hi]
    exact hh i

def Config.packedInitial (c : Config) : PackedGrid :=
  let p := c.sourcePack 0 0
  ⟨p,Pack.choose (c.H+1) p (Pack.const (c.H+1) Config.cap)⟩

def Config.packedOffer (c : Config) (n gate : ℕ) (g : PackedGrid) : PackedGrid :=
  if n ≤ c.limit then
    let p := c.sourcePack n gate
    ⟨Pack.splice gate g.up (Pack.choose (c.H+1) g.up p),
      Pack.splice gate g.down (Pack.choose (c.H+1) g.down p)⟩
  else g

def Config.packedStep (c : Config) (n : ℕ) (tick : Tick) (g : PackedGrid) : PackedGrid :=
  c.packedOffer n tick.gate (g.advance (c.H+1) tick.shift tick.alpha (tick.beta c.k) Config.cap)

def Config.packedReplay (c : Config) : ℕ → List Tick → PackedGrid → Bool × PackedGrid
  | _,[],g => (g.ok (c.H+1),g)
  | n,t::ts,g =>
    let g' := g.advance (c.H+1) t.shift t.alpha (t.beta c.k) Config.cap
    let g'' := c.packedOffer (n+1) t.gate g'
    let result := c.packedReplay (n+1) ts g''
    (g.ok (c.H+1) && g'.ok (c.H+1) && result.1,result.2)

def Config.packedProfile (c : Config) (ticks : List Tick) : Bool × PackedGrid :=
  c.packedReplay 0 ticks c.packedInitial

noncomputable section
open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cap_fit0 : Config.cap.c0 < lim := by decide
theorem cap_fit1 : Config.cap.c1 < lim := by decide

theorem tick_alpha_limit {t : Tick} (ht : 3 ≤ t.prime) : t.alpha ≤ 2*S := by
  have hd : 0 < flowNum*(t.prime-2) := Nat.mul_pos (by decide) (by omega)
  unfold Tick.alpha
  apply Pack.ceil_le hd
  have hq : flowNum ≤ flowNum*(t.prime-2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact (show priceScale*flowDen ≤ 2*S*flowNum by decide).trans (Nat.mul_le_mul_left _ hq)

theorem packed_initial_valid (c : Config) (hc : c.geometryOK)
    (hf : ∀ i≤c.H,lane c.fast i≤E) (hfast : c.fastValid)
    (r : ι → ℝ) (hr : ∀ p, 0<r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460) :
    c.packedInitial.Valid (c.H+1) r c.realH (50/193) c.realCenter 10000000
      (compactC r symbol) (maskAmplitude ∅) c.k := by
  intro b i hi
  have hp := source_valid c r hr symbol hv hcard hc.2.1 hfast ∅ (i:=i) (gate:=0)
    (by omega) (Nat.zero_le _) (by simp [cost]) b
  rw [card_empty] at hp
  have hs := sourcePack_read c hc hf (n:=0) (gate:=0) (i:=i) (Nat.zero_le _) (by decide) (by omega)
  have hsfit := sourcePack_fit c hc hf (n:=0) (gate:=0) (Nat.zero_le _) (by decide)
  have hcap := Pack.const_read (n:=c.H+1) (a:=Config.cap) hi (cap_fit0.trans lB) (cap_fit1.trans lB)
  unfold Config.packedInitial PackedGrid.read
  cases b
  · simpa [hs] using hp
  · simp only [ite_true]
    rw [Pack.choose_read (Pack.fit_wide hsfit) (Pack.fit_wide (Pack.const_fit cap_fit0 cap_fit1)) hi,hs,hcap]
    split
    · intro β hβ hβ'
      exact cap_valid r hr symbol hv hcard c.realH c.realCenter _ β _ (fun p => by simp [maskAmplitude])
    · exact hp

theorem packed_offer_valid (c : Config) (hc : c.geometryOK)
    (hf : ∀ i≤c.H,lane c.fast i≤E) (hfast : c.fastValid)
    (r : ι → ℝ) (hr : ∀ p,0<r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460)
    (A : Finset ι) {gate : ℕ} (hg : gate ≤ 1000000)
    (hgate : A.card ≤ c.limit → cost r A ≤ (gate:ℝ)/c.k)
    (g : PackedGrid) (hfit : g.fit (c.H+1))
    (hvalid : g.Valid (c.H+1) r c.realH (50/193) c.realCenter 10000000 (compactC r symbol)
      (maskAmplitude A) c.k) :
    (c.packedOffer A.card gate g).Valid (c.H+1) r c.realH (50/193) c.realCenter 10000000
      (compactC r symbol) (maskAmplitude A) c.k := by
  unfold Config.packedOffer
  split
  swap
  · exact hvalid
  rename_i hn
  have hsf := sourcePack_fit c hc hf hn hg
  intro b i hi
  have hs := sourcePack_read c hc hf hn hg (i:=i) (by omega)
  have hprice (hs : gate ≤ i) := source_valid c r hr symbol hv hcard hc.2.1 hfast A (by omega)
    hs (hgate hn) b
  have hside : (if b then g.down else g.up).fit (c.H+1) := by
    cases b
    · exact hfit.1
    · exact hfit.2
  have he : (if b then
      Pack.splice gate g.down (Pack.choose (c.H+1) g.down (c.sourcePack A.card gate)) else
      Pack.splice gate g.up (Pack.choose (c.H+1) g.up (c.sourcePack A.card gate))) =
      Pack.splice gate (if b then g.down else g.up)
        (Pack.choose (c.H+1) (if b then g.down else g.up) (c.sourcePack A.card gate)) := by cases b <;> rfl
  unfold PackedGrid.read
  rw [he,Pack.splice_read]
  split
  · rename_i hgatei
    rw [Pack.choose_read (Pack.fit_wide hside) (Pack.fit_wide hsf) hi,hs]
    by_cases hh : (c.sourcePrice A.card gate i).total ≤ ((if b then g.down else g.up).read i).total
    · rw [ite_eq_left hh]
      exact hprice hgatei
    · rw [ite_eq_right hh]
      exact hvalid b i hi
  · exact hvalid b i hi

theorem packed_advance_valid (c : Config) (hc : c.geometryOK)
    (r : ι → ℝ) (hr : ∀ p, 0<r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460)
    (A : Finset ι) (p : ι) (hp : p ∉ A) (t : Tick) (ht : t.valid c.k)
    (hval : r p = (t.prime:ℝ)-2)
    (g : PackedGrid) (hfit : g.fit (c.H+1))
    (hvalid : g.Valid (c.H+1) r c.realH (50/193) c.realCenter 10000000 (compactC r symbol)
      (maskAmplitude A) c.k) :
    (g.advance (c.H+1) t.shift t.alpha (t.beta c.k) Config.cap).Valid (c.H+1)
      r c.realH (50/193) c.realCenter 10000000 (compactC r symbol) (maskAmplitude (insert p A)) c.k := by
  have hk := hc.2.1
  have hshift : Real.log (r p+2) ≤ (t.shift:ℝ)/c.k := by
    rw [hval,sub_add_cancel]
    exact SpectralChen.Resolvent.Finite.log_bound (by have := ht.1; omega) hk ht.2.2.1
  have hα : (1:ℝ)*((r p)⁻¹/flowU) ≤ t.alpha/priceScale := by
    rw [hval,one_mul]
    exact tick_alpha_bound ht.1
  have hbeta : attenuation r p flowU (t.shift/c.k:ℝ) ≤ t.beta c.k/priceScale := by
    unfold attenuation
    rw [hval]
    simpa only [neg_div] using tick_beta_bound hk ht
  have hn : ∀ q,0 ≤ maskAmplitude A q := by intro q; unfold maskAmplitude; split <;> norm_num
  have hmax : ∀ q,maskAmplitude A q ≤ 1 := by intro q; unfold maskAmplitude; split <;> norm_num
  have hmax' : ∀ q,Function.update (maskAmplitude A) p (maskAmplitude A p+1) q ≤ 1 := by
    rw [mask_insert_update A p hp]
    intro q
    unfold maskAmplitude
    split <;> norm_num
  have hnew := PackedGrid.advance_valid _ _ _ _ Config.cap g hfit (tick_alpha_limit ht.1)
    (show t.beta c.k≤S from ht.2.2.2) cap_fit0 cap_fit1 r c.realH (50/193) c.realCenter
    10000000 (compactC r symbol) (maskAmplitude A) p hk (hr p) flowU_range.1 flowU_range.2
    (by norm_num : (0:ℝ)≤50/193) hn (δ:=1) zero_le_one hshift hα hbeta hvalid
    (fun x β _ _ => cap_valid r hr symbol hv hcard c.realH c.realCenter x β _ hmax)
    (fun x β _ _ => cap_valid r hr symbol hv hcard c.realH c.realCenter x β _ hmax')
  rw [mask_insert_update A p hp] at hnew
  exact hnew

theorem packed_replay_valid (c : Config) (hc : c.geometryOK)
    (hf : ∀ i≤c.H,lane c.fast i≤E) (hfast : c.fastValid)
    (r : ι → ℝ) (hr : ∀ p,0<r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460)
    (A : Finset ι) (s : List (ι×Tick)) (hok : ScheduleOK c r A s)
    (hgates : ∀ t ∈ s.map Prod.snd,t.gate ≤ 1000000)
    (g : PackedGrid) (hvalid : g.Valid (c.H+1) r c.realH (50/193) c.realCenter 10000000
      (compactC r symbol) (maskAmplitude A) c.k)
    (hcheck : (c.packedReplay A.card (s.map Prod.snd) g).1 = true) :
    (c.packedReplay A.card (s.map Prod.snd) g).2.Valid (c.H+1) r c.realH (50/193)
      c.realCenter 10000000 (compactC r symbol) (maskAmplitude (endSet A s)) c.k := by
  induction s generalizing A g with
  | nil => exact hvalid
  | cons a s ih =>
    obtain ⟨p,t⟩ := a
    obtain ⟨hp,ht,hval,hgate,hrest⟩ := hok
    let g' := g.advance (c.H+1) t.shift t.alpha (t.beta c.k) Config.cap
    let g'' := c.packedOffer (A.card+1) t.gate g'
    change (g.ok (c.H+1) && g'.ok (c.H+1) && (c.packedReplay (A.card+1) (s.map Prod.snd) g'').1) = true at hcheck
    simp only [Bool.and_eq_true] at hcheck
    obtain ⟨⟨hfit,hfit'⟩,hcheck⟩ := hcheck
    have hnew := packed_advance_valid c hc r hr symbol hv hcard A p hp t ht hval g
      (PackedGrid.fit_of_ok hfit) hvalid
    have hs : (insert p A).card=A.card+1 := card_insert_of_notMem hp
    have hnew' := packed_offer_valid c hc hf hfast r hr symbol hv hcard (insert p A)
      (hgates t (by simp)) (fun h => hgate (hs.symm ▸ h)) g' (PackedGrid.fit_of_ok hfit') hnew
    rw [hs] at hnew'
    have hh := ih (insert p A) hrest
      (fun t ht => hgates t (by simp [ht])) g'' hnew' (by rw [hs]; exact hcheck)
    rw [hs] at hh
    exact hh

theorem packed_profile_valid (c : Config) (hc : c.geometryOK)
    (hf : ∀ i≤c.H,lane c.fast i≤E) (hfast : c.fastValid)
    (r : ι → ℝ) (hr : ∀ p,0<r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460)
    (s : List (ι×Tick)) (hok : ScheduleOK c r ∅ s)
    (hgates : ∀ t ∈ s.map Prod.snd,t.gate ≤ 1000000)
    (hall : endSet ∅ s = univ) (hcheck : (c.packedProfile (s.map Prod.snd)).1 = true) :
    (c.packedProfile (s.map Prod.snd)).2.Valid (c.H+1) r c.realH (50/193) c.realCenter 10000000
      (compactC r symbol) (fun _ => 1) c.k := by
  have h := packed_replay_valid c hc hf hfast r hr symbol hv hcard ∅ s hok hgates c.packedInitial
    (packed_initial_valid c hc hf hfast r hr symbol hv hcard) (by simpa [Config.packedProfile] using hcheck)
  have he : maskAmplitude (Finset.univ : Finset ι) = fun _ => (1:ℝ) := by funext p; simp [maskAmplitude]
  rw [hall,he] at h
  simpa [Config.packedProfile] using h

end
end Second.Early

