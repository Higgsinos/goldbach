import Second.Early.PackedSource
import Second.Flow.FastSound
import Second.Flow.CompactCompute
import Second.Flow.PackedBlockSound

namespace Second.Flow.Compact

open Second.Early
open Finset Real
open Second.Rows.ActualDensity
open scoped Classical
noncomputable section

def config (H k : ℕ) : Second.Early.Config :=
  ⟨H*k/2,k,false,601,0,7,fastWord H k⟩

def headTick (k i : ℕ) : Tick :=
  ⟨headPrimes[i]?.getD 3,ceilNat (k*(headJumps[i]?.getD 0)) 32,
    ceilNat (k*(headGates[i+1]?.getD 0)) 32⟩

def headTicks (k count : ℕ) : List Tick := (List.range count).map (headTick k)

def headChecked (H k count : ℕ) : Bool × PackedGrid :=
  (config H k).packedProfile (headTicks k count)

def headPacked (H k count : ℕ) : BlockGrid :=
  let P := (headChecked H k count).2
  ⟨P.up,P.down⟩

def actualHead (Z : ℝ) (k count : ℕ) : Finset (I Z) :=
  univ.filter fun p => p.val∈(headTicks k count).map Tick.prime

lemma config_geometry {H k : ℕ} (hH : H ≤ 4600) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) :
    (config H k).geometryOK := by
  rcases hk with ⟨rfl,hHeven⟩|rfl|rfl|rfl <;> unfold config Config.geometryOK <;> norm_num <;> omega

lemma config_height {H k : ℕ} (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) :
    (config H k).realH=H := by
  have hk0 : 0 < (k:ℝ) := by rcases hk with ⟨rfl,hHeven⟩|rfl|rfl|rfl <;> norm_num
  have he : 2*(H*k/2)=H*k := by
    rcases hk with ⟨rfl,hHeven⟩|rfl|rfl|rfl
    · obtain ⟨a,ha⟩ := hHeven
      omega
    · omega
    · omega
    · omega
  unfold config Config.realH
  apply (div_eq_iff hk0.ne').mpr
  exact_mod_cast he

lemma config_center {H k : ℕ} : (config H k).realCenter=(601/1000:ℝ) := rfl

lemma headTicks_data (k count : ℕ) (hcount : count ≤ 29) :
    (headTicks k count).map Tick.prime = headPrimes.take count := by
  apply List.ext_getElem
  · simp [headTicks,headPrimes,List.length_take]
    omega
  · intro i h1 h2
    have hi : i < count := by simpa [headTicks] using h1
    simp [headTicks,headTick,List.getElem?_eq_getElem (show i < headPrimes.length by simp [headPrimes]; omega)]

lemma headTicks_nodup (k count : ℕ) (hcount : count ≤ 29) :
    ((headTicks k count).map Tick.prime).Nodup := by
  rw [headTicks_data k count hcount]
  exact (show headPrimes.Nodup by decide).take

lemma headTicks_gates {H : ℕ} (k count : ℕ) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) (hcount : count ≤ 29) :
    ∀ t∈headTicks k count,t.gate ≤ 1000000 := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have h1 := (List.mem_range.mp hi).trans_le hcount
  rcases hk with ⟨rfl,hHeven⟩|rfl|rfl|rfl <;> interval_cases i <;> decide

def headTickCheck (k : ℕ) : ℕ → ℕ → List Tick → Bool
  | _,_,[] => true
  | n,P,t::ts =>
    decide (3 ≤ t.prime ∧ 0 < t.shift ∧ t.prime*T ≤ expLower t.shift k ∧ t.beta k ≤ S) &&
      (if n+1 ≤ 7 then decide (P*t.prime*T ≤ expLower t.gate k) else true) &&
      headTickCheck k (n+1) (P*t.prime) ts

lemma headTickCheck_sound (H k n P : ℕ) (ts : List Tick)
    (h : headTickCheck k n P ts=true) : TickListOK (config H k) n P ts := by
  induction ts generalizing n P with
  | nil => trivial
  | cons t ts ih =>
    simp only [headTickCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.1,?_ ,ih _ _ h.2⟩
    intro hn
    change n+1 ≤ 7 at hn
    change P*t.prime*T ≤ expLower t.gate k
    simpa [hn] using h.1.2

lemma headTicks_OK (H k count : ℕ) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) (hc : count=15 ∨ count=20 ∨ count=29) :
    TickListOK (config H k) 0 1 (headTicks k count) := by
  apply headTickCheck_sound
  rcases hk with ⟨rfl,hHeven⟩|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> decide +kernel

lemma headPacked_valid (G : SignedReflection.Targets.GRH) (H k count : ℕ) (Z : ℝ)
    (hH : H ≤ 4600) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) (hc : count=15 ∨ count=20 ∨ count=29)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) (hcard : (Fintype.card (I Z):ℝ) ≤ exp 460)
    (hP : ∀ t∈headTicks k count,t.prime∈lowPrimes Z)
    (hfast : fastCheck H k=true)
    (hcheck : (headChecked H k count).1=true)
    (symbol : Bool) :
    (headPacked H k count).Valid (H*k/2+1) (r Z) H (50/193) (601/1000) 10000000
      (compactC (r Z) symbol) (maskAmplitude (actualHead Z k count)) k := by
  let c := config H k
  let ts := headTicks k count
  let s := liftTicks ts hP
  have hgeom := config_geometry hH hk
  have hc' : count ≤ 29 := by rcases hc with rfl|rfl|rfl <;> decide
  have hticks := headTicks_OK H k count hk hc
  have hlen : 0 < c.k := hgeom.2.1
  obtain ⟨hfa,hf⟩ := fastCheck_sound hfast
  have hf' : ∀ i ≤ c.H, SpectralChen.Lanes.lane c.fast i ≤ SpectralChen.Lanes.E := hf
  have hfa' : c.fastValid := hfa
  have hval := liftTicks_val ts hP
  have hs := liftTicks_second ts hP
  have hn : (s.map Prod.fst).Nodup :=
    List.Nodup.of_map Subtype.val (hval.symm ▸ headTicks_nodup k count hc')
  have hvs : ∀ a∈s,a.1.val=a.2.prime := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    rfl
  have hok := schedule_of_ticks c hlen (∅ : Finset (I Z)) s hn
    (fun p hp => notMem_empty _) hvs (by simpa [s,hs,modeList] using hticks)
  have hgate : ∀ t∈s.map Prod.snd,t.gate ≤ 1000000 := by rw [hs]; exact headTicks_gates k count hk hc'
  have hfinal := packed_replay_valid c hgeom hf' hfa' (r Z) (r_pos Z) symbol hv hcard ∅ s hok hgate
    c.packedInitial (packed_initial_valid c hgeom hf' hfa' (r Z) (r_pos Z) symbol hv hcard)
    (by simpa [headChecked,Config.packedProfile,s,hs] using hcheck)
  have hA : endSet ∅ s=actualHead Z k count := by
    ext p
    rw [endSet_mem]
    simp only [actualHead,notMem_empty,false_or,mem_filter,mem_univ,true_and]
    rw [←hval]
    constructor
    · intro hp
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    · intro hp
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
      exact (Subtype.ext he : q=p) ▸ hq
  rw [hA] at hfinal
  change (c.packedReplay 0 (s.map Prod.snd) c.packedInitial).2.Valid _ _ _ _ _ _ _ _ _ at hfinal
  rw [hs] at hfinal
  simpa [c,ts,headPacked,headChecked,BlockGrid.Valid,BlockGrid.read,PackedGrid.Valid,PackedGrid.read,
    Config.packedProfile,config_height hk,config_center,
    show (config H k).H=H*k/2 from rfl,show (config H k).k=k from rfl] using hfinal

end
end Second.Flow.Compact
