import Second.Early.ProfileSound
import Second.Rows.ActualDensity

/-! A checked list of prime coordinates acts on every physical low-prime
state. A source gate pays the product of all coordinates already visited. -/
noncomputable section
namespace Second.Early

open Second.Flow
open Second.Rows.ActualDensity
open SpectralChen.Resolvent.Finite (prec lower log_bound expUnit)
open Finset Real
open scoped Classical

def TickListOK (c : Config) : ℕ → ℕ → List Tick → Prop
  | _, _, [] => True
  | n, P, t::ts => t.valid c.k ∧
      (n+1 ≤ c.limit → P*t.prime*prec ≤ lower t.gate c.k) ∧
      TickListOK c (n+1) (P*t.prime) ts

theorem modeList_prod_insert {Z : ℝ} (A : Finset (I Z)) (p : I Z) (hp : p ∉ A) :
    (modeList (insert p A)).prod = (modeList A).prod*p.val := by
  unfold modeList
  rw [prod_map_toList,prod_map_toList,prod_insert hp]
  exact Nat.mul_comm _ _

theorem modeList_prod_pos {Z : ℝ} (A : Finset (I Z)) : 0 < (modeList A).prod := by
  apply SpectralChen.Resolvent.list_primes_pos
  intro p hp
  obtain ⟨q,hq,rfl⟩ := modeList_mem hp
  exact (lowPrime_spec q.property).1

/-- Read every log shift and prefix source gate from a rational
exponential enclosure. -/
theorem schedule_of_ticks (c : Config) {Z : ℝ} (hk : 0 < c.k)
    (A : Finset (I Z)) (s : List (I Z × Tick))
    (hn : (s.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ s.map Prod.fst,p ∉ A)
    (hval : ∀ a ∈ s,a.1.val = a.2.prime)
    (hcheck : TickListOK c A.card (modeList A).prod (s.map Prod.snd)) :
    ScheduleOK c (r Z) A s := by
  induction s generalizing A with
  | nil => trivial
  | cons a s ih =>
    obtain ⟨p,t⟩ := a
    have hp : p ∉ A := hdisj p (by simp)
    have hpt := hval (p,t) (by simp)
    obtain ⟨ht,hgate,hrest⟩ := hcheck
    have he := modeList_prod_insert A p hp
    rw [hpt] at he
    refine ⟨hp,ht,?_,?_,?_⟩
    · unfold r; rw [show p.val = t.prime from hpt]
    · intro h
      have hpos := modeList_prod_pos (insert p A)
      rw [cost_log]
      apply log_bound hpos hk
      rw [he]
      exact hgate h
    · have hdn : (s.map Prod.fst).Nodup := (List.nodup_cons.mp hn).2
      have hd : ∀ q ∈ s.map Prod.fst,q ∉ insert p A := by
        intro q hq
        have hA := hdisj q (by simp [hq])
        have hn' : p ∉ s.map Prod.fst := by
          exact (List.nodup_cons.mp hn).1
        have hne : q ≠ p := fun h => hn' (h ▸ hq)
        simp [hne,hA]
      apply ih (insert p A) hdn hd (fun a ha => hval a (List.mem_cons_of_mem _ ha))
      rw [card_insert_of_notMem hp,he]
      exact hrest

/-- The finite state type depends only on the true cutoff and therefore
admits the checked prime list as its complete activation order. -/
def liftTicks {Z : ℝ} (ts : List Tick)
    (hP : ∀ t ∈ ts,t.prime ∈ lowPrimes Z) : List (I Z × Tick) :=
  ts.attach.map (fun t => (⟨t.val.prime,hP t.val t.property⟩,t.val))

theorem liftTicks_second {Z : ℝ} (ts : List Tick) (hP : ∀ t ∈ ts,t.prime ∈ lowPrimes Z) :
    (liftTicks ts hP).map Prod.snd = ts := by
  simp [liftTicks,List.map_map]

theorem liftTicks_val {Z : ℝ} (ts : List Tick) (hP : ∀ t ∈ ts,t.prime ∈ lowPrimes Z) :
    ((liftTicks ts hP).map Prod.fst).map Subtype.val = ts.map Tick.prime := by
  simp [liftTicks,List.map_map,Function.comp_def]

theorem endSet_mem (Z : ℝ) (A : Finset (I Z)) (s : List (I Z × Tick)) (p : I Z) :
    p ∈ endSet A s ↔ p ∈ A ∨ p ∈ s.map Prod.fst := by
  induction s generalizing A with
  | nil => simp [endSet]
  | cons a s ih =>
    rw [endSet,ih]
    simp only [mem_insert,List.map_cons,List.mem_cons]
    tauto

theorem actual_profile_valid (c : Config) (Z : ℝ) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅)
    (hc : (Fintype.card (I Z):ℝ) ≤ exp 460)
    (hk : 0 < c.k) (hfast : c.fastValid)
    (ts : List Tick) (hP : ∀ t ∈ ts,t.prime ∈ lowPrimes Z)
    (hn : (ts.map Tick.prime).Nodup)
    (hall : ∀ p ∈ lowPrimes Z,p ∈ ts.map Tick.prime)
    (hcheck : TickListOK c 0 1 ts) :
    (c.profile ts).Valid (r Z) c.realH (50/193) c.realCenter 10000000
      (compactC (r Z) symbol) (fun _ => 1) c.k := by
  let s := liftTicks ts hP
  have hs := liftTicks_second ts hP
  have hval := liftTicks_val ts hP
  have hn' : (s.map Prod.fst).Nodup := by
    exact List.Nodup.of_map Subtype.val (hval.symm ▸ hn)
  have hvals : ∀ a ∈ s,a.1.val = a.2.prime := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    rfl
  have hok := schedule_of_ticks c hk (∅ : Finset (I Z)) s hn'
    (fun p hp => notMem_empty _) hvals (by simpa [s,hs,modeList] using hcheck)
  have hfull : endSet ∅ s = univ := by
    ext p
    rw [endSet_mem]
    simp only [notMem_empty,false_or,mem_univ,iff_true]
    have hp : p.val ∈ (s.map Prod.fst).map Subtype.val := by
      rw [hval]
      exact hall p.val p.property
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
    exact (Subtype.ext he : q=p) ▸ hq
  have h := profile_valid c (r Z) (r_pos Z) symbol hv hc hk hfast s hok hfull
  change (c.profile (s.map Prod.snd)).Valid _ _ _ _ _ _ _ _ at h
  rw [hs] at h
  exact h

theorem fast_from_tables (c : Config)
    (hh : SpectralChen.Resolvent.Finite.Tables c.k (c.H+1) c.fast
      (SpectralChen.Lanes.slow c.k (c.H+1))) : c.fastValid := by
  intro i hi
  obtain ⟨k,a,hk,ht⟩ := hh.main
  rw [hk,Nat.cast_mul,Nat.cast_ofNat,
      show -(i:ℝ)/(2*(k:ℝ)) = -(i*(1/(k:ℝ)))/2 by ring]
  exact ht.half (by omega)

end Second.Early



