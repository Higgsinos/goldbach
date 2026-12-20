import Second.Early.LowSets03
import Second.Early.FortySchedule
import Second.Early.FastChecks

/-! Actual prime lists for the twenty-one through forty-two cells. The
same strictly positive primitive channel is used at every cutoff. -/
noncomputable section
namespace Second.Early
open Second.Flow SpectralChen.Lanes Second.Rows.ActualDensity
open Finset Real
open scoped Classical

theorem ticks03_counts :
    groups03.all (fun g => g.rows.all (fun q => decide (count03 q.Z=g.count)))=true := by
  decide +kernel

theorem actual_set03 {g : Group03} {q : Row03} (hg : g ∈ groups03) (hr : q ∈ g.rows) :
    lowPrimes ((q.Z:ℝ)/16)=((ticks03.take g.count).map Tick.prime).toFinset := by
  have hh := geometry03 hg hr
  obtain ⟨_,_,_,_,_,_,_,_,_,hlo,hhi⟩ := hh
  have hcount : count03 q.Z=g.count := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp ticks03_counts) g hg)) q hr)
  rw [low03_complete hlo hhi,hcount]

theorem g03_count {g : Group03} (hg : g ∈ groups03) : g.count ≤ 20 := by
  have h : groups03.all (fun g => decide (g.count ≤ 20))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) g hg)

theorem g03_height {g : Group03} (hg : g ∈ groups03) : g.H ≤ 1360 := by
  have h : groups03.all (fun g => decide (g.H ≤ 1360))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) g hg)

theorem lowPrimes_mono {Z W : ℝ} (h : Z ≤ W) : lowPrimes Z ⊆ lowPrimes W := by
  intro p hp
  obtain ⟨hpr,hthree,hle⟩ := lowPrime_spec hp
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
    ((log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp (hle.trans h)))),hpr,hthree⟩

theorem vacant03 {z : ℕ} (hz : z ≤ 69) : (0.16:ℝ) ≤ vacant (r ((z:ℝ)/16)) ∅ := by
  have h := forty_vacant_second
  rw [show (552:ℝ)/128=69/16 by ring] at h
  rw [vacant_lowPrimes] at h ⊢
  apply h.trans
  apply prod_le_prod_of_subset_of_le_one₀
  · apply lowPrimes_mono
    have hz' : (z:ℝ) ≤ 69 := by exact_mod_cast hz
    linarith
  · intro p hp
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast (lowPrime_spec hp).2.1
    exact div_nonneg (by linarith) (by linarith)
  · intro p hp hn
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast (lowPrime_spec hp).2.1
    exact (div_le_one (by linarith)).mpr (by linarith)

theorem card03 {g : Group03} {q : Row03} (hg : g ∈ groups03) (hr : q ∈ g.rows) :
    (Fintype.card (I ((q.Z:ℝ)/16)):ℝ) ≤ exp 460 := by
  have h := actual_set03 hg hr
  have hc : Fintype.card (I ((q.Z:ℝ)/16)) ≤ 20 := by
    rw [show Fintype.card (I ((q.Z:ℝ)/16))=(lowPrimes ((q.Z:ℝ)/16)).card by simp [I],h]
    have hh := List.toFinset_card_le ((ticks03.take g.count).map Tick.prime)
    simp only [List.length_map,List.length_take] at hh
    exact hh.trans ((min_le_left _ _).trans (g03_count hg))
  have hc' : (Fintype.card (I ((q.Z:ℝ)/16)):ℝ) ≤ 20 := by exact_mod_cast hc
  linarith only [hc',add_one_le_exp (460:ℝ)]

theorem ticks03_nodup {g : Group03} (hg : g ∈ groups03) :
    ((ticks03.take g.count).map Tick.prime).Nodup := by
  have h : (ticks03.map Tick.prime).Nodup := by decide +kernel
  rw [List.map_take]
  exact h.take

theorem tickListOK_take (c : Config) (n P k : ℕ) (ts : List Tick)
    (h : TickListOK c n P ts) : TickListOK c n P (ts.take k) := by
  induction ts generalizing n P k with
  | nil => simp [TickListOK]
  | cons t ts ih =>
    cases k with
    | zero => trivial
    | succ k =>
      obtain ⟨ht,hg,hs⟩ := h
      exact ⟨ht,hg,ih (n+1) (P*t.prime) k hs⟩

theorem tickListOK_congr (c d : Config) (hk : c.k=d.k) (hl : c.limit=d.limit)
    (n P : ℕ) (ts : List Tick) : TickListOK c n P ts ↔ TickListOK d n P ts := by
  induction ts generalizing n P with
  | nil => rfl
  | cons t ts ih =>
    simp only [TickListOK,hk,hl,ih]

theorem schedule03_check {g : Group03} (hg : g ∈ groups03) (mark : Bool) :
    TickListOK (config03Literal g.H mark) 0 1 (ticks03.take g.count) := by
  have h : TickListOK (config03Literal 1360 false) 0 1 (ticks03.take 20) := by decide +kernel
  have hh := tickListOK_take _ 0 1 g.count _ h
  rw [List.take_take,min_eq_left (g03_count hg)] at hh
  exact (tickListOK_congr (config03Literal g.H mark) (config03Literal 1360 false) rfl rfl 0 1 _).mpr hh

theorem tick_gate03 {g : Group03} : ∀ t ∈ ticks03.take g.count,t.gate ≤ 1000000 := by
  intro t ht
  have h : ticks03.all (fun t => decide (t.gate ≤ 1000000))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) t (List.mem_of_mem_take ht))

theorem config03_geometry {g : Group03} (hg : g ∈ groups03) (mark : Bool) :
    (config03Literal g.H mark).geometryOK := by
  have h := g03_height hg
  unfold Config.geometryOK config03Literal config03
  cases mark <;> simp <;> omega

theorem packed03_valid {g : Group03} {q : Row03} (hg : g ∈ groups03) (hr : q ∈ g.rows)
    (mark symbol : Bool)
    (hcheck : ((config03Literal g.H mark).packedProfile (ticks03.take g.count)).1=true) :
    let Z : ℝ := (q.Z:ℝ)/16
    let c := config03Literal g.H mark
    let ts := ticks03.take g.count
    (c.packedProfile ts).2.Valid (c.H+1) (r Z) c.realH (50/193) c.realCenter 10000000
      (compactC (r Z) symbol) (fun _=>1) c.k := by
  dsimp only
  obtain ⟨hfast,hf⟩ := config03_literal_valid (g03_height hg) mark fast64_checked
  have hset := actual_set03 hg hr
  have hp : ∀ t ∈ ticks03.take g.count,t.prime ∈ lowPrimes ((q.Z:ℝ)/16) := by
    intro t ht
    rw [hset,List.mem_toFinset]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hall : ∀ p ∈ lowPrimes ((q.Z:ℝ)/16),p ∈ (ticks03.take g.count).map Tick.prime := by
    intro p hp
    simpa [hset] using hp
  have hh := geometry03 hg hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hhi⟩ := hh
  exact packed_actual_valid _ _ symbol (config03_geometry hg mark) hf hfast
    ((by norm_num : (1/1000:ℝ) ≤ 0.16).trans (vacant03 hhi)) (card03 hg hr) _ hp
      (ticks03_nodup hg) hall (schedule03_check hg mark) (tick_gate03) hcheck

end Second.Early


