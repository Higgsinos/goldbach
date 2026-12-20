import Second.Early.LowSets
import Second.Early.PackedActual
import Second.Early.FastChecks
import Second.Early.GeometryTable

/-! Actual coordinate order on each forty-two through fifty-six cell.
The rounded clock source gates are checked on the full prime list. -/
noncomputable section
namespace Second.Early
open Second.Flow SpectralChen.Lanes Second.Rows.ActualDensity
open Finset Real
open scoped Classical

instance (t : Tick) (k : ℕ) : Decidable (t.valid k) := by
  unfold Tick.valid
  infer_instance

def tickListDecidable (c : Config) (n P : ℕ) (ts : List Tick) : Decidable (TickListOK c n P ts) := by
  induction ts generalizing n P with
  | nil => change Decidable True; exact isTrue trivial
  | cons t ts ih =>
    change Decidable (t.valid c.k ∧
      (n+1 ≤ c.limit → P*t.prime*SpectralChen.Resolvent.Finite.prec ≤ SpectralChen.Resolvent.Finite.lower t.gate c.k) ∧
      TickListOK c (n+1) (P*t.prime) ts)
    letI := ih (n+1) (P*t.prime)
    infer_instance

instance (c : Config) (n P : ℕ) (ts : List Tick) : Decidable (TickListOK c n P ts) :=
  tickListDecidable c n P ts

theorem forty_actual_set {g : Group45} {q : Row45} (hg : g ∈ groups45) (hr : q ∈ g.rows) :
    lowPrimes ((q.Z:ℝ)/128)=((ticks45.take g.count).map Tick.prime).toFinset := by
  have hh := geometry45 hg hr
  obtain ⟨_,_,_,_,_,_,_,_,hZ,_,_⟩ := hh
  rcases hZ with ⟨hZ,hc⟩|⟨hZ,hc⟩|⟨hZ,hc⟩
  · rw [hZ,hc]
    exact low45_first
  · rw [hZ,hc]
    exact low45_second
  · rw [hZ,hc]
    exact low45_third

theorem forty_counts {g : Group45} {q : Row45} (hg : g ∈ groups45) (hr : q ∈ g.rows) :
    g.count=15 ∨ g.count=20 ∨ g.count=30 := by
  have hh := geometry45 hg hr
  obtain ⟨_,_,_,_,_,_,_,_,hZ,_,_⟩ := hh
  tauto

theorem forty_vacant_first : (0.18:ℝ) ≤ vacant (r (520/128)) ∅ := by
  rw [vacant_lowPrimes,low45_first]
  change (0.18:ℝ) ≤ ∏ p ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53}:Finset ℕ),
    ((p:ℝ)-2)/((p:ℝ)-1)
  norm_num [Finset.prod_insert]

theorem forty_vacant_second : (0.16:ℝ) ≤ vacant (r (552/128)) ∅ := by
  rw [vacant_lowPrimes,low45_second]
  change (0.16:ℝ) ≤ ∏ p ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}:Finset ℕ),
    ((p:ℝ)-2)/((p:ℝ)-1)
  norm_num [Finset.prod_insert]

theorem forty_vacant_third : (0.15:ℝ) ≤ vacant (r (624/128)) ∅ := by
  rw [vacant_lowPrimes,low45_third]
  change (0.15:ℝ) ≤ ∏ p ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
    79,83,89,97,101,103,107,109,113,127}:Finset ℕ),((p:ℝ)-2)/((p:ℝ)-1)
  norm_num [Finset.prod_insert]

theorem forty_vacant {g : Group45} {q : Row45} (hg : g ∈ groups45) (hr : q ∈ g.rows) :
    (0.15:ℝ) ≤ vacant (r ((q.Z:ℝ)/128)) ∅ := by
  have hh := geometry45 hg hr
  obtain ⟨_,_,_,_,_,_,_,_,hZ,_,_⟩ := hh
  rcases hZ with ⟨hZ,_⟩|⟨hZ,_⟩|⟨hZ,_⟩
  · rw [hZ]
    exact (by norm_num : (0.15:ℝ) ≤ 0.18).trans forty_vacant_first
  · rw [hZ]
    exact (by norm_num : (0.15:ℝ) ≤ 0.16).trans forty_vacant_second
  · rw [hZ]
    exact forty_vacant_third

theorem forty_card {g : Group45} {q : Row45} (hg : g ∈ groups45) (hr : q ∈ g.rows) :
    (Fintype.card (I ((q.Z:ℝ)/128)):ℝ) ≤ exp 460 := by
  have h := forty_actual_set hg hr
  have hc : Fintype.card (I ((q.Z:ℝ)/128)) ≤ 30 := by
    rw [show Fintype.card (I ((q.Z:ℝ)/128))=(lowPrimes ((q.Z:ℝ)/128)).card by simp [I],h]
    rcases forty_counts hg hr with hh|hh|hh <;> rw [hh] <;> decide +kernel
  have hc' : (Fintype.card (I ((q.Z:ℝ)/128)):ℝ) ≤ 30 := by exact_mod_cast hc
  linarith only [hc',add_one_le_exp (460:ℝ)]

theorem forty_ticks_nodup {g : Group45} {q : Row45} (hg : g ∈ groups45) (hr : q ∈ g.rows) :
    ((ticks45.take g.count).map Tick.prime).Nodup := by
  rcases forty_counts hg hr with h|h|h <;> rw [h] <;> decide +kernel

theorem forty_tick_gate {g : Group45} {q : Row45} (hg : g ∈ groups45) (hr : q ∈ g.rows) :
    ∀ t ∈ ticks45.take g.count,t.gate ≤ 1000000 := by
  intro t ht
  have h : ticks45.all (fun t => decide (t.gate ≤ 1000000))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) t ((List.mem_of_mem_take ht)))

theorem forty_schedule_check (H : ℕ) (mark : Bool) {g : Group45} {q : Row45}
    (hg : g ∈ groups45) (hr : q ∈ g.rows) :
    TickListOK (config45Literal H mark) 0 1 (ticks45.take g.count) := by
  rcases forty_counts hg hr with h|h|h
  · rw [h]; change TickListOK (config45Literal 56 false) 0 1 (ticks45.take 15); decide +kernel
  · rw [h]; change TickListOK (config45Literal 56 false) 0 1 (ticks45.take 20); decide +kernel
  · rw [h]; change TickListOK (config45Literal 56 false) 0 1 (ticks45.take 30); decide +kernel

theorem forty_config_geometry {g : Group45} (hg : g ∈ groups45) (mark : Bool) :
    (config45Literal g.H mark).geometryOK := by
  have h : groups45.all (fun g => decide (g.H ≤ 56))=true := by decide +kernel
  have hh := of_decide_eq_true ((List.all_eq_true.mp h) g hg)
  unfold Config.geometryOK config45Literal config45
  cases mark <;> simp <;> omega

theorem forty_packed_valid {g : Group45} {q : Row45} (hg : g ∈ groups45) (hr : q ∈ g.rows)
    (mark symbol : Bool) (ht : testPower 897 1117449839007427529 fast32Literal=true)
    (hcheck : ((config45Literal g.H mark).packedProfile (ticks45.take g.count)).1=true) :
    let Z : ℝ := (q.Z:ℝ)/128
    let c := config45Literal g.H mark
    let ts := ticks45.take g.count
    (c.packedProfile ts).2.Valid (c.H+1) (r Z) c.realH (50/193) c.realCenter 10000000
      (compactC (r Z) symbol) (fun _=>1) c.k := by
  dsimp only
  have h : groups45.all (fun g => decide (g.H ≤ 56))=true := by decide +kernel
  have hh := of_decide_eq_true ((List.all_eq_true.mp h) g hg)
  have hlo : g.H*16 ≤ 896 := by omega
  obtain ⟨hfast,hf⟩ := config45_literal_valid hlo mark ht
  have hset := forty_actual_set hg hr
  have hp : ∀ t ∈ ticks45.take g.count,t.prime ∈ lowPrimes ((q.Z:ℝ)/128) := by
    intro t ht
    rw [hset,List.mem_toFinset]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hall : ∀ p ∈ lowPrimes ((q.Z:ℝ)/128),p ∈ (ticks45.take g.count).map Tick.prime := by
    intro p hp
    simpa [hset] using hp
  exact packed_actual_valid _ _ symbol (forty_config_geometry hg mark) hf hfast
    ((by norm_num : (1/1000:ℝ) ≤ 0.15).trans (forty_vacant hg hr)) (forty_card hg hr) _ hp
      (forty_ticks_nodup hg hr) hall (forty_schedule_check _ _ hg hr) (forty_tick_gate hg hr) hcheck

theorem forty_packed_valid_checked {g : Group45} {q : Row45} (hg : g ∈ groups45) (hr : q ∈ g.rows)
    (mark symbol : Bool)
    (hcheck : ((config45Literal g.H mark).packedProfile (ticks45.take g.count)).1=true) :
    let Z : ℝ := (q.Z:ℝ)/128
    let c := config45Literal g.H mark
    let ts := ticks45.take g.count
    (c.packedProfile ts).2.Valid (c.H+1) (r Z) c.realH (50/193) c.realCenter 10000000
      (compactC (r Z) symbol) (fun _=>1) c.k :=
  forty_packed_valid hg hr mark symbol fast32_checked hcheck

end Second.Early


