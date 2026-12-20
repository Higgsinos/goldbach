import Second.Early.FortySchedule
import Second.Early.MarkPrice
import Second.Early.FastChecks

/-! The actual short-cell geometry, principal reading and marked
prime-power prices for the forty-two through fifty-six cells. -/
noncomputable section
namespace Second.Early
open Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open Real Finset
open scoped Classical

theorem forty_parameters {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hl : (row.lo:ℝ)/128 ≤ log N)
    (hu : log N < (row.hi:ℝ)/128) :
    let Z : ℝ := (row.Z:ℝ)/128
    let Y : ℝ := (row.Y:ℝ)/128
    let b : ℝ := (row.hi:ℝ)/128
    0 ≤ Z ∧ Z ≤ Y ∧ 14 ≤ b ∧ b ≤ Z+3*Y ∧ b ≤ 19*Z ∧
      42 ≤ log N ∧ log N ≤ 56 ∧ Z ≤ log N/10 ∧ log N ≤ g.H ∧
      (row.lo/8) ≤ g.H*16 := by
  obtain ⟨hlo,hhi,hlt,hHor,hzy,hcut,hsize,hz,hc,hclock,_⟩ := geometry45 hg hr
  have hlo' : (5411:ℝ) ≤ row.lo := by exact_mod_cast hlo
  have hhi' : (row.hi:ℝ) ≤ 7168 := by exact_mod_cast hhi
  have hh : (row.hi:ℝ) ≤ 128*g.H := by exact_mod_cast hHor
  have hzy' : (row.Z:ℝ) ≤ row.Y := by exact_mod_cast hzy
  have hcut' : (row.hi:ℝ) ≤ row.Z+3*row.Y := by exact_mod_cast hcut
  have hsize' : (row.hi:ℝ) ≤ 19*row.Z := by exact_mod_cast hsize
  have hz' : (10:ℝ)*row.Z ≤ row.lo := by exact_mod_cast hz
  constructor
  · positivity
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by simpa [Nat.mul_comm] using hclock⟩

theorem forty_Nlarge {N : ℕ} (hN : 0 < N) (hL : 42 ≤ log N) : (16:ℝ) ≤ N := by
  by_contra! h
  have hh := log_le_sub_one_of_pos (by exact_mod_cast hN : (0:ℝ) < N)
  linarith

def actualCell45 (N : ℕ) (g : Group45) (row : Row45)
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128) : Cell N :=
  let hp := forty_parameters hg hr hl hu
  shortCell N ((row.Z:ℝ)/128) ((row.Y:ℝ)/128) ((row.hi:ℝ)/128) hN
    hp.2.2.1 hp.1 hp.2.1 hu.le hp.2.2.2.1 hp.2.2.2.2.1

theorem forty_plain_cell_lower (G : GRH) {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128)
    (hcheck : ((config45Literal g.H false).packedProfile (ticks45.take g.count)).1=true) :
    let c := actualCell45 N g row hg hr hN hl hu
    let cfg := config45Literal g.H false
    let ts := ticks45.take g.count
    1-(16/1000000000000:ℝ)-priceAt cfg ts true (row.lo/8) ≤ c.starAverage c.FF := by
  dsimp only
  let Z : ℝ := (row.Z:ℝ)/128
  let cfg := config45Literal g.H false
  let ts := ticks45.take g.count
  obtain ⟨_,_,_,_,_,hL,hL',hz,hH,hclock⟩ := forty_parameters hg hr hl hu
  have hbox := forty_packed_valid hg hr false false fast32_checked hcheck
  have hv : (1/1000:ℝ) ≤ vacant (r Z) ∅ := (by norm_num : (1/1000:ℝ) ≤ 0.15).trans (forty_vacant hg hr)
  have hheight : ((row.lo/8:ℕ):ℝ)/cfg.k ≤ log N/2 := by
    have hh : ((row.lo/8:ℕ):ℝ) ≤ (row.lo:ℝ)/8 := Nat.cast_div_le
    change ((row.lo/8:ℕ):ℝ)/32 ≤ log N/2
    linarith
  have h := forty_star_plain_price G (N:=N) (Z:=Z) cfg ts (by change 0 < (32:ℕ); decide) (by norm_num [cfg,config45Literal,config45,Config.realCenter]) he
    (forty_Nlarge hN hL) hL hL' hz
    (by unfold Config.realH cfg config45Literal config45; push_cast; linarith)
    hv (forty_card hg hr) (active_ge_vacant N Z) hcheck hbox
    (i:=row.lo/8) hclock hheight
  rw [starProgression_one] at h
  exact h

theorem forty_mark_cell_upper (G : GRH) {N q a : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128)
    (hq : q.Prime) (ha : 1 ≤ a) (hlarge : 59 ≤ q) (hqN : ¬q ∣ N)
    (hqZ : (row.Z:ℝ)/128 < log q)
    (hcheck : ((config45Literal g.H true).packedProfile (ticks45.take g.count)).1=true)
    {i : ℕ} (hi : i ≤ row.lo/8) (hheight : log (q^a:ℕ)+(i:ℝ)/32 ≤ log N/2) :
    let c := actualCell45 N g row hg hr hN hl hu
    let cfg := config45Literal g.H true
    let ts := ticks45.take g.count
    c.starNormProgression c.VV (q^a) ≤ (1+priceAt cfg ts false i+eh 16384*((3/2)*log N)/(vacant (r ((row.Z:ℝ)/128)) ∅))/
        (q^a).totient := by
  dsimp only
  let Z : ℝ := (row.Z:ℝ)/128
  let cfg := config45Literal g.H true
  let ts := ticks45.take g.count
  obtain ⟨_,_,_,_,_,hL,hL',hz,hH,hclock⟩ := forty_parameters hg hr hl hu
  have hbox := forty_packed_valid hg hr true true fast32_checked hcheck
  have hv : (1/1000:ℝ) ≤ vacant (r Z) ∅ := (by norm_num : (1/1000:ℝ) ≤ 0.15).trans (forty_vacant hg hr)
  have h := forty_star_mark_price G (N:=N) (Z:=Z) cfg ts (by change 0 < (32:ℕ); decide) (by norm_num [cfg,config45Literal,config45,Config.realCenter]) he
    (forty_Nlarge hN hL) hL hL' hq ha hqZ hqN hlarge hz
    (by unfold Config.realH cfg config45Literal config45; push_cast; linarith)
    hv (forty_card hg hr) (active_ge_vacant N Z) hcheck hbox
    (i:=i) (hi.trans hclock) hheight
  exact h

end Second.Early



