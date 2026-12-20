import Second.Early.Schedule03
import Second.Early.MicroMarkPrice

/-! Actual cells on the sixty-fourth logarithm clock, with their
principal and marked primitive readings. -/
noncomputable section
namespace Second.Early
open Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open Real Finset
open scoped Classical

theorem micro_parameters {N : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hl : (row.lo:ℝ)/400 ≤ log N)
    (hu : log N < (row.hi:ℝ)/400) :
    let Z : ℝ := (row.Z:ℝ)/16
    let Y : ℝ := (row.Y:ℝ)/16
    let b : ℝ := (row.hi:ℝ)/400
    0 ≤ Z ∧ Z ≤ Y ∧ 14 ≤ b ∧ b ≤ Z+3*Y ∧ b ≤ 19*Z ∧
      21 ≤ log N ∧ log N ≤ 43 ∧ exp Z ≤ 240 ∧ log N ≤ (g.H:ℝ)/32 ∧ row.lo*2/25 ≤ g.H := by
  obtain ⟨hlo,hhi,hlt,hHor,hzy,hcut,hsize,hclock,_,_,hzmax⟩ := geometry03 hg hr
  have hlo' : (8400:ℝ) ≤ row.lo := by exact_mod_cast hlo
  have hhi' : (row.hi:ℝ) ≤ 16950 := by exact_mod_cast hhi
  have hh : (2:ℝ)*row.hi ≤ 25*g.H := by exact_mod_cast hHor
  have hzy' : (row.Z:ℝ) ≤ row.Y := by exact_mod_cast hzy
  have hcut' : (row.hi:ℝ) ≤ 25*(row.Z+3*row.Y) := by exact_mod_cast hcut
  have hsize' : (row.hi:ℝ) ≤ 475*row.Z := by exact_mod_cast hsize
  have hZ' : (row.Z:ℝ) ≤ 69 := by exact_mod_cast hzmax
  have hup : exp ((row.Z:ℝ)/16) ≤ 240 := by
    have h : (69:ℝ)/16 < log 79 := by
      have hh := SpectralChen.Intervals.Rows.Quadratic.Mark.log_lower (by norm_num : (0:ℝ) < 79) 202
      norm_num at hh ⊢
      linarith
    have h' := (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 79)).mp h
    exact ((exp_le_exp.mpr (by linarith)).trans h'.le).trans (by norm_num)
  exact ⟨by positivity,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
    hup,by linarith,hclock⟩

theorem micro_Nlarge {N : ℕ} (hN : 0 < N) (hL : 21 ≤ log N) : (16:ℝ) ≤ N := by
  by_contra! h
  have hh := log_le_sub_one_of_pos (by exact_mod_cast hN : (0:ℝ) < N)
  linarith

def actualCell03 (N : ℕ) (g : Group03) (row : Row03)
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400) : Cell N :=
  let hp := micro_parameters hg hr hl hu
  shortCell N ((row.Z:ℝ)/16) ((row.Y:ℝ)/16) ((row.hi:ℝ)/400) hN
    hp.2.2.1 hp.1 hp.2.1 hu.le hp.2.2.2.1 hp.2.2.2.2.1

theorem micro_plain_cell_lower (G : GRH) {N : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    (hcheck : ((config03Literal g.H false).packedProfile (ticks03.take g.count)).1=true) :
    let c := actualCell03 N g row hg hr hN hl hu
    let cfg := config03Literal g.H false
    let ts := ticks03.take g.count
    1-(16/1000000000000:ℝ)-priceAt cfg ts true (row.lo*2/25) ≤ c.starAverage c.FF := by
  dsimp only
  let Z : ℝ := (row.Z:ℝ)/16
  let cfg := config03Literal g.H false
  let ts := ticks03.take g.count
  obtain ⟨_,_,_,_,_,hL,hL',hz,hH,hclock⟩ := micro_parameters hg hr hl hu
  have hbox := packed03_valid hg hr false false hcheck
  have hzmax : row.Z ≤ 69 := (geometry03 hg hr).2.2.2.2.2.2.2.2.2.2
  have hv : (1/1000:ℝ) ≤ vacant (r Z) ∅ := (by norm_num : (1/1000:ℝ) ≤ 0.16).trans (vacant03 hzmax)
  have hheight : ((row.lo*2/25:ℕ):ℝ)/cfg.k ≤ log N/2 := by
    have hh : ((row.lo*2/25:ℕ):ℝ) ≤ (row.lo:ℝ)*2/25 := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_div_le (m:=row.lo*2) (n:=25) (α:=ℝ))
    change ((row.lo*2/25:ℕ):ℝ)/64 ≤ log N/2
    linarith
  have h := micro_star_plain_price G (N:=N) (Z:=Z) cfg ts (by change 0 < (64:ℕ); decide)
    (by norm_num [cfg,config03Literal,config03,Config.realCenter]) he
    (micro_Nlarge hN hL) hL hL' hz
    (by unfold Config.realH cfg config03Literal config03; push_cast; linarith)
    hv (card03 hg hr) (active_ge_vacant N Z) hcheck hbox
    (i:=row.lo*2/25) hclock hheight
  rw [starProgression_one] at h
  exact h

theorem micro_mark_cell_upper (G : GRH) {N q a : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    (hq : q.Prime) (ha : 1 ≤ a) (hlarge : 13 ≤ q) (hqN : ¬q ∣ N)
    (hqZ : (row.Z:ℝ)/16 < log q)
    (hcheck : ((config03Literal g.H true).packedProfile (ticks03.take g.count)).1=true)
    {i : ℕ} (hi : i ≤ row.lo*2/25) (hheight : log (q^a:ℕ)+(i:ℝ)/64 ≤ log N/2) :
    let c := actualCell03 N g row hg hr hN hl hu
    let cfg := config03Literal g.H true
    let ts := ticks03.take g.count
    c.starNormProgression c.VV (q^a) ≤ (1+priceAt cfg ts false i+eh 16384*((3/2)*log N)/(vacant (r ((row.Z:ℝ)/16)) ∅))/
        (q^a).totient := by
  dsimp only
  let Z : ℝ := (row.Z:ℝ)/16
  let cfg := config03Literal g.H true
  let ts := ticks03.take g.count
  obtain ⟨_,_,_,_,_,hL,hL',hz,hH,hclock⟩ := micro_parameters hg hr hl hu
  have hbox := packed03_valid hg hr true true hcheck
  have hzmax : row.Z ≤ 69 := (geometry03 hg hr).2.2.2.2.2.2.2.2.2.2
  have hv : (1/1000:ℝ) ≤ vacant (r Z) ∅ := (by norm_num : (1/1000:ℝ) ≤ 0.16).trans (vacant03 hzmax)
  have h := micro_star_mark_price G (N:=N) (Z:=Z) cfg ts (by change 0 < (64:ℕ); decide)
    (by norm_num [cfg,config03Literal,config03,Config.realCenter]) he
    (micro_Nlarge hN hL) hL hL' hq ha hqZ hqN hlarge hz
    (by unfold Config.realH cfg config03Literal config03; push_cast; linarith)
    hv (card03 hg hr) (active_ge_vacant N Z) hcheck hbox
    (i:=i) (hi.trans hclock) hheight
  exact h

end Second.Early

