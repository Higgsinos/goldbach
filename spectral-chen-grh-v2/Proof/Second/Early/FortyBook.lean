import Second.Early.FortyCell
import Second.Early.PackedMonotone
import Second.Rows.OddSquareTail
import SpectralChen.Prime.GlobalMarkExact

/-! Combining the actual marked modes on the full prime and prime-square
progressions. The independent reciprocal sums use the same monotone
price profile as the physical marked rows. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Flow SpectralChen.Lanes Second.Rows Second.Rows.ActualDensity
open SignedReflection.Targets
open scoped Classical

def packedMajor (g : PackedGrid) (n k : ℕ) (i : ℕ) : ℝ :=
  1+SpectralChen.Lanes.val (fetch (g.envelope n false) (k-i))

theorem packedMajor_mono {g : PackedGrid} {n k : ℕ} (hg : g.fit n) (hk : k < n) :
    Monotone (packedMajor g n k) := by
  have hx : ∀ i < n,lane g.up.total i < 2*lim := by
    intro i hi
    rw [Pack.total_read (Pack.fit_wide hg.1) hi]
    have h₀ := hg.1.1 i hi
    have h₁ := hg.1.2 i hi
    change lane g.up.c₀ i+lane g.up.c₁ i < 2*lim
    omega
  intro i j hij
  unfold packedMajor SpectralChen.Lanes.val
  rw [fetch_lane,fetch_lane]
  have h := envelopeLoop_antitone hx (Nat.sub_le_sub_left hij _) ((Nat.sub_le _ _).trans_lt hk)
  have h' : lane (g.envelope n false) (k-i) ≤ lane (g.envelope n false) (k-j) := by
    simpa [PackedGrid.envelope] using h
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast h') (by positivity))

theorem packedMajor_one (g : PackedGrid) (n k i : ℕ) : 1 ≤ packedMajor g n k i :=
  le_add_of_nonneg_right (val_nonneg _)

theorem packedMajor_eq_price (c : Config) (ts : List Tick) (k i : ℕ) :
    packedMajor (c.packedProfile ts).2 (c.H+1) k i = 1+priceAt c ts false (k-i) := by
  unfold packedMajor priceAt SpectralChen.Lanes.val
  rw [fetch_lane]
  rfl

theorem forty_book_geometry {g : Group45} {row : Row45} (hg : g ∈ groups45) (hr : row ∈ g.rows) :
    224 < row.Y/4 ∧ row.Y%4=0 ∧ 224 ≤ min 416 (row.lo/16) ∧
      53 ≤ row.lastPrime ∧
      (row.lastPrime=53 ∧ row.Z=520 ∨ row.lastPrime=73 ∧ row.Z=552 ∨ row.lastPrime=127 ∧ row.Z=624) := by
  have h : groups45.all (fun g => g.rows.all fun row => decide
      (224 < row.Y/4 ∧ row.Y%4=0 ∧ 224 ≤ min 416 (row.lo/16) ∧ 53 ≤ row.lastPrime ∧
        (row.lastPrime=53 ∧ row.Z=520 ∨ row.lastPrime=73 ∧ row.Z=552 ∨ row.lastPrime=127 ∧ row.Z=624)))=true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) g hg)) row hr)

theorem forty_lastPrime_lower {g : Group45} {row : Row45} (hg : g ∈ groups45) (hr : row ∈ g.rows) :
    (row.lastPrime:ℝ) ≤ exp ((row.Z:ℝ)/128) := by
  obtain ⟨_,_,_,_,h⟩ := forty_book_geometry hg hr
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 53)).mp
      (by have h := SpectralChen.Resolvent.Finite.log_bound (x:=53) (a:=520) (b:=128) (by decide) (by decide) (by decide +kernel)
          norm_num at h ⊢
          exact h)
  · rw [h₁,h₂]
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 73)).mp
      (by have h := SpectralChen.Resolvent.Finite.log_bound (x:=73) (a:=552) (b:=128) (by decide) (by decide) (by decide +kernel)
          norm_num at h ⊢
          exact h)
  · rw [h₁,h₂]
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 127)).mp
      (by have h := SpectralChen.Resolvent.Finite.log_bound (x:=127) (a:=624) (b:=128) (by decide) (by decide) (by decide +kernel)
          norm_num at h ⊢
          exact h)

theorem forty_mark_large {g : Group45} {row : Row45} (hg : g ∈ groups45) (hr : row ∈ g.rows)
    {q : ℕ} (hq : q.Prime) (hZ : (row.Z:ℝ)/128 < log q) : 59 ≤ q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hl := forty_lastPrime_lower hg hr
  have hlarge := (forty_book_geometry hg hr).2.2.2.1
  have hq' := hl.trans_lt ((lt_log_iff_exp_lt hq0).mp hZ)
  have hh : row.lastPrime < q := by exact_mod_cast hq'
  by_contra! hn
  have hmin : 54 ≤ q := by omega
  interval_cases q <;> norm_num at hq

theorem actual_ordinary45_bound (G : GRH) {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128)
    (hcheck : ((config45Literal g.H true).packedProfile (ticks45.take g.count)).1=true) :
    let c := actualCell45 N g row hg hr hN hl hu
    let cfg := config45Literal g.H true
    let ts := ticks45.take g.count
    let X := (cfg.packedProfile ts).2.envelope (cfg.H+1) false
    (∑ q ∈ activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤ (1+eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅))*units (Short.markedCost row.lastPrime X (row.lo/8) (row.Y/4)) := by
  dsimp only
  let c := actualCell45 N g row hg hr hN hl hu
  let cfg := config45Literal g.H true
  let ts := ticks45.take g.count
  let p := (cfg.packedProfile ts).2
  let k := row.lo/8
  let y := row.Y/4
  let X := p.envelope (cfg.H+1) false
  let W := packedMajor p (cfg.H+1) k
  let ε := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  have hE : 0 ≤ ε := by
    have hV := active_ge_vacant N c.Z
    have hv : 0 < vacant (r c.Z) ∅ := by rw [survival_factor N c.Z]; positivity [activeSurvival_pos N c.Z,virtualSurvival_pos N c.Z]
    unfold ε eh
    positivity
  obtain ⟨hy,hy4,_,hlast,_⟩ := forty_book_geometry hg hr
  have hk : k ≤ cfg.H := (forty_parameters hg hr hl hu).2.2.2.2.2.2.2.2.2
  have hyk : y ≤ k := (geometry45 hg hr).2.2.2.2.2.2.2.2.2.2
  have hY : c.Y=(y:ℝ)/32 := by
    change (row.Y:ℝ)/128=(y:ℝ)/32
    have he : row.Y/4*4=row.Y := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hy4)
    have he' : (y:ℝ)*4=row.Y := by exact_mod_cast he
    linarith
  have hZ : c.Z=(row.Z:ℝ)/128 := rfl
  have hfit := PackedGrid.fit_of_ok (packedReplay_final_ok cfg 0 ts cfg.packedInitial hcheck)
  have hm : Monotone W := packedMajor_mono hfit (Nat.lt_succ_of_le hk)
  have hw (j : ℕ) : W j=1+SpectralChen.Lanes.val (fetch X (k-j)) := rfl
  have hs (q : ℕ) (hq : q ∈ activeBand N c.Z c.Y) :
      q.Prime ∧ exp c.Z < (q:ℝ) ∧ (q:ℝ) ≤ exp ((y:ℝ)/32) := by
    obtain ⟨h₀,hY'⟩ := mem_filter.mp hq
    obtain ⟨_,hp,hn,hz'⟩ := mem_filter.mp h₀
    have hp0 : (0:ℝ) < q := by exact_mod_cast hp.pos
    refine ⟨hp,(lt_log_iff_exp_lt hp0).mp hz',?_⟩
    rw [←hY]
    exact (log_le_iff_le_exp hp0).mp hY'
  have hA := Short.ordinary_bound (W:=W) G (show 2 ≤ row.lastPrime by omega)
    (by rw [hZ]; exact forty_lastPrime_lower hg hr) hy hs hw hm
  have hpoint (q : ℕ) (hq : q ∈ activeBand N c.Z c.Y) :
      c.starNormProgression c.VV q ≤ (1+ε)*(W (shift 32 q)/((q:ℝ)-1)) := by
    obtain ⟨ha,hy'⟩ := mem_filter.mp hq
    obtain ⟨_,hpr,hNq,hz'⟩ := mem_filter.mp ha
    have hqshift : shift 32 q ≤ y := (shift_le (by decide) hpr.pos).mpr (hs q hq).2.2
    have hqk : shift 32 q ≤ k := hqshift.trans hyk
    have hi : k-shift 32 q ≤ k := Nat.sub_le _ _
    have hqheight : log (q^1:ℕ)+((k-shift 32 q:ℕ):ℝ)/32 ≤ log N/2 := by
      have hp := shift_time (by decide : 0 < 32) q
      have hh : (k:ℝ)/32 ≤ log N/2 := by
        have h := (Nat.cast_div_le (α:=ℝ) (m:=row.lo) (n:=8))
        change ((row.lo/8:ℕ):ℝ) ≤ (row.lo:ℝ)/8 at h
        linarith
      rw [pow_one,Nat.cast_sub hqk]
      linarith
    have hU := forty_mark_cell_upper (G:=G) (q:=q) (a:=1) hg hr hN he hl hu hpr (by decide)
      (forty_mark_large hg hr hpr (by simpa [hZ] using hz')) hNq (by simpa [hZ] using hz') hcheck hi hqheight
    rw [pow_one,Nat.totient_prime hpr] at hU
    have hqpos : (1:ℝ) < q := by exact_mod_cast hpr.one_lt
    rw [Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hU
    have hW : 1 ≤ W (shift 32 q) := packedMajor_one _ _ _ _
    have hmul := mul_nonneg hE (sub_nonneg.mpr hW)
    have h' : W (shift 32 q)+ε ≤ (1+ε)*W (shift 32 q) := by nlinarith only [hmul]
    have heW := packedMajor_eq_price cfg ts k (shift 32 q)
    change c.starNormProgression c.VV q ≤ (1+ε)*(W (shift 32 q)/((q:ℝ)-1))
    rw [←mul_div_assoc]
    have hU' : c.starNormProgression c.VV q ≤ (W (shift 32 q)+ε)/((q:ℝ)-1) := by
      rw [show W (shift 32 q)=1+priceAt cfg ts false (k-shift 32 q) from heW]
      exact hU
    exact hU'.trans (div_le_div_of_nonneg_right h' (by linarith))
  refine (sum_le_sum hpoint).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hA (by linarith)

theorem actual_square45_bound (G : GRH) {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128)
    (hcheck : ((config45Literal g.H true).packedProfile (ticks45.take g.count)).1=true)
    (A : ℕ→ℝ) (hA : ∀ q,0 ≤ A q ∧ A q ≤ 1) :
    let c := actualCell45 N g row hg hr hN hl hu
    let cfg := config45Literal g.H true
    let ts := ticks45.take g.count
    let X := (cfg.packedProfile ts).2.envelope (cfg.H+1) false
    let J := min 416 (row.lo/16)
    (∑ q ∈ (activePrimes N c.Z).filter (fun q : ℕ => log q ≤ (J:ℝ)/32),
        A q*c.starNormProgression c.VV (q^2)) ≤ (1+eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅))*units (Short.squaredCost row.lastPrime X (row.lo/8) J) := by
  dsimp only
  let c := actualCell45 N g row hg hr hN hl hu
  let cfg := config45Literal g.H true
  let ts := ticks45.take g.count
  let p := (cfg.packedProfile ts).2
  let k := row.lo/8
  let J := min 416 (row.lo/16)
  let F := (activePrimes N c.Z).filter (fun q : ℕ => log q ≤ (J:ℝ)/32)
  let X := p.envelope (cfg.H+1) false
  let W := packedMajor p (cfg.H+1) k
  let ε := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  have hE : 0 ≤ ε := by
    have hv : 0 < vacant (r c.Z) ∅ := by rw [survival_factor N c.Z]; positivity [activeSurvival_pos N c.Z,virtualSurvival_pos N c.Z]
    unfold ε eh
    positivity
  obtain ⟨_,_,hJ,hlast,_⟩ := forty_book_geometry hg hr
  have hJ' : J ≤ 416 := min_le_left _ _
  have hJk : 2*J ≤ k := by
    have hh : J ≤ k/2 := by unfold J k; rw [Nat.div_div_eq_div_mul]; exact min_le_right _ _
    omega
  have hk : k ≤ cfg.H := (forty_parameters hg hr hl hu).2.2.2.2.2.2.2.2.2
  have hZ : c.Z=(row.Z:ℝ)/128 := rfl
  have hfit := PackedGrid.fit_of_ok (packedReplay_final_ok cfg 0 ts cfg.packedInitial hcheck)
  have hm : Monotone W := packedMajor_mono hfit (Nat.lt_succ_of_le hk)
  have hw (j : ℕ) : W j=1+SpectralChen.Lanes.val (fetch X (k-j)) := rfl
  have hs (q : ℕ) (hq : q ∈ F) :
      q.Prime ∧ exp c.Z < (q:ℝ) ∧ (q:ℝ) ≤ exp ((J:ℝ)/32) := by
    obtain ⟨h₀,hqJ⟩ := mem_filter.mp hq
    obtain ⟨_,hp,hn,hz'⟩ := mem_filter.mp h₀
    have hp0 : (0:ℝ) < q := by exact_mod_cast hp.pos
    exact ⟨hp,(lt_log_iff_exp_lt hp0).mp hz',(log_le_iff_le_exp hp0).mp hqJ⟩
  have hPrice := Short.square_bound (W:=W) G (show 2 ≤ row.lastPrime by omega)
    (by rw [hZ]; exact forty_lastPrime_lower hg hr) hJ hJ' hs hw hm
  have hpoint (q : ℕ) (hq : q ∈ F) :
      A q*c.starNormProgression c.VV (q^2) ≤ (1+ε)*(W (2*shift 32 q)/((q:ℝ)*((q:ℝ)-1))) := by
    have ha := (mem_filter.mp hq).1
    obtain ⟨_,hpr,hNq,hz'⟩ := mem_filter.mp ha
    have hqshift : shift 32 q ≤ J := (shift_le (by decide) hpr.pos).mpr (hs q hq).2.2
    have hqk : 2*shift 32 q ≤ k := (Nat.mul_le_mul_left 2 hqshift).trans hJk
    have hi : k-2*shift 32 q ≤ k := Nat.sub_le _ _
    have hqheight : log (q^2:ℕ)+((k-2*shift 32 q:ℕ):ℝ)/32 ≤ log N/2 := by
      have hp := shift_time (by decide : 0 < 32) q
      have hh : (k:ℝ)/32 ≤ log N/2 := by
        have h := (Nat.cast_div_le (α:=ℝ) (m:=row.lo) (n:=8))
        change ((row.lo/8:ℕ):ℝ) ≤ (row.lo:ℝ)/8 at h
        linarith
      rw [Nat.cast_pow,log_pow,Nat.cast_sub hqk]
      push_cast
      linarith
    have hU := forty_mark_cell_upper (G:=G) (q:=q) (a:=2) hg hr hN he hl hu hpr (by decide)
      (forty_mark_large hg hr hpr (by simpa [hZ] using hz')) hNq (by simpa [hZ] using hz') hcheck hi hqheight
    have hφ : (q^2).totient=q*(q-1) := by rw [Nat.totient_prime_pow hpr (by decide)]; simp
    rw [hφ,Nat.cast_mul,Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hU
    have hqpos : (1:ℝ) < q := by exact_mod_cast hpr.one_lt
    have hW := packedMajor_one p (cfg.H+1) k (2*shift 32 q)
    have hmul := mul_nonneg hE (sub_nonneg.mpr hW)
    have h' : W (2*shift 32 q)+ε ≤ (1+ε)*W (2*shift 32 q) := by nlinarith only [hmul]
    have heW := packedMajor_eq_price cfg ts k (2*shift 32 q)
    have hU' : c.starNormProgression c.VV (q^2) ≤ (W (2*shift 32 q)+ε)/((q:ℝ)*((q:ℝ)-1)) := by
      rw [show W (2*shift 32 q)=1+priceAt cfg ts false (k-2*shift 32 q) from heW]
      exact hU
    have hcap : 0 ≤ (W (2*shift 32 q)+ε)/((q:ℝ)*((q:ℝ)-1)) := by positivity [hW]
    have hprod := (mul_le_mul_of_nonneg_left hU' (hA q).1).trans
      (mul_le_of_le_one_left hcap (hA q).2)
    rw [←mul_div_assoc]
    exact hprod.trans (div_le_div_of_nonneg_right h' (by positivity))
  refine (sum_le_sum hpoint).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hPrice (by linarith)

/-- The genuine diagonal payment uses the ordinary price, the weighted
square clock, and the elementary terminal square estimate. -/
theorem actual_diagonal45_bound (G : GRH) {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128)
    (hcheck : ((config45Literal g.H true).packedProfile (ticks45.take g.count)).1=true) :
    let c := actualCell45 N g row hg hr hN hl hu
    let cfg := config45Literal g.H true
    let ts := ticks45.take g.count
    let X := (cfg.packedProfile ts).2.envelope (cfg.H+1) false
    let J := min 416 (row.lo/16)
    let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
    c.starAverage (fun t => c.J t*c.VV t) ≤
      cPlus c.θ*(1+eps)*units (Short.markedCost row.lastPrime X (row.lo/8) (row.Y/4))+
      (1+eps)*units (Short.squaredCost row.lastPrime X (row.lo/8) J)+
      (log N/4)/(vacant (r c.Z) ∅)*(1/(2*(exp ((J:ℝ)/32)-2)))+
      (Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar) := by
  dsimp only
  let c := actualCell45 N g row hg hr hN hl hu
  let cfg := config45Literal g.H true
  let ts := ticks45.take g.count
  let X := (cfg.packedProfile ts).2.envelope (cfg.H+1) false
  let J := min 416 (row.lo/16)
  let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  let A := fun q : ℕ => 1-factorCost c.θ c.M c.Y q
  have hA (q : ℕ) : 0 ≤ A q ∧ A q ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := factorCost_bounds c.theta_nonneg c.theta_max q
    exact ⟨by unfold A; linarith,by unfold A; linarith⟩
  have hordinary := actual_ordinary45_bound G hg hr hN he hl hu hcheck
  have hsquare := actual_square45_bound G hg hr hN he hl hu hcheck A hA
  let P := (activePrimes N c.Z).filter (fun q : ℕ => ¬ log q ≤ (J:ℝ)/32)
  have hZ : log 3 ≤ c.Z := by
    have h := (forty_book_geometry hg hr).2.2.2.2
    have hZ' : (2:ℝ) ≤ c.Z := by
      change (2:ℝ) ≤ (row.Z:ℝ)/128
      rcases h with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> norm_num
    exact (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)).trans (by linarith)
  have hJ : 224 ≤ J := (forty_book_geometry hg hr).2.2.1
  have hJ' : (7:ℝ) ≤ (J:ℝ)/32 := by
    have h : (224:ℝ) ≤ (J:ℝ) := by exact_mod_cast hJ
    linarith
  have hu' : (2:ℝ) < exp ((J:ℝ)/32) := by
    linarith only [add_one_le_exp ((J:ℝ)/32),hJ']
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ c.Z < log q ∧ exp ((J:ℝ)/32) ≤ (q:ℝ) := by
    obtain ⟨ha,hqJ⟩ := mem_filter.mp hq
    obtain ⟨_,hpr,_,hqZ⟩ := mem_filter.mp ha
    have hqpos : (0:ℝ)<q := by exact_mod_cast hpr.pos
    exact ⟨hpr,hqZ,((lt_log_iff_exp_lt hqpos).mp (lt_of_not_ge hqJ)).le⟩
  have htail := c.weighted_square_tail_cap he hN hZ hu' rfl A hA P hP
  show c.starAverage (fun t => c.J t*c.VV t) ≤ _
  have hM : c.M=c.Y := rfl
  have h := c.star_diagonal_mark_prices
  change c.starAverage (fun t => c.J t*c.VV t)=_ at h
  have heq : activeBand N c.Z c.M=activeBand N c.Z c.Y := by rw [hM]
  rw [heq,←add_mul,show cMinus c.θ+2*c.θ=cPlus c.θ by unfold cMinus cPlus; ring] at h
  change _ = _+∑ q ∈ activePrimes N c.Z,A q*c.starNormProgression c.VV (q^2) at h
  rw [←sum_filter_add_sum_filter_not (activePrimes N c.Z) (fun q => log q ≤ (J:ℝ)/32)] at h
  rw [h]
  have hnonneg : 0 ≤ cPlus c.θ := by unfold cPlus; linarith [c.theta_nonneg]
  have h₁ := mul_le_mul_of_nonneg_left hordinary hnonneg
  change cPlus c.θ*(∑ q ∈ activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤
    cPlus c.θ*((1+eps)*units (Short.markedCost row.lastPrime X (row.lo/8) (row.Y/4))) at h₁
  change (∑ q ∈ (activePrimes N c.Z).filter (fun q : ℕ => log q ≤ (J:ℝ)/32),
    A q*c.starNormProgression c.VV (q^2)) ≤ (1+eps)*units (Short.squaredCost row.lastPrime X (row.lo/8) J) at hsquare
  rw [mul_assoc]
  linarith only [h₁,hsquare,htail]
end Second.Early

