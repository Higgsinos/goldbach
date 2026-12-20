import Second.Flow.InfiniteMarks
import Second.Frames.HalfFinal

namespace Second.Flow

open Finset Real
open Second.Rows
open Second.Rows.ActualDensity
open Second.Frequencies
open SignedReflection.Targets
open SpectralChen.Resolvent (start points x)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

lemma infinite_pair_reading (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N) (hL : 4600 ≤ log N)
    {q r : ℕ} (hq : q ∈ trueWindow N (infiniteZ N) ((135/1000:ℝ)*log N))
    (hr : r ∈ trueWindow N (infiniteZ N) ((135/1000:ℝ)*log N)) :
    (54/100:ℝ)/(q*r).totient ≤
      starProgression N (infiniteZ N) (q*r) (fun t => lowF ((log N)^2*K (N-t) (infiniteZ N)))/
        (((N:ℝ)/6)*activeSurvival N (infiniteZ N)) := by
  have hqpr := true_prime hq
  have hrpr := true_prime hr
  have hZ : 0 < infiniteZ N := by unfold infiniteZ; linarith
  obtain ⟨hql,hqu⟩ := logWindow hZ (mem_filter.mp hq).1
  obtain ⟨hrl,hru⟩ := logWindow hZ (mem_filter.mp hr).1
  have hpos : 0 < q*r := Nat.mul_pos hqpr.pos hrpr.pos
  have hlog : log ((q*r:ℕ):ℝ) = log q+log r := by
    rw [Nat.cast_mul,log_mul (by exact_mod_cast hqpr.ne_zero) (by exact_mod_cast hrpr.ne_zero)]
  have hX : 0 ≤ infiniteHeight N (q*r) := by unfold infiniteHeight; rw [hlog]; linarith
  have hfact : (q*r).primeFactors = {q,r} := by
    rw [Nat.primeFactors_mul hqpr.ne_zero hrpr.ne_zero,hqpr.primeFactors,hrpr.primeFactors]
    ext p
    simp
  have hcard : (q*r).primeFactors.card ≤ 2 := by rw [hfact]; exact (card_insert_le _ _).trans (by simp)
  have hbig : ∀ p ∈ (q*r).primeFactors, infiniteZ N<log p := by
    rw [hfact]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  have hcQ := ((hqpr.coprime_iff_not_dvd).mpr (mem_filter.mp hq).2.2).symm
  have hcR := ((hrpr.coprime_iff_not_dvd).mpr (mem_filter.mp hr).2.2).symm
  have hc : N.Coprime (q*r) := hcQ.mul_right hcR
  have hs : x 80 ≤ infiniteHeight N (q*r)/((10051/10000:ℝ)*infiniteZ N) := by
    unfold x infiniteHeight
    rw [hlog,le_div_iff₀ (by positivity),infiniteZ]
    linarith
  have hh := infinite_F_reading G hN hNpos hpos hL hX hcard hbig hc 80 (by decide) (by decide) hs
  have hnum : points true 80=456101905 := by decide
  rw [hnum] at hh
  have hφ : 0 < ((q*r).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
  rw [div_le_iff₀ hφ]
  rw [mul_div_assoc,mul_comm] at hh
  linarith only [hh]

lemma infinite_decay (G : GRH) {N : ℕ} (hNpos : 0 < N) (hL : 4600 ≤ log N) :
    (log N)^2*exp (-(infiniteZ N)) ≤ 1/10^48 := by
  have hZ : 200 ≤ infiniteZ N := by unfold infiniteZ; linarith
  have h := SignedReflection.Reciprocal.endpoint_small hZ
  have h0 : 0 ≤ infiniteZ N*exp (-infiniteZ N/2) := by positivity
  have hsq := mul_le_mul h h h0 (by positivity : 0≤(1:ℝ)/10^26)
  rw [show (infiniteZ N*exp (-infiniteZ N/2))*(infiniteZ N*exp (-infiniteZ N/2)) =
      (infiniteZ N)^2*exp (-(infiniteZ N)) by
        rw [show (infiniteZ N*exp (-infiniteZ N/2))*(infiniteZ N*exp (-infiniteZ N/2)) = (infiniteZ N)^2*(exp (-infiniteZ N/2)*exp (-infiniteZ N/2)) by ring,←exp_add]
        congr 2 <;> ring] at hsq
  unfold infiniteZ at hsq ⊢
  nlinarith only [hsq]

lemma infinite_square_charge (G : GRH) {N : ℕ} (hNpos : 0 < N) (hL : 4600 ≤ log N)
    (c : Cell N) (hZ : c.Z=infiniteZ N) (hh : c.h=(log N)^2)
    (hB : c.Bstar=((N:ℝ)/6)*activeSurvival N (infiniteZ N)) :
    (∑ q ∈ activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ 1/1000000000000 := by
  let v := activeSurvival N (infiniteZ N)
  have hv : 0<v := activeSurvival_pos _ _
  have hcap : (3/2:ℝ)*log N/v ≤ (log N)^2 := by
    exact (div_le_div_of_nonneg_left (by positivity [log_natCast_nonneg N]) (vacant_pos _ (r_pos _) _)
      (actual_active_v_lower N (infiniteZ N))).trans (infinite_actual_cap G hL)
  have hprice : ∀ q ∈ activePrimes N c.Z,
      c.starNormProgression c.VV (q^2) ≤ (log N)^2*(1/(q:ℝ)^2) := by
    intro q hq
    have hpr := (mem_filter.mp hq).2.1
    have hq0 : 0 < q := hpr.pos
    have hQ : 0 < q^2 := pow_pos hq0 _
    let E := deletedBases N c.Z (q^2)
    have hpre := SpectralChen.Resolvent.integer_ap_cap hQ N E
    have hs : starProgression N c.Z (q^2) c.VV ≤
        SpectralChen.Intervals.Rows.Quadratic.ap N (q^2) (SpectralChen.Intervals.Rows.Quadratic.starWeight N E) := by
      unfold starProgression SpectralChen.Intervals.Rows.Quadratic.ap
      apply sum_le_sum
      intro t ht
      by_cases he : q^2 ∣ N-t
      · rw [if_pos he,if_pos he,←starWeightQ_eq N c.Z (q^2) hNpos hQ,
          star_modulus_eq (mem_range.mp ht).le he]
        exact mul_le_of_le_one_right (star_bounds (mem_range.mp ht)).1
          ((le_abs_self _).trans (V_abs_le_one c.height_bound))
      · simp [he]
    have hn : 0<(N:ℝ) := by exact_mod_cast hNpos
    unfold Cell.starNormProgression
    rw [hB]
    apply (div_le_div_of_nonneg_right (hs.trans hpre) (by positivity)).trans
    push_cast
    change _/((N:ℝ)/6*v) ≤ _
    rw [show ((N:ℝ)/(q:ℝ)^2*(log N/4))/((N:ℝ)/6*v) =
        ((3/2:ℝ)*log N/v)*(1/(q:ℝ)^2) by field_simp [hn.ne',hv.ne']; ring]
    exact mul_le_mul_of_nonneg_right hcap (by positivity)
  have hsum : (∑ q ∈ activePrimes N c.Z,1/(q:ℝ)^2) ≤ 1/(exp c.Z-1) := by
    have hz : 400<c.Z := by rw [hZ,infiniteZ]; linarith
    have he : 2≤exp c.Z := by linarith [add_one_le_exp c.Z]
    by_cases hNsmall : (N:ℝ)<exp c.Z
    · have hs : activePrimes N c.Z=∅ := by
        apply filter_eq_empty_iff.mpr
        intro q hq h
        have hqN : (q:ℝ)<N := by exact_mod_cast mem_range.mp hq
        have hqpos : 0<(q:ℝ) := by exact_mod_cast h.1.pos
        have := (lt_log_iff_exp_lt hqpos).mp h.2.2
        linarith
      simp [hs]
      positivity
    · have hh := SignedReflection.Reciprocal.reciprocal_tail
        (by linarith : 0<exp c.Z-1) (by linarith : exp c.Z-1≤(N:ℝ)) (activePrimes N c.Z) (by
          intro q hq
          obtain ⟨hqr,hpr,hnd,hqbig⟩ := mem_filter.mp hq
          have hq0 : 0<(q:ℝ) := by exact_mod_cast hpr.pos
          exact ⟨by linarith [(lt_log_iff_exp_lt hq0).mp hqbig],by exact_mod_cast (mem_range.mp hqr).le⟩)
      apply le_trans _ (hh.trans (by linarith [show 0≤1/(N:ℝ) by positivity]))
      apply sum_le_sum
      intro q hq
      have hpr := (mem_filter.mp hq).2.1
      have hq0 : 0<(q:ℝ) := by exact_mod_cast hpr.pos
      have hq1 : 0<(q:ℝ)-1 := by
        have hqone : (1:ℝ)<q := by exact_mod_cast hpr.one_lt
        linarith
      field_simp
      nlinarith [sq_nonneg (q:ℝ)]
  have hz : 400<c.Z := by rw [hZ,infiniteZ]; linarith
  have he : 2≤exp c.Z := by linarith [add_one_le_exp c.Z]
  have hrecip : 1/(exp c.Z-1) ≤ 2*exp (-c.Z) := by
    rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  calc
    _ ≤ ∑ q ∈ activePrimes N c.Z,(log N)^2*(1/(q:ℝ)^2) := by
      apply sum_le_sum
      intro q hq
      have hc := factorCost_bounds (M:=c.M) (Y:=c.Y) c.theta_nonneg c.theta_max q
      exact (mul_le_mul_of_nonneg_left (hprice q hq) (sub_nonneg.mpr hc.2)).trans
        (mul_le_of_le_one_left (by positivity) (by linarith [hc.1]))
    _ = (log N)^2*(∑ q ∈ activePrimes N c.Z,1/(q:ℝ)^2) := by rw [mul_sum]
    _ ≤ (log N)^2*(2*exp (-c.Z)) := mul_le_mul_of_nonneg_left (hsum.trans hrecip) (by positivity)
    _ ≤ _ := by rw [hZ]; nlinarith only [infinite_decay G hNpos hL]

lemma infinite_restoring (G : GRH) {N : ℕ} (hNpos : 0 < N) (hL : 4600 ≤ log N)
    (c : Cell N) (hZ : c.Z=infiniteZ N)
    (hB : c.Bstar=((N:ℝ)/6)*activeSurvival N (infiniteZ N)) :
    c.restoringCost ≤ 1/10^20 := by
  let v := activeSurvival N (infiniteZ N)
  have hv : 0<v := activeSurvival_pos _ _
  have hZ' : c.Z≤log N/10 := by rw [hZ,infiniteZ]; linarith
  have hcap : (3/2:ℝ)*log N/v ≤ (log N)^2 := by
    exact (div_le_div_of_nonneg_left (by positivity [log_natCast_nonneg N]) (vacant_pos _ (r_pos _) _)
      (actual_active_v_lower N (infiniteZ N))).trans (infinite_actual_cap G hL)
  have hh := normalized_restoration_bound hNpos hZ' hv (show 0≤(1:ℝ) by norm_num)
  have h0 : 0≤log N := by linarith
  have hz : infiniteZ N ≤ log N/2 := by unfold infiniteZ; linarith
  have h1 : exp (-log N/2) ≤ exp (-infiniteZ N) := exp_le_exp.mpr (by linarith)
  have h2 : exp (-9*log N/10) ≤ exp (-infiniteZ N) := exp_le_exp.mpr (by linarith)
  have h3 : exp (-log N) ≤ exp (-infiniteZ N) := exp_le_exp.mpr (by linarith)
  unfold Cell.restoringCost
  rw [hB]
  calc
    _ ≤ ((3/2:ℝ)*log N/v)*(exp (-log N/2)+exp (-9*log N/10)+exp (-log N)) := by
      change (log N/4)*((Nat.sqrt N:ℝ)+exp c.Z+1)/((N:ℝ)/6*v) ≤ _
      simpa only [one_mul,show ((N:ℝ)/6)*v=(N:ℝ)*v/6 by ring,show 3*log N/(2*v)=(3/2:ℝ)*log N/v by ring] using hh
    _ ≤ (log N)^2*(3*exp (-infiniteZ N)) := mul_le_mul hcap (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith only [infinite_decay G hNpos hL]

lemma infinite_pair_nonneg (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N) (hL : 4600 ≤ log N)
    (c : Cell N) (hZ : c.Z=infiniteZ N) (hh : c.h=(log N)^2)
    (hB : c.Bstar=((N:ℝ)/6)*activeSurvival N (infiniteZ N))
    (hC : ∀ t, c.Cmass t = activeSignal N c.Z ((135/1000:ℝ)*log N) (N-t)) :
    0 ≤ c.average (fun t => c.Cmass t*c.FF t) := by
  have hn2 : 2≤N := by
    by_contra! h
    have he : N=1 := by omega
    rw [he] at hL
    norm_num at hL
  have hz : 400<c.Z := by rw [hZ,infiniteZ]; linarith
  have h53 : log 53 ≤ c.Z := by
    apply (log_le_self (by norm_num)).trans
    linarith
  have hZT : c.Z<(135/1000:ℝ)*log N := by rw [hZ,infiniteZ]; linarith
  have hsize : log N<13*c.Z := by rw [hZ,infiniteZ]; linarith
  have ha : (3/10:ℝ) ≤ log (((135/1000:ℝ)*log N)/c.Z)-0.019 := by
    rw [hZ,infiniteZ,show (135/1000:ℝ)*log N/((89/1000)*log N) = (135/89:ℝ) by field_simp]
    have h := log_le_sub_one_of_pos (by norm_num : 0<(89/135:ℝ))
    rw [show (89/135:ℝ)=(135/89:ℝ)⁻¹ by norm_num,log_inv] at h
    linarith
  have hp : ∀ q ∈ trueWindow N c.Z ((135/1000:ℝ)*log N),
      ∀ r ∈ trueWindow N c.Z ((135/1000:ℝ)*log N), q≠r →
      (54/100:ℝ)/(q*r).totient ≤ c.starNormProgression c.FF (q*r) := by
    intro q hq r hr _
    rw [hZ] at hq hr
    have hFF : c.FF = fun t => lowF ((log N)^2*K (N-t) (infiniteZ N)) := by funext t; unfold Cell.FF; rw [hZ,hh]
    simpa [Cell.starNormProgression,hFF,hB,hZ] using infinite_pair_reading G hN hNpos hL hq hr
  have h := HighRows.actual_high_pair G c hn2 h53 (by linarith) hZT hsize hC (by norm_num : 0≤(3/10:ℝ)) ha
    (by norm_num : 0≤(54/100:ℝ)) hp
  have hrest := infinite_restoring G hNpos hL c hZ hB
  norm_num [threePrice] at h
  linarith only [h,hrest]

/-- All ordinary and reflected prices are connected to the same physical
infinite-range sample. -/
theorem infinite_cell_positive (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N) (hL : 4600 ≤ log N)
    (c : Cell N) (hZ : c.Z=infiniteZ N) (hM : c.M=log N/6) (hY : c.Y=log N/3)
    (hb : c.b=log N) (hθ : c.θ=0.001675) (hh : c.h=(log N)^2)
    (hB : c.Bstar=((N:ℝ)/6)*activeSurvival N (infiniteZ N))
    (hC : ∀ t, c.Cmass t = activeSignal N c.Z ((135/1000:ℝ)*log N) (N-t))
    (hBzero : ∀ t, c.Bmass t=0) :
    0 < SignedReflection.Rj N 1 + SignedReflection.Rj N 2 := by
  have hz : 400<c.Z := by rw [hZ,infiniteZ]; linarith
  have h53 : log 53 ≤ c.Z := (log_le_self (by norm_num)).trans (by linarith)
  have hrest := infinite_restoring G hNpos hL c hZ hB
  have hF : 1-0.000616 ≤ c.starAverage c.FF := by
    simpa [Cell.starAverage,Cell.FF,starProgression_one,hZ,hh,hB] using infinite_unmarked G hN hNpos hL
  have hmk := infinite_mark_sum G hN hNpos hL
  have hYsum : (∑ q ∈ activeBand N c.Z c.Y, c.starNormProgression c.VV q) ≤ 2*0.797726086 := by
    have he : ∀ q, c.starNormProgression c.VV q = markedV N q := by
      intro q
      have hVV : c.VV = fun t => lowV ((log N)^2*K (N-t) (infiniteZ N)) := by funext t; unfold Cell.VV; rw [hZ,hh]
      simp [Cell.starNormProgression,hVV,markedV,hZ,hB]
    simp only [he,hZ,hY]
    have h := sum_le_sum (s:=activeBand N (infiniteZ N) (log N/3)) (fun q hq => le_max_right 0 (markedV N q))
    linarith only [h,hmk]
  have hMsum : (∑ q ∈ activeBand N c.Z c.M, c.starNormProgression c.VV q) ≤ 2*0.797726086 := by
    have he : ∀ q, c.starNormProgression c.VV q = markedV N q := by
      intro q
      have hVV : c.VV = fun t => lowV ((log N)^2*K (N-t) (infiniteZ N)) := by funext t; unfold Cell.VV; rw [hZ,hh]
      simp [Cell.starNormProgression,hVV,markedV,hZ,hB]
    simp only [he,hZ,hM]
    have hsub : activeBand N (infiniteZ N) (log N/6) ⊆ activeBand N (infiniteZ N) (log N/3) := by
      intro q hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨h1,by linarith⟩
    have h := sum_le_sum (s:=activeBand N (infiniteZ N) (log N/6)) (fun q hq => le_max_right 0 (markedV N q))
    have h' := sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => le_max_left 0 (markedV N q))
    linarith only [h,h',hmk]
  have hsquare := infinite_square_charge G hNpos hL c hZ hh hB
  rw [hθ] at hsquare
  have hJ : c.starAverage (fun t => c.J t*c.VV t) ≤ 0.8005 := by
    simp_rw [c.Jraw_cell]
    rw [c.star_diagonal_mark_prices]
    rw [hθ]
    unfold cMinus
    linarith only [hYsum,hMsum,hsquare]
  have hdim : log N<12*c.Z := by rw [hZ,infiniteZ]; linarith
  have hd := c.diagonal_restore (d:=11) hNpos h53 (by norm_num; linarith only [hdim])
  norm_num at hd hrest
  have hpair := infinite_pair_nonneg G hN hNpos hL c hZ hh hB hC
  have hB' : c.Bstar=((N:ℝ)/6)*SpectralChen.Intervals.Rows.V N (Second.Frames.halfZ N) := by
    rw [hB,activeSurvival_eq_V,infiniteZ,Second.Frames.halfZ]
    norm_num
  have hz' : c.Z=0.089*log N := by rw [hZ,infiniteZ]; ring
  have hrefF := Second.Frames.halfF_row_bound G hNpos hL (even_iff_two_dvd.mp hN) c hz' hY hb hB'
  have hrefG := Second.Frames.halfG_row_bound G hNpos hL (even_iff_two_dvd.mp hN) c hz' hM hY hb hB'
  have hκ : 0 ≤ kappa c.θ := (parameter_bounds c.theta_nonneg c.theta_max).2.2.2.2
  have hp := mul_nonneg hκ hpair
  have h := c.lower_observed
  have hB0 : c.average (fun t => c.Bmass t*c.VV t)=0 := by simp [Cell.average,hBzero]
  have hB1 : c.average c.Bmass=0 := by simp [Cell.average,hBzero]
  simp only [hB0,hB1,mul_zero,sub_zero] at h
  apply c.positive_count_real_weight (by rw [hb]; linarith)
  rw [hθ]
  linarith only [hF,hJ,hd,hrest,hp,hrefF,hrefG,h]

def infiniteCell (N : ℕ) (hN : 0 < N) (hL : 4600 ≤ log N) : Cell N where
  Z := infiniteZ N
  M := log N/6
  Y := log N/3
  b := log N
  θ := 0.001675
  h := (log N)^2
  Bstar := ((N:ℝ)/6)*activeSurvival N (infiniteZ N)
  positiveNorm := mul_pos (by positivity) (activeSurvival_pos _ _)
  theta_nonneg := by norm_num
  theta_max := by norm_num
  Z_nonneg := by unfold infiniteZ; linarith
  Z_le_M := by unfold infiniteZ; linarith
  M_le_Y := by linarith
  log_le_b := le_rfl
  cut₁ := by unfold infiniteZ; linarith
  cut₂ := by linarith
  dim_bound := by unfold infiniteZ; linarith
  height_bound := by nlinarith [sq_nonneg (log N-4600)]
  mode := HighRows.mode N (infiniteZ N) (log N/6) (log N/3) ((135/1000:ℝ)*log N) 0.001675
    (by unfold infiniteZ; linarith) (by unfold infiniteZ; linarith) (by linarith) (by unfold infiniteZ; linarith)
    (by norm_num) (by norm_num)

theorem infinite_positive (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N) (hL : 4600 ≤ log N) :
    0 < SignedReflection.Rj N 1 + SignedReflection.Rj N 2 := by
  apply infinite_cell_positive G hN hNpos hL (infiniteCell N hNpos hL) rfl rfl rfl rfl rfl rfl rfl
  · intro t
    simp [Cell.Cmass,infiniteCell,HighRows.mode]
  · intro t
    rfl

end
end Second.Flow