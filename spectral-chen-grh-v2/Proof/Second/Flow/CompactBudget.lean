import Second.Flow.CompactSquare
import Second.Flow.InfiniteMarks
import Chen.Estimates.Middle.ReciprocalSmallEuler
import SpectralChen.Reflection.GlobalOrderedGridProduct

namespace Second.Flow.Compact

open Real Finset
open SignedReflection.Targets
open Second.Rows Second.Rows.ActualDensity
open SpectralChen.Resolvent.Finite.Middle (SquareTail inner_price early_price second_price outer_charge)
open scoped Classical
noncomputable section

lemma compact_restoring_bound (G : GRH) {N : ℕ} (hNpos : 0 < N) (hL : 56 ≤ log N)
    (c : Cell N) (hZ : c.Z ≤ log N/10) (hZ' : c.Z ≤ 460)
    (hB : c.Bstar=((N:ℝ)/6)*activeSurvival N c.Z) :
    13*c.restoringCost ≤ 1/50000 := by
  let v := activeSurvival N c.Z
  have hv : 0 < v := activeSurvival_pos _ _
  have hv' : (1/1000:ℝ) ≤ v := (actual_compact_vlower G hZ').trans (actual_active_v_lower N c.Z)
  have hnorm := normalized_restoration_bound hNpos hZ hv (show 0 ≤ (13:ℝ) by norm_num)
  have hL0 : 0 ≤ log N := by linarith
  have hcap : 3*log N/(2*v) ≤ 1500*log N := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hv' hL0]
  have hdec1 : exp (-9*log N/10) ≤ exp (-log N/2) := exp_le_exp.mpr (by linarith)
  have hdec2 : exp (-log N) ≤ exp (-log N/2) := exp_le_exp.mpr (by linarith)
  have ht : log N ≤ 56*exp ((log N-56)/2) := by
    have h := add_one_le_exp ((log N-56)/2)
    linarith
  have hLdec := mul_le_mul_of_nonneg_right ht (exp_pos (-log N/2)).le
  rw [mul_assoc,←exp_add,show (log N-56)/2+(-log N/2) = -(28:ℝ) by ring] at hLdec
  have hExp : exp (-28) ≤ 1/10^12 := by
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (27/10:ℝ))
      (by linarith [exp_one_gt_d9] : (27/10:ℝ) ≤ exp 1) 28
    rw [←exp_nat_mul] at h
    norm_num at h
    linarith
  calc
    _ ≤ 13*(3*log N/(2*v))*(exp (-log N/2)+exp (-9*log N/10)+exp (-log N)) := by
      unfold Cell.restoringCost
      rw [hB]
      change 13*(log N/4*((Nat.sqrt N:ℝ)+exp c.Z+1)/((N:ℝ)/6*v)) ≤ _
      simpa only [show ((N:ℝ)/6*v)=(N:ℝ)*v/6 by ring,mul_div_assoc,mul_assoc] using hnorm
    _ ≤ 13*(1500*log N)*(3*exp (-log N/2)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hcap (by norm_num)) (by linarith) (by positivity) (by positivity)
    _ = 58500*(log N*exp (-log N/2)) := by ring
    _ ≤ _ := by linarith only [hLdec,hExp]

lemma compact_high_dimension (G : GRH) {N : ℕ} {Z : ℝ} (hZ : 9.875 ≤ Z) :
    (738/1000:ℝ)/Z ≤ activeSurvival N Z := by
  rw [activeSurvival_eq_V]
  convert SpectralChen.Intervals.Rows.Ordered.Grid.V_lower G hZ N using 1 <;> norm_num

lemma compact_mid_dimension {N : ℕ} {Z : ℝ}
    {t : SignedReflection.Reciprocal.Small.Item} (ht : t∈SignedReflection.Reciprocal.Small.points)
    (hZ : Z=t.i/32) :
    (t.r:ℝ)/10^10 ≤ activeSurvival N Z := by
  have h := SignedReflection.Reciprocal.Small.W_checked ht (lowPrimes Z) (by
    intro p hp
    obtain ⟨hpr,hp3,hpZ⟩ := lowPrime_spec hp
    exact ⟨hpr,hp3,(log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp (hZ ▸ hpZ)⟩)
  rw [←actual_vacant_eq_W] at h
  exact h.trans (actual_active_v_lower N Z)

lemma outer_tail_price (G : GRH) {u b : ℝ} (hu : 11 ≤ u) (hb : u ≤ b) :
    SquareTail (b:=b) u (0.1*exp (-u)) := outer_charge G hu hb

lemma compact_square_high (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N) (hL : 106 ≤ log N)
    {H K k e i y : ℕ} (hH : log N ≤ H) (hH' : H ≤ 4600) (hK : K∣32) (hK0 : 0 < K)
    (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) {Z : ℝ} (hZ : Z=(e:ℝ)/K) (hZL : Z ≤ log N/10) (hZ0 : 9.875 ≤ Z)
    (hcheck : (packedProfile H K k 29 e).1=true)
    (hi : i*k/K < H*k/2+1) (hxi : (i:ℝ)/K ≤ log N/2) (hyi : y ≤ i)
    (c : Cell N) (hcZ : c.Z=Z) (hcY : c.Y=(y:ℝ)/K) (hch : c.h=16384)
    (hcB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z) (hcb : log N ≤ c.b)
    (hYbig : 35.875 ≤ c.Y) (hZb : Z ≤ c.b/10) (hYb : (30/100:ℝ)*c.b ≤ c.Y)
    (hpos : packedPriceAt (packedProfile H K k 29 e).2 K k false (i-y) ≤ 3*S)
    (hZgrid : ∃ j : ℕ,Z=(j:ℝ)/32 ∧ 200 ≤ j) :
    (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ 0.000640201 := by
  obtain ⟨j,hj,hj'⟩ := hZgrid
  have hZb' : Z ≤ c.b := by linarith [log_natCast_nonneg N]
  have hYb' : c.Y/2 ≤ c.b := by
    have ht : c.Y ≤ log N/2 := by rw [hcY]; exact (div_le_div_of_nonneg_right (by exact_mod_cast hyi) (by positivity)).trans hxi
    linarith
  have ht₁ := inner_price G hj' hj hZb'
  let A := (activePrimes N Z).filter (fun q : ℕ => log q ≤ c.Y/2)
  let B := (activePrimes N Z).filter (fun q : ℕ => c.Y/2 < log q)
  have ha : A⊆activePrimes N Z := filter_subset _ _
  have hbb : B⊆activePrimes N c.Z := by rw [hcZ]; exact filter_subset _ _
  have hinner := compact_square_slice G hN hNpos (by linarith) hH hH' hK hK0 hk hZ hZL (by linarith) hcheck hi hxi hyi
    c hcZ hch hcB hcb A ha (fun q hq => by rw [←hcY]; linarith [(mem_filter.mp hq).2])
    ht₁ (fun q hq => (mem_filter.mp (ha hq)).2.2.2)
  have hv : 0 < (738/1000:ℝ)/Z := by positivity
  have hv' : (738/1000:ℝ)/Z ≤ activeSurvival N c.Z := by rw [hcZ]; exact compact_high_dimension G hZ0
  have htail := compact_square_tail hNpos c B hbb (outer_tail_price G (by linarith : 11 ≤ c.Y/2) hYb')
    (fun q hq => (mem_filter.mp hq).2) hcb hv hv' (by simpa [hcZ] using hcB)
  have he1 : exp (-Z) ≤ 1/8000 := by
    have h : exp (9:ℝ)≥8000 := by
      have ht := pow_le_pow_left₀ (by norm_num : 0 ≤ (2718/1000:ℝ)) (by linarith [exp_one_gt_d9] : (2718/1000:ℝ) ≤ exp 1) 9
      rw [←exp_nat_mul] at ht
      norm_num at ht
      linarith
    have h' := h.trans (exp_le_exp.mpr (by linarith : (9:ℝ) ≤ Z))
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) h'
  have hprice : (packedPriceAt (packedProfile H K k 29 e).2 K k false (i-y):ℝ)/S ≤ 3 := by
    rw [div_le_iff₀ priceScale_real_pos]
    exact_mod_cast hpos
  have hi' : (∑ q∈A,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ 1/10000 := by
    refine hinner.trans ?_
    have h1 := mul_le_mul (show 1+(packedPriceAt (packedProfile H K k 29 e).2 K k false (i-y):ℝ)/S+2/10000000000000 ≤ 4.000001 by linarith)
      he1 (exp_pos _).le (by norm_num) 
    nlinarith
  have hY0 : 0 < c.Y := by linarith
  have hprod : c.b*Z ≤ (10/9:ℝ)*c.Y^2 := by
    have h1 : c.b ≤ (10/3:ℝ)*c.Y := by linarith
    have h2 : Z ≤ c.Y/3 := by linarith
    have h := mul_le_mul h1 h2 (show 0 ≤ Z by linarith) (by positivity)
    nlinarith
  have hstep : c.Y ≤ 35*exp ((c.Y-35)/4) := by
    have h := add_one_le_exp ((c.Y-35)/4)
    linarith
  have hsq : c.Y^2*exp (-c.Y/2) ≤ (35:ℝ)^2*exp (-(35:ℝ)/2) := by
    have h := pow_le_pow_left₀ hY0.le hstep 2
    have hm := mul_le_mul_of_nonneg_right h (exp_pos (-c.Y/2)).le
    rw [mul_pow,←exp_nat_mul,mul_assoc,←exp_add] at hm
    simpa [show (2:ℝ)*((c.Y-35)/4)+(-c.Y/2)=-(35:ℝ)/2 by ring] using hm
  have he2 : exp (-(35:ℝ)/2) ≤ 1/10000000 := by
    rw [show -(35:ℝ)/2 = -(35/2) by ring]
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (27/10:ℝ)) (by linarith [exp_one_gt_d9] : (27/10:ℝ) ≤ exp 1) 17
    rw [←exp_nat_mul] at hp
    have h := hp.trans (exp_le_exp.mpr (by norm_num : (17:ℕ)*((1:ℝ)) ≤ 35/2))
    norm_num at h
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have houter : (∑ q∈B,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ 1/10000 := by
    apply htail.trans
    have hZ0' : 0 < Z := by linarith
    rw [show (3/2:ℝ)*c.b/((738/1000:ℝ)/Z)*(0.1*exp (-(c.Y/2))) =
      ((150/738:ℝ)*(c.b*Z))*exp (-c.Y/2) by field_simp; ring]
    have h := mul_le_mul_of_nonneg_right hprod (exp_pos (-c.Y/2)).le
    have hs := mul_le_mul_of_nonneg_left he2 (by norm_num : 0 ≤ (35:ℝ)^2)
    nlinarith only [h,hs,hsq]
  rw [hcZ,←sum_filter_add_sum_filter_not (activePrimes N Z) (fun q : ℕ => log q ≤ c.Y/2)]
  simp_rw [not_le]
  change (∑ q∈A,_) + (∑ q∈B,_) ≤ _
  linarith only [hi',houter]

end
end Second.Flow.Compact



