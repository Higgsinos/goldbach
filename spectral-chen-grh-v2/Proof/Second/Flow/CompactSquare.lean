import Second.Flow.CompactProfile
import Second.Rows.StarMarks
import SpectralChen.Prime.GlobalEarlierSquare

namespace Second.Flow.Compact

open Finset Real
open Second.Rows Second.Rows.ActualDensity
open SignedReflection.Targets
open SpectralChen.Resolvent.Finite.Middle (SquareTail)
open scoped Classical
noncomputable section

lemma prime_square_log {q : ℕ} (hq : q.Prime) : log ((q^2:ℕ):ℝ)=2*log q := by
  rw [Nat.cast_pow,log_pow]
  norm_num

lemma prime_square_outer {q N : ℕ} {Z : ℝ} (hq : q∈activePrimes N Z) :
    0 < q^2 ∧ (q^2).primeFactors.card ≤ 2 ∧
      (∀ p∈(q^2).primeFactors,Z < log p) ∧ N.Coprime (q^2) := by
  obtain ⟨_,hp,hnd,hbig⟩ := mem_filter.mp hq
  have hfact : (q^2).primeFactors={q} := by rw [pow_two,Nat.primeFactors_mul hp.ne_zero hp.ne_zero,hp.primeFactors,union_self]
  refine ⟨pow_pos hp.pos _,by simp [hfact],?_,((hp.coprime_iff_not_dvd).mpr hnd).symm.pow_right _⟩
  intro p hm
  rw [hfact] at hm
  exact (mem_singleton.mp hm).symm ▸ hbig

lemma square_recip {q : ℕ} (hq : q.Prime) :
    1/((q^2).totient:ℝ)=1/((q:ℝ)-1)-1/q :=
  SpectralChen.Resolvent.Finite.Corrections.inverse_totient hq

theorem compact_square_slice (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 56 ≤ log N) {H K k e i R : ℕ}
    (hH : log N ≤ H) (hH' : H ≤ 4600) (hK : K∣32) (hK0 : 0 < K) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8)
    {Z : ℝ} (hZ : Z=(e:ℝ)/K) (hZL : Z ≤ log N/10) (hZ0 : 4.875 ≤ Z)
    (hcheck : (packedProfile H K k 29 e).1=true)
    (hi : i*k/K < H*k/2+1) (hxi : (i:ℝ)/K ≤ log N/2) (hRi : R ≤ i)
    (c : Cell N) (hcZ : c.Z=Z) (hch : c.h=16384)
    (hcB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z) (hcb : log N ≤ c.b)
    (A : Finset ℕ) (hA : A⊆activePrimes N Z) (hR : ∀ q∈A,2*log q ≤ (R:ℝ)/K)
    {t X : ℝ} (ht : SquareTail (b:=c.b) t X) (ht' : ∀ q∈A,t < log q) :
    (∑ q∈A,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ (1+(packedPriceAt (packedProfile H K k 29 e).2 K k false (i-R):ℝ)/S+
        2/10000000000000)*X := by
  let W := 1+(packedPriceAt (packedProfile H K k 29 e).2 K k false (i-R):ℝ)/S+2/10000000000000
  have hW : 0 ≤ W := by unfold W; positivity
  have hp : ∀ q∈A,c.starNormProgression c.VV (q^2) ≤ W/((q^2).totient:ℝ) := by
    intro q hq
    have hqA := hA hq
    have hpr := (mem_filter.mp hqA).2.1
    obtain ⟨hpos,hcard,hbig,hcop⟩ := prime_square_outer hqA
    have hshift : log ((q^2:ℕ):ℝ)+((i-R:ℕ):ℝ)/K ≤ log N/2 := by
      rw [prime_square_log hpr,Nat.cast_sub hRi,sub_div]
      linarith [hR q hq]
    have hidx : (i-R)*k/K < H*k/2+1 :=
      (Nat.div_le_div_right (Nat.mul_le_mul_right k (Nat.sub_le ..))).trans_lt hi
    have hh := compact_profile_V G hN hNpos hpos (by linarith) hH hH' hK hK0 hk hZ hZL rfl hZ0
      hcheck hidx hshift hcard hbig hcop
    have hφ : 0 < ((q^2).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
    rw [le_div_iff₀ hφ]
    have hVV : c.VV=fun t=>lowV (16384*Second.Rows.K (N-t) Z) := by
      funext t; unfold Cell.VV; rw [hcZ,hch]
    unfold Cell.starNormProgression
    rw [hcB,hcZ,hVV]
    unfold W
    rw [mul_div_assoc,mul_comm] at hh
    exact hh
  have hmass := ht A (by
    intro q hq
    obtain ⟨hqN,hpr,_,_⟩ := mem_filter.mp (hA hq)
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast hpr.pos
    have hN0 : 0 < (N:ℝ) := by exact_mod_cast hNpos
    exact ⟨hpr,(lt_log_iff_exp_lt hq0).mp (ht' q hq),
      (Nat.cast_le.mpr (mem_range.mp hqN).le).trans ((log_le_iff_le_exp hN0).mp hcb)⟩)
  have hs : (∑ q∈A,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ ∑ q∈A,W/((q^2).totient:ℝ) := by
    apply sum_le_sum
    intro q hq
    have hh := factorCost_bounds (M:=c.M) (Y:=c.Y) c.theta_nonneg c.theta_max q
    exact (mul_le_mul_of_nonneg_left (hp q hq) (sub_nonneg.mpr hh.2)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith [hh.1]))
  apply hs.trans
  change (∑ q∈A,W/((q^2).totient:ℝ)) ≤ W*X
  rw [show (∑ q∈A,W/((q^2).totient:ℝ)) = W*(∑ q∈A,1/((q^2).totient:ℝ)) by rw [mul_sum]; apply sum_congr rfl; intro q hq; ring]
  apply mul_le_mul_of_nonneg_left _ hW
  apply le_trans _ hmass
  apply le_of_eq
  apply sum_congr rfl
  intro q hq
  exact square_recip ((mem_filter.mp (hA hq)).2.1)

lemma square_ap_cap {N q : ℕ} (hNpos : 0 < N) (hq : q.Prime) {Z : ℝ} {h : ℝ} (hh : 64 ≤ h) :
    starProgression N Z (q^2) (fun t=>lowV (h*Second.Rows.K (N-t) Z)) ≤ (N:ℝ)/(q:ℝ)^2*(log N/4) := by
  have hQ : 0 < q^2 := pow_pos hq.pos _
  let E := deletedBases N Z (q^2)
  have hpre := SpectralChen.Resolvent.integer_ap_cap hQ N E
  have hs : starProgression N Z (q^2) (fun t=>lowV (h*Second.Rows.K (N-t) Z)) ≤ SpectralChen.Intervals.Rows.Quadratic.ap N (q^2) (SpectralChen.Intervals.Rows.Quadratic.starWeight N E) := by
    unfold starProgression SpectralChen.Intervals.Rows.Quadratic.ap
    apply sum_le_sum
    intro t ht
    by_cases he : q^2∣N-t
    · rw [if_pos he,if_pos he,←starWeightQ_eq N Z (q^2) hNpos hQ,star_modulus_eq (mem_range.mp ht).le he]
      exact mul_le_of_le_one_right (star_bounds (mem_range.mp ht)).1 ((le_abs_self _).trans (V_abs_le_one hh))
    · simp [he]
  simpa [Nat.cast_pow] using hs.trans hpre

theorem compact_square_tail {N : ℕ} (hNpos : 0 < N) (c : Cell N)
    (A : Finset ℕ) (hA : A⊆activePrimes N c.Z)
    {t X v b : ℝ} (ht : SquareTail (b:=b) t X) (ht' : ∀ q∈A,t < log q)
    (hb : log N ≤ b) (hv : 0 < v) (hv' : v ≤ activeSurvival N c.Z)
    (hB : c.Bstar=((N:ℝ)/6)*activeSurvival N c.Z) :
    (∑ q∈A,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ (3/2:ℝ)*b/v*X := by
  have hL0 := log_natCast_nonneg N
  have hb0 : 0 ≤ b := hL0.trans hb
  have hp : ∀ q∈A,c.starNormProgression c.VV (q^2) ≤ ((3/2:ℝ)*b/v)*(1/((q^2).totient:ℝ)) := by
    intro q hq
    have hpr := (mem_filter.mp (hA hq)).2.1
    have hn0 : 0 < (N:ℝ) := by exact_mod_cast hNpos
    have hs := square_ap_cap hNpos hpr c.height_bound (Z:=c.Z)
    unfold Cell.starNormProgression
    rw [hB]
    have hpos : 0 < activeSurvival N c.Z := activeSurvival_pos _ _
    apply (div_le_div_of_nonneg_right hs (by positivity)).trans
    change ((N:ℝ)/(q:ℝ)^2*(log N/4))/((N:ℝ)/6*activeSurvival N c.Z) ≤ _
    rw [show ((N:ℝ)/(q:ℝ)^2*(log N/4))/((N:ℝ)/6*activeSurvival N c.Z) =
      ((3/2:ℝ)*log N/activeSurvival N c.Z)*(1/(q:ℝ)^2) by field_simp [hn0.ne',hpos.ne']; ring]
    have hp1 : (3/2:ℝ)*log N/activeSurvival N c.Z ≤ (3/2:ℝ)*b/v :=
      (div_le_div_of_nonneg_left (by positivity) hv hv').trans
        (div_le_div_of_nonneg_right (by linarith) hv.le)
    have hp2 : 1/(q:ℝ)^2 ≤ 1/((q^2).totient:ℝ) := by
      apply one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr (pow_pos hpr.pos 2))
      exact_mod_cast Nat.totient_le (q^2)
    exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
  have hmass := ht A (by
    intro q hq
    obtain ⟨hqN,hpr,_,_⟩ := mem_filter.mp (hA hq)
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast hpr.pos
    have hN0 : 0 < (N:ℝ) := by exact_mod_cast hNpos
    exact ⟨hpr,(lt_log_iff_exp_lt hq0).mp (ht' q hq),
      (Nat.cast_le.mpr (mem_range.mp hqN).le).trans ((log_le_iff_le_exp hN0).mp hb)⟩)
  have hs : (∑ q∈A,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ ∑ q∈A,((3/2:ℝ)*b/v)*(1/((q^2).totient:ℝ)) := by
    apply sum_le_sum
    intro q hq
    have hc := factorCost_bounds (M:=c.M) (Y:=c.Y) c.theta_nonneg c.theta_max q
    exact (mul_le_mul_of_nonneg_left (hp q hq) (sub_nonneg.mpr hc.2)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith [hc.1]))
  refine hs.trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ∑ q∈A, (1/((q:ℝ)-1)-1/(q:ℝ)) := by
      apply sum_congr rfl
      intro q hq
      exact square_recip ((mem_filter.mp (hA hq)).2.1)
    _ ≤ _ := hmass

end
end Second.Flow.Compact
