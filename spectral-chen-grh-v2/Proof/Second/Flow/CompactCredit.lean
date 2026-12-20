import Second.Flow.CompactCharge

namespace Second.Flow.Compact

open Finset Real
open SignedReflection.Targets
open Second.Rows
open Second.Rows.ActualDensity
open SpectralChen.Lanes (shift shift_le shift_time)
open scoped Classical
noncomputable section

/-- Inactive outer primes supply a separate positive reciprocal credit from the same spectral price. -/
theorem compact_marked_credit (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 56 ≤ log N) {H K k e i stop : ℕ}
    (hH : log N ≤ H) (hH' : H ≤ 4600) (hK : K∣32) (hK0 : 0 < K) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8)
    {Z : ℝ} (hZ : Z=(e:ℝ)/K) (hZL : Z ≤ log N/10) (hZ0 : 4.875 ≤ Z)
    (hcheck : (packedProfile H K k 29 e).1=true)
    (hi : i*k/K < H*k/2+1) (hxi : (i:ℝ)/K ≤ log N/2)
    (hes : e < stop) (hsi : stop ≤ i) (A D : Finset ℕ) (hA : A⊆activeBand N Z ((stop:ℝ)/K))
    (hD : ∀ q∈D,q.Prime ∧ exp Z < (q:ℝ) ∧ (q:ℝ) ≤ exp ((stop:ℝ)/K)) (hdisj : Disjoint A D) :
    (∑ q∈A,starProgression N Z q
      (fun t=>lowV (16384*Second.Rows.K (N-t) Z))/(((N:ℝ)/6)*activeSurvival N Z))+(∑ q∈D,1/((q:ℝ)-1)) ≤ (1+2/10000000000000:ℝ)*(packedTagNum (packedProfile H K k 29 e).2 K k i e stop:ℝ)/(S:ℝ)^2 := by
  let P := (packedProfile H K k 29 e).2
  let W := fun j => 1+(packedPriceAt P K k false (i-j):ℝ)/S
  have hW : ∀ j,0 ≤ W j := fun j=>by unfold W; positivity
  have hmono : Monotone W := by
    intro a b hab
    have hab' : i-b ≤ i-a := Nat.sub_le_sub_left hab i
    have hi' : (i-a)*k/K < H*k/2+1 := (Nat.div_le_div_right (Nat.mul_le_mul_right k (Nat.sub_le i a))).trans_lt hi
    have hprice := packedProfile_price_antitone hcheck false hab' hi'
    unfold W
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hprice) priceScale_real_pos.le)
  have hsetA : ∀ q∈A,q.Prime ∧ exp ((e:ℝ)/K) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((stop:ℝ)/K) := by
    intro q hq
    obtain ⟨hq,hhi⟩ := mem_filter.mp (hA hq)
    obtain ⟨_,hpr,_,hlo⟩ := mem_filter.mp hq
    have hq0 := hpr.pos
    exact ⟨hpr,(lt_log_iff_exp_lt (by exact_mod_cast hq0)).mp (hZ ▸ hlo),
      (log_le_iff_le_exp (by exact_mod_cast hq0)).mp hhi⟩
  have hset : ∀ q∈A∪D,q.Prime ∧ exp ((e:ℝ)/K) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((stop:ℝ)/K) := by
    intro q hq
    rcases mem_union.mp hq with hq|hq
    · exact hsetA q hq
    · simpa only [←hZ] using hD q hq
  have hroot : ∀ q∈A,
      starProgression N Z q (fun t=>lowV (16384*Second.Rows.K (N-t) Z))/(((N:ℝ)/6)*activeSurvival N Z) ≤ (1+2/10000000000000:ℝ)*(W (shift K q)/((q:ℝ)-1)) := by
    intro q hq
    obtain ⟨hqA,hlog⟩ := mem_filter.mp (hA hq)
    obtain ⟨_,hpr,hnd,hbig⟩ := mem_filter.mp hqA
    have hq0 := hpr.pos
    have hqφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hφ : (q.totient:ℝ)=(q:ℝ)-1 := by rw [Nat.totient_prime hpr,Nat.cast_sub hq0,Nat.cast_one]
    have htop : shift K q ≤ stop := (shift_le hK0 hq0).mpr ((hsetA q hq).2.2)
    have hit : shift K q ≤ i := htop.trans hsi
    have hshift' : log q ≤ (shift K q:ℝ)/K := by simpa [div_eq_mul_inv] using shift_time hK0 q
    have hxi' : log q+((i-shift K q:ℕ):ℝ)/K ≤ log N/2 := by
      rw [Nat.cast_sub hit,sub_div]
      linarith
    have hidx : (i-shift K q)*k/K < H*k/2+1 :=
      (Nat.div_le_div_right (Nat.mul_le_mul_right k (Nat.sub_le ..))).trans_lt hi
    have hQnum : q.primeFactors.card ≤ 2 := by simp [hpr.primeFactors]
    have hQbig : ∀ p∈q.primeFactors,Z < log p := by
      rw [hpr.primeFactors]
      intro p hp
      exact (mem_singleton.mp hp).symm ▸ hbig
    have hc := ((hpr.coprime_iff_not_dvd).mpr hnd).symm
    have h := compact_profile_V G hN hNpos hq0 (by linarith) hH hH' hK hK0 hk
      hZ hZL rfl hZ0 hcheck hidx hxi' hQnum hQbig hc
    rw [hφ,mul_div_assoc,mul_comm] at h
    have hq1 : (0:ℝ) < (q:ℝ)-1 := by rw [←hφ]; exact hqφ
    rw [←mul_div_assoc,le_div_iff₀ hq1]
    have hw1 : 1 ≤ W (shift K q) := by
      unfold W; have : 0≤(packedPriceAt P K k false (i-shift K q):ℝ)/S := by positivity
      linarith
    unfold W P at hw1 ⊢
    nlinarith only [h,hw1]
  have hmass := SpectralChen.Lanes.marked_bound_base G hK hK0 (by linarith : 4.875 ≤ (e:ℝ)/K)
    hes (A∪D) hset W hW hmono
  have hsum := sum_le_sum (s:=A) hroot
  change (∑ q∈A,_) ≤ _ at hsum
  rw [←mul_sum] at hsum
  have hcredit : (∑ q∈D,1/((q:ℝ)-1)) ≤ (1+2/10000000000000:ℝ)*(∑ q∈D,W (shift K q)/((q:ℝ)-1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hq1 : (0:ℝ)<(q:ℝ)-1 := by have h := (show (2:ℝ)≤q by exact_mod_cast (hD q hq).1.two_le); linarith
    have hW1 : 1≤W (shift K q) := by
      unfold W
      have h : 0≤(packedPriceAt P K k false (i-shift K q):ℝ)/S := by positivity
      linarith
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hq1.le
    nlinarith only [hW1]
  have htot := add_le_add hsum hcredit
  rw [←mul_add,←sum_union hdisj] at htot
  have he : (packedTagNum P K k i e stop:ℝ)/(S:ℝ)^2 =
      (∑ j∈Ioc e stop,SpectralChen.Lanes.val (SpectralChen.Intervals.Rows.Ordered.Grid.tick K j)*W j)+
      SpectralChen.Lanes.val (SpectralChen.Intervals.Rows.Ordered.Grid.extra K stop)*W stop := by
    unfold packedTagNum SpectralChen.Lanes.val W
    push_cast
    rw [add_div,sum_div]
    congr 1
    · apply sum_congr rfl
      intro j hj
      change ((SpectralChen.Intervals.Rows.Ordered.Grid.tick K j:ℝ)*(S+packedPriceAt P K k false (i-j)))/(S:ℝ)^2 =
        ((SpectralChen.Intervals.Rows.Ordered.Grid.tick K j:ℝ)/S)*(1+(packedPriceAt P K k false (i-j):ℝ)/S)
      field_simp [priceScale_real_pos.ne']
    · change ((SpectralChen.Intervals.Rows.Ordered.Grid.extra K stop:ℝ)*(S+packedPriceAt P K k false (i-stop)))/(S:ℝ)^2 =
        ((SpectralChen.Intervals.Rows.Ordered.Grid.extra K stop:ℝ)/S)*(1+(packedPriceAt P K k false (i-stop):ℝ)/S)
      field_simp [priceScale_real_pos.ne']
  have hfinal := htot.trans (mul_le_mul_of_nonneg_left hmass (by norm_num))
  rw [←he] at hfinal
  simpa only [P,mul_div_assoc] using hfinal

end
end Second.Flow.Compact
