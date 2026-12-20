import Second.Flow.CompactBudget
import Second.Flow.CompactShort
import Second.Flow.CompactCharge

namespace Second.Flow.Compact

open Finset Real SignedReflection.Targets Second.Rows Second.Rows.ActualDensity
open scoped Classical
noncomputable section

/-- All unmarked and once-marked ordinary rows use the same profile and
normalization, even when the physical B and C bands have distinct cutoffs. -/
theorem compact_ordinary_prices (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 56 ≤ log N) {H K k e i y : ℕ} (hH : log N ≤ H) (hH' : H ≤ 4600)
    (hK : K∣32) (hK0 : 0 < K) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) {Z : ℝ} (hZ : Z=(e:ℝ)/K)
    (hZL : Z ≤ log N/10) (hZ0 : 4.875 ≤ Z) (hcheck : (packedProfile H K k 29 e).1=true)
    (hi : i*k/K < H*k/2+1) (hxi : (i:ℝ)/K ≤ log N/2) (hey : e < y) (hyi : y ≤ i)
    (c : Cell N) (hcZ : c.Z=Z) (hcY : c.Y=(y:ℝ)/K) (hch : c.h=16384)
    (hcB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z)
    {D A : ℕ} (hD : packedPriceAt (packedProfile H K k 29 e).2 K k true i ≤ D)
    (hA : packedTagNum (packedProfile H K k 29 e).2 K k i e y ≤ A)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hSq : (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ Q) :
    1-(16/1000000000000+(D:ℝ)/S) ≤ c.starAverage c.FF ∧
    c.starAverage (fun t=>c.J t*c.VV t) ≤ (1+2*c.θ)*((1+2/10000000000000)*(A:ℝ)/((S:ℝ)^2*2)+Q) ∧
    13*c.restoringCost ≤ 1/50000 := by
  have hf := compact_profile_F G hN hNpos (by decide : 0 < (1:ℕ)) (by linarith) hH hH' hK hK0 hk hZ hZL rfl hZ0
    hcheck hi (by norm_num; exact hxi) (by simp) (by simp) (Nat.coprime_one_right N)
  have hFF : c.FF=fun t=>lowF (16384*Second.Rows.K (N-t) Z) := by funext t; unfold Cell.FF; rw [hcZ,hch]
  have hVV : c.VV=fun t=>lowV (16384*Second.Rows.K (N-t) Z) := by funext t; unfold Cell.VV; rw [hcZ,hch]
  have hcast : (packedPriceAt (packedProfile H K k 29 e).2 K k true i:ℝ)/S ≤ (D:ℝ)/S :=
    div_le_div_of_nonneg_right (by exact_mod_cast hD) priceScale_real_pos.le
  have hFn : 1-(16/1000000000000+(D:ℝ)/S) ≤ c.starAverage c.FF := by
    unfold Cell.starAverage
    rw [hcZ,hcB,hFF]
    simp only [Nat.totient_one,Nat.cast_one,one_mul] at hf
    have he : starProgression N Z 1 (fun t=>lowF (16384*Second.Rows.K (N-t) Z)) =
        ∑ t∈range N, starWeight N Z t*lowF (16384*Second.Rows.K (N-t) Z) := by simp [starProgression]
    rw [he] at hf
    linarith only [hf,hcast]
  let W : ℝ := (1+2/10000000000000)*(A:ℝ)/(S:ℝ)^2
  have hW : 0 ≤ W := by unfold W; positivity
  have hAcast : (1+2/10000000000000:ℝ)*(packedTagNum (packedProfile H K k 29 e).2 K k i e y:ℝ)/(S:ℝ)^2 ≤ W := by
    unfold W; gcongr
  have hmark : ∀ (P : Finset ℕ), P⊆activeBand N c.Z c.Y →
       (∑ q∈P,c.starNormProgression c.VV q) ≤ W := by
    intro P hP
    have hP' : P⊆activeBand N Z ((y:ℝ)/K) := by simpa only [←hcZ,←hcY] using hP
    have h := compact_marked_charge G hN hNpos hL hH hH' hK hK0 hk hZ hZL hZ0 hcheck hi hxi hey hyi P hP'
    apply le_trans _ hAcast
    unfold Cell.starNormProgression
    rw [hcZ,hcB,hVV]
    exact h
  have hm : activeBand N c.Z c.M⊆activeBand N c.Z c.Y := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1,h2.trans c.M_le_Y⟩
  have hj := shortPhysical_book c hW hQ (hmark _ Subset.rfl) (hmark _ hm) hSq
  have hZhi : Z ≤ 460 := by linarith [show (H:ℝ) ≤ 4600 from by exact_mod_cast hH']
  have hr := compact_restoring_bound G hNpos hL c (by simpa only [hcZ] using hZL)
    (by simpa only [hcZ] using hZhi) (by simpa only [hcZ] using hcB)
  refine ⟨hFn,?_,hr⟩
  convert hj using 1 <;> unfold W <;> ring

end
end Second.Flow.Compact


