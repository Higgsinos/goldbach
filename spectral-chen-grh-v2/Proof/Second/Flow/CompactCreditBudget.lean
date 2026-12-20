import Second.Flow.CompactCredit
import Second.Flow.CompactOrdinary

namespace Second.Flow.Compact
open Finset Real SignedReflection.Targets Second.Rows Second.Rows.ActualDensity
open scoped Classical
noncomputable section

/-- The inactive primes in the physical one-mark band. -/
def inactiveBand (N : ℕ) (Z Y : ℝ) : Finset ℕ := N.primeFactors.filter fun q=>Z < log q  ∧  log q ≤ Y

def inactiveCredit (N : ℕ) (Z Y : ℝ) : ℝ := ∑ q∈inactiveBand N Z Y,1/((q:ℝ)-1)

lemma inactiveBand_eq_exp (N : ℕ) (Z Y : ℝ) :
    inactiveBand N Z Y = N.primeFactors.filter (fun q : ℕ=>exp Z<(q:ℝ) ∧ (q:ℝ)≤exp Y) := by
  ext q
  simp only [inactiveBand,mem_filter]
  constructor
  · rintro ⟨hq,hz,hy⟩
    have hq0 : 0<(q:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.pos
    exact ⟨hq,(lt_log_iff_exp_lt hq0).mp hz,(log_le_iff_le_exp hq0).mp hy⟩
  · rintro ⟨hq,hz,hy⟩
    have hq0 : 0<(q:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.pos
    exact ⟨hq,(lt_log_iff_exp_lt hq0).mpr hz,(log_le_iff_le_exp hq0).mpr hy⟩

lemma inactiveCredit_nonneg (N : ℕ) (Z Y : ℝ) : 0 ≤ inactiveCredit N Z Y := by
  apply sum_nonneg
  intro q hq
  have hq' := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1.two_le
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq'
  exact div_nonneg (by norm_num) (by linarith)

/-- Both marked bands may use the same removed-prime credit because both
are contained in the original Y band. The two coefficients then sum to
exactly one half of the common amplification. -/
theorem compact_credit_book (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 56 ≤ log N) {H K k e i y : ℕ} (hH : log N ≤ H) (hH' : H ≤ 4600)
    (hK : K∣32) (hK0 : 0 < K) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) {Z : ℝ} (hZ : Z=(e:ℝ)/K)
    (hZL : Z ≤ log N/10) (hZ0 : 4.875 ≤ Z) (hcheck : (packedProfile H K k 29 e).1=true)
    (hi : i*k/K < H*k/2+1) (hxi : (i:ℝ)/K ≤ log N/2) (hey : e < y) (hyi : y ≤ i)
    (c : Cell N) (hcZ : c.Z=Z) (hcY : c.Y=(y:ℝ)/K) (hch : c.h=16384)
    (hcB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z)
    {A : ℕ} (hA : packedTagNum (packedProfile H K k 29 e).2 K k i e y ≤ A)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hSq : (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ Q) :
    let W : ℝ := (1+2/10000000000000)*(A:ℝ)/(S:ℝ)^2-inactiveCredit N Z c.Y
    0 ≤ W  ∧  c.starAverage (fun t=>c.J t*c.VV t) ≤ (1+2*c.θ)*(W/2+Q) := by
  let D := inactiveBand N Z c.Y
  let W : ℝ := (1+2/10000000000000)*(A:ℝ)/(S:ℝ)^2-inactiveCredit N Z c.Y
  have hD : ∀ q∈D,q.Prime  ∧  exp Z < (q:ℝ)  ∧  (q:ℝ) ≤ exp ((y:ℝ)/K) := by
    intro q hq
    obtain ⟨hq',h1,h2⟩:=mem_filter.mp hq
    have hpr := (Nat.mem_primeFactors.mp hq').1
    rw [hcY] at h2
    exact ⟨hpr,(lt_log_iff_exp_lt (by exact_mod_cast hpr.pos)).mp h1,(log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp h2⟩
  have hAcast : (1+2/10000000000000:ℝ)*(packedTagNum (packedProfile H K k 29 e).2 K k i e y:ℝ)/(S:ℝ)^2  ≤ 
      (1+2/10000000000000)*(A:ℝ)/(S:ℝ)^2 := by gcongr
  have hVV : c.VV=fun t=>lowV (16384*Second.Rows.K (N-t) Z) := by funext t; unfold Cell.VV; rw [hcZ,hch]
  have hmark : ∀ (P : Finset ℕ), P⊆activeBand N c.Z c.Y →
    (∑ q∈P,c.starNormProgression c.VV q) ≤ W := by
    intro P hP
    have hP' : P⊆activeBand N Z ((y:ℝ)/K) := by simpa only [←hcZ,←hcY] using hP
    have hdisj : Disjoint P D := by
      apply disjoint_left.mpr
      intro q hq hqd
      have hn := (mem_filter.mp (mem_filter.mp (hP' hq)).1).2.2.1
      exact hn (Nat.mem_primeFactors.mp (mem_filter.mp hqd).1).2.1
    have h := compact_marked_credit G hN hNpos hL hH hH' hK hK0 hk hZ hZL hZ0 hcheck hi hxi hey hyi P D hP' hD hdisj
    unfold Cell.starNormProgression
    rw [hcZ,hcB,hVV]
    unfold W inactiveCredit
    linarith only [h,hAcast]
  have hW : 0 ≤ W := by simpa using hmark ∅ (empty_subset _)
  have hm : activeBand N c.Z c.M⊆activeBand N c.Z c.Y := by
    intro q hq
    obtain ⟨h1,h2⟩:=mem_filter.mp hq
    exact mem_filter.mpr ⟨h1,h2.trans c.M_le_Y⟩
  exact ⟨hW,shortPhysical_book c hW hQ (hmark _ Subset.rfl) (hmark _ hm) hSq⟩

end
end Second.Flow.Compact




