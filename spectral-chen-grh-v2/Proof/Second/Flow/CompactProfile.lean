import Second.Flow.CompactPlan
import Second.Flow.ActualCompact

namespace Second.Flow.Compact

open Finset Real
open Second.Rows
open Second.Rows.ActualDensity
open SignedReflection.Targets
open scoped Classical
noncomputable section

def rawPackedProfile (H K k count e : ℕ) : Bool × BlockGrid :=
  let n := H*k/2+1
  let head := headChecked H k count
  let P := headPacked H k count
  if count < 29 then (head.1 && P.ok n,P) else
    let res := replay n K k P (fullPlan K e)
    (head.1 && res.1,res.2)

def packedProfile (H K k count e : ℕ) : Bool × BlockGrid :=
  let n := H*k/2+1
  let res := rawPackedProfile H K k count e
  (res.1 && fastCheck H k,BlockGrid.lowerEnvelope n res.2)

def packedPriceAt (P : BlockGrid) (K k : ℕ) (b : Bool) (i : ℕ) : ℕ :=
  (P.read b (i*k/K)).total

def packedTagNum (P : BlockGrid) (K k i z e : ℕ) : ℕ :=
  (∑ slot ∈ Ioc z e, SpectralChen.Intervals.Rows.Ordered.Grid.tick K slot*
    (S+packedPriceAt P K k false (i-slot)))+
    SpectralChen.Intervals.Rows.Ordered.Grid.extra K e*(S+packedPriceAt P K k false (i-e))

lemma packedProfile_valid (G : GRH) (H K k count e : ℕ) {Z : ℝ}
    (hH : H ≤ 4600) (hK : K ∣ 32) (hK0 : 0 < K) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8)
    (hZ : Z=(e:ℝ)/K) (hZ' : Z ≤ 460)
    (hc0 : count=29) (hZ0 : 4.875 ≤ Z)
    (hcheck : (packedProfile H K k count e).1=true) (symbol : Bool) :
    (packedProfile H K k count e).2.Valid (H*k/2+1) (r Z) H (50/193) (601/1000) 10000000
      (compactC (r Z) symbol) (fun _=>1) k := by
  have hv := actual_compact_vlower G hZ'
  have hcard := (actual_card_bound Z).trans (exp_le_exp.mpr hZ')
  have kh : 0 < k := by rcases hk with ⟨rfl,hHeven⟩|rfl|rfl|rfl <;> decide
  subst count
  have hP : ∀ t∈headTicks k 29, t.prime∈lowPrimes Z := by
    exact head_large_mem k (by linarith)
  simp only [packedProfile,Bool.and_eq_true] at hcheck ⊢
  obtain ⟨hraw,hfast⟩ := hcheck
  simp only [rawPackedProfile,show ¬29<29 by decide,ite_false,Bool.and_eq_true] at hraw ⊢
  obtain ⟨hhead,hcheck'⟩ := hraw
  have h := headPacked_valid G H k 29 Z hH hk (Or.inr (Or.inr rfl)) hv hcard hP hfast hhead symbol
  obtain ⟨w,hspec,hfull⟩ := compact_plan_assignment G (k:=k) hK hK0 hZ (by linarith)
  have ha : ∀ p,0 ≤ maskAmplitude (actualHead Z k 29) p := by intro p; unfold maskAmplitude; split <;> norm_num
  have hfinal : ∀ p,finalAmplitude (maskAmplitude (actualHead Z k 29)) (fullPlan K e) w p ≤ 1 := by rw [hfull]; simp
  have hp := replay_valid (headPacked H k 29) (H*k/2+1) H K k (r Z)
    (actual_r_ge_one Z) symbol hv hcard _ _ w hK0 kh ha hfinal hspec hcheck' h
  rw [hfull] at hp
  exact BlockGrid.prefix_valid (replay_fit _ _ _ _ _ hcheck') _ _ _ _ _ _ _ kh (by norm_num) hp

lemma compact_grid_floor {i K k : ℕ} (hK : 0 < K) (hk : 0 < k) :
    ((i*k/K:ℕ):ℝ)/k ≤ (i:ℝ)/K := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (i*k) K

lemma affine_total_eval (P : AffineNat) : P.eval 1 = (P.total:ℝ)/S := by
  unfold AffineNat.eval AffineNat.total
  push_cast
  ring

theorem compact_profile_F (G : GRH) {N Q : ℕ} (hN : Even N) (hNpos : 0 < N) (hQ : 0 < Q)
    (hL : 42 ≤ log N) {H K k count e i : ℕ}
    (hH : log N ≤ H) (hH' : H ≤ 4600) (hK : K∣32) (hK0 : 0 < K) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8)
    {Z : ℝ} (hZ : Z=(e:ℝ)/K) (hZL : Z ≤ log N/10)
    (hc0 : count=29) (hZ0 : 4.875 ≤ Z)
    (hcheck : (packedProfile H K k count e).1=true)
    (hi : i*k/K < H*k/2+1) (hx : log Q+(i:ℝ)/K ≤ log N/2)
    (hQnum : Q.primeFactors.card ≤ 2) (hbig : ∀ p∈Q.primeFactors,Z < log p) (hcN : N.Coprime Q) :
    1-16/1000000000000-(packedPriceAt (packedProfile H K k count e).2 K k true i:ℝ)/S ≤ (Q.totient:ℝ)*starProgression N Z Q (fun t => lowF (16384*Second.Rows.K (N-t) Z))/
        (((N:ℝ)/6)*activeSurvival N Z) := by
  have hH'' : (H:ℝ) ≤ 4600 := by exact_mod_cast hH'
  have hZ' : Z ≤ 460 := by linarith
  have kh : 0 < k := by rcases hk with ⟨rfl,hHeven⟩|rfl|rfl|rfl <;> decide
  have hv := actual_compact_vlower G hZ'
  have hs := packedProfile_valid G H K k count e hH' hK hK0 hk hZ hZ' hc0 hZ0 hcheck false
  have hx' : log Q+((i*k/K:ℕ):ℝ)/k ≤ log N/2 := by linarith [compact_grid_floor (i:=i) hK0 kh]
  have hf := compact_F_reading G hN hNpos hQ hL hZL hH hH'' hQnum hbig hcN hv (k:=k) (i:=i*k/K) hx' _
    (by simpa only [SpectralChen.Intervals.Rows.Quadratic.eta,show (0.601:ℝ)=601/1000 by norm_num] using hs true _ hi)
  simpa [packedPriceAt,affine_total_eval] using hf

theorem compact_profile_V (G : GRH) {N Q : ℕ} (hN : Even N) (hNpos : 0 < N) (hQ : 0 < Q)
    (hL : 42 ≤ log N) {H K k count e i : ℕ}
    (hH : log N ≤ H) (hH' : H ≤ 4600) (hK : K∣32) (hK0 : 0 < K) (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8)
    {Z : ℝ} (hZ : Z=(e:ℝ)/K) (hZL : Z ≤ log N/10)
    (hc0 : count=29) (hZ0 : 4.875 ≤ Z)
    (hcheck : (packedProfile H K k count e).1=true)
    (hi : i*k/K < H*k/2+1) (hx : log Q+(i:ℝ)/K ≤ log N/2)
    (hQnum : Q.primeFactors.card ≤ 2) (hbig : ∀ p∈Q.primeFactors,Z < log p) (hcN : N.Coprime Q) :
    (Q.totient:ℝ)*starProgression N Z Q (fun t => lowV (16384*Second.Rows.K (N-t) Z))/
        (((N:ℝ)/6)*activeSurvival N Z) ≤ 1+(packedPriceAt (packedProfile H K k count e).2 K k false i:ℝ)/S+2/10000000000000 := by
  have hH'' : (H:ℝ) ≤ 4600 := by exact_mod_cast hH'
  have hZ' : Z ≤ 460 := by linarith
  have kh : 0 < k := by rcases hk with ⟨rfl,hHeven⟩|rfl|rfl|rfl <;> decide
  have hv := actual_compact_vlower G hZ'
  have hs := packedProfile_valid G H K k count e hH' hK hK0 hk hZ hZ' hc0 hZ0 hcheck true
  have hx' : log Q+((i*k/K:ℕ):ℝ)/k ≤ log N/2 := by linarith [compact_grid_floor (i:=i) hK0 kh]
  have hf := compact_V_reading G hN hNpos hQ hL hZL hH hH'' hQnum hbig hcN hv (k:=k) (i:=i*k/K) hx' _
    (by simpa only [SpectralChen.Intervals.Rows.Quadratic.eta,show (0.601:ℝ)=601/1000 by norm_num] using hs false _ hi)
  simpa [packedPriceAt,affine_total_eval] using hf

end
end Second.Flow.Compact
