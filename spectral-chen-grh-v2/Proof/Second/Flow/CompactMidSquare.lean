import Second.Flow.CompactBudget

namespace Second.Flow.Compact

open Finset Real SignedReflection.Targets Second.Rows Second.Rows.ActualDensity
open SpectralChen.Resolvent.Finite.Middle (early_price inner_price second_price outer_charge)
open scoped Classical
noncomputable section

/-- Two resolved square ranges followed by the row-count estimate for the last range. -/
theorem compact_square_mid_early (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 56  ≤  log N) {H k e i j u : ℕ} (hH : log N  ≤  H) (hH' : H  ≤  4600)
    (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) (he : 156  ≤  e) (hj : 232  ≤  j) (hu : 352  ≤  u)
    (hju : j  ≤  u) (hui : 2*u  ≤  i) {Z : ℝ} (hZ : Z=(e:ℝ)/32) (hZL : Z  ≤  log N/10)
    (hcheck : (packedProfile H 32 k 29 e).1=true) (hi : i*k/32 < H*k/2+1)
    (hxi : (i:ℝ)/32  ≤  log N/2) (c : Cell N)
    (hcZ : c.Z=Z) (hch : c.h=16384) (hcB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z)
    (hcb : log N  ≤  c.b) {v : ℝ} (hv : 0 < v) (hv' : v  ≤  activeSurvival N Z) :
    (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2))  ≤ 
      (1+(packedPriceAt (packedProfile H 32 k 29 e).2 32 k false (i-2*j):ℝ)/S+2/10000000000000)*
        (0.23*exp (-Z)) +
      (1+(packedPriceAt (packedProfile H 32 k 29 e).2 32 k false (i-2*u):ℝ)/S+2/10000000000000)*
        (0.16*exp (-((j:ℝ)/32)))+(3/2:ℝ)*c.b/v*(0.1*exp (-((u:ℝ)/32))) := by
  let t : ℝ := (j:ℝ)/32
  let w : ℝ := (u:ℝ)/32
  have htw : t  ≤  w := by unfold t w; gcongr
  have hti : 2*j  ≤  i := le_trans (Nat.mul_le_mul_left 2 hju) hui
  have hjb : t  ≤  c.b := by unfold t; have h := (show (2:ℝ)*(j:ℝ)  ≤  i by exact_mod_cast hti); linarith
  have hub : w  ≤  c.b := by unfold w; have h := (show (2:ℝ)*(u:ℝ)  ≤  i by exact_mod_cast hui); linarith
  have hZ0 : 4.875  ≤  Z := by rw [hZ]; have h := (show (156:ℝ)  ≤  e by exact_mod_cast he); linarith
  have hZb : Z  ≤  c.b := by linarith
  let A := (activePrimes N Z).filter (fun q : ℕ=> log q  ≤  t)
  let D := (activePrimes N Z).filter (fun q : ℕ=> t < log q)
  let B := D.filter (fun q : ℕ=> log q  ≤  w)
  let C := D.filter (fun q : ℕ=> w < log q)
  have hA : A⊆activePrimes N Z := filter_subset _ _
  have hB : B⊆activePrimes N Z := (filter_subset _ _).trans (filter_subset _ _)
  have hC : C⊆activePrimes N c.Z := by rw [hcZ]; exact (filter_subset _ _).trans (filter_subset _ _)
  have h1 := compact_square_slice G hN hNpos hL hH hH' (by decide : (32:ℕ)∣32) (by decide) hk
    hZ hZL hZ0 hcheck hi hxi hti c hcZ hch hcB hcb A hA (fun q hq=> by
      push_cast; have ht := (mem_filter.mp hq).2; change log q  ≤  (j:ℝ)/32 at ht; linarith)
    (early_price G he hZ hZb) (fun q hq=>(mem_filter.mp (hA hq)).2.2.2)
  have h2 := compact_square_slice G hN hNpos hL hH hH' (by decide : (32:ℕ)∣32) (by decide) hk
    hZ hZL hZ0 hcheck hi hxi hui c hcZ hch hcB hcb B hB (fun q hq=> by
      push_cast; have ht := (mem_filter.mp hq).2; change log q  ≤  (u:ℝ)/32 at ht; linarith)
    (second_price G hj (show t=(j:ℝ)/32 from rfl) hjb) (fun q hq=>(mem_filter.mp (mem_filter.mp hq).1).2)
  have h3 := compact_square_tail hNpos c C hC (outer_charge G (show 11  ≤  w by unfold w; have hh := (show (352:ℝ)  ≤  u by exact_mod_cast hu); linarith) hub)
    (fun q hq=>(mem_filter.mp hq).2) hcb hv (by simpa [hcZ] using hv') (by simpa [hcZ] using hcB)
  rw [hcZ,←sum_filter_add_sum_filter_not (activePrimes N Z) (fun q : ℕ=>log q  ≤  t)]
  simp_rw [not_le]
  change (∑ q∈A,_) + (∑ q∈D,_)  ≤  _
  rw [←sum_filter_add_sum_filter_not D (fun q : ℕ=>log q  ≤  w)]
  simp_rw [not_le]
  change (∑ q∈A,_) + ((∑ q∈B,_)+(∑ q∈C,_))  ≤  _
  linarith only [h1,h2,h3]

/-- One resolved square range before the large square tail. -/
theorem compact_square_mid_late (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 56  ≤  log N) {H k e i u : ℕ} (hH : log N  ≤  H) (hH' : H  ≤  4600)
    (hk : (k=1 ∧ 2∣H) ∨ k=2 ∨ k=4 ∨ k=8) (he : 200  ≤  e) (hu : 352  ≤  u)
    (hui : 2*u  ≤  i) {Z : ℝ} (hZ : Z=(e:ℝ)/32) (hZL : Z  ≤  log N/10)
    (hcheck : (packedProfile H 32 k 29 e).1=true) (hi : i*k/32 < H*k/2+1)
    (hxi : (i:ℝ)/32  ≤  log N/2) (c : Cell N)
    (hcZ : c.Z=Z) (hch : c.h=16384) (hcB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z)
    (hcb : log N  ≤  c.b) {v : ℝ} (hv : 0 < v) (hv' : v  ≤  activeSurvival N Z) :
    (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2))  ≤ 
      (1+(packedPriceAt (packedProfile H 32 k 29 e).2 32 k false (i-2*u):ℝ)/S+2/10000000000000)*
        (0.18*exp (-Z))+(3/2:ℝ)*c.b/v*(0.1*exp (-((u:ℝ)/32))) := by
  let w : ℝ := (u:ℝ)/32
  have hub : w  ≤  c.b := by unfold w; have h := (show (2:ℝ)*(u:ℝ)  ≤  i by exact_mod_cast hui); linarith
  have hZ0 : 4.875  ≤  Z := by rw [hZ]; have h := (show (200:ℝ)  ≤  e by exact_mod_cast he); linarith
  have hZb : Z  ≤  c.b := by linarith
  let A := (activePrimes N Z).filter (fun q : ℕ=> log q  ≤  w)
  let B := (activePrimes N Z).filter (fun q : ℕ=> w < log q)
  have hA : A⊆activePrimes N Z := filter_subset _ _
  have hB : B⊆activePrimes N c.Z := by rw [hcZ]; exact filter_subset _ _
  have h1 := compact_square_slice G hN hNpos hL hH hH' (by decide : (32:ℕ)∣32) (by decide) hk
    hZ hZL hZ0 hcheck hi hxi hui c hcZ hch hcB hcb A hA (fun q hq=> by
      push_cast; have ht := (mem_filter.mp hq).2; change log q  ≤  (u:ℝ)/32 at ht; linarith)
    (inner_price G he hZ hZb) (fun q hq=>(mem_filter.mp (hA hq)).2.2.2)
  have h2 := compact_square_tail hNpos c B hB (outer_charge G (show 11  ≤  w by unfold w; have hh := (show (352:ℝ)  ≤  u by exact_mod_cast hu); linarith) hub)
    (fun q hq=>(mem_filter.mp hq).2) hcb hv (by simpa [hcZ] using hv') (by simpa [hcZ] using hcB)
  rw [hcZ,←sum_filter_add_sum_filter_not (activePrimes N Z) (fun q : ℕ=>log q  ≤  w)]
  simp_rw [not_le]
  change (∑ q∈A,_) + (∑ q∈B,_)  ≤  _
  linarith only [h1,h2]

end
end Second.Flow.Compact


