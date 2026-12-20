import Second.Flow.MidChecks

namespace Second.Flow.Compact
open Finset Real SignedReflection.Targets Second.Rows Second.Rows.ActualDensity
open scoped Classical
noncomputable section

/-- Directed square price in a middle cell, using the same support
clock as its ordinary one-mark price. -/
theorem mid_square_price (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N) (hL : 56 ≤ log N)
    (p : MidSquareData×CellData) (hg : midGeometry p) (hd : midExpGood p)
    (hH : log N ≤ p.2.H) (hH' : p.2.H ≤ 4600) {Z : ℝ} (hZ : Z=(p.2.endpoint:ℝ)/32) (hZL : Z ≤ log N/10)
    (hcheck : (packedProfile p.2.H 32 p.2.k 29 p.2.endpoint).1=true)
    (hi : p.2.root*p.2.k/32 < p.2.H*p.2.k/2+1) (hx : (p.2.root:ℝ)/32 ≤ log N/2)
    (c : Cell N) (hcZ : c.Z=Z) (hch : c.h=16384) (hcB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z)
    (hcb : log N ≤ c.b) (hcb' : c.b=(p.2.hi:ℝ)/128)
    (hprice1 : packedPriceAt (packedProfile p.2.H 32 p.2.k 29 p.2.endpoint).2 32 p.2.k false
      (p.2.root-(if midEarly p.2 then p.2.markY-160 else p.2.markY)) ≤ p.2.posSq1)
    (hprice2 : packedPriceAt (packedProfile p.2.H 32 p.2.k 29 p.2.endpoint).2 32 p.2.k false
      (p.2.root-p.2.markY-96) ≤ p.2.posSq2) :
    (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ (midSquareCost p:ℝ) := by
  obtain ⟨_,_,_,_,_,hk,_,hy,he,_,_,_,hyroot,_,hcase⟩:=hg
  obtain ⟨hv,hvtest,hex,hf,hg⟩:=hd
  let a := p.2
  change a.markY+96 ≤ a.root at hyroot
  have hScale : (normalScale:ℝ)=10^10 := by norm_num [normalScale]
  let v : ℝ := (p.1.v:ℝ)/normalScale
  let P := (packedProfile a.H 32 a.k 29 a.endpoint).2
  have hk' : (a.k=1 ∧ 2∣a.H) ∨ a.k=2 ∨ a.k=4 ∨ a.k=8 := Or.inr (Or.inr (Or.inr hk))
  have hv0 : 0 < v := by unfold v; positivity
  have hv' : v ≤ activeSurvival N Z := mid_dim_lower G hvtest hZ
  have hE : exp (-Z) ≤ (p.1.ex:ℝ)/normalScale := by rw [hZ]; exact mid_exp_bound hex
  have hT := mid_exp_bound hf
  obtain ⟨m,hm⟩ := hy
  by_cases hc : midEarly a=true
  · simp only [show midEarly p.2=true from hc,ite_true] at hcase hprice1
    obtain ⟨hj,hu,hju,hy0⟩ := hcase
    have hj' : 2*midJ a=a.markY-160 := by unfold midJ; change a.markY=2*m at hm; omega
    have hu' : 2*midU a=a.markY+96 := by unfold midU; rw [hc]; simp only [if_true]; change a.markY=2*m at hm; omega
    have hui : 2*midU a ≤ a.root := by rw [hu']; exact hyroot
    have h1 : packedPriceAt P 32 a.k false (a.root-2*midJ a) ≤ a.posSq1 := by rw [hj']; exact hprice1
    have h2 : packedPriceAt P 32 a.k false (a.root-2*midU a) ≤ a.posSq2 := by rw [hu',←Nat.sub_sub]; exact hprice2
    have hp1 : (packedPriceAt P 32 a.k false (a.root-2*midJ a):ℝ)/S ≤ (a.posSq1:ℝ)/S := div_le_div_of_nonneg_right (by exact_mod_cast h1) priceScale_real_pos.le
    have hp2 : (packedPriceAt P 32 a.k false (a.root-2*midU a):ℝ)/S ≤ (a.posSq2:ℝ)/S := div_le_div_of_nonneg_right (by exact_mod_cast h2) priceScale_real_pos.le
    have hG := mid_exp_bound (hg hc)
    have hSq := compact_square_mid_early G hN hNpos hL hH hH' hk' he hj hu hju hui hZ hZL hcheck hi hx c hcZ hch hcB hcb hv0 hv'
    refine hSq.trans ?_
    unfold midSquareCost
    simp only [show midEarly p.2=true from hc,ite_true]
    push_cast
    rw [←hcb',←hScale]
    change (1+(_ :ℝ)/S+2/10000000000000)*(0.23*exp (-Z))+
      (1+(_ :ℝ)/S+2/10000000000000)*(0.16*exp (-((midJ a:ℝ)/32)))+(3/2:ℝ)*c.b/v*(0.1*exp (-((midU a:ℝ)/32)))  ≤  _
    have hpA : 0 ≤ (3/2:ℝ)*c.b/v := by have hb := (log_natCast_nonneg N).trans hcb; positivity
    have h1' := mul_le_mul (show 1+(packedPriceAt P 32 a.k false (a.root-2*midJ a):ℝ)/S+2/10000000000000 ≤ 1+(a.posSq1:ℝ)/S+2/10000000000000 by linarith only [hp1])
      (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 0.23)) (by positivity) (by positivity)
    have h2' := mul_le_mul (show 1+(packedPriceAt P 32 a.k false (a.root-2*midU a):ℝ)/S+2/10000000000000 ≤ 1+(a.posSq2:ℝ)/S+2/10000000000000 by linarith only [hp2])
      (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 0.16)) (by positivity) (by positivity)
    have h3' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 0.1)) hpA
    change _  ≤  (1+(a.posSq1:ℝ)/S+2/10000000000000)*0.23*((p.1.ex:ℝ)/normalScale)+
      (1+(a.posSq2:ℝ)/S+2/10000000000000)*0.16*((p.1.g:ℝ)/normalScale)+(3/2:ℝ)*c.b/v*(0.1*((p.1.f:ℝ)/normalScale))
    nlinarith only [h1',h2',h3']
  · have hc' : midEarly a=false := Bool.eq_false_iff.mpr hc
    simp only [show midEarly p.2=false from hc',Bool.false_eq_true,ite_false] at hcase hprice1
    obtain ⟨he',hu⟩ := hcase
    have hu' : 2*midU a=a.markY := by unfold midU; rw [hc']; simp only [Bool.false_eq_true,ite_false]; change a.markY=2*m at hm; omega
    have hui : 2*midU a ≤ a.root := by rw [hu']; omega
    have h1 : packedPriceAt P 32 a.k false (a.root-2*midU a) ≤ a.posSq1 := by rw [hu']; exact hprice1
    have hp1 : (packedPriceAt P 32 a.k false (a.root-2*midU a):ℝ)/S ≤ (a.posSq1:ℝ)/S := div_le_div_of_nonneg_right (by exact_mod_cast h1) priceScale_real_pos.le
    have hSq := compact_square_mid_late G hN hNpos hL hH hH' hk' he' hu hui hZ hZL hcheck hi hx c hcZ hch hcB hcb hv0 hv'
    refine hSq.trans ?_
    unfold midSquareCost
    simp only [show midEarly p.2=false from hc',Bool.false_eq_true,ite_false]
    push_cast
    rw [←hcb',←hScale]
    have hpA : 0 ≤ (3/2:ℝ)*c.b/v := by have hb := (log_natCast_nonneg N).trans hcb; positivity
    have h1' := mul_le_mul (show 1+(packedPriceAt P 32 a.k false (a.root-2*midU a):ℝ)/S+2/10000000000000 ≤ 1+(a.posSq1:ℝ)/S+2/10000000000000 by linarith only [hp1])
      (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 0.18)) (by positivity) (by positivity)
    have h2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 0.1)) hpA
    change _  ≤  (1+(a.posSq1:ℝ)/S+2/10000000000000)*0.18*((p.1.ex:ℝ)/normalScale)+0+(3/2:ℝ)*c.b/v*(0.1*((p.1.f:ℝ)/normalScale))
    nlinarith only [h1',h2']

end
end Second.Flow.Compact


