import Second.Flow.MidSquareRead
import Second.Flow.CompactCreditBudget
import Second.Flow.StreamCheck

namespace Second.Flow.Compact
open Finset Real SignedReflection.Targets Second.Rows Second.Rows.ActualDensity
open scoped Classical
noncomputable section

/-- The physical middle row, including the once-only inactive-prime
credit below 67 and all square and restoration costs. -/
theorem compact_mid_positive_of_prices (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 56 ≤ log N) (hR : log N < 106)
    (prices : ∀ a∈cells, a.lo < 106*128 → (packedProfile a.H a.K a.k 29 a.endpoint).1=true  ∧ 
      packedPriceAt (packedProfile a.H a.K a.k 29 a.endpoint).2 a.K a.k true a.root ≤ a.neg  ∧ 
      packedPriceAt (packedProfile a.H a.K a.k 29 a.endpoint).2 a.K a.k false (a.root-a.markY) ≤ a.posY  ∧ 
      packedPriceAt (packedProfile a.H a.K a.k 29 a.endpoint).2 a.K a.k false
        (a.root-(if midEarly a then a.markY-160 else a.markY)) ≤ a.posSq1  ∧ 
      packedPriceAt (packedProfile a.H a.K a.k 29 a.endpoint).2 a.K a.k false (a.root-a.markY-96) ≤ a.posSq2  ∧ 
      packedTagNum (packedProfile a.H a.K a.k 29 a.endpoint).2 a.K a.k a.root a.endpoint a.markY ≤ a.tagY)
    (reflected : ∀ p∈midPairs, ∀ c : Cell N,
      (p.2.lo:ℝ)/128 ≤ log N → log N ≤ (p.2.hi:ℝ)/128 →
      c.Z=(p.2.iz:ℝ)/128 → c.Y=(p.2.iy:ℝ)/128 → c.b=(p.2.hi:ℝ)/128 →
      c.Bstar=((N:ℝ)/6)*activeSurvival N c.Z →
      ∃ fee : ℝ, 0 ≤ fee  ∧  c.F₃ ≤ fee+(if midEarly p.2 then inactiveCredit N c.Z c.Y/2 else 0)  ∧ 
        (16/1000000000000+(p.2.neg:ℝ)/S)+(1+2/10000000000000)*(p.2.tagY:ℝ)/((S:ℝ)^2*2)+
        (midSquareCost p:ℝ)+fee+1/50000 < 1-0.00230) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  obtain ⟨p,hp,ha,hb⟩:=midPairs_cover hL hR
  obtain ⟨hc,hgeo,hdata⟩:=midPair_read hp
  let a := p.2
  change a∈cells at hc
  change (a.lo:ℝ)/128 ≤ log N at ha
  change log N < (a.hi:ℝ)/128 at hb
  have hgeoCopy := hgeo
  obtain ⟨h56,h106,_,_,hK,hk,_,_,he156,hZY,hMcut,heY,hyroot,hidx,hcase⟩ := hgeo
  change a.hi ≤ 106*128 at h106
  change a.K=32 at hK
  change a.iz ≤ a.iy at hZY
  change a.hi ≤ 4*a.iy at hMcut
  change a.endpoint < a.markY at heY
  change a.markY+96 ≤ a.root at hyroot
  change a.root*a.k/a.K < a.H*a.k/2+1 at hidx
  obtain ⟨h56',ha_lt,hHi,hHcap,hKd,hK0,hk',he,hy,hroot,hZlin,hZsmall,hYlin,hcut,hdim,hdim',_,_⟩ := cell_geometry hc
  have ha106 : a.lo < 106*128 := by omega
  let Z : ℝ := (a.iz:ℝ)/128
  let Y : ℝ := (a.iy:ℝ)/128
  let b : ℝ := (a.hi:ℝ)/128
  let M : ℝ := max Z (b/2-Y)
  have hbb : log N < b := hb
  have hb0 : 14 ≤ b := by linarith only [hL,hbb]
  have hZ0 : 4.875 ≤ Z := by unfold Z; have h := (show (624:ℝ) ≤ a.iz by exact_mod_cast hZsmall); linarith
  have hZnonneg : 0 ≤ Z := by linarith only [hZ0]
  have hZY' : Z ≤ Y := by unfold Z Y; have h := (show (a.iz:ℝ) ≤ a.iy by exact_mod_cast hZY); linarith
  have hM0 : Z ≤ M := le_max_left _ _
  have hM1 : M ≤ Y := by apply max_le hZY'; unfold b Y; have h := (show (a.hi:ℝ) ≤ 4*a.iy by exact_mod_cast hMcut); linarith
  have hcut' : b ≤ Z+3*Y := by unfold b Z Y; have h := (show (a.hi:ℝ) ≤ a.iz+3*a.iy by exact_mod_cast hcut); linarith
  have hcut₂ : b ≤ 2*M+2*Y := by linarith only [le_max_right Z (b/2-Y)]
  have hdim0 : b ≤ 19*Z := by unfold b Z; have h := (show (a.hi:ℝ) ≤ 19*a.iz by exact_mod_cast hdim); linarith
  have hdim1 : log N < 13*Z := by unfold Z; have h := (show (a.hi:ℝ) < 13*a.iz by exact_mod_cast hdim'); linarith
  have hZL : Z ≤ log N/10 := by unfold Z; have h := (show (10:ℝ)*a.iz ≤ a.lo by exact_mod_cast hZlin); linarith
  have hK' : a.K=32 := hK
  have hZ : Z=(a.endpoint:ℝ)/32 := by
    rw [hK'] at he
    have h := (show (128:ℝ)*a.endpoint=(a.iz:ℝ)*32 by exact_mod_cast he)
    unfold Z; linarith
  have hY : Y=(a.markY:ℝ)/32 := by
    rw [hK'] at hy
    have h := (show (128:ℝ)*a.markY=(a.iy:ℝ)*32 by exact_mod_cast hy)
    unfold Y; linarith
  have hH : log N ≤ a.H := by have h := (show (a.hi:ℝ) ≤ 128*a.H by exact_mod_cast hHi); linarith
  have hxi : (a.root:ℝ)/32 ≤ log N/2 := by
    rw [hK'] at hroot
    have hh : a.root*256 ≤ a.lo*32 := by rw [hroot]; exact Nat.div_mul_le_self _ _
    have h := (show (a.root:ℝ)*256 ≤ (a.lo:ℝ)*32 by exact_mod_cast hh)
    linarith
  have hidx' : a.root*a.k/32 < a.H*a.k/2+1 := by simpa only [hK'] using hidx
  have hyi : a.markY ≤ a.root := by exact (Nat.le_add_right _ _).trans hyroot
  have h53 : log 53 ≤ Z := by
    have h := log_le_log (by norm_num : (0:ℝ) < 53) (by norm_num : (53:ℝ) ≤ 2^6)
    rw [log_pow] at h; norm_num at h; linarith [log_two_lt_d9]
  let c := shortPhysicalCell N Z M Y b hNpos hb0 hZnonneg hM0 hM1 hb hcut' hcut₂ hdim0
  have hB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z := rfl
  obtain ⟨hcheck,hn,hu,hU1,hU2,ht⟩:=prices a hc ha106
  simp only [hK'] at hcheck hn hu hU1 hU2 ht
  have hSq := mid_square_price G hN hNpos hL p hgeoCopy hdata hH hHcap hZ hZL hcheck hidx' hxi c rfl rfl hB hb.le rfl hU1 hU2
  let Q : ℝ := midSquareCost p
  have hQ : 0 ≤ Q := by unfold Q midSquareCost; split_ifs <;> positivity
  have hOrd := compact_ordinary_prices G hN hNpos hL hH hHcap (by decide : (32:ℕ)∣32) (by decide) hk' hZ hZL hZ0
    hcheck hidx' hxi heY hyi c rfl hY rfl hB hn ht hQ hSq
  obtain ⟨fee,hfee,hF3,hgap⟩ := reflected p hp c ha hb.le rfl rfl rfl hB
  let U : ℝ := (1+2/10000000000000)*(a.tagY:ℝ)/(S:ℝ)^2
  have hU : 0 ≤ U := by unfold U; positivity
  have hUeq : U/2=(1+2/10000000000000)*(a.tagY:ℝ)/((S:ℝ)^2*2) := by unfold U; field_simp [priceScale_real_pos.ne'] <;> ring
  by_cases hmid : midEarly a=true
  · have hcbook := compact_credit_book G hN hNpos hL hH hHcap (by decide : (32:ℕ)∣32) (by decide) hk' hZ hZL hZ0
      hcheck hidx' hxi heY hyi c rfl hY rfl hB ht hQ hSq
    let D := inactiveCredit N Z Y
    have hD : 0 ≤ D := inactiveCredit_nonneg _ _ _
    have hWD : 0 ≤ U-D := hcbook.1
    have hF3' : c.F₃ ≤ fee+D/2 := by
      simp only [show midEarly p.2=true from hmid,ite_true] at hF3
      change c.F₃ ≤ fee+inactiveCredit N Z Y/2 at hF3
      exact hF3
    apply shortPhysical_positive Z M Y b hNpos hb0 hZnonneg hM0 hM1 hb hcut' hcut₂ hdim0 hdim1 h53
      (fLoss:=16/1000000000000+(a.neg:ℝ)/S) (book:=(U-D)/2+Q) (f3:=fee+D/2) (restore:=1/50000)
      (by positivity) (by positivity) (by positivity) (by norm_num) hOrd.1 hcbook.2 hF3' hOrd.2.2
    change (16/1000000000000+(a.neg:ℝ)/S)+((U-D)/2+Q)+(fee+D/2)+1/50000 < 1-0.00230
    linarith only [hgap,hUeq]
  · have hmid' : midEarly a=false := Bool.eq_false_iff.mpr hmid
    have hF3' : c.F₃ ≤ fee := by simpa only [show midEarly p.2=false from hmid',Bool.false_eq_true,ite_false,add_zero] using hF3
    apply shortPhysical_positive Z M Y b hNpos hb0 hZnonneg hM0 hM1 hb hcut' hcut₂ hdim0 hdim1 h53
      (fLoss:=16/1000000000000+(a.neg:ℝ)/S) (book:=(1+2/10000000000000)*(a.tagY:ℝ)/((S:ℝ)^2*2)+Q)
      (f3:=fee) (restore:=1/50000) (by positivity) (by positivity) hfee (by norm_num) hOrd.1 hOrd.2.1 hF3' hOrd.2.2
    linarith only [hgap]

end
end Second.Flow.Compact




