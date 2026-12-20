import Second.Flow.CompactOrdinary
import Second.Flow.HighPairs
import Second.Flow.StreamCheck
import Second.Frames.CompactFRowRead

namespace Second.Flow.Compact

open Finset Real SignedReflection.Targets Second.Rows Second.Rows.ActualDensity
open Second.Frames.CompactPrincipal (NumericRow numericRows)
open scoped Classical
noncomputable section

/-- The high compact row uses the actual reflected subcell cutoff. The
ordinary source and mark prices are inherited from the checked mother
cell, whose left clock endpoint is no larger than the subcell endpoint. -/
theorem compact_high_positive_of_prices (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 106 ≤ log N) (hR : log N < 4600)
    (prices : ∀ a∈cells, 106*128≤a.lo → (packedProfile a.H a.K a.k 29 a.endpoint).1=true ∧
      packedPriceAt (packedProfile a.H a.K a.k 29 a.endpoint).2 a.K a.k true a.root ≤ a.neg ∧
      packedPriceAt (packedProfile a.H a.K a.k 29 a.endpoint).2 a.K a.k false (a.root-a.markY) ≤ a.posY ∧
      packedTagNum (packedProfile a.H a.K a.k 29 a.endpoint).2 a.K a.k a.root a.endpoint a.markY ≤ a.tagY) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  obtain ⟨p,hp,ha,hb⟩ := highPairs_cover hL hR
  obtain ⟨hr,hc,hgeom,hgap⟩ := highPair_read hp
  let r := p.1
  let a := p.2
  change r∈numericRows at hr
  change a∈cells at hc
  change (r.lo:ℝ)/256 ≤ log N at ha
  change log N < (r.hi:ℝ)/256 at hb
  obtain ⟨h106,hparentlo,hparenthi,hiz,hiy,hZhigh,hZdiv,hYbig,hZY,hYmajor,heY,hYi,hidx,hprice⟩ := hgeom
  change 2*a.lo ≤ r.lo at hparentlo
  change r.hi ≤ 2*a.hi at hparenthi
  obtain ⟨h56,ha_lt,hHi,hHcap,hK,hK0,hk,he,hy,hroot,hZlin,hZsmall,hYlin,hcut,hdim,hdim',_,_⟩ := cell_geometry hc
  have hlo : (a.lo:ℝ)/128 ≤ log N := by
    have h := (show (2:ℝ)*a.lo ≤ r.lo by exact_mod_cast hparentlo)
    linarith
  have hhi : (r.hi:ℝ)/256 ≤ (a.hi:ℝ)/128 := by
    have h := (show (r.hi:ℝ) ≤ 2*a.hi by exact_mod_cast hparenthi)
    linarith
  let Z : ℝ := (a.iz:ℝ)/128
  let Y : ℝ := (a.iy:ℝ)/128
  let b : ℝ := (r.hi:ℝ)/256
  let M : ℝ := max Z (b/2-Y)
  have hbb : log N < b := hb
  have hbpos : 0 ≤ b := by linarith only [hbb,hL]
  have hZ0 : 9.875 ≤ Z := by unfold Z; have h := (show (1264:ℝ) ≤ a.iz by exact_mod_cast hZhigh); linarith
  have hY0 : 35.875 ≤ Y := by unfold Y; have h := (show (4592:ℝ) ≤ a.iy by exact_mod_cast hYbig); linarith
  have hZY' : Z ≤ Y := by unfold Z Y; have h := (show (a.iz:ℝ) ≤ a.iy by exact_mod_cast hZY); linarith
  have hbY : (30/100:ℝ)*b ≤ Y := by
    have h := (show (3:ℝ)*r.hi ≤ 10*r.iy by exact_mod_cast hYmajor)
    have h' := (show (2:ℝ)*a.iy=r.iy by exact_mod_cast hiy)
    unfold b Y; linarith
  have hM0 : Z ≤ M := le_max_left _ _
  have hM1 : M ≤ Y := max_le hZY' (by linarith only [hbY,hbpos])
  have hcut' : b ≤ Z+3*Y := by
    have h := (show (a.hi:ℝ) ≤ a.iz+3*a.iy by exact_mod_cast hcut)
    unfold b Z Y; linarith
  have hcut₂ : b ≤ 2*M+2*Y := by linarith only [le_max_right Z (b/2-Y)]
  have hdim0 : b ≤ 19*Z := by
    have h := (show (a.hi:ℝ) ≤ 19*a.iz by exact_mod_cast hdim)
    unfold b Z; linarith
  have hdim1 : log N < 13*Z := by
    have h := (show (a.hi:ℝ) < 13*a.iz by exact_mod_cast hdim')
    unfold Z; linarith
  have hZL : Z ≤ log N/10 := by
    have h := (show (10:ℝ)*a.iz ≤ a.lo by exact_mod_cast hZlin)
    unfold Z; linarith
  have hKreal : 0 < (a.K:ℝ) := by exact_mod_cast hK0
  have hZ : Z=(a.endpoint:ℝ)/a.K := by
    unfold Z
    have hh := (show (128:ℝ)*a.endpoint=(a.iz:ℝ)*a.K by exact_mod_cast he)
    field_simp [hKreal.ne']; linarith only [hh]
  have hY : Y=(a.markY:ℝ)/a.K := by
    unfold Y
    have hh := (show (128:ℝ)*a.markY=(a.iy:ℝ)*a.K by exact_mod_cast hy)
    field_simp [hKreal.ne']; linarith only [hh]
  have hH : log N ≤ a.H := by
    have h := (show (a.hi:ℝ) ≤ 128*a.H by exact_mod_cast hHi)
    linarith
  have hxi : (a.root:ℝ)/a.K ≤ log N/2 := by
    have hh : a.root*256 ≤ a.lo*a.K := by rw [hroot]; exact Nat.div_mul_le_self _ _
    have hhc := (show (a.root:ℝ)*256 ≤ (a.lo:ℝ)*a.K by exact_mod_cast hh)
    have hht := mul_le_mul_of_nonneg_right hlo hKreal.le
    rw [div_le_iff₀ hKreal]
    nlinarith only [hhc,hht]
  have hZgrid : ∃ j : ℕ,Z=(j:ℝ)/32  ∧  200 ≤ j := by
    obtain ⟨j,hj⟩ := hZdiv
    refine ⟨j,?_,by omega⟩
    unfold Z
    rw [hj]; push_cast; ring
  have h53 : log 53 ≤ Z := by
    have h := log_le_log (by norm_num : (0:ℝ) < 53) (by norm_num : (53:ℝ) ≤ 2^6)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have hb0 : 14 ≤ b := by change log N < b at hb; linarith
  let c := shortPhysicalCell N Z M Y b hNpos hb0 (by linarith : 0 ≤ Z) hM0 hM1 hb hcut' hcut₂ hdim0
  have hB : c.Bstar=((N:ℝ)/6)*activeSurvival N Z := rfl
  obtain ⟨hcheck,hn,huv,ht⟩ := prices a hc h106
  have hpos := huv.trans hprice
  have hSq := compact_square_high G hN hNpos hL hH hHcap hK hK0 hk hZ hZL hZ0 hcheck hidx hxi hYi
    c rfl hY rfl hB hb.le hY0 (by linarith only [hZL,hbb] : Z ≤ b/10) hbY hpos hZgrid
  have hpOrd := compact_ordinary_prices G hN hNpos (by linarith) hH hHcap hK hK0 hk hZ hZL (by linarith) hcheck
    hidx hxi heY hYi c rfl hY rfl hB hn ht (by norm_num : 0 ≤ (0.000640201:ℝ)) hSq
  have hZr : c.Z=(r.iz:ℝ)/256 := by
    change Z=_; unfold Z; have h := (show (2:ℝ)*a.iz=r.iz by exact_mod_cast hiz); linarith
  have hYr : c.Y=(r.iy:ℝ)/256 := by
    change Y=_; unfold Y; have h := (show (2:ℝ)*a.iy=r.iy by exact_mod_cast hiy); linarith
  have hB' : c.Bstar=((N:ℝ)/6)*SpectralChen.Intervals.Rows.V N (exp c.Z) := by
    rw [hB,activeSurvival_eq_V]; rfl
  have hf3 := NumericRow.reflected_F3 G hNpos (even_iff_two_dvd.mp hN) r hr c ha hb.le hZr hYr rfl hB'
  have hf3' : c.F₃ ≤ (r.fee:ℝ)/10^9 := by norm_num [Second.Frames.CompactPrincipal.feeScale] at hf3 ⊢; exact hf3
  apply shortPhysical_positive Z M Y b hNpos hb0 (by linarith) hM0 hM1 hb hcut' hcut₂ hdim0 hdim1 h53
    (fLoss:=16/1000000000000+(a.neg:ℝ)/S)
    (book:=(1+2/10000000000000)*(a.tagY:ℝ)/((S:ℝ)^2*2)+0.000640201)
    (f3:=(r.fee:ℝ)/10^9) (restore:=1/50000)
    (by positivity) (by positivity) (by positivity) (by norm_num) hpOrd.1 hpOrd.2.1 hf3' hpOrd.2.2
  exact highGap_real hgap

end
end Second.Flow.Compact




