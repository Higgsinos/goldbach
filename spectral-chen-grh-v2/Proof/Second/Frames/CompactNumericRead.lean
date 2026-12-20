import Second.Frames.CompactNumeric
import Second.Frames.CompactEndpoint
import Second.Frames.CompactGram

/-! Transfer of every directed rational witness into the real Gram and
trace price. The floor in the column cutoff is charged explicitly. -/
open Real
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
namespace Second.Frames.CompactPrincipal
noncomputable section

namespace NumericRow

theorem a_cast (r : NumericRow) : (r.a:ℝ)=(r.lo:ℝ)/256 := by simp [a]
theorem b_cast (r : NumericRow) : (r.b:ℝ)=(r.hi:ℝ)/256 := by simp [b]
theorem Z_cast (r : NumericRow) : (r.Z:ℝ)=(r.iz:ℝ)/256 := by simp [Z]
theorem Y_cast (r : NumericRow) : (r.Y:ℝ)=(r.iy:ℝ)/256 := by simp [Y]
theorem H_cast (r : NumericRow) : (r.H:ℝ)=(r.hnum:ℝ)/hScale := by simp [H]
theorem zDecay_cast (r : NumericRow) : (r.zDecay:ℝ)=(r.zexp:ℝ)/rScale := by simp [zDecay]
theorem wDecay_cast (r : NumericRow) : (r.wDecay:ℝ)=(r.wexp:ℝ)/rScale := by simp [wDecay]
theorem rootBound_cast (r : NumericRow) : (r.rootBound:ℝ)=(r.root:ℝ)/rScale := by simp [rootBound]
theorem principal_cast (r : NumericRow) : (r.principal:ℝ)=(r.m:ℝ)/D := by simp [principal]
theorem sigma_cast (r : NumericRow) : (r.sigma:ℝ)=(r.s:ℝ)/D := by simp [sigma]
theorem feeBound_cast (r : NumericRow) : (r.feeBound:ℝ)=(r.fee:ℝ)/feeScale := by simp [feeBound]

theorem P_cast (r : NumericRow) : (r.P:ℝ)=Moment.price (0.60+0.5*((r.H:ℝ)+3.402)) 0.5 := by
  unfold P c Moment.price
  push_cast
  ring

theorem hs_cast (r : NumericRow) : (r.hs:ℝ)=(4/15)*((0.36:ℝ)^2*((r.H:ℝ)/2+2.3)+8.01*1.14^2) := by
  unfold hs
  push_cast
  ring

theorem deltaFactor_cast (r : NumericRow) : (r.deltaFactor:ℝ)=6*0.368*(r.P:ℝ)/(r.b:ℝ)^2 := by
  unfold deltaFactor
  push_cast
  ring

theorem eta_cast (r : NumericRow) : (r.eta:ℝ)=1-3*(r.zDecay:ℝ)/(1-(r.zDecay:ℝ)) := by
  unfold eta
  push_cast
  ring

theorem formula_cast (r : NumericRow) : (r.formula:ℝ)=1e-8+(1.322/0.738)*(r.Z:ℝ)/((r.H:ℝ)/2+2.0299999)*
    ((r.principal:ℝ)+(r.deltaFactor:ℝ)*(r.rootBound:ℝ))/(r.eta:ℝ)^2 := by
  unfold formula
  push_cast
  ring

theorem H_real_ge (r : NumericRow) (hr : r.good) : (36:ℝ)≤r.H := by exact_mod_cast hr.1.1

theorem Z_real_pos (r : NumericRow) (hr : r.good) : (0:ℝ)<r.Z := by
  rw [Z_cast]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hZ,_,_,_⟩:=hr.1
  have h : (2528:ℝ)≤r.iz := by exact_mod_cast hZ
  have hz : (0:ℝ)<r.iz := by linarith
  positivity

theorem b_real_pos (r : NumericRow) (hr : r.good) : (0:ℝ)<r.b := by
  rw [b_cast]
  obtain ⟨_,_,_,_,_,_,_,_,h1,h2,_,_,_,_⟩:=hr.1
  have h3 : 0<r.hi := by omega
  have h4 : (0:ℝ)<r.hi := by exact_mod_cast h3
  positivity
set_option maxHeartbeats 3000000 in
theorem compact_formula_price (r : NumericRow) (hr : r.good) :
    let U:=compactU (r.H:ℝ)
    (1.322/0.738)*(r.Z:ℝ)/(log U+2.03)*
      (((r.principal:ℝ)+6*(r.b:ℝ)*(r.P:ℝ)*exp ((r.H:ℝ)-(r.a:ℝ)/2)*
        √((r.sigma:ℝ)*0.17^2+0.12*exp ((r.b:ℝ)-2*(r.Y:ℝ)-(r.H:ℝ))*compactHS U))/(1-3/(exp (r.Z:ℝ)-1))^2)
    +1e-8≤(r.feeBound:ℝ) := by
  let a:ℝ:=r.a
  let b:ℝ:=r.b
  let Z:ℝ:=r.Z
  let Y:ℝ:=r.Y
  let H:ℝ:=r.H
  let U:=compactU H
  let P:ℝ:=r.P
  let σ:ℝ:=r.sigma
  let M:ℝ:=r.principal
  have hH : 36≤H := H_real_ge r hr
  have hZ : 0<Z := Z_real_pos r hr
  have hb : 0<b := b_real_pos r hr
  have hP : 0≤P := by
    dsimp [P]
    rw [P_cast]
    unfold Moment.price
    positivity
  have hσ : 0≤σ := by dsimp [σ]; rw [sigma_cast]; positivity
  have hM : 0≤M := by dsimp [M]; rw [principal_cast]; positivity
  have hU:=compactU_large hH
  have hu : 0<(U:ℝ) := by exact_mod_cast (show 0<U by change 16000000≤U at hU; omega)
  have hUlog : log U≤H/2 := (log_le_log hu (Nat.floor_le (exp_pos (H/2)).le)).trans_eq (log_exp _)
  have hUlog' := compactU_log_floor hH
  have hd : exp (b-2*Y-H)≤(r.wDecay:ℝ) := by
    dsimp [b,Y,H]
    rw [b_cast,Y_cast,H_cast,wDecay_cast]
    rw [show 2*((r.iy:ℝ)/256)=2*(r.iy:ℝ)/256 by ring]
    simpa only [Nat.cast_ofNat] using wDecay_real r hr
  have hzdec : exp (-Z)≤(r.zDecay:ℝ) := by
    dsimp [Z]
    rw [Z_cast,zDecay_cast]
    rw [show -((r.iz:ℝ)/256)=-(r.iz:ℝ)/256 by ring]
    exact zDecay_real r hr
  obtain ⟨_,_,_,hEtR,hZDR,hRootR,hFeeR⟩:=hr.2.2
  have hEt : 0<(r.eta:ℝ) := by exact_mod_cast hEtR
  have hZD : (r.zDecay:ℝ)<1 := by exact_mod_cast hZDR
  have hrootC : (0.17:ℝ)^2*σ+0.12*(r.wDecay:ℝ)*(r.hs:ℝ)≤(r.rootBound:ℝ)^2 := by
    have h := (Rat.cast_le (K:=ℝ)).2 hRootR
    push_cast at h
    dsimp [σ]
    linarith only [h]
  have hfee : (r.formula:ℝ)≤r.feeBound := by exact_mod_cast hFeeR
  have hA : 6*b*P*exp (H-a/2)≤(r.deltaFactor:ℝ) := by
    have h:=prefactor_real r hr
    have h' : b^3*exp (H-a/2)≤0.368 := by
      dsimp [b,H,a]
      rw [b_cast,H_cast,a_cast]
      convert h using 1 <;> ring
    have ht : exp (H-a/2)≤0.368/b^3 := (le_div_iff₀ (by positivity)).mpr (by linarith only [h'])
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0≤6*b*P)).trans_eq ?_
    rw [deltaFactor_cast]
    change 6*b*P*(0.368/b^3)=6*0.368*P/b^2
    field_simp [hb.ne']
  have hhS : compactHS U≤(r.hs:ℝ) := by
    unfold compactHS
    rw [hs_cast]
    change _≤(4/15)*((0.36:ℝ)^2*(H/2+2.3)+8.01*1.14^2)
    linarith only [hUlog]
  have hHS : 0≤compactHS U := by unfold compactHS; positivity
  have hdec_nonneg : 0≤(r.wDecay:ℝ) := by rw [wDecay_cast]; positivity
  have hroot : √(σ*0.17^2+0.12*exp (b-2*Y-H)*compactHS U)≤(r.rootBound:ℝ) := by
    apply sqrt_le_iff.mpr
    refine ⟨by rw [rootBound_cast]; positivity,?_⟩
    have h := mul_le_mul hd hhS hHS hdec_nonneg
    nlinarith only [h,hrootC]
  have hze : 1<exp Z := one_lt_exp_iff.mpr hZ
  have hz1 : exp (-Z)<1 := exp_lt_one_iff.mpr (by linarith)
  have he : 1/(exp Z-1)=exp (-Z)/(1-exp (-Z)) := by
    rw [exp_neg]
    have hp := exp_pos Z
    have hh : (1:ℝ)-1/exp Z≠0 := by
      have h := (div_lt_one hp).mpr hze
      linarith
    field_simp [hp.ne',show exp Z-1≠0 by linarith] <;> ring
  have hratio : exp (-Z)/(1-exp (-Z))≤(r.zDecay:ℝ)/(1-(r.zDecay:ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hzdec]
  have heta : (r.eta:ℝ)≤1-3/(exp Z-1) := by
    rw [eta_cast,show 3/(exp Z-1)=3*(1/(exp Z-1)) by ring,he]
    have hh := mul_le_mul_of_nonneg_left hratio (by norm_num : (0:ℝ)≤3)
    rw [show 3*(r.zDecay:ℝ)/(1-(r.zDecay:ℝ))=3*((r.zDecay:ℝ)/(1-(r.zDecay:ℝ))) by ring]
    exact sub_le_sub_left hh 1
  have hEtaR : (0:ℝ)<1-3/(exp Z-1) := hEt.trans_le heta
  have hmain : M+6*b*P*exp (H-a/2)*√(σ*0.17^2+0.12*exp (b-2*Y-H)*compactHS U)≤M+(r.deltaFactor:ℝ)*(r.rootBound:ℝ) := by
    have ha0 : 0≤6*b*P*exp (H-a/2) := by positivity
    have hd0 : 0≤(r.deltaFactor:ℝ) := ha0.trans hA
    exact add_le_add_right (mul_le_mul hA hroot (sqrt_nonneg _) hd0) M
  have htop : 0≤M+6*b*P*exp (H-a/2)*√(σ*0.17^2+0.12*exp (b-2*Y-H)*compactHS U) := by positivity
  have htop' : 0≤M+(r.deltaFactor:ℝ)*(r.rootBound:ℝ) := htop.trans hmain
  have hbig := div_le_div₀ htop' hmain (sq_pos_of_pos hEt) (pow_le_pow_left₀ hEt.le heta 2)
  have hden : H/2+2.0299999≤log U+2.03 := by linarith [hUlog']
  have hden0 : 0<H/2+2.0299999 := by linarith
  have hcoef := div_le_div_of_nonneg_left (show 0≤(1.322/0.738)*Z by positivity) hden0 hden
  have hbig0 : 0≤(M+(r.deltaFactor:ℝ)*(r.rootBound:ℝ))/(r.eta:ℝ)^2 := by
    apply div_nonneg (htop.trans hmain) (sq_nonneg _)
  have h := mul_le_mul hcoef hbig (div_nonneg htop (sq_nonneg _)) (by positivity)
  change (1.322/0.738)*Z/(log U+2.03)*((M+6*b*P*exp (H-a/2)*
    √(σ*0.17^2+0.12*exp (b-2*Y-H)*compactHS U))/(1-3/(exp Z-1))^2)+1e-8≤_
  rw [add_comm _ (1e-8:ℝ)]
  refine (add_le_add_right h 1e-8).trans ?_
  rw [formula_cast] at hfee
  convert hfee using 1 <;> dsimp [Z,H,M] <;> ring

end NumericRow
end
end Second.Frames.CompactPrincipal


