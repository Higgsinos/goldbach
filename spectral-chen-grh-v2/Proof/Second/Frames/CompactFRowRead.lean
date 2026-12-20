import Second.Frames.CompactNumericCertificate
import Second.Frames.CompactNumericRead
import Second.Frames.CompactFActual

/-! The recomputed finite reflected F3 price for a genuine row cell.
Every geometry, source estimate, endpoint loss and rational upper bound
is read at the same subcell. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.CompactPrincipal
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows
open SignedReflection.Targets

namespace NumericRow

set_option maxHeartbeats 4000000 in
theorem reflected_F3 (g : GRH) {N : ℕ} (hN : 0<N) (heven : 2∣N)
    (r : NumericRow) (hr : r∈numericRows) (c : Second.Rows.Cell N)
    (ha : (r.lo:ℝ)/256≤log N) (hb : log N≤(r.hi:ℝ)/256)
    (hZ : c.Z=(r.iz:ℝ)/256) (hY : c.Y=(r.iy:ℝ)/256) (hb' : c.b=(r.hi:ℝ)/256)
    (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z)) : c.F₃≤(r.fee:ℝ)/feeScale := by
  have hgood:=numericRows_member hr
  obtain ⟨s,hs,hkey⟩:=numericRows_subcell hr
  have hlo : r.lo=s.lo := congrArg Prod.fst hkey
  have hhi : r.hi=s.hi := congrArg (fun t=>t.2.1) hkey
  have hiz : r.iz=s.iz := congrArg (fun t=>t.2.2.1) hkey
  have hiy : r.iy=s.iy := congrArg (fun t=>t.2.2.2) hkey
  have geom : Geometry r.hi r.iz r.iy := by rw [hhi,hiz,hiy]; exact cells_geometry hs
  have hsub:=cells_good hs
  obtain ⟨_,_,_,_,_,_,_,_,hYb,_,_⟩:=hsub
  have hYb' : 3*r.hi≤10*r.iy := by rwa [hhi,hiy]
  obtain ⟨hH,hHZ,hHa,hcap,hw,hu,hwin,hYU,halarge,hbgt,hZlarge,hba,hZa,hbZ⟩:=hgood.1
  obtain ⟨hm,hsigma,hmpos,_,_,_,_⟩:=hgood.2.2
  let a:ℝ:=r.a
  let b:ℝ:=r.b
  let Z:ℝ:=r.Z
  let Y:ℝ:=r.Y
  let H:ℝ:=r.H
  let M:ℝ:=r.principal
  let σ:ℝ:=r.sigma
  let U:=compactU H
  have ha0 : 106≤a := by
    dsimp [a]
    rw [a_cast]
    have h : (106:ℝ)*256≤r.lo := by exact_mod_cast halarge
    linarith
  have hab : a≤b := by
    dsimp [a,b]
    rw [a_cast,b_cast]
    have h : (r.lo:ℝ)≤r.hi := by exact_mod_cast hbgt.le
    linarith
  have hZ0 : 9.875≤Z := by
    dsimp [Z]
    rw [Z_cast]
    have h : (2528:ℝ)≤r.iz := by exact_mod_cast hZlarge
    linarith
  have hbaR : 20*b≤21*a := by
    dsimp [b,a]
    rw [b_cast,a_cast]
    have h : (20:ℝ)*r.hi≤21*r.lo := by exact_mod_cast hba
    linarith
  have hZaR : 10*Z≤a := by
    dsimp [Z,a]
    rw [Z_cast,a_cast]
    have h : (10:ℝ)*r.iz≤r.lo := by exact_mod_cast hZa
    linarith
  have hbZR : b≤12*Z := by
    dsimp [b,Z]
    rw [b_cast,Z_cast]
    have h : (r.hi:ℝ)≤12*r.iz := by exact_mod_cast hbZ
    linarith
  have hYbR : 3*b≤10*Y := by
    dsimp [b,Y]
    rw [b_cast,Y_cast]
    have h : (3:ℝ)*r.hi≤10*r.iy := by exact_mod_cast hYb'
    linarith
  have hZR : c.Z=Z := by simpa [Z,Z_cast] using hZ
  have hYR : c.Y=Y := by simpa [Y,Y_cast] using hY
  have hbR : c.b=b := by simpa [b,b_cast] using hb'
  have haR : a≤log N := by simpa [a,a_cast] using ha
  have hbL : log N≤b := by simpa [b,b_cast] using hb
  have hbpos : 25/12<c.b := by rw [hbR]; linarith
  let d : Cell := ⟨c.Z,c.Y,c.b,1/64,by norm_num,hbpos,c.Z_le_M.trans c.M_le_Y⟩
  have hfit : Fits d r.hi r.iz r.iy := ⟨rfl,hb',hZ,hY⟩
  have hprincipal := geom.principal hfit g hN c.log_le_b
  rw [←hm] at hprincipal
  have hprincipal' : d.L N (fun _=>1)≤(N:ℝ)/6*M := by simpa [M,principal_cast] using hprincipal
  have hshort := geom.short_mass hfit g N
  rw [←hsigma] at hshort
  have hshort' : (∑ q∈d.short N,1/(q:ℝ))≤σ := by simpa [σ,sigma_cast] using hshort
  have hM : 0<M := by
    dsimp [M]
    rw [principal_cast]
    have hh : (0:ℝ)<r.m := by exact_mod_cast hmpos
    exact div_pos hh SignedReflection.Reciprocal.Window.Fast.D_pos
  have hσ : 0≤σ := by dsimp [σ]; rw [sigma_cast]; positivity
  have hH' : 36≤H := H_real_ge r hgood
  have hHZ' : Z+1≤H/2 := by
    have hh := (Rat.cast_le (K:=ℝ)).2 hHZ
    push_cast at hh
    linarith only [hh]
  have hHa' : H+3.402≤a/2 := by
    have hh := (Rat.cast_le (K:=ℝ)).2 hHa
    push_cast at hh
    linarith only [hh]
  have hcap' : H+3.402<3*(Y-1/64) := by
    have hh := (Rat.cast_lt (K:=ℝ)).2 hcap
    push_cast at hh
    linarith only [hh]
  have hw' : 20.375≤b-2*Y := by
    have hh := (Rat.cast_le (K:=ℝ)).2 hw
    push_cast at hh
    linarith only [hh]
  have hu' : 35.8≤Y-1/64 := by
    have hh := (Rat.cast_le (K:=ℝ)).2 hu
    push_cast at hh
    linarith only [hh]
  have hwin' : b-Z-Y+1/64≤1.81*(Y-1/64) := by
    have hh := (Rat.cast_le (K:=ℝ)).2 hwin
    push_cast at hh
    linarith only [hh]
  have hYU' : Y≤b-Z-Y := by
    have hh := (Rat.cast_le (K:=ℝ)).2 hYU
    push_cast at hh
    linarith only [hh]
  have hzlarge:=compact_z_large hZ0
  have holo : Z≤Y-1/64 := by linarith
  have hU := compactU_large hH'
  have hUz:=compactU_ge_z (by linarith : 0≤Z) hHZ'
  have hu2:=compactU_square H
  have hgeom : 35.8≤d.lo ∧ d.Y≤d.U ∧ d.hi≤1.81*d.lo ∧ 20.375≤d.b-2*d.Y := by
    dsimp [d,Cell.lo,Cell.hi,Cell.U]
    rw [hZR,hYR,hbR]
    exact ⟨hu',hYU',hwin',hw'⟩
  have hmass := compactF_actual_mass d g hN heven (U:=U) (a:=a) (H:=H) (M:=M) (σ:=σ)
    haR c.log_le_b rfl (by simpa [d,hZR] using hZ0) (by simpa [d,Cell.z,hZR] using hzlarge)
    (by simpa [d,Cell.lo,hZR,hYR] using holo) hgeom (by simpa [d,hZR] using hbL.trans hbZR)
    (by linarith) (by simpa [d,Cell.lo,hYR] using hcap') hU
    (by simpa [d,Cell.z,hZR] using hUz) hu2 hM hσ hprincipal' hshort'
  have hformula:=compact_formula_price r hgood
  change (1.322/0.738)*Z/(log U+2.03)*((M+6*b*(r.P:ℝ)*exp (H-a/2)*
      √(σ*0.17^2+0.12*exp (b-2*Y-H)*compactHS U))/(1-3/(exp Z-1))^2)+1e-8≤(r.feeBound:ℝ) at hformula
  rw [P_cast] at hformula
  have he : c.b*(U:ℝ)/c.Bstar≤1e-8 := by
    rw [hB,hbR,hZR]
    exact compact_endpoint g hN (H:=H) ha0 haR (by linarith) hbaR hZ0 hZaR (by linarith)
  have hf := Second.Rows.Reflection.F₃_frame c d rfl rfl rfl U
  rw [add_div] at hf
  have hf' : c.F₃≤c.b*(U:ℝ)/c.Bstar+d.L N (reflectedPrime N U)/c.Bstar := hf
  rw [hB] at hf'
  change d.L N (reflectedPrime N U)/(((N:ℝ)/6)*V N (exp c.Z))≤
    (1.322/0.738)*c.Z/(log U+2.03)*((M+6*c.b*Moment.price (0.60+0.5*(H+3.402)) 0.5*exp (H-a/2)*
      √(σ*0.17^2+0.12*exp (c.b-2*c.Y-H)*compactHS U))/(1-3/(exp c.Z-1))^2) at hmass
  rw [hbR,hZR,hYR] at hmass
  rw [hB,hZR,hbR] at he
  rw [hZR,hbR] at hf'
  rw [feeBound_cast] at hformula
  linarith only [hf',hmass,hformula,he]

end NumericRow
end
end Second.Frames.CompactPrincipal

