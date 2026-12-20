import Second.Frames.MiddleExactNormalize

/-! Reflected fee for a genuine finite ordered row. The last scalar
comparison includes the small reflected-prime endpoint and the inactive
credit where the column cutoff lies inside the marking interval. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.ExactMiddleRow
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows
open SpectralChen.Resolvent.Finite (prec prec_pos lower lower_le)

set_option maxHeartbeats 3000000 in
theorem exact_reflected_row (r : ExactMiddleRow) {rs : List PrefixTicket} (hp : ∀ t∈rs,t.valid)
    (hr : r.good rs.toArray) {N : ℕ} (hN : 0< N) (heven : 2∣N)
    (c : Second.Rows.Cell N) (d : Cell) (hZ : d.Z=c.Z) (hY : d.Y=c.Y) (hb : d.b=c.b) (hh : d.h=1/64)
    (hZr : d.Z=(r.Z:ℝ)) (hYr : d.Y=(r.Y:ℝ)) (hbr : d.b=(r.b:ℝ))
    (ha : (r.a:ℝ)≤ log N) (hL : log N≤(r.b:ℝ)) (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z))
    (hv₀ : (r.V0:ℝ)≤ V 1 d.z) (hT : ∀ m,d.T5 m (middleConstantsAt r.band).J (middleConstantsAt r.band).B)
    (hprincipal : d.L N (fun _=>1)≤(N:ℝ)/6*(r.M:ℝ))
    (hshort : SpectralChen.Intervals.Fourier.mass (d.short N)≤(r.S:ℝ))
    (hspace : SpectralChen.Intervals.Fourier.spacing (d.short N) d.Q≤(middleConstantsAt r.band).beta*exp (d.b-2*d.Y)) :
    c.F₃≤(r.fee:ℝ)/middleScale+(if r.hi≤67*128 then Second.Early.inactiveMark N c.Z c.Y/2 else 0) := by
  let A:=(r.Z:ℝ)
  let B:=(r.b:ℝ)
  let M:=(r.M:ℝ)
  let Δ:=(r.gramFee rs.toArray:ℝ)
  let v:=(r.V0:ℝ)
  let G:=(r.G0 rs.toArray:ℝ)
  let T:=(r.T rs.toArray:ℝ)
  let C:=(r.cutFactor:ℝ)
  let E:=(r.endpoint:ℝ)
  let R:=(r.dBound:ℝ)
  have hgood:=hr
  obtain ⟨_,hU,hA,hY2,hM0,hv0,_,htrace,hG0,_,hUlo,hz,ha0,_,_,_,_,_,_,_,hΔ0,hden0,hT0,hR,hT1,hfee⟩:=hgood
  have hA0 : 0< A := by unfold A Z;push_cast;positivity
  have hB0 : 0<B := by change 0<(r.b:ℝ);rw [←hbr];exact d.bpos
  have hM : 0<M := by
    unfold M ExactMiddleRow.M
    push_cast
    apply div_pos (by exact_mod_cast hM0)
    exact SignedReflection.Reciprocal.Window.Fast.D_pos
  have hv : 0< v := by unfold v V0;push_cast;positivity
  have hG : 0<G := by unfold G;exact_mod_cast hG0
  have hΔ : 0≤Δ := by unfold Δ;exact_mod_cast hΔ0
  have hσ : 0≤(r.S:ℝ) := by unfold S;push_cast;positivity
  have hZlo : d.Z≤ d.lo := by
    unfold Cell.lo
    rw [hZr,hYr,hh]
    unfold Z Y
    push_cast
    have ht: (r.iz:ℝ)+2≤ r.iy := by exact_mod_cast hY2
    linarith
  have hUl : (r.U:ℝ)≤ exp d.lo := by
    have h :=lower_le (r.iy-2) (b:=128) (by decide)
    have h' : ((r.U:ℝ)*(prec:ℝ))≤ lower (r.iy-2) 128 := by exact_mod_cast hUlo
    have hy : 2≤ r.iy := by omega
    have he : ((r.iy-2:ℕ):ℝ)/128=d.lo := by
      unfold Cell.lo; rw [hYr,hh,Nat.cast_sub hy]
      unfold Y;push_cast;ring
    norm_num only [Nat.cast_ofNat] at h
    rw [he] at h
    exact (mul_le_mul_iff_right₀ prec_pos).mp (by simpa [mul_comm] using h'.trans h)
  have hz' : 5≤ d.z := by
    unfold Cell.z
    rw [hZr]
    have h:=lower_le r.iz (b:=128) (by decide)
    have h' : (5:ℝ)*prec≤ lower r.iz 128 := by exact_mod_cast hz
    norm_num only [Nat.cast_ofNat] at h
    unfold Z;push_cast;exact (mul_le_mul_iff_right₀ prec_pos).mp (by simpa [mul_comm] using h'.trans h)
  have hGtrue : G≤ columnMass (labels 15 1 r.U) colH := by
    have h :=PrefixTicket.trace_read (PrefixTicket.readAt_valid hp r.traceIndex)
    rw [htrace] at h
    unfold G G0;push_cast;exact h
  have hΔreal :=feeD_read r hp hN heven d hbr hYr hL hr
  have hC :=cutFactor_read r hr
  rw [←hZr] at hC
  change 1/(d.z-1)≤ C at hC
  have hden : (0:ℝ)<1-2*C*(1+Δ/M) := by
    have h : 0<((1-2*r.cutFactor*(1+r.gramFee rs.toArray/r.M):ℚ):ℝ) := by exact_mod_cast hden0
    push_cast at h; exact h
  have hden' : 1-2*C*(1+Δ/M)≤1-2*(1/(d.z-1))*(1+Δ/M) := by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤2)) (by positivity : 0≤1+Δ/M)
    linarith only [hh]
  have hprice:=middle_row_price c d hN hU hZ hY hb hh ha hz' hZlo hUl hB hM hΔ hσ hG hv hGtrue hv₀ _ (middleConstantsAt_checked r.band) hT hprincipal hshort hspace hΔreal (hden.trans_le hden')
  have hTreal : 3*(M+Δ)/(8*v*G*(1-2*(1/(d.z-1))*(1+Δ/M)))≤ T := by
    unfold T ExactMiddleRow.T
    push_cast
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hden' (by positivity)
  have hEreal : c.b*(r.U:ℝ)/c.Bstar≤ E := by
    have hV:=hv₀.trans (V_one_le N d.z)
    have hVpos :=hv.trans_le hV
    have hN0 : (0:ℝ)< N := by exact_mod_cast hN
    have hN' :=(le_log_iff_exp_le hN0).mp ha
    have hNrecip : 1/(N:ℝ)≤ exp (-(r.a:ℝ)) := by rw [exp_neg,←one_div]; exact div_le_div_of_nonneg_left zero_le_one (exp_pos _) hN'
    have hdec:=E_read (a:=r.lo) (b:=128) (by decide) ha0
    have hdec' : exp (-(r.a:ℝ))≤(ExactMiddleRow.E r.lo 128:ℝ) := by simpa [a] using hdec
    have hrecip:=hNrecip.trans hdec'
    rw [hB,←hZ,←hb]
    change d.b*(r.U:ℝ)/((N:ℝ)/6*V N d.z)≤ E
    unfold E endpoint
    push_cast
    rw [←hbr]
    calc
      _ = 6*d.b*r.U*(1/(N:ℝ))/V N d.z := by field_simp [hN0.ne',hVpos.ne'] <;> ring
      _ ≤ 6*d.b*r.U*(ExactMiddleRow.E r.lo 128:ℝ)/v := by
        have hcoeff : 0≤6*d.b*(r.U:ℝ) := mul_nonneg (mul_nonneg (by norm_num) d.bpos.le) (Nat.cast_nonneg _)
        exact div_le_div₀ (mul_nonneg hcoeff (E_nonneg r.lo 128)) (mul_le_mul_of_nonneg_left hrecip hcoeff) hv hV
      _ = _ := rfl
  have hTnon : 0≤ T := by unfold T;exact_mod_cast hT0
  have hRmax : R≤0.30 := by
    have h : (r.dBound:ℝ)≤((0.30:ℚ):ℝ) := Rat.cast_le.mpr hR
    norm_num at h ⊢
    exact h
  have htail : 0≤ tailLoss N d.z r.U := by
    unfold tailLoss
    apply prod_nonneg
    intro p hp
    have hh:(5:ℝ)< p:=by exact_mod_cast (middleDivisors_prime (mem_filter.mp hp).1).2
    exact div_nonneg (by linarith) (by linarith)
  have hfbound :=hprice.trans (add_le_add hEreal (mul_le_mul_of_nonneg_left hTreal htail))
  have hd : B/(A*(exp A-1))≤ R := by
    unfold R dBound
    push_cast
    rw [←hZr,←hbr]
    have hx :=mul_le_mul_of_nonneg_left hC (show 0≤ d.b/d.Z by rw [hZr,hbr];positivity)
    have he : B/(A*(exp A-1))=(d.b/d.Z)*(1/(d.z-1)) := by simp only [A,B,Cell.z,hZr,hbr,div_eq_mul_inv,mul_inv_rev];ring
    rwa [←he] at hx
  have hfee' : (r.finalFee rs.toArray:ℝ)≤(r.fee:ℝ)/middleScale := by
    have h : (r.finalFee rs.toArray:ℝ)≤((r.fee:ℚ)/middleScale:ℚ) := Rat.cast_le.mpr hfee
    push_cast at h
    exact h
  unfold finalFee at hfee'
  by_cases hcut : r.hi≤67*128
  · have hUY : (r.U:ℝ)≤ exp d.Y := hUl.trans (exp_le_exp.mpr (by unfold Cell.lo;rw [hh];linarith))
    have hd' :=(inactiveMark_bound hN (Z:=A) (Y:=d.Y) hA0 hL).trans hd
    have hcredit : Second.Early.inactiveMark N d.Z d.Y≤0.30 := by rw [hZr];exact hd'.trans hRmax
    have hcredit0 :=Second.Early.inactiveMark_nonneg N d.Z d.Y
    have htail':=tailLoss_le_credit hN (Z:=d.Z) (Y:=d.Y) (by rwa [hZr]) hUY (by linarith)
    have hTmax : T≤0.30 := by
      have h : (r.T rs.toArray:ℝ)≤((0.30:ℚ):ℝ) := Rat.cast_le.mpr (hT1 hcut)
      norm_num at h ⊢
      exact h
    have hm:=middle_credit_absorb hTnon hTmax hcredit0 hcredit htail'
    simp only [hcut,if_true] at hfee' ⊢
    push_cast at hfee'
    rw [←hZ,←hY]
    change tailLoss N d.z r.U*T≤T+Second.Early.inactiveMark N d.Z d.Y/2 at hm
    change E+T≤(r.fee:ℝ)/middleScale at hfee'
    linarith only [hfbound,hm,hfee']
  · have htail':=tailLoss_bound (U:=r.U) hN hA0 hL (show B/(A*(exp A-1))<1 from hd.trans_lt (by linarith))
    have htail'' : tailLoss N d.z r.U≤1/(1-R) := by
      unfold Cell.z
      rw [hZr]
      exact htail'.trans (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [hd]))
    have hm:=mul_le_mul_of_nonneg_right htail'' hTnon
    have hm' : tailLoss N d.z r.U*T≤T/(1-R) := by simpa [div_eq_mul_inv,mul_comm] using hm
    simp only [hcut,if_false,add_zero] at hfee' ⊢
    push_cast at hfee'
    change E+T/(1-R)≤(r.fee:ℝ)/middleScale at hfee'
    linarith only [hfbound,hm',hfee']

end
end Second.Frames.ExactMiddleRow












