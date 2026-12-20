import Second.Early.FortyFinal

/-! The integer comparison uses the independently verified reciprocal
weights directly. Both inputs are finite packed spectral envelopes. -/
namespace Second.Early
open Second.Flow SpectralChen.Lanes

def checkActualRow45 (row : Row45) (u d : ℕ) : Bool :=
  let k := row.lo/8
  let D := lane d k
  let A := Short.markedCost row.lastPrime u k (row.Y/4)
  let Q := Short.squaredCost row.lastPrime u k (min 416 (row.lo/16))
  let den := 2*S*S
  let tailDen := 100*128*row.v
  let direct := 2*D*S+A+2*Q
  decide (10000*(direct*tailDen*scale45+15*row.hi*row.tail*den*scale45+
    (2540000000+row.reflection)*den*tailDen)+23*den*tailDen*scale45<10000*den*tailDen*scale45)

theorem actual_numeric45 {row : Row45} {u d : ℕ} (hv : 0 < row.v)
    (h : checkActualRow45 row u d=true) :
    (lane d (row.lo/8):ℝ)/priceScale+units (Short.markedCost row.lastPrime u (row.lo/8) (row.Y/4))/2+
      units (Short.squaredCost row.lastPrime u (row.lo/8) (min 416 (row.lo/16)))+
      15*(row.hi:ℝ)*row.tail/(100*128*row.v)+(row.reflection:ℝ)/10^12+0.0025+0.00004 < 1-0.00230 := by
  let k := row.lo/8
  let D := lane d k
  let A := Short.markedCost row.lastPrime u k (row.Y/4)
  let Q := Short.squaredCost row.lastPrime u k (min 416 (row.lo/16))
  let den := (2:ℝ)*S*S
  let td := (100:ℝ)*128*row.v
  let direct := 2*(D:ℝ)*S+A+2*Q
  have hp : 0 < (S:ℝ) := by norm_num [S]
  have hv' : (0:ℝ) < row.v := by exact_mod_cast hv
  have hd : 0 < den := by unfold den; positivity
  have ht : 0 < td := by unfold td; positivity
  have hraw : 10000*(direct*td*10^12+15*(row.hi:ℝ)*row.tail*den*10^12+
      (2540000000+(row.reflection:ℝ))*den*td)+23*den*td*10^12 < 10000*den*td*10^12 := by
    have h' := of_decide_eq_true h
    change 10000*((2*D*S+A+2*Q)*(100*128*row.v)*scale45+15*row.hi*row.tail*(2*S*S)*scale45+
      (2540000000+row.reflection)*(2*S*S)*(100*128*row.v))+23*(2*S*S)*(100*128*row.v)*scale45 <
      10000*(2*S*S)*(100*128*row.v)*scale45 at h'
    unfold direct td den
    unfold scale45 at h'
    exact_mod_cast h'
  have hh := (div_lt_div_of_pos_right hraw (show 0 < 10000*den*td*10^12 by positivity))
  have hEq : (10000*(direct*td*10^12+15*(row.hi:ℝ)*row.tail*den*10^12+
      (2540000000+(row.reflection:ℝ))*den*td)+23*den*td*10^12)/(10000*den*td*10^12)=
      (D:ℝ)/S+((A:ℝ)/(S:ℝ)^2)/2+(Q:ℝ)/(S:ℝ)^2+
      15*(row.hi:ℝ)*row.tail/(100*128*row.v)+(row.reflection:ℝ)/10^12+0.0025+0.00004+0.00230 := by
    unfold direct den td
    field_simp [hp.ne',hv'.ne']
    <;> ring
  rw [hEq,div_self (by positivity : (10000*den*td*10^12:ℝ)≠0)] at hh
  change (D:ℝ)/priceScale+units A/2+units Q+15*(row.hi:ℝ)*row.tail/(100*128*row.v)+
    (row.reflection:ℝ)/10^12+0.0025+0.00004 < 1-0.00230
  unfold units
  change (D:ℝ)/S+((A:ℝ)/(S:ℝ)^2)/2+(Q:ℝ)/(S:ℝ)^2+
    15*(row.hi:ℝ)*row.tail/(100*128*row.v)+(row.reflection:ℝ)/10^12+0.0025+0.00004 < 1-0.00230
  linarith only [hh]

end Second.Early
