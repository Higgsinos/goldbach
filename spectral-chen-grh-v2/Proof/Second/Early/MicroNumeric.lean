import Second.Early.MicroFinal

/-! The fine-grid comparison uses finite integer sums of precisely the
ordinary and squared reciprocal weights charged in the physical row. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Flow SpectralChen.Lanes
open SpectralChen.Resolvent.Finite (prec lower)
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def actualOrdinaryNat03 (row : Row03) (u : ℕ) : ℕ :=
  let k := row.lo*2/25
  let i := 4*row.Z
  let j := 4*row.Y
  (∑ l ∈ Ioc i j,(bins03[l]?.getD (0,0)).1*(priceScale+lane u (k-l)))+
    if 832<j then 2*err03 j*(priceScale+lane u (k-j)) else 0

def actualSquareNat03 (row : Row03) (u : ℕ) (ts : List Tick) : ℕ :=
  let k := row.lo*2/25
  let i := 4*row.Z
  let J := min (4*row.Y) 832
  let U := squareCap03 row ts
  ∑ l ∈ Ioc i J,(bins03[l]?.getD (0,0)).2*
    (if 2*l≤k then min U (priceScale+lane u (k-2*l)) else U)

def actualTermNat03 (row : Row03) : ℕ :=
  360*ceilNat (priceScale*prec) (lower row.lo 800)+
    11*ceilNat (priceScale*prec) (lower (min 416 (2*row.Y)) 32)

def checkActualRow03 (row : Row03) (u d : ℕ) (ts : List Tick) : Bool :=
  let D := 10*priceScale*priceScale
  let cost := 10*lane d (row.lo*2/25)*priceScale+5*(actualOrdinaryNat03 row u+actualSquareNat03 row u ts)+
    squareCap03 row ts*actualTermNat03 row
  decide (10000*(row.reflection*D+cost*scaleReflection)+23*D*scaleReflection<10000*D*scaleReflection)

def realMajor03 (u k l : ℕ) : ℝ := (priceScale+lane u (k-l):ℝ)/priceScale

theorem realMajor03_packed (g : PackedGrid) (n k l : ℕ) :
    realMajor03 (g.envelope n false) k l = packedMajor g n k l := by
  unfold realMajor03 packedMajor SpectralChen.Lanes.val
  rw [fetch_lane]
  change ((priceScale:ℝ)+lane (g.envelope n false) (k-l))/priceScale =
    1+(lane (g.envelope n false) (k-l):ℝ)/priceScale
  rw [add_div,div_self priceScale_real_pos.ne']

theorem ordinaryNat03_eq (row : Row03) (u : ℕ) :
    (actualOrdinaryNat03 row u:ℝ)/(priceScale:ℝ)^2=
      (∑ l ∈ Ioc (4*row.Z) (4*row.Y),((bins03[l]?.getD (0,0)).1:ℝ)/S*realMajor03 u (row.lo*2/25) l)+
      if 832<4*row.Y then ((2*err03 (4*row.Y):ℕ):ℝ)/S*realMajor03 u (row.lo*2/25) (4*row.Y) else 0 := by
  unfold actualOrdinaryNat03
  dsimp only
  rw [Nat.cast_add,add_div,Nat.cast_sum,sum_div]
  congr 1
  · apply sum_congr rfl
    intro l hl
    unfold realMajor03
    push_cast
    change _/(priceScale:ℝ)^2 = _/priceScale*_
    ring
  · split <;> simp_all [realMajor03]
    change _/(priceScale:ℝ)^2 = _/priceScale*_
    ring

theorem squareNat03_eq (row : Row03) (u : ℕ) (ts : List Tick) :
    (actualSquareNat03 row u ts:ℝ)/(priceScale:ℝ)^2=
      ∑ l ∈ Ioc (4*row.Z) (min (4*row.Y) 832),((bins03[l]?.getD (0,0)).2:ℝ)/S*
        squareOffer03 (realMajor03 u (row.lo*2/25)) ((squareCap03 row ts:ℝ)/priceScale) (row.lo*2/25) l := by
  unfold actualSquareNat03
  dsimp only
  rw [Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro l hl
  rw [Nat.cast_mul,squareOffer03]
  split
  · rename_i h
    rw [Nat.cast_min,Nat.cast_add]
    have he : (min (squareCap03 row ts:ℝ) ((priceScale:ℝ)+lane u (row.lo*2/25-2*l)))/priceScale=
        min ((squareCap03 row ts:ℝ)/priceScale) (((priceScale:ℝ)+lane u (row.lo*2/25-2*l))/priceScale) :=
      (min_div_div_right priceScale_real_pos.le _ _).symm
    unfold realMajor03
    change _/(priceScale:ℝ)^2 = _/priceScale*_
    rw [←he]
    ring
  · rename_i h
    change _/(priceScale:ℝ)^2 = _/priceScale*_
    ring

theorem actual_numeric03 {row : Row03} {u d : ℕ} {ts : List Tick}
    (h : checkActualRow03 row u d ts=true) :
    let k := row.lo*2/25
    let i := 4*row.Z
    let j := 4*row.Y
    let J := min j 832
    let W := realMajor03 u k
    let U := (squareCap03 row ts:ℝ)/priceScale
    let A := (∑ l ∈ Ioc i j,((bins03[l]?.getD (0,0)).1:ℝ)/S*W l)+
      (if 832<j then ((2*err03 j:ℕ):ℝ)/S*W j else 0)
    let Q := ∑ l ∈ Ioc i J,((bins03[l]?.getD (0,0)).2:ℝ)/S*squareOffer03 W U k l
    let B := 36*((ceilNat (priceScale*prec) (lower row.lo 800):ℕ):ℝ)/priceScale+
      (11/10)*((ceilNat (priceScale*prec) (lower (min 416 (2*row.Y)) 32):ℕ):ℝ)/priceScale
    (lane d k:ℝ)/priceScale+(A+Q)/2+U*B+(row.reflection:ℝ)/10^10<1-0.00230 := by
  dsimp only
  let k := row.lo*2/25
  let D := lane d k
  let A := actualOrdinaryNat03 row u
  let Q := actualSquareNat03 row u ts
  let U := squareCap03 row ts
  let C := actualTermNat03 row
  let den := (10:ℝ)*priceScale*priceScale
  let direct := (10:ℝ)*D*priceScale+5*((A:ℝ)+Q)+U*C
  have hp := priceScale_real_pos
  have hraw : 10000*((row.reflection:ℝ)*den+direct*10^10)+23*den*10^10<10000*den*10^10 := by
    have h' := of_decide_eq_true h
    change 10000*(row.reflection*(10*priceScale*priceScale)+(10*D*priceScale+5*(A+Q)+U*C)*scaleReflection)+
      23*(10*priceScale*priceScale)*scaleReflection<10000*(10*priceScale*priceScale)*scaleReflection at h'
    unfold den direct
    unfold scaleReflection at h'
    exact_mod_cast h'
  have hh := div_lt_div_of_pos_right hraw (show 0 < 10000*den*10^10 by positivity)
  have heq : (10000*((row.reflection:ℝ)*den+direct*10^10)+23*den*10^10)/(10000*den*10^10)=
      (D:ℝ)/priceScale+((A:ℝ)/(priceScale:ℝ)^2+(Q:ℝ)/(priceScale:ℝ)^2)/2+
      ((U:ℝ)/priceScale)*(36*((ceilNat (priceScale*prec) (lower row.lo 800):ℕ):ℝ)/priceScale+
      (11/10)*((ceilNat (priceScale*prec) (lower (min 416 (2*row.Y)) 32):ℕ):ℝ)/priceScale)+
      (row.reflection:ℝ)/10^10+0.00230 := by
    unfold den direct C actualTermNat03
    push_cast
    field_simp [hp.ne']
    <;>ring
  rw [heq,div_self (by positivity : (10000*den*10^10:ℝ)≠0)] at hh
  rw [show (A:ℝ)/(priceScale:ℝ)^2=_ from ordinaryNat03_eq row u,
    show (Q:ℝ)/(priceScale:ℝ)^2=_ from squareNat03_eq row u ts] at hh
  linarith only [hh]

end Second.Early
