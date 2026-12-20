import Second.Flow.MidData
import Second.Flow.CompactMidSquare

namespace Second.Flow.Compact
open Real Finset SignedReflection.Targets Second.Rows Second.Rows.ActualDensity
open SignedReflection.Reciprocal.Small (points Item)
open SpectralChen.Resolvent.Finite (prec lower inverse_bound)
open scoped Classical

abbrev normalScale : ℕ := 10^10

def midEarly (c : CellData) : Bool := c.hi ≤ 67*128

def midJ (c : CellData) : ℕ := (c.markY-160)/2

def midU (c : CellData) : ℕ := (if midEarly c then c.markY+96 else c.markY)/2

def midGeometry (p : MidSquareData × CellData) : Prop :=
  let c := p.2
  56*128  ≤  c.lo  ∧  c.hi  ≤  106*128  ∧  p.1.lo=c.lo  ∧  p.1.hi=c.hi  ∧  c.K=32  ∧  c.k=8  ∧ 
  4∣c.iz  ∧  2∣c.markY  ∧  156  ≤  c.endpoint  ∧  c.iz  ≤  c.iy  ∧  c.hi  ≤  4*c.iy  ∧ 
  c.endpoint < c.markY  ∧  c.markY+96  ≤  c.root  ∧  c.root*c.k/c.K < c.H*c.k/2+1  ∧ 
  (if midEarly c then 232 ≤ midJ c  ∧  352 ≤ midU c  ∧  midJ c ≤ midU c  ∧  160 ≤ c.markY
   else 200 ≤ c.endpoint  ∧  352 ≤ midU c)

instance (p : MidSquareData × CellData) : Decidable (midGeometry p) := by unfold midGeometry; infer_instance

def midDimTest (p : MidSquareData × CellData) : Bool :=
  if p.2.endpoint < 316 then points.any (fun t=>decide (t.i=p.2.endpoint  ∧  p.1.v ≤ t.r))
  else decide (p.1.v*p.2.endpoint  ≤  738*10^7*32)

def midExpGood (p : MidSquareData × CellData) : Prop :=
  0 < p.1.v  ∧  midDimTest p=true  ∧  normalScale*prec ≤ p.1.ex*lower p.2.endpoint 32  ∧ 
  normalScale*prec ≤ p.1.f*lower (midU p.2) 32  ∧ 
  (midEarly p.2=true → normalScale*prec ≤ p.1.g*lower (midJ p.2) 32)

instance (p : MidSquareData × CellData) : Decidable (midExpGood p) := by unfold midExpGood; infer_instance

def midSquareCost (p : MidSquareData × CellData) : ℚ :=
  (1+(p.2.posSq1:ℚ)/S+2/10000000000000)*(if midEarly p.2 then 0.23 else 0.18)*((p.1.ex:ℚ)/normalScale) +
    (if midEarly p.2 then (1+(p.2.posSq2:ℚ)/S+2/10000000000000)*0.16*((p.1.g:ℚ)/normalScale) else 0) +
    (3/2:ℚ)*((p.2.hi:ℚ)/128)/((p.1.v:ℚ)/normalScale)*(0.1*((p.1.f:ℚ)/normalScale))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mid_continuous : continuous (56*128) (106*128) (midPairs.map Prod.snd)=true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mid_checked : midPairs.all (fun p => decide (midGeometry p  ∧  midExpGood p))=true := by decide +kernel

lemma midPair_right {α β : Type*} {a : List α} {b : List β} {p : α×β} (hp : p∈a.zip b) : p.2∈b := by
  induction a generalizing b with
  | nil=>simp at hp
  | cons a as ih=>
    cases b with
    | nil=>simp at hp
    | cons b bs=>
      simp only [List.zip_cons_cons,List.mem_cons] at hp
      rcases hp with rfl|hp
      · simp
      · exact List.mem_cons_of_mem _ (ih hp)

lemma midPair_read {p : MidSquareData × CellData} (hp : p∈midPairs) :
    p.2∈cells  ∧  midGeometry p  ∧  midExpGood p := by
  exact ⟨List.mem_of_mem_take (midPair_right hp),of_decide_eq_true (List.all_eq_true.mp mid_checked p hp)⟩

theorem midPairs_cover {L : ℝ} (hL : 56 ≤ L) (hR : L < 106) :
    ∃ p∈midPairs,(p.2.lo:ℝ)/128 ≤ L  ∧  L < p.2.hi/128 := by
  obtain ⟨c,hc,ha,hb⟩ := continuous_cover mid_continuous (x:=128*L) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  exact ⟨p,hp,by linarith,by linarith⟩

lemma mid_dim_lower (G : GRH) {N : ℕ} {p : MidSquareData×CellData} (h : midDimTest p=true)
    {Z : ℝ} (hZ : Z=(p.2.endpoint:ℝ)/32) : (p.1.v:ℝ)/normalScale ≤ activeSurvival N Z := by
  unfold midDimTest at h
  split at h
  · obtain ⟨t,ht,hh⟩:=List.any_eq_true.mp h
    obtain ⟨hi,hv⟩:=of_decide_eq_true hh
    have hh := compact_mid_dimension (N:=N) ht (show Z=(t.i:ℝ)/32 by rwa [hi])
    have hp : (p.1.v:ℝ) ≤ (t.r:ℝ) := by exact_mod_cast hv
    have hdiv := div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 10^10)
    convert hdiv.trans hh using 1 <;> norm_num [normalScale]
  · rename_i he
    have hE : (316:ℝ) ≤ p.2.endpoint := by exact_mod_cast Nat.le_of_not_gt he
    have hZ0 : 9.875 ≤ Z := by rw [hZ]; linarith
    have hNumb : (p.1.v:ℝ)*p.2.endpoint ≤ 738*10^7*32 := by exact_mod_cast (of_decide_eq_true h)
    refine le_trans ?_ (compact_high_dimension (N:=N) G hZ0)
    rw [le_div_iff₀ (by linarith : 0 < Z),hZ]
    norm_num [normalScale]
    linarith only [hNumb]

lemma mid_exp_bound {a x : ℕ} (h : normalScale*prec ≤ x*lower a 32) :
    exp (-((a:ℝ)/32)) ≤ (x:ℝ)/normalScale := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < normalScale),mul_comm]
  exact inverse_bound (by decide) h

end Second.Flow.Compact





