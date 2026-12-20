import Second.Early.MicroWordData

/-! The actual ordinary and square prices are carry-free products of
verified reciprocal words with the monotone spectral envelope. -/
namespace Second.Early
open Finset SpectralChen.Lanes Second.Flow
open Second.Flow.Compact (lane_weighted_dot)
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def weight03 (square : Bool) (q : ℕ) : ℕ :=
  if square then (bins03[q]?.getD (0,0)).2 else (bins03[q]?.getD (0,0)).1

theorem weight_mass03 (sq : Bool) {i j : ℕ} (hj : j ≤ 952) :
    (∑ q∈Ioc i j,weight03 sq q) ≤ 128*S := by
  have hcard : (Ioc i j).card ≤ 953 := by
    have hs : Ioc i j⊆range 953 := fun q hq => mem_range.mpr ((mem_Ioc.mp hq).2.trans_lt (by omega))
    exact (card_le_card hs).trans_eq (card_range _)
  have hpoint (q : ℕ) (hq : q∈Ioc i j) : weight03 sq q ≤ S/8 := by
    have hh := word03_at ((mem_Ioc.mp hq).2.trans hj)
    cases sq
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2
  calc
    _ ≤ ∑ q∈Ioc i j,S/8 := sum_le_sum hpoint
    _ = (Ioc i j).card*(S/8) := by simp [sum_const,nsmul_eq_mul]
    _ ≤ 953*(S/8) := Nat.mul_le_mul_right _ hcard
    _ ≤ _ := by decide

theorem ordinarySlice03_eq {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 952) :
    weightSlice ordinaryWord03 i j=∑ q∈Ioc i j,weight03 false q*B^q := by
  apply packed_weight_eq _ _ id _ j (128*S) (weight_mass03 false hj) (by decide)
  · exact fun q hq=> (mem_Ioc.mp hq).2
  · exact weightSlice_lt hij
  intro l hl
  rw [weightSlice_read hl]
  change (if i<l then lane ordinaryWord03 l else 0)=∑ q∈Ioc i j,if l=q then weight03 false q else 0
  rw [sum_ite_eq]
  by_cases h : i<l
  · rw [ite_eq_left h,ite_eq_left (mem_Ioc.mpr ⟨h,hl⟩)]
    exact (word03_at (hl.trans hj)).1
  · rw [ite_eq_right h,ite_eq_right (fun hh => h (mem_Ioc.mp hh).1)]

theorem squareSlice03_eq {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 952) :
    weightSlice squareWord03 (2*i) (2*j)=∑ q∈Ioc i j,weight03 true q*B^(2*q) := by
  apply packed_weight_eq _ _ (fun q => 2*q) _ (2*j) (128*S) (weight_mass03 true hj) (by decide)
  · intro q hq; exact Nat.mul_le_mul_left _ (mem_Ioc.mp hq).2
  · exact weightSlice_lt (Nat.mul_le_mul_left _ hij)
  intro l hl
  rw [weightSlice_read hl]
  let t := l/2
  have ht : t ≤ j := by omega
  by_cases he : l=2*t
  · have hcong (q : ℕ) : l=2*q ↔ t=q := by omega
    simp_rw [hcong]
    rw [sum_ite_eq]
    by_cases h : i<t
    · rw [ite_eq_left (by omega : 2*i<l),ite_eq_left (mem_Ioc.mpr ⟨h,ht⟩),he]
      exact (word03_at (ht.trans hj)).2.1
    · rw [ite_eq_right (by omega : ¬2*i<l),ite_eq_right (fun hh=>h (mem_Ioc.mp hh).1)]
  · have hodd : l=2*t+1 := by omega
    have heq : (∑ q∈Ioc i j,if l=2*q then weight03 true q else 0)=0 := by
      apply sum_eq_zero
      intro q hq
      exact ite_eq_right (by omega : l≠2*q)
    rw [heq]
    split
    · rw [hodd]
      exact (word03_at (ht.trans hj)).2.2.1
    · rfl

def priceWord03 (u n : ℕ) : ℕ := u+fill n S

theorem priceWord03_read {u n l : ℕ} (hu : ∀ l<n,lane u l ≤ 2*lim) (hl : l<n) :
    lane (priceWord03 u n) l=S+lane u l := by
  have hbound (j : ℕ) (hj : j<n) : lane u j+lane (fill n S) j<B := by
    rw [lane_fill hj (by decide)]
    exact (Nat.add_le_add_right (hu j hj) S).trans_lt (by decide)
  unfold priceWord03
  rw [lane_add hl hbound,lane_fill hl (by decide),Nat.add_comm]

theorem priceWord03_bound {u n l : ℕ} (hu : ∀ l<n,lane u l ≤ 2*lim) (hl : l<n) :
    lane (priceWord03 u n) l ≤ 4*lim := by
  rw [priceWord03_read hu hl]
  have h := hu l hl
  have hs : S ≤ lim := by decide
  omega

def squareWordPrice03 (u k top U : ℕ) : ℕ :=
  slide (top-k) U (meet (k+1) (priceWord03 u (k+1)) (fill (k+1) U))

theorem squareWordPrice03_read {u k top U l : ℕ} (hk : k ≤ top) (hl : l ≤ top)
    (hu : ∀ l<k+1,lane u l ≤ 2*lim) (hU : U ≤ lim) :
    lane (squareWordPrice03 u k top U) l=
      if top-k ≤ l then min U (S+lane u (l-(top-k))) else U := by
  have hU' : U<B := hU.trans_lt (by decide)
  have hsmall : Small (k+1) (priceWord03 u (k+1)) := fun j hj => (priceWord03_bound hu hj).trans_lt (by decide)
  have hsmall' : Small (k+1) (fill (k+1) U) := by
    intro j hj
    rw [lane_fill hj hU']
    exact hU.trans_lt (by decide)
  unfold squareWordPrice03
  rw [lane_slide hU']
  split
  · rename_i hh
    rw [lane_meet hsmall hsmall' (by omega),lane_fill (by omega) hU',priceWord03_read hu (by omega),min_comm]
  · rfl

theorem squareWordPrice03_bound {u k top U l : ℕ} (hk : k ≤ top) (hl : l ≤ top)
    (hu : ∀ l<k+1,lane u l ≤ 2*lim) (hU : U ≤ lim) : lane (squareWordPrice03 u k top U) l ≤ 4*lim := by
  rw [squareWordPrice03_read hk hl hu hU]
  have h : U ≤ 4*lim := hU.trans (Nat.le_mul_of_pos_left _ (by decide))
  split
  · exact (min_le_left ..).trans h
  · exact h

def dotOrdinary03 (row : Row03) (u : ℕ) : ℕ :=
  lane (priceWord03 u (row.lo*2/25+1)*weightSlice ordinaryWord03 (4*row.Z) (4*row.Y)) (row.lo*2/25)+
    if 832<4*row.Y then 2*err03 (4*row.Y)*(priceScale+lane u (row.lo*2/25-4*row.Y)) else 0

def dotSquare03 (row : Row03) (u : ℕ) (ts : List Tick) : ℕ :=
  let k := row.lo*2/25
  let J := min (4*row.Y) 832
  let top := max k (2*J)
  lane (squareWordPrice03 u k top (squareCap03 row ts)*weightSlice squareWord03 (8*row.Z) (2*J)) top

theorem dotOrdinary03_eq (row : Row03) (u : ℕ) (hi : 4*row.Z ≤ 4*row.Y) (hj : 4*row.Y ≤ 952)
    (hjk : 4*row.Y ≤ row.lo*2/25) (hu : ∀ l<row.lo*2/25+1,lane u l ≤ 2*lim) :
    dotOrdinary03 row u=actualOrdinaryNat03 row u := by
  unfold dotOrdinary03 actualOrdinaryNat03
  dsimp only
  rw [ordinarySlice03_eq hi hj]
  congr 1
  let k := row.lo*2/25
  let X := priceWord03 u (k+1)
  change lane (X*(∑ q∈Ioc (4*row.Z) (4*row.Y),weight03 false q*B^(id q))) k = _
  rw [lane_weighted_dot X (Ioc (4*row.Z) (4*row.Y)) (weight03 false) id k (4*lim) (128*S)
    (fun j hj => priceWord03_bound hu (by omega)) (weight_mass03 false hj) (by decide)
    (fun q hq => (mem_Ioc.mp hq).2.trans hjk)]
  apply sum_congr rfl
  intro q hq
  rw [priceWord03_read hu (by omega : k-id q<k+1)]
  rfl

theorem dotSquare03_eq (row : Row03) (u : ℕ) (ts : List Tick) (hi : 4*row.Z ≤ min (4*row.Y) 832)
    (hU : squareCap03 row ts ≤ lim) (hu : ∀ l<row.lo*2/25+1,lane u l ≤ 2*lim) :
    dotSquare03 row u ts=actualSquareNat03 row u ts := by
  unfold dotSquare03 actualSquareNat03
  dsimp only
  let k := row.lo*2/25
  let J := min (4*row.Y) 832
  let top := max k (2*J)
  let U := squareCap03 row ts
  let X := squareWordPrice03 u k top U
  have hJ : J ≤ 952 := (min_le_right _ _).trans (by decide)
  rw [show 8*row.Z=2*(4*row.Z) by omega]
  change lane (X*weightSlice squareWord03 (2*(4*row.Z)) (2*J)) top= _
  rw [squareSlice03_eq hi hJ]
  rw [lane_weighted_dot X (Ioc (4*row.Z) J) (weight03 true) (fun q=>2*q) top (4*lim) (128*S)
    (fun j hj=>squareWordPrice03_bound (le_max_left _ _) hj hu hU) (weight_mass03 true hJ) (by decide)
    (fun q hq=>(Nat.mul_le_mul_left _ (mem_Ioc.mp hq).2).trans (le_max_right _ _))]
  apply sum_congr rfl
  intro q hq
  have ht : 2*q ≤ top := (Nat.mul_le_mul_left _ (mem_Ioc.mp hq).2).trans (le_max_right _ _)
  have hk : k ≤ top := le_max_left _ _
  rw [squareWordPrice03_read hk (Nat.sub_le _ _) hu hU]
  by_cases h : 2*q ≤ k
  · rw [ite_eq_left (by omega : top-k ≤ top-2*q),ite_eq_left h,show top-2*q-(top-k)=k-2*q by omega]
    rfl
  · rw [ite_eq_right (by omega : ¬top-k ≤ top-2*q),ite_eq_right h]
    rfl

/-- Replace the two complete scalar sums by their carry-free integer
products before the final row comparison. -/
def checkDotRow03 (row : Row03) (u d : ℕ) (ts : List Tick) : Bool :=
  let D := 10*priceScale*priceScale
  let cost := 10*lane d (row.lo*2/25)*priceScale+5*(dotOrdinary03 row u+dotSquare03 row u ts)+
    squareCap03 row ts*actualTermNat03 row
  decide (10000*(row.reflection*D+cost*scaleReflection)+23*D*scaleReflection<10000*D*scaleReflection)

theorem checkedDot03_of (row : Row03) (u d : ℕ) (ts : List Tick)
    (hij : 4*row.Z ≤ min (4*row.Y) 832) (hj : 4*row.Y ≤ 952) (hjk : 4*row.Y ≤ row.lo*2/25)
    (hU : squareCap03 row ts ≤ lim) (hu : ∀ l < row.lo*2/25+1,lane u l ≤ 2*lim)
    (h : checkDotRow03 row u d ts=true) : checkActualRow03 row u d ts=true := by
  have h' : 4*row.Z ≤ 4*row.Y := hij.trans (min_le_left _ _)
  unfold checkDotRow03 at h
  rw [dotOrdinary03_eq row u h' hj hjk hu,dotSquare03_eq row u ts hij hU hu] at h
  exact h

theorem packedEnvelope_small {g : PackedGrid} {n : ℕ} (hfit : g.fit n) (b : Bool) :
    ∀ i<n,lane (g.envelope n b) i ≤ 2*lim := by
  intro i hi
  obtain ⟨j,hj,he⟩ := g.envelope_witness hfit b hi
  rw [he]
  cases b
  · have h₁ := hfit.1.1 j (hj.trans_lt hi)
    have h₂ := hfit.1.2 j (hj.trans_lt hi)
    change lane g.up.c₀ j+lane g.up.c₁ j ≤ 2*lim
    omega
  · have h₁ := hfit.2.1 j (hj.trans_lt hi)
    have h₂ := hfit.2.2 j (hj.trans_lt hi)
    change lane g.down.c₀ j+lane g.down.c₁ j ≤ 2*lim
    omega
end Second.Early
