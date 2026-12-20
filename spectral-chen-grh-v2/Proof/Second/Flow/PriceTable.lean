import Second.Flow.ClockBlock

namespace Second.Flow

structure PriceRow where
  pos : AffineNat
  neg : AffineNat
  deriving DecidableEq, Repr

def PriceRow.get (r : PriceRow) (b : Bool) : AffineNat := if b then r.neg else r.pos

def PriceRow.from (P : Bool → AffineNat) : PriceRow := ⟨P false,P true⟩

lemma PriceRow.get_from (P : Bool → AffineNat) (b : Bool) : (PriceRow.from P).get b = P b := by cases b <;> rfl

def emptyPrice : AffineNat := ⟨0,0⟩
def emptyRow : PriceRow := ⟨emptyPrice, emptyPrice⟩
abbrev PriceTable := Array PriceRow

def PriceTable.read (T : PriceTable) (b : Bool) (i : ℕ) : AffineNat := (T[i]?.getD emptyRow).get b

/-- Materialize one affine block in increasing grid height order so that no
recursive price is recomputed during the integer certificate. -/
def blockArray (P : PriceTable) (j m1 b1 : ℕ) (cap : AffineNat) : ℕ → PriceTable
  | 0 => #[]
  | n+1 =>
    let T := blockArray P j m1 b1 cap n
    T.push (PriceRow.from (fun b => if 0<j then
      if n<j then if b then cap else (P.read b n).move cap m1 b1 else
        let q := (P.read b n).move (T.read (!b) (n-j)) m1 b1
        if b then q.choose cap else q
      else P.read b n))

lemma blockArray_size (P : PriceTable) (j m1 b1 : ℕ) (cap : AffineNat) (n : ℕ) :
    (blockArray P j m1 b1 cap n).size = n := by induction n <;> simp [blockArray, *]

lemma blockArray_read (P : PriceTable) (j m1 b1 : ℕ) (cap : AffineNat) (n i : ℕ) (b : Bool) (hi : i<n) :
    (blockArray P j m1 b1 cap n).read b i = blockPrice P.read j m1 b1 cap b i := by
  induction n generalizing i b with
  | zero => omega
  | succ n ih =>
    by_cases h : i<n
    · unfold PriceTable.read
      rw [blockArray,Array.getElem?_push,blockArray_size,if_neg (Nat.ne_of_lt h)]
      change (blockArray P j m1 b1 cap n).read b i = blockPrice P.read j m1 b1 cap b i
      exact ih i b h
    · have he : i=n := by omega
      subst i
      unfold PriceTable.read
      rw [blockArray,Array.getElem?_push,blockArray_size,if_pos rfl]
      simp only [Option.getD_some,PriceRow.get_from]
      rw [blockPrice]
      by_cases hj : 0<j
      · simp only [hj,dite_true,ite_true]
        by_cases hnj : n<j
        · simp [hnj,PriceTable.read]
        · simp only [hnj,ite_false]
          have hprev : n-j<n := by omega
          rw [ih (n-j) (!b) hprev]
          rfl
      · simp [hj,PriceTable.read]

def singletonArray (P : PriceTable) (j m1 b1 : ℕ) (cap : AffineNat) : PriceTable :=
  (Array.range P.size).map (fun i => PriceRow.from (fun b => singletonPrice P.read j m1 b1 cap b i))

lemma singletonArray_read (P : PriceTable) (j m1 b1 : ℕ) (cap : AffineNat) (b : Bool) (i : ℕ) (hi : i<P.size) :
    (singletonArray P j m1 b1 cap).read b i = singletonPrice P.read j m1 b1 cap b i := by
  unfold singletonArray PriceTable.read
  rw [Array.getElem?_map,Array.getElem?_range]
  simp [hi,PriceRow.get_from]

/-- A new source replaces an entire affine pair only at its certified height. -/
def insertSource (P : PriceTable) (gate : ℕ) (Q : ℕ → AffineNat) : PriceTable :=
  (Array.range P.size).map (fun i => PriceRow.from (fun b => if gate ≤ i then (P.read b i).choose (Q i) else P.read b i))

lemma insertSource_read (P : PriceTable) (gate : ℕ) (Q : ℕ → AffineNat) (b : Bool) (i : ℕ) (hi : i<P.size) :
    (insertSource P gate Q).read b i = if gate ≤ i then (P.read b i).choose (Q i) else P.read b i := by
  unfold insertSource PriceTable.read
  rw [Array.getElem?_map,Array.getElem?_range]
  simp [hi,PriceRow.get_from]

/-- The lower-height envelope chooses complete pairs, never separate minima. -/
def bestPrice (P : PriceTable) (b : Bool) : ℕ → AffineNat
  | 0 => P.read b 0
  | i+1 => (bestPrice P b i).choose (P.read b (i+1))

lemma bestPrice_exists (P : PriceTable) (b : Bool) (i : ℕ) : ∃ j ≤ i, bestPrice P b i = P.read b j := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    rw [bestPrice,AffineNat.choose]
    split
    · exact ⟨i+1,le_rfl,rfl⟩
    · obtain ⟨j,hj,he⟩ := ih
      exact ⟨j,hj.trans (Nat.le_succ _),he⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma bestPrice_valid (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ) (a : ι → ℝ)
    {k : ℕ} (hk : 0 < k) (hη : 0 ≤ η) (P : PriceTable) (b : Bool) (i : ℕ)
    (h : ∀ j ≤ i, AffineValid r H η c D C a k b j (P.read b j)) :
    AffineValid r H η c D C a k b i (bestPrice P b i) := by
  obtain ⟨j,hj,he⟩ := bestPrice_exists P b i
  rw [he]
  exact affine_height_mono r H η c D C a hk hj hη b _ (h j hj)

end Second.Flow
