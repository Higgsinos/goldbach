import Second.Flow.PriceTable

namespace Second.Flow

open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def PriceTable.Valid (P : PriceTable) (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ)
    (a : ι → ℝ) (k : ℕ) : Prop := ∀ b i, i<P.size → AffineValid r H η c D C a k b i (P.read b i)

lemma blockPrice_congr_below {P Q : Bool → ℕ → AffineNat} {n : ℕ}
    (h : ∀ b i, i<n → P b i=Q b i) (j m1 b1 : ℕ) (cap : AffineNat)
    (i : ℕ) (hi : i<n) (b : Bool) :
    blockPrice P j m1 b1 cap b i = blockPrice Q j m1 b1 cap b i := by
  induction i using Nat.strong_induction_on generalizing b with
  | ind i ih =>
    conv_lhs => rw [blockPrice]
    conv_rhs => rw [blockPrice]
    rw [h b i hi]
    by_cases hj : 0<j
    · simp only [hj,dite_true]
      by_cases hij : i<j
      · simp [hij]
      · simp only [hij,ite_false]
        rw [ih (i-j) (by omega) (by omega) (!b)]
    · simp [hj]

lemma singletonPrice_congr_below {P Q : Bool → ℕ → AffineNat} {n : ℕ}
    (h : ∀ b i, i<n → P b i=Q b i) (j m1 b1 : ℕ) (cap : AffineNat)
    (i : ℕ) (hi : i<n) (b : Bool) :
    singletonPrice P j m1 b1 cap b i = singletonPrice Q j m1 b1 cap b i := by
  unfold singletonPrice
  rw [h b i hi,h (!b) (i-j) (by omega)]

def widePair (D : ℝ) (C : Finset ι → ℝ) : AffineNat :=
  ⟨⌈((D+1)*(∑ A ∈ (Finset.univ : Finset ι).powerset, |C A|))*(priceScale:ℝ)⌉₊,0⟩

lemma widePair_valid (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (H η c D : ℝ) (hD : 0 ≤ D)
    (C : Finset ι → ℝ) (a : ι → ℝ) (ha : ∀ p, a p ≤ 1) (k : ℕ) (b : Bool) (i : ℕ) :
    AffineValid r H η c D C a k b i (widePair D C) := by
  intro β hβ hb T hT R lam hlam
  have h := support_uniform r hr H η c D ((i:ℝ)/k) β (signValue b) hD
    (by simp [signValue_abs]) C a ha T hT R lam hlam
  exact h.trans (by
    unfold widePair AffineNat.eval
    simp only [Nat.cast_zero,zero_div,mul_zero,add_zero]
    rw [le_div_iff₀ priceScale_real_pos]
    exact Nat.le_ceil _)

lemma PriceTable.valid_extend {P : PriceTable} (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (H η c D : ℝ)
    (hD : 0 ≤ D) (C : Finset ι → ℝ) (a : ι → ℝ) (ha : ∀ p, a p ≤ 1) (k : ℕ)
    (h : P.Valid r H η c D C a k) :
    ∀ b i, AffineValid r H η c D C a k b i (if i<P.size then P.read b i else widePair D C) := by
  intro b i
  split_ifs with hi
  · exact h b i hi
  · exact widePair_valid r hr H η c D hD C a ha k b i

/-- The materialized finite arrays retain validity at every stored height. -/
theorem blockArray_valid (P : PriceTable) (r : ι → ℝ) (H η c D : ℝ)
    (C : Finset ι → ℝ) (a w : ι → ℝ) (k j m1 b1 : ℕ) (cap : AffineNat) {u m : ℝ}
    (hk : 0 < k) (hj : 0 < j) (hr : ∀ p, 1 ≤ r p) (hu : 0 < u) (hu' : u < 1)
    (hη : 0 ≤ η) (hD : 0 ≤ D) (ha : ∀ p, 0 ≤ a p) (hw : ∀ p, 0 ≤ w p) (ha1 : ∀ p, a p+w p ≤ 1)
    (hshift : ∀ p, 0 < w p → Real.log (r p+2) ≤ (j:ℝ)/k)
    (hm : 0 ≤ m) (hα : Real.exp m - 1 ≤ m1/(priceScale:ℝ))
    (hmass : (∑ p, influence r u w p) ≤ m)
    (hweighted : (∑ p, influence r u w p * attenuation r p u ((j:ℝ)/k)) ≤ m*(b1/(priceScale:ℝ)))
    (hold : P.Valid r H η c D C a k)
    (hcap : ∀ x β, 0 < β → β ≤ 1 → SupportBound r H η c D x β (-1) C (fun p => a p+w p) (cap.eval β)) :
    (blockArray P j m1 b1 cap P.size).Valid r H η c D C (fun p => a p+w p) k := by
  let Q := fun b i => if i<P.size then P.read b i else widePair D C
  have ha' : ∀ p, a p ≤ 1 := fun p => by linarith [ha1 p,hw p]
  have h := block_valid r H η c D C a w k j m1 b1 cap Q hk hj hr hu hu' hη hD ha hw ha1 hshift
    hm hα hmass hweighted (P.valid_extend r hr H η c D hD C a ha' k hold) hcap
  intro b i hi
  rw [blockArray_size] at hi
  rw [blockArray_read _ _ _ _ _ _ _ _ hi,
    blockPrice_congr_below (fun b i hi => show P.read b i=Q b i by simp [Q,hi]) j m1 b1 cap i hi b]
  exact h b i

theorem singletonArray_valid (P : PriceTable) (r : ι → ℝ) (H η c D : ℝ)
    (C : Finset ι → ℝ) (a : ι → ℝ) (p : ι) (k j m1 b1 : ℕ) (cap : AffineNat) {u δ : ℝ}
    (hk : 0 < k) (hj : 0 < j) (hr : ∀ p, 1 ≤ r p) (hu : 0 < u) (hu' : u < 1)
    (hη : 0 ≤ η) (hD : 0 ≤ D) (ha : ∀ q, 0 ≤ a q) (ha' : ∀ q, a q≤1) (hδ : 0 ≤ δ)
    (hshift : Real.log (r p+2) ≤ (j:ℝ)/k)
    (hα : δ*((r p)⁻¹/u) ≤ m1/(priceScale:ℝ))
    (hatt : attenuation r p u ((j:ℝ)/k) ≤ b1/(priceScale:ℝ)) (hb1 : b1 ≤ priceScale)
    (hold : P.Valid r H η c D C a k)
    (hcapOld : ∀ x β, 0 < β → β ≤ 1 → SupportBound r H η c D x β (-1) C a (cap.eval β))
    (hcapNew : ∀ x β, 0 < β → β ≤ 1 → SupportBound r H η c D x β (-1) C (Function.update a p (a p+δ)) (cap.eval β)) :
    (singletonArray P j m1 b1 cap).Valid r H η c D C (Function.update a p (a p+δ)) k := by
  let Q := fun b i => if i<P.size then P.read b i else widePair D C
  have h := singleton_valid r H η c D C a p k j m1 b1 cap Q hk hj
    (lt_of_lt_of_le zero_lt_one (hr p)) hu hu' hη ha hδ hshift hα hatt hb1
    (P.valid_extend r hr H η c D hD C a ha' k hold) hcapOld hcapNew
  intro b i hi
  have hi' : i<P.size := by simpa [singletonArray] using hi
  rw [singletonArray_read _ _ _ _ _ _ _ hi',
    singletonPrice_congr_below (fun b i hi => show P.read b i=Q b i by simp [Q,hi]) j m1 b1 cap i hi' b]
  exact h b i

lemma insertSource_valid (P : PriceTable) (r : ι → ℝ) (H η c D : ℝ)
    (C : Finset ι → ℝ) (a : ι → ℝ) (k gate : ℕ) (Q : ℕ → AffineNat)
    (hold : P.Valid r H η c D C a k)
    (hsource : ∀ b i, i<P.size → gate ≤ i → AffineValid r H η c D C a k b i (Q i)) :
    (insertSource P gate Q).Valid r H η c D C a k := by
  intro b i hi
  have hi' : i<P.size := by simpa [insertSource] using hi
  rw [insertSource_read _ _ _ _ _ hi']
  split_ifs with hg
  · exact affine_choose_valid r H η c D C a k b i _ _ (hold b i hi') (hsource b i hi' hg)
  · exact hold b i hi'

end
end Second.Flow
