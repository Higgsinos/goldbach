import Second.Flow.GridPrice
import Second.Flow.Singleton

namespace Second.Flow

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One common block is computed in increasing height order. Both signs use
final opposite prices strictly below the current height. -/
def blockPrice (P : Bool → ℕ → AffineNat) (j m1 b1 : ℕ) (cap : AffineNat)
    (b : Bool) (i : ℕ) : AffineNat :=
  if hj : 0 < j then
    if i < j then if b then cap else (P b i).move cap m1 b1 else
      let cand := (P b i).move (blockPrice P j m1 b1 cap (!b) (i-j)) m1 b1
      if b then cand.choose cap else cand
  else P b i
termination_by i
decreasing_by omega

/-- Independent singleton block: both terms are read from the old amplitude box. -/
def singletonPrice (P : Bool → ℕ → AffineNat) (j m1 b1 : ℕ) (cap : AffineNat)
    (b : Bool) (i : ℕ) : AffineNat :=
  if i < j then if b then cap else (P b i).move cap m1 b1 else
    let cand := (P b i).move (P (!b) (i-j)) m1 b1
    if b then cand.choose cap else cand

lemma affine_move_support (r : ι → ℝ) (H η c D x β σ : ℝ) (C : Finset ι → ℝ)
    (a w : ι → ℝ) (A Q : AffineNat) (m1 b1 : ℕ) {u d m : ℝ}
    (hr : ∀ p, 1 ≤ r p) (hu : 0 < u) (hu' : u < 1) (hη : 0 ≤ η) (hβ : 0 < β)
    (hσ : |σ| ≤ 1) (hD : 0 ≤ D) (ha : ∀ p, 0 ≤ a p) (hw : ∀ p, 0 ≤ w p) (ha1 : ∀ p, a p+w p ≤ 1)
    (hshift : ∀ p, 0 < w p → Real.log (r p+2) ≤ d)
    (hm : 0 ≤ m) (hα : Real.exp m - 1 ≤ m1/(priceScale:ℝ))
    (hmass : (∑ p, influence r u w p) ≤ m)
    (hweighted : (∑ p, influence r u w p * attenuation r p u d) ≤ m*(b1/(priceScale:ℝ)))
    (hinitial : SupportBound r H η c D x β σ C a (A.eval β))
    (hopposite : ∀ p, 0 < w p → SupportBound r H η c D (x-d) (β*attenuation r p u d)
      (-σ) C (fun p => a p+w p) (Q.eval (β*attenuation r p u d))) :
    SupportBound r H η c D x β σ C (fun p => a p+w p) ((A.move Q m1 b1).eval β) := by
  have hr' : ∀ p, 0 < r p := fun p => lt_of_lt_of_le zero_lt_one (hr p)
  have h := support_affine_segment (A := A.c0/(priceScale:ℝ)) (B := A.c1/(priceScale:ℝ))
    (A' := Q.c0/(priceScale:ℝ)) (B' := Q.c1/(priceScale:ℝ)) (b := b1/(priceScale:ℝ))
    (α := m1/(priceScale:ℝ)) (M := (D+1)*∑ A ∈ (Finset.univ : Finset ι).powerset, |C A|)
    r H η c D x β σ C a w hr' hu hu' hη hβ ha hw hshift
    (by positivity) (by positivity) (by positivity) (by positivity) hm (by positivity)
    (by positivity) hα hmass hweighted hinitial
    (support_uniform r hr H η c D x β σ hD hσ C _ ha1) hopposite
  intro S hS R lam hlam
  have hle := h S hS R lam hlam
  have hround := AffineNat.move_eval A Q m1 b1 hβ.le
  unfold AffineNat.eval at hround
  unfold AffineNat.eval
  linarith only [hle,hround]

lemma affine_single_move_support (r : ι → ℝ) (H η c D x β σ : ℝ) (C : Finset ι → ℝ)
    (a : ι → ℝ) (p : ι) (A Q : AffineNat) (m1 b1 : ℕ) {u d δ : ℝ}
    (hr : 0 < r p) (hu : 0 < u) (hu' : u < 1) (hη : 0 ≤ η) (hβ : 0 < β)
    (ha : ∀ q, 0 ≤ a q) (hδ : 0 ≤ δ) (hshift : Real.log (r p+2) ≤ d)
    (hα : δ*((r p)⁻¹/u) ≤ m1/(priceScale:ℝ))
    (hatt : attenuation r p u d ≤ b1/(priceScale:ℝ))
    (hinitial : SupportBound r H η c D x β σ C a (A.eval β))
    (hopposite : SupportBound r H η c D (x-d) (β*(b1/(priceScale:ℝ))) (-σ) C a (Q.eval (β*(b1/(priceScale:ℝ))))) :
    SupportBound r H η c D x β σ C (Function.update a p (a p+δ)) ((A.move Q m1 b1).eval β) := by
  -- The single-coordinate proof may use the weaker attenuation uniformly.
  intro S hS R lam hlam
  have hbase : SupportBound r H η c D (x-d) (β*attenuation r p u d) (-σ) C a (Q.eval (β*(b1/(priceScale:ℝ)))) := by
    intro T hT R' lam' hlam'
    exact hopposite T (feasible_mono_beta _ _ _ _ _ _ _ _ T hT
      (mul_pos hβ (attenuation_pos r p hr (d := d) hu.le)) (mul_le_mul_of_nonneg_left hatt hβ.le)) R' lam' hlam'
  have h := support_singleton r H η c D x β σ C a p (A := A.eval β) (B := 0)
    (A' := Q.eval (β*(b1/(priceScale:ℝ)))) (B' := 0) (α := m1/(priceScale:ℝ))
    hr hu hu' hη hβ ha hδ hshift (A.eval_nonneg hβ.le) (by norm_num)
    (Q.eval_nonneg (by positivity)) (by norm_num) hα (by simpa using hinitial) (by simpa using hbase)
  have he := h S hS R lam hlam
  have hm := AffineNat.move_eval A Q m1 b1 hβ.le
  linarith only [he,hm]

/-- Soundness of the ordinary affine segment clock over all grid heights. -/
theorem block_valid (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ) (a w : ι → ℝ)
    (k j m1 b1 : ℕ) (cap : AffineNat) (P : Bool → ℕ → AffineNat) {u m : ℝ}
    (hk : 0 < k) (hj : 0 < j) (hr : ∀ p, 1 ≤ r p) (hu : 0 < u) (hu' : u < 1)
    (hη : 0 ≤ η) (hD : 0 ≤ D) (ha : ∀ p, 0 ≤ a p) (hw : ∀ p, 0 ≤ w p) (ha1 : ∀ p, a p+w p ≤ 1)
    (hshift : ∀ p, 0 < w p → Real.log (r p+2) ≤ (j:ℝ)/k)
    (hm : 0 ≤ m) (hα : Real.exp m - 1 ≤ m1/(priceScale:ℝ))
    (hmass : (∑ p, influence r u w p) ≤ m)
    (hweighted : (∑ p, influence r u w p * attenuation r p u ((j:ℝ)/k)) ≤ m*(b1/(priceScale:ℝ)))
    (hold : ∀ b i, AffineValid r H η c D C a k b i (P b i))
    (hcap : ∀ x β, 0 < β → β ≤ 1 → SupportBound r H η c D x β (-1) C (fun p => a p+w p) (cap.eval β)) :
    ∀ b i, AffineValid r H η c D C (fun p => a p+w p) k b i (blockPrice P j m1 b1 cap b i) := by
  have hr' : ∀ p, 0 < r p := fun p => lt_of_lt_of_le zero_lt_one (hr p)
  have hshiftβ : ∀ p β, 0 < w p → 0 < β → β ≤ 1 →
      0 < β*attenuation r p u ((j:ℝ)/k) ∧ β*attenuation r p u ((j:ℝ)/k) ≤ 1 := by
    intro p β hp hβ hb
    exact ⟨mul_pos hβ (attenuation_pos r p (hr' p) hu.le),
      mul_le_one₀ hb (attenuation_pos r p (hr' p) hu.le).le (attenuation_lt_one r p (hr' p) hu' (hshift p hp)).le⟩
  intro b i
  induction i using Nat.strong_induction_on generalizing b with
  | ind i ih =>
    intro β hβ hβ'
    rw [blockPrice]
    simp only [hj,dite_true]
    by_cases hi : i<j
    · simp only [hi,ite_true]
      cases b
      · simp only [Bool.false_eq_true,ite_false]
        have hin := hold false i β hβ hβ'
        have hopp : ∀ p, 0 < w p → SupportBound r H η c D ((i:ℝ)/k-(j:ℝ)/k)
            (β*attenuation r p u ((j:ℝ)/k)) (-signValue false) C (fun p => a p+w p)
            (cap.eval (β*attenuation r p u ((j:ℝ)/k))) := by
          intro p hp
          exact hcap _ _ (hshiftβ p β hp hβ hβ').1 (hshiftβ p β hp hβ hβ').2
        exact affine_move_support r H η c D _ β (signValue false) C a w (P false i) cap m1 b1
          hr hu hu' hη hβ (by simp [signValue]) hD ha hw ha1 hshift hm hα hmass hweighted hin hopp
      · simp only [ite_true]
        exact hcap _ _ hβ hβ'
    · simp only [hi,ite_false]
      have hindex : i-j < i := by omega
      have heq : (i:ℝ)/k-(j:ℝ)/k = ((i-j:ℕ):ℝ)/k := by rw [Nat.cast_sub (by omega)]; ring
      have hold' := hold b i β hβ hβ'
      have hopp : ∀ p, 0 < w p → SupportBound r H η c D ((i:ℝ)/k-(j:ℝ)/k)
          (β*attenuation r p u ((j:ℝ)/k)) (-signValue b) C (fun p => a p+w p)
          ((blockPrice P j m1 b1 cap (!b) (i-j)).eval (β*attenuation r p u ((j:ℝ)/k))) := by
        intro p hp
        rw [heq,← signValue_flip]
        exact ih (i-j) hindex (!b) _ (hshiftβ p β hp hβ hβ').1 (hshiftβ p β hp hβ hβ').2
      have hstep := affine_move_support r H η c D _ β (signValue b) C a w (P b i)
        (blockPrice P j m1 b1 cap (!b) (i-j)) m1 b1 hr hu hu' hη hβ
        (by rw [signValue_abs]) hD ha hw ha1 hshift hm hα hmass hweighted hold' hopp
      cases b
      · exact hstep
      · simp only [ite_true]
        unfold AffineNat.choose
        split
        · exact hcap _ _ hβ hβ'
        · exact hstep

/-- Soundness of the exact linear singleton profile. At a missing height the
positive price reads the old negative cap. At every charged height both signs
read the preceding amplitude box. -/
theorem singleton_valid (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ) (a : ι → ℝ)
    (p : ι) (k j m1 b1 : ℕ) (cap : AffineNat) (P : Bool → ℕ → AffineNat) {u δ : ℝ}
    (hk : 0 < k) (hj : 0 < j) (hr : 0 < r p) (hu : 0 < u) (hu' : u < 1)
    (hη : 0 ≤ η) (ha : ∀ q, 0 ≤ a q) (hδ : 0 ≤ δ)
    (hshift : Real.log (r p+2) ≤ (j:ℝ)/k)
    (hα : δ*((r p)⁻¹/u) ≤ m1/(priceScale:ℝ))
    (hatt : attenuation r p u ((j:ℝ)/k) ≤ b1/(priceScale:ℝ))
    (hb1 : b1 ≤ priceScale)
    (hold : ∀ b i, AffineValid r H η c D C a k b i (P b i))
    (hcapOld : ∀ x β, 0 < β → β ≤ 1 → SupportBound r H η c D x β (-1) C a (cap.eval β))
    (hcapNew : ∀ x β, 0 < β → β ≤ 1 → SupportBound r H η c D x β (-1) C (Function.update a p (a p+δ)) (cap.eval β)) :
    ∀ b i, AffineValid r H η c D C (Function.update a p (a p+δ)) k b i (singletonPrice P j m1 b1 cap b i) := by
  have hb1' : 0 < b1/(priceScale:ℝ) := (attenuation_pos r p hr hu.le (d := (j:ℝ)/k)).trans_le hatt
  have hb1'' : b1/(priceScale:ℝ) ≤ 1 := (div_le_one priceScale_real_pos).2 (by exact_mod_cast hb1)
  intro b i β hβ hβ'
  have hβb : 0 < β*(b1/(priceScale:ℝ)) := mul_pos hβ hb1'
  have hβb' : β*(b1/(priceScale:ℝ)) ≤ 1 := mul_le_one₀ hβ' hb1'.le hb1''
  unfold singletonPrice
  by_cases hi : i<j
  · simp only [hi,ite_true]
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      exact affine_single_move_support r H η c D _ β (signValue false) C a p (P false i) cap m1 b1
        hr hu hu' hη hβ ha hδ hshift hα hatt (hold false i β hβ hβ') (hcapOld _ _ hβb hβb')
    · simp only [ite_true]
      exact hcapNew _ _ hβ hβ'
  · simp only [hi,ite_false]
    have heq : (i:ℝ)/k-(j:ℝ)/k = ((i-j:ℕ):ℝ)/k := by rw [Nat.cast_sub (by omega)]; ring
    have hopp : SupportBound r H η c D ((i:ℝ)/k-(j:ℝ)/k) (β*(b1/(priceScale:ℝ)))
        (-signValue b) C a ((P (!b) (i-j)).eval (β*(b1/(priceScale:ℝ)))) := by
      rw [heq,← signValue_flip]
      exact hold (!b) (i-j) _ hβb hβb'
    have hstep := affine_single_move_support r H η c D _ β (signValue b) C a p (P b i) (P (!b) (i-j)) m1 b1
      hr hu hu' hη hβ ha hδ hshift hα hatt (hold b i β hβ hβ') hopp
    cases b
    · exact hstep
    · simp only [ite_true]
      unfold AffineNat.choose
      split
      · exact hcapNew _ _ hβ hβ'
      · exact hstep

end
end Second.Flow
