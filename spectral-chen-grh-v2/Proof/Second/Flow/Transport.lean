import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Second.Flow

open scoped BigOperators
noncomputable section

def prefixMass (f : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ Finset.range i, f k

def clippedMass (lo hi t : ℝ) : ℝ := min hi t-min lo t

def allocatedMass (f g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  clippedMass (prefixMass f i) (prefixMass f (i+1)) (prefixMass g (j+1)) -
    clippedMass (prefixMass f i) (prefixMass f (i+1)) (prefixMass g j)

def allocatedFraction (f g : ℕ → ℝ) (i j : ℕ) : ℝ := allocatedMass f g i j / f i

lemma prefixMass_succ (f : ℕ → ℝ) (i : ℕ) : prefixMass f (i+1) = prefixMass f i+f i := Finset.sum_range_succ f i

lemma prefixMass_mono (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : Monotone (prefixMass f) := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
  exact fun k _ _ => hf k

lemma prefixMass_nonneg (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ prefixMass f i :=
  Finset.sum_nonneg (fun k _ => hf k)

lemma clip_mono {a b : ℝ} (hab : a ≤ b) : Monotone (clippedMass a b) := by
  intro x y hxy
  unfold clippedMass
  rcases le_total y a with hy|hy
  · rw [min_eq_right (hy.trans hab),min_eq_right hy,min_eq_right (hxy.trans (hy.trans hab)),min_eq_right (hxy.trans hy)]
    simp
  · rw [min_eq_left hy]
    rcases le_total x a with hx|hx
    · rw [min_eq_right (hx.trans hab),min_eq_right hx,sub_self]
      exact sub_nonneg.mpr (le_min hab hy)
    · rw [min_eq_left hx]
      exact sub_le_sub_right (min_le_min_left b hxy) a

lemma min_diff_le {a x y : ℝ} (hxy : x ≤ y) : min a y-min a x ≤ y-x := by
  rcases le_total a x with h|h
  · rw [min_eq_left h,min_eq_left (h.trans hxy),sub_self]
    exact sub_nonneg.mpr hxy
  · rw [min_eq_right h]
    exact sub_le_sub_right (min_le_right a y) x

lemma allocatedMass_nonneg (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (i j : ℕ) :
    0 ≤ allocatedMass f g i j := sub_nonneg.mpr
      (clip_mono (prefixMass_mono f hf (Nat.le_succ i)) (prefixMass_mono g hg (Nat.le_succ j)))

lemma sum_differences (F : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (F (i+1)-F i)) = F n-F 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

lemma allocatedMass_row (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    {n m i : ℕ} (hi : i<n) (ht : prefixMass f n ≤ prefixMass g m) :
    (∑ j ∈ Finset.range m, allocatedMass f g i j) = f i := by
  unfold allocatedMass
  rw [sum_differences (fun j => clippedMass (prefixMass f i) (prefixMass f (i+1)) (prefixMass g j))]
  have h0 : prefixMass f i ≤ prefixMass g m := (prefixMass_mono f hf hi.le).trans ht
  have h1 : prefixMass f (i+1) ≤ prefixMass g m := (prefixMass_mono f hf hi).trans ht
  have hzero : prefixMass g 0=0 := by simp [prefixMass]
  unfold clippedMass
  rw [hzero,min_eq_left h1,min_eq_left h0,min_eq_right (prefixMass_nonneg f hf _),min_eq_right (prefixMass_nonneg f hf _)]
  rw [prefixMass_succ]
  ring

lemma allocatedMass_column (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (n j : ℕ) :
    (∑ i ∈ Finset.range n, allocatedMass f g i j) ≤ g j := by
  simp only [allocatedMass,clippedMass]
  rw [Finset.sum_sub_distrib,sum_differences (fun i => min (prefixMass f i) (prefixMass g (j+1))),
    sum_differences (fun i => min (prefixMass f i) (prefixMass g j))]
  have hzero : prefixMass f 0=0 := by simp [prefixMass]
  rw [hzero,min_eq_left (prefixMass_nonneg g hg _),min_eq_left (prefixMass_nonneg g hg _),sub_zero,sub_zero]
  have hh := min_diff_le (a := prefixMass f n) (prefixMass_mono g hg (Nat.le_succ j))
  rw [prefixMass_succ g j] at hh
  rw [prefixMass_succ g j]
  linarith

lemma allocatedMass_after (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (i j : ℕ) (hj : prefixMass f (i+1) ≤ prefixMass g j) : allocatedMass f g i j=0 := by
  have h1 := hj.trans (prefixMass_mono g hg (Nat.le_succ j))
  have h0 := (prefixMass_mono f hf (Nat.le_succ i)).trans hj
  have h2 := (prefixMass_mono f hf (Nat.le_succ i)).trans h1
  unfold allocatedMass clippedMass
  rw [min_eq_left h1,min_eq_left h2,min_eq_left hj,min_eq_left h0,sub_self]

/-- Terminal mass domination yields actual fractional amplitude assignments.
Both lists are ordered from larger to smaller shifts. The assignment comes
from intersecting their cumulative mass intervals. -/
theorem transport_amplitudes (f g : ℕ → ℝ) (req slot : ℕ → ℕ) (n m : ℕ)
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 ≤ g j)
    (hreq : Antitone req) (hslot : Antitone slot)
    (htail : ∀ u : ℕ, (∑ i ∈ (Finset.range n).filter (fun i => u ≤ req i), f i) ≤
      ∑ j ∈ (Finset.range m).filter (fun j => u ≤ slot j), g j) :
    ∃ w : ℕ → ℕ → ℝ,
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i < n, ∑ j ∈ Finset.range m, w i j = 1) ∧
      (∀ j < m, ∑ i ∈ Finset.range n, f i*w i j ≤ g j) ∧
      (∀ i<n, ∀ j<m, 0 < w i j → req i ≤ slot j) := by
  let w := allocatedFraction f g
  have hf' : ∀ i, 0 ≤ f i := fun i => (hf i).le
  have htotal : prefixMass f n ≤ prefixMass g m := by simpa [prefixMass] using htail 0
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i j
    exact div_nonneg (allocatedMass_nonneg f g hf' hg i j) (hf i).le
  · intro i hi
    unfold w allocatedFraction
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, allocatedMass_row f g hf' hg hi htotal, mul_inv_cancel₀ (hf i).ne']
  · intro j hj
    have hprod : ∀ i, f i*w i j = allocatedMass f g i j := by
      intro i
      unfold w allocatedFraction
      rw [mul_comm,div_mul_cancel₀ _ (hf i).ne']
    simp only [hprod]
    exact allocatedMass_column f g hf' hg n j
  · intro i hi j hj hw
    by_contra! hn
    have hpri : prefixMass f (i+1) ≤ ∑ a ∈ (Finset.range n).filter (fun a => req i ≤ req a), f a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        have ha' : a ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt ha' hi),hreq ha'⟩
      · exact fun a _ _ => hf' a
    have hslot' : (∑ b ∈ (Finset.range m).filter (fun b => req i ≤ slot b), g b) ≤ prefixMass g j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb
        have hbs := (Finset.mem_filter.mp hb).2
        apply Finset.mem_range.mpr
        by_contra! hge
        exact (not_le_of_gt hn) (hbs.trans (hslot hge))
      · exact fun b _ _ => hg b
    have hfill := hpri.trans ((htail (req i)).trans hslot')
    have hz := allocatedMass_after f g hf' hg i j hfill
    unfold w allocatedFraction at hw
    rw [hz,zero_div] at hw
    exact (lt_irrefl _) hw

end
end Second.Flow
