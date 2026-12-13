import SpectralChen.LargeSieveBilinear

/-!
# Separating a variable endpoint by bisection

A prefix in the second variable gives three pieces when we bisect
its range. Two pieces have disjoint projections on both axes and
can be combined by Cauchy--Schwarz. The third piece is a rectangle.
This avoids any truncation of the product constraint.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

abbrev Spectrum := (r : ℕ) → DirichletCharacter ℂ r → ℂ

def blockCost (T : Finset ℕ+) (l : ℕ) (G : Spectrum) : ℝ :=
  ∑ d ∈ T, (∑ χ ∈ primitiveChars (d:ℕ), ‖G d χ‖) / (l*(d:ℕ)).totient

theorem blockCost_add (T : Finset ℕ+) (l : ℕ) (G H : Spectrum) :
    blockCost T l (G+H) ≤ blockCost T l G + blockCost T l H := by
  unfold blockCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun χ _ => norm_add_le _ _)) (by positivity)

theorem blockCost_sub (T : Finset ℕ+) (l : ℕ) (G H : Spectrum) :
    blockCost T l (G-H) ≤ blockCost T l G + blockCost T l H := by
  unfold blockCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun χ _ => norm_sub_le _ _)) (by positivity)

def rectangular (s t : Finset ℕ) (a b : ℕ → ℂ) : Spectrum :=
  fun _ χ => twisted s a χ * twisted t b χ

def prefixSum (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ) : Spectrum :=
  fun _ χ => ∑ d ∈ s, a d * χ d * twisted (t.filter (fun j => j ≤ y d)) b χ

def before (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) := s.filter (fun d => y d < p)
def after (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) := s.filter (fun d => ¬ y d < p)

theorem split_card (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) :
    ((before s y p).card:ℝ) + (after s y p).card = s.card := by
  exact_mod_cast card_filter_add_card_filter_not (s:=s) (fun d => y d < p)

theorem prefix_single (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ)
    {x : ℕ} (ht : ∀ j ∈ t, j = x) :
    prefixSum s t a b y = rectangular (after s y x) t a b := by
  funext r χ
  unfold prefixSum rectangular after
  rw [twisted, sum_mul, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hy : y d < x
  · have he : t.filter (fun j => j ≤ y d) = ∅ :=
      filter_eq_empty_iff.mpr fun j hj => by rw [ht j hj]; omega
    simp [he,hy,twisted]
  · have he : t.filter (fun j => j ≤ y d) = t :=
      filter_true_of_mem fun j hj => by rw [ht j hj]; omega
    simp only [hy, not_false_eq_true, ↓reduceIte, he]

theorem prefix_split (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ) (p : ℕ) :
    prefixSum s t a b y =
      prefixSum (before s y p) (before t id p) a b y +
      prefixSum (after s y p) (after t id p) a b y +
      rectangular (after s y p) (before t id p) a b := by
  funext r χ
  simp only [Pi.add_apply, prefixSum, rectangular]
  rw [← sum_filter_add_sum_filter_not s (fun d => y d < p), add_assoc,
    show twisted (after s y p) a χ = ∑ d ∈ after s y p, a d * χ d from rfl,
    sum_mul, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    have h := (mem_filter.mp hd).2
    have he : t.filter (fun j => j ≤ y d) =
        (before t id p).filter (fun j => j ≤ y d) := by
      ext j; by_cases hj : j ∈ t <;> simp [before, hj]; omega
    rw [he]
  · refine sum_congr rfl fun d hd => ?_
    have h := (mem_filter.mp hd).2
    rw [← mul_add]
    congr 1
    have ha : (t.filter (fun j => j ≤ y d)).filter (fun j => j < p) = before t id p := by
      ext j; by_cases hj : j ∈ t <;> simp [before, hj]; omega
    have hb : (t.filter (fun j => j ≤ y d)).filter (fun j => ¬j < p) =
        (after t id p).filter (fun j => j ≤ y d) := by
      ext j; simp only [mem_filter, after, id_eq]; tauto
    unfold twisted
    rw [← sum_filter_add_sum_filter_not _ (fun j => j < p), ha, hb, add_comm]

theorem sqrt_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a*√c + √b*√d ≤ √(a+b)*√(c+d) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have ht := sq_nonneg (√a*√d-√b*√c)
  rw [sub_sq, mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_sqrt hd] at ht
  rw [add_sq, mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_sqrt hd]
  linarith

theorem prefix_bound (T : Finset ℕ+) (l : ℕ) (S U : Finset ℕ) (a b : ℕ → ℂ)
    (y : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ s ⊆ S, ∀ t ⊆ U, blockCost T l (rectangular s t a b) ≤
      C * (√(s.card:ℝ)*√(t.card:ℝ))) (k : ℕ)
    {s t : Finset ℕ} (hs : s ⊆ S) (ht : t ⊆ U)
    {x : ℕ} (hx : ∀ i ∈ t, x ≤ i ∧ i < x+2^k) :
    blockCost T l (prefixSum s t a b y) ≤ ((k:ℝ)+1)*C*(√(s.card:ℝ)*√(t.card:ℝ)) := by
  induction k generalizing s t x with
  | zero =>
    rw [prefix_single s t a b y (x:=x) (by intro i hi; have h := hx i hi; simp at h; omega)]
    refine (hr _ ((filter_subset _ _).trans hs) _ ht).trans ?_
    simp only [Nat.cast_zero, zero_add, one_mul]
    gcongr
    exact filter_subset _ _
  | succ k ih =>
    let p := x+2^k
    let s₁ := before s y p
    let s₂ := after s y p
    let t₁ := before t id p
    let t₂ := after t id p
    have hs₁ : s₁ ⊆ s := filter_subset _ _
    have hs₂ : s₂ ⊆ s := filter_subset _ _
    have ht₁ : t₁ ⊆ t := filter_subset _ _
    have ht₂ : t₂ ⊆ t := filter_subset _ _
    have h₁ := ih (hs₁.trans hs) (ht₁.trans ht) (x:=x) (fun i hi =>
      ⟨(hx i (ht₁ hi)).1,(mem_filter.mp hi).2⟩)
    have h₂ := ih (hs₂.trans hs) (ht₂.trans ht) (x:=p) (by
      intro i hi
      have h := (hx i (ht₂ hi)).2
      rw [pow_succ] at h
      have hh : ¬i < p := (mem_filter.mp hi).2
      unfold p at *
      omega)
    have h₃ := hr s₂ (hs₂.trans hs) t₁ (ht₁.trans ht)
    have hc : √(s₁.card:ℝ)*√(t₁.card:ℝ) + √(s₂.card:ℝ)*√(t₂.card:ℝ) ≤
        √(s.card:ℝ)*√(t.card:ℝ) := by
      rw [← split_card s y p, ← split_card t id p]
      exact sqrt_pair (by positivity) (by positivity) (by positivity) (by positivity)
    have hd : √(s₂.card:ℝ)*√(t₁.card:ℝ) ≤ √(s.card:ℝ)*√(t.card:ℝ) := by
      have := card_le_card hs₂
      have := card_le_card ht₁
      gcongr
    rw [prefix_split s t a b y p]
    refine (blockCost_add _ _ _ _).trans (add_le_add
      ((blockCost_add _ _ _ _).trans (add_le_add h₁ h₂)) h₃ |>.trans ?_)
    rw [← mul_add, Nat.cast_succ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hd hC)).trans_eq (by ring)

end SpectralChen.LargeSieve