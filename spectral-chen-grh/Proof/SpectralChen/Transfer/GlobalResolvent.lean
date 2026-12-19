import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The two half-line shifts before interchanging the integrations in (A5).
The inputs are the two actual nonnegative readings, each extended to a
nonincreasing function by taking a supremum over scales above the argument.
We keep the negative reading separate from its upper bound D in (A4).
-/

noncomputable section
namespace SpectralChen.Resolvent

open MeasureTheory Set Real

/-- False denotes the positive reading, true the negative one. -/
def start (b : Bool) : ℕ := if b then 64 else 32

def shift (b : Bool) (i : ℕ) : ℕ := max (start (!b)) (i - 32)

def lead (b : Bool) (i : ℕ) : ℕ := if b then 0 else 96 - i

def x (i : ℕ) : ℝ := i / 32

def r : ℝ := 32/33

theorem r_pos : 0 < r := by norm_num [r]

theorem x_mono : Monotone x := by
  intro a b h
  unfold x
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem forcing (i : ℕ) :
    0.01 * exp (-2 * x i) ≤ r ^ i / 100 := by
  have h : exp (-(1/32)) ≤ r := by
    rw [exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/32+1)
      (add_one_le_exp (1/32))).trans (by norm_num [r])
  have h' : exp (-2 * x i) ≤ r ^ i := by
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h i)
    rw [← exp_nat_mul, exp_le_exp]
    unfold x
    linarith [Nat.cast_nonneg (α := ℝ) i]
  linarith only [h']

def tail (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioi s, f t

structure Readings (F : Bool → ℝ → ℝ) : Prop where
  decreasing : ∀ b, AntitoneOn (F b) (Ici (x (start b)))
  integrable : ∀ b, IntegrableOn (F b) (Ioi (x (start b)))
  compact : ∃ R : ℝ, ∀ b s, R ≤ s → F b s = 0
  pos : ∀ s : ℝ, 1 ≤ s → F false s ≤
    0.01 * exp (-2*s) + (max (3-s) 0 + tail (F true) (max 2 (s-1))) / s
  neg : ∀ s : ℝ, 2 ≤ s → F true s ≤
    0.01 * exp (-2*s) + tail (F false) (s-1) / s

variable {F : Bool → ℝ → ℝ}

theorem Readings.grid (h : Readings F) {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    F b (x i) ≤ r ^ i / 100 +
      ((lead b i : ℝ) + 32 * tail (F (!b)) (x (shift b i))) / i := by
  have hi' : 32 ≤ i := by cases b <;> simp [start] at hi <;> omega
  have hx : x (i - 32) = x i - 1 := by
    unfold x
    rw [Nat.cast_sub hi']
    norm_num
    ring
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have h32 : (32:ℝ) ≤ i := by exact_mod_cast hi'
  cases b
  · refine (h.pos _ (show 1 ≤ x i by unfold x; linarith)).trans
      (add_le_add (forcing i) ?_)
    have hj : x (shift false i) = max 2 (x i - 1) := by
      unfold shift
      rw [x_mono.map_max, hx]
      norm_num [x,start]
    have hl : (lead false i : ℝ) = 32 * max (3-x i) 0 := by
      simp only [lead, Bool.false_eq_true, ↓reduceIte]
      norm_num [x]
      rcases le_total (i : ℝ) 96 with h | h
      · rw [max_eq_left (by linarith),Nat.cast_sub (show i ≤ 96 by exact_mod_cast h)]
        norm_num
        ring
      · rw [max_eq_right (by linarith),Nat.sub_eq_zero_of_le (show 96 ≤ i by exact_mod_cast h)]
        norm_num
    rw [hj,hl,Bool.not_false]
    unfold x
    apply le_of_eq
    field_simp
  · have h64 : (64:ℝ) ≤ i := by exact_mod_cast (show 64 ≤ i from hi)
    refine (h.neg _ (show 2 ≤ x i by unfold x; linarith)).trans
      (add_le_add (forcing i) ?_)
    have hj : shift true i = i-32 := by
      simp [shift,start]
      change 64 ≤ i at hi
      omega
    rw [hj,hx]
    simp only [lead, ↓reduceIte, Nat.cast_zero, zero_add, Bool.not_true]
    unfold x
    apply le_of_eq
    field_simp

/-- Cumulative weights. Their successive differences bound point values. -/
def weight (A : Bool → ℕ → ℝ) (b : Bool) (i : ℕ) : ℝ :=
  A b i - A b (i+1)

structure Majorant (A : Bool → ℕ → ℝ) : Prop where
  nonneg : ∀ b i, 0 ≤ A b i
  step : ∀ b i, start b ≤ i → r ^ i / 100 +
    ((lead b i : ℝ) + A (!b) (shift b i)) / i ≤ weight A b i

variable {A : Bool → ℕ → ℝ}

theorem Majorant.positive (a : Majorant A) {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    0 < weight A b i := by
  have := r_pos
  have := a.nonneg (!b) (shift b i)
  exact lt_of_lt_of_le (by positivity) (a.step b i hi)

/-- The integral operator is bounded directly in the norm with weight
`weight A`. Summing upper rectangles telescopes, including the last interval. -/
theorem Readings.integral_bound (h : Readings F) (a : Majorant A)
    {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ b i, start b ≤ i → F b (x i) ≤ M * weight A b i)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    32 * tail (F b) (x i) ≤ M * A b i := by
  obtain ⟨R,hR⟩ := h.compact
  obtain ⟨n,hn⟩ := exists_nat_gt (32*R)
  obtain ⟨N,hnN,hiN⟩ : ∃ N, n ≤ N ∧ i ≤ N := ⟨max n i, le_max_left _ _,le_max_right _ _⟩
  induction hiN using Nat.decreasingInduction with
  | self =>
    have ht : R ≤ x N := by
      have h' : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N from hnN)
      unfold x
      linarith
    unfold tail
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun s hs => hR b s
      (ht.trans (le_of_lt hs))),mul_zero]
    exact mul_nonneg hm (a.nonneg _ _)
  | of_succ i _ ih =>
    have hx : x i ≤ x (i+1) := x_mono (Nat.le_succ i)
    have hf := (h.integrable b).mono_set (Ioi_subset_Ioi (x_mono hi))
    have hg := hf.mono_set (show Ioc (x i) (x (i+1)) ⊆ Ioi (x i) from fun _ ht => ht.1)
    have hcell : (∫ t in Ioc (x i) (x (i+1)), F b t) ≤
        (1 / 32) * (M * weight A b i) := by
      have hle := setIntegral_mono_on hg
        (integrableOn_const (C := M * weight A b i) measure_Ioc_lt_top.ne)
        measurableSet_Ioc (fun t ht =>
          (h.decreasing b (x_mono hi) ((x_mono hi).trans ht.1.le) ht.1.le).trans (hb b i hi))
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hx),
        smul_eq_mul, show x (i+1) - x i = 1 / 32 by unfold x; push_cast; ring] at hle
      exact hle
    have hu : Ioc (x i) (x (i+1)) ∪ Ioi (x (i+1)) = Ioi (x i) := by
      rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left hx]
    have ih' := ih (hi.trans (Nat.le_succ i))
    unfold tail at *
    rw [← hu,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg
      (hf.mono_set (Ioi_subset_Ioi hx))]
    unfold weight at hcell
    linarith only [hcell,ih']

/-- The homogeneous integral term is strictly smaller than the available
weight at every coordinate. In particular, for any M > 1 the whole affine
operator maps the M-ball strictly inside itself. -/
theorem Readings.strict (h : Readings F) (a : Majorant A)
    {M : ℝ} (hm : 1 < M)
    (hb : ∀ b i, start b ≤ i → F b (x i) ≤ M * weight A b i)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) :
    F b (x i) < M * weight A b i := by
  have hm0 : 0 ≤ M := by linarith
  have hi0 : (0:ℝ) < i := by
    exact_mod_cast (show 0 < i by cases b <;> simp [start] at hi <;> omega)
  have ht := h.integral_bound a hm0 hb (show start (!b) ≤ shift b i from le_max_left _ _)
  have hl : (lead b i : ℝ) ≤ M * lead b i :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hm.le
  have hr := r_pos
  refine lt_of_le_of_lt (h.grid hi) (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (a.step b i hi) hm0))
  rw [mul_add,← mul_div_assoc M (_ + _),mul_add M]
  exact add_lt_add_of_lt_of_le (lt_mul_of_one_lt_left (by positivity) hm)
    (div_le_div_of_nonneg_right (add_le_add hl ht) hi0.le)

/-- Comparison for the two shifts. The compact support of the actual
readings is used only to attain a maximum. The weights have no cutoff. -/
theorem Readings.bound (h : Readings F) (a : Majorant A)
    {b : Bool} {i : ℕ} (hi : start b ≤ i) : F b (x i) ≤ weight A b i := by
  obtain ⟨R,hR⟩ := h.compact
  obtain ⟨n,hn⟩ := exists_nat_gt (32*R)
  let S := (Finset.univ ×ˢ Finset.range (max n i + 1)).filter
    (fun p : Bool × ℕ => start p.1 ≤ p.2)
  let ratio (p : Bool × ℕ) := F p.1 (x p.2) / weight A p.1 p.2
  have hmem : (b,i) ∈ S := by simp [S,hi]
  obtain ⟨⟨c,j⟩,hp,hmax⟩ := S.exists_max_image ratio ⟨_,hmem⟩
  have hj : start c ≤ j := (Finset.mem_filter.mp hp).2
  let M := ratio (c,j)
  have hbi : F b (x i) ≤ M * weight A b i :=
    (div_le_iff₀ (a.positive hi)).mp (hmax _ hmem)
  by_cases hm : M ≤ 1
  · exact hbi.trans (mul_le_of_le_one_left (a.positive hi).le hm)
  have hm1 := lt_of_not_ge hm
  have hall : ∀ d k, start d ≤ k → F d (x k) ≤ M * weight A d k := by
    intro d k hk
    by_cases hkn : k ≤ max n i
    · apply (div_le_iff₀ (a.positive hk)).mp
      exact hmax (d,k) (by simp [S,hk]; omega)
    · have hl : (n : ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
      rw [hR d _ (by unfold x; linarith)]
      exact mul_nonneg (by linarith) (a.positive hk).le
  have hlt := h.strict a hm1 hall hj
  exact False.elim ((lt_irrefl M) ((div_lt_iff₀ (a.positive hj)).mpr hlt))

end SpectralChen.Resolvent

#print axioms SpectralChen.Resolvent.Readings.bound
