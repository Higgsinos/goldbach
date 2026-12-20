import Second.Flow.Singleton

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- I1 uses a fixed extra conductor allowance and a common exponential reserve. -/
def infinitePrice (r : ι → ℝ) (L x : ℝ) (A : Finset ι) : ℝ :=
  6*Real.exp (-(4/1000:ℝ)*L-x) * ((601/1000:ℝ)+(50/193:ℝ)*((496/1000:ℝ)*L-x+cost r A))

def InfiniteFeasible (r : ι → ℝ) (L k D x β : ℝ) (S : State ι → ℝ) : Prop :=
  (∀ s, 0 ≤ S s ∧ S s ≤ D) ∧ (0 ≤ x →
    ∀ A : Finset ι, cost r A ≤ x+k → |coeff r S A| ≤ β*infinitePrice r L x A)

lemma infinite_price_rescale (r : ι → ℝ) (L k x β : ℝ) (A : Finset ι) :
    β*infinitePrice r L x A =
      (β*Real.exp (k-(4/1000:ℝ)*L))*freqPrice r (2*((496/1000:ℝ)*L+k)) (50/193)
        (601/1000) (x+k) A := by
  unfold infinitePrice freqPrice
  rw [show (-(4/1000:ℝ)*L-x) = (k-(4/1000:ℝ)*L)+(-(x+k)) by ring, Real.exp_add]
  ring

lemma infinite_feasible_pos (r : ι → ℝ) (L k D x β : ℝ) (hx : 0 ≤ x) (S : State ι → ℝ) :
    InfiniteFeasible r L k D x β S ↔
      Feasible r (2*((496/1000:ℝ)*L+k)) (50/193) (601/1000) D (x+k)
        (β*Real.exp (k-(4/1000:ℝ)*L)) S := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro A hA
    rw [← infinite_price_rescale]
    exact h.2 hx A hA
  · intro h
    refine ⟨h.1,?_⟩
    intro _ A hA
    rw [infinite_price_rescale]
    exact h.2 A hA

lemma infinite_R (r : ι → ℝ) (L k D x β : ℝ) (p : ι) (hr : 0 < r p)
    (hβ : 0 < β) (S : State ι → ℝ) (hS : InfiniteFeasible r L k D x β S) :
    InfiniteFeasible r L k D x β (channel r p 0 S) := by
  by_cases hx : 0 ≤ x
  · rw [infinite_feasible_pos r L k D x β hx] at hS ⊢
    exact feasible_R _ _ _ _ _ _ _ p hr S hS (by positivity)
  · refine ⟨channel_interval r p hr le_rfl zero_lt_one S hS.1,?_⟩
    intro hx'
    contradiction

lemma infinite_L (r : ι → ℝ) (L k D x β : ℝ) (p : ι) (hr : 0 < r p)
    (hβ : 0 < β) (S : State ι → ℝ) (hS : InfiniteFeasible r L k D x β S)
    {u d : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hd : Real.log (r p+2) ≤ d) :
    InfiniteFeasible r L k D (x-d) (β*attenuation r p u d) (channel r p u S) := by
  by_cases htarget : 0 ≤ x-d
  · have hd' : 0 ≤ d := (Real.log_nonneg (show 1 ≤ r p+2 by linarith)).trans hd
    have hx : 0 ≤ x := by linarith
    rw [infinite_feasible_pos r L k D x β hx] at hS
    rw [infinite_feasible_pos r L k D (x-d) _ htarget]
    have h := feasible_L r _ _ _ D (x+k) (β*Real.exp (k-(4/1000:ℝ)*L)) p hr S hS
      (by positivity) (by norm_num) hu hu' hd
    have heq1 : x-d+k = x+k-d := by ring
    have heq2 : β*attenuation r p u d*Real.exp (k-(4/1000:ℝ)*L) =
        β*Real.exp (k-(4/1000:ℝ)*L)*attenuation r p u d := by ring
    rw [heq1,heq2]
    exact h
  · refine ⟨channel_interval r p hr hu hu' S hS.1,?_⟩
    intro hx'
    contradiction

/-- A normalized infinite-range price with the exact I1 spectral window. -/
def InfiniteSupport (r : ι → ℝ) (L k D x β σ : ℝ) (C : Finset ι → ℝ)
    (a : ι → ℝ) (E : ℝ) : Prop :=
  ∀ S, InfiniteFeasible r L k D x β S → ∀ R lam, InAmplitude a lam →
    σ*centered r S (observable r C R lam) ≤ E

lemma infinite_support_pos (r : ι → ℝ) (L k D x β σ : ℝ) (hx : 0 ≤ x)
    (C : Finset ι → ℝ) (a : ι → ℝ) (E : ℝ) :
    InfiniteSupport r L k D x β σ C a E ↔
      SupportBound r (2*((496/1000:ℝ)*L+k)) (50/193) (601/1000) D (x+k)
        (β*Real.exp (k-(4/1000:ℝ)*L)) σ C a E := by
  unfold InfiniteSupport SupportBound
  simp only [infinite_feasible_pos r L k D x β hx]

/-- Infinite-range single-mode update while the height stays positive. -/
theorem infinite_singleton (r : ι → ℝ) (L k D x β σ : ℝ) (C : Finset ι → ℝ)
    (a : ι → ℝ) (p : ι) {u d δ A B : ℝ}
    (hr : 0 < r p) (hu : 0 < u) (hu' : u < 1) (hβ : 0 < β) (ha : ∀ q, 0 ≤ a q)
    (hδ : 0 ≤ δ) (hd : Real.log (r p+2) ≤ d) (hx : 0 ≤ x) (hxd : 0 ≤ x-d)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : InfiniteSupport r L k D x β σ C a A)
    (hopp : InfiniteSupport r L k D (x-d) (β*attenuation r p u d) (-σ) C a B) :
    InfiniteSupport r L k D x β σ C (Function.update a p (a p+δ))
      (A+δ*((r p)⁻¹/u)*(A+B)) := by
  rw [infinite_support_pos r L k D x β σ hx] at h0 ⊢
  rw [infinite_support_pos r L k D (x-d) _ (-σ) hxd] at hopp
  have heq1 : (x-d)+k = (x+k)-d := by ring
  have heq2 : β*attenuation r p u d*Real.exp (k-(4/1000:ℝ)*L) =
      (β*Real.exp (k-(4/1000:ℝ)*L))*attenuation r p u d := by ring
  rw [heq1,heq2] at hopp
  have h := support_singleton r (2*((496/1000:ℝ)*L+k)) (50/193) (601/1000)
    D (x+k) (β*Real.exp (k-(4/1000:ℝ)*L)) σ C a p
    (A := A) (B := 0) (A' := B) (B' := 0)
    hr hu hu' (by norm_num) (by positivity) ha hδ hd hA (by norm_num : 0 ≤ (0:ℝ)) hB
    (by norm_num : 0 ≤ (0:ℝ)) (α := δ*((r p)⁻¹/u)) le_rfl (by simpa using h0) (by simpa using hopp)
  simpa using h

end
end Second.Flow
