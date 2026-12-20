import Second.Flow.Support
import Second.Flow.Bounds

namespace Second.Flow

noncomputable section

/-- All integer prices share the fixed scale 2^52. -/
def priceScale : ℕ := 2^52

lemma priceScale_pos : 0 < priceScale := by unfold priceScale; positivity
lemma priceScale_real_pos : 0 < (priceScale:ℝ) := by exact_mod_cast priceScale_pos

def ceilNat (n d : ℕ) : ℕ := (n+d-1)/d

lemma le_ceilNat_mul (n d : ℕ) (hd : 0 < d) : n ≤ ceilNat n d*d := by
  unfold ceilNat
  have h := Nat.mod_add_div (n+d-1) d
  have hm := Nat.mod_lt (n+d-1) hd
  rw [mul_comm ((n+d-1)/d) d]
  omega

lemma ceilNat_le_real (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ ceilNat n d := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast le_ceilNat_mul n d hd

structure AffineNat where
  c0 : ℕ
  c1 : ℕ
  deriving DecidableEq, Repr

namespace AffineNat

def eval (a : AffineNat) (β : ℝ) : ℝ := a.c0/(priceScale:ℝ)+β*(a.c1/(priceScale:ℝ))

def move (a c : AffineNat) (m1 b1 : ℕ) : AffineNat :=
  (⟨a.c0+ceilNat (m1*(a.c0+c.c0)) priceScale,
    a.c1+ceilNat (m1*(a.c1*priceScale+b1*c.c1)) (priceScale*priceScale)⟩)

def total (a : AffineNat) : ℕ := a.c0+a.c1

def choose (a c : AffineNat) : AffineNat := if c.total < a.total then c else a

lemma eval_nonneg (a : AffineNat) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ a.eval β := by unfold eval; positivity

lemma move_c0 (a c : AffineNat) (m1 b1 : ℕ) :
    a.c0/(priceScale:ℝ)+(m1/(priceScale:ℝ))*(a.c0/(priceScale:ℝ)+c.c0/(priceScale:ℝ)) ≤
      (move a c m1 b1).c0/(priceScale:ℝ) := by
  have h := ceilNat_le_real (m1*(a.c0+c.c0)) priceScale priceScale_pos
  push_cast at h
  calc
    _ = (a.c0+(m1*(a.c0+c.c0):ℝ)/priceScale)/priceScale := by push_cast; ring
    _ ≤ _ := by unfold move; push_cast; exact div_le_div_of_nonneg_right (add_le_add le_rfl h) priceScale_real_pos.le

lemma move_c1 (a c : AffineNat) (m1 b1 : ℕ) :
    a.c1/(priceScale:ℝ)+(m1/(priceScale:ℝ))*(a.c1/(priceScale:ℝ)+(b1/(priceScale:ℝ))*(c.c1/(priceScale:ℝ))) ≤
      (move a c m1 b1).c1/(priceScale:ℝ) := by
  have h := ceilNat_le_real (m1*(a.c1*priceScale+b1*c.c1)) (priceScale*priceScale) (Nat.mul_pos priceScale_pos priceScale_pos)
  push_cast at h
  calc
    _ = (a.c1+(m1*(a.c1*priceScale+b1*c.c1):ℝ)/(priceScale*priceScale))/priceScale := by
      push_cast
      field_simp [priceScale_real_pos.ne']
      <;> ring
    _ ≤ _ := by unfold move; push_cast; exact div_le_div_of_nonneg_right (add_le_add le_rfl h) priceScale_real_pos.le

lemma move_eval (a c : AffineNat) (m1 b1 : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    a.eval β+(m1/(priceScale:ℝ))*(a.eval β+c.eval (β*(b1/(priceScale:ℝ)))) ≤
      (move a c m1 b1).eval β := by
  have h0 := move_c0 a c m1 b1
  have h1 := mul_le_mul_of_nonneg_left (move_c1 a c m1 b1) hβ
  unfold eval
  linarith only [h0,h1]

lemma choose_valid (a c : AffineNat) {P : AffineNat → Prop} (ha : P a) (hc : P c) : P (choose a c) := by
  unfold choose
  split <;> assumption

end AffineNat

def signValue (b : Bool) : ℝ := if b then -1 else 1

lemma signValue_flip (b : Bool) : signValue (!b) = -signValue b := by cases b <;> norm_num [signValue]
lemma signValue_abs (b : Bool) : |signValue b|=1 := by cases b <;> norm_num [signValue]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite grid carries a pair for every height and sign, uniformly in β. -/
def AffineValid (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ) (a : ι → ℝ)
    (k : ℕ) (b : Bool) (i : ℕ) (P : AffineNat) : Prop := ∀ β : ℝ, 0 < β → β ≤ 1 →
      SupportBound r H η c D ((i:ℝ)/k) β (signValue b) C a (P.eval β)

/-- A larger height imposes a tighter primitive frequency box. -/
lemma feasible_height_mono (r : ι → ℝ) (H η c D x y β : ℝ) (hη : 0 ≤ η) (hβ : 0 < β)
    (hxy : x ≤ y) (S : State ι → ℝ) (hS : Feasible r H η c D y β S) : Feasible r H η c D x β S := by
  refine ⟨hS.1,?_⟩
  intro A hA
  have h0 := hS.2 A (hA.trans hxy)
  have hprice : 0 ≤ freqPrice r H η c y A := by
    by_contra! hn
    exact (not_lt_of_ge ((abs_nonneg _).trans h0)) (mul_neg_of_pos_of_neg hβ hn)
  have hbracket : 0 ≤ c+η*(H/2-y+cost r A) := by
    unfold freqPrice at hprice
    have hp : 0 < 6*Real.exp (-y) := by positivity
    exact nonneg_of_mul_nonneg_right hprice hp
  have hbr : c+η*(H/2-y+cost r A) ≤ c+η*(H/2-x+cost r A) := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hη)
  have hprice' : freqPrice r H η c y A ≤ freqPrice r H η c x A := by
    unfold freqPrice
    apply mul_le_mul _ hbr hbracket (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  exact h0.trans (mul_le_mul_of_nonneg_left hprice' hβ.le)

lemma affine_height_mono (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ) (a : ι → ℝ)
    {k i j : ℕ} (hk : 0 < k) (hij : i ≤ j) (hη : 0 ≤ η) (b : Bool) (P : AffineNat)
    (h : AffineValid r H η c D C a k b i P) : AffineValid r H η c D C a k b j P := by
  intro β hβ hβ' S hS R lam hlam
  apply h β hβ hβ' S _ R lam hlam
  exact feasible_height_mono r H η c D _ _ β hη hβ
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)) S hS

/-- Soundness of whole-pair replacement; the budget is never split between two
separate minimizing components. -/
lemma affine_choose_valid (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ) (a : ι → ℝ)
    (k : ℕ) (b : Bool) (i : ℕ) (P Q : AffineNat)
    (hP : AffineValid r H η c D C a k b i P) (hQ : AffineValid r H η c D C a k b i Q) :
    AffineValid r H η c D C a k b i (P.choose Q) := AffineNat.choose_valid P Q hP hQ

/-- The scalar attenuation may be replaced by any larger nonnegative budget. -/
lemma box_budget_widen (r : ι → ℝ) (H η c D x β σ : ℝ) (C : Finset ι → ℝ) (a : ι → ℝ)
    (p : ι) (u d b E0 E1 : ℝ) (hr : 0 < r p) (hu : 0 ≤ u) (hβ : 0 < β)
    (hb : attenuation r p u d ≤ b) (hE1 : 0 ≤ E1)
    (h : SupportBound r H η c D x (β*b) σ C a (E0+β*b*E1)) :
    SupportBound r H η c D x (β*attenuation r p u d) σ C a (E0+β*b*E1) := by
  intro S hS R lam hlam
  exact h S (feasible_mono_beta _ _ _ _ _ _ _ _ S hS (mul_pos hβ (attenuation_pos r p hr (d := d) hu))
    (mul_le_mul_of_nonneg_left hb hβ.le)) R lam hlam

end
end Second.Flow
