import SpectralChen.MellinPole
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local estimates after removing the zeta quotient

Write t = 1/p and x,y for the two phases p^(-u), p^(-v). The key
cancellation in the normalized kernel is exact, including at zeros
of the unnormalized local kernel. Only the zeta factors are inverted.
-/
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def B (x y : ℂ) := x*y-x-y
def S (x y : ℂ) := (1-x)*(1-y)
def D (t : ℝ) (x y : ℂ) := (1-t*x)*(1-t*y)
def Zp (t : ℝ) (x y : ℂ) := D t x y / (1-t*(x*y))

/-- Normalized single-pair factor for excluded primes. -/
def A (t : ℝ) (x y : ℂ) := (1-(t:ℂ)) / Zp t x y

/-- Normalized factors away from the modulus. -/
def R₁ (t : ℝ) (x y : ℂ) :=
  (1+(t:ℂ)*S x y/(1-2*(t:ℂ)))*A t x y
def R₂ (t : ℝ) (x y z w : ℂ) :=
  (1+(t:ℂ)*(S x y+S z w)/(1-2*(t:ℂ)))*A t x y*A t z w

variable {t : ℝ} {x y z w : ℂ}

structure Local (t : ℝ) (x y : ℂ) : Prop where
  nonneg : 0 ≤ t
  small : t ≤ 1/2
  left : ‖x‖ ≤ 1
  right : ‖y‖ ≤ 1

theorem Local.denom (h : Local t x y) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    1/2 ≤ ‖1-t*a‖ ∧ ‖1-t*a‖ ≤ 2 := by
  have hb : ‖(t:ℂ)*a‖ ≤ 1/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.nonneg]
    exact (mul_le_of_le_one_right h.nonneg ha).trans h.small
  constructor
  · have hl := norm_sub_norm_le (1:ℂ) ((t:ℂ)*a)
    rw [norm_one] at hl
    linarith
  · have hl := norm_sub_le (1:ℂ) ((t:ℂ)*a)
    rw [norm_one] at hl
    linarith

theorem Local.denom_prod (h : Local t x y) :
    1/2 ≤ ‖1-t*(x*y)‖ ∧ ‖1-t*(x*y)‖ ≤ 2 := by
  apply h.denom
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right

theorem Local.D_lower (h : Local t x y) : 1/4 ≤ ‖D t x y‖ := by
  rw [D,norm_mul,show (1:ℝ)/4=1/2*(1/2) by norm_num]
  exact mul_le_mul (h.denom h.left).1 (h.denom h.right).1 (by norm_num) (norm_nonneg _)

theorem Local.D_ne (h : Local t x y) : D t x y ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.D_lower)

theorem Local.H_ne (h : Local t x y) : 1-t*(x*y) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.denom_prod.1)

theorem Local.Zp_ne (h : Local t x y) : Zp t x y ≠ 0 :=
  div_ne_zero h.D_ne h.H_ne

theorem Local.S_bound (h : Local t x y) : ‖S x y‖ ≤ 4 := by
  have aux {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖1-a‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [S,norm_mul,show (4:ℝ)=2*2 by norm_num]
  exact mul_le_mul (aux h.left) (aux h.right) (norm_nonneg _) (by norm_num)

theorem Local.A_bound (h : Local t x y) : ‖A t x y‖ ≤ 8 := by
  rw [A,Zp,div_div_eq_mul_div,norm_div,norm_mul]
  apply (div_le_iff₀ (by linarith [h.D_lower] : 0 < ‖D t x y‖)).mpr
  have h₁ : ‖1-(t:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h.small])]
    linarith [h.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
    (h.denom_prod.2.trans (by linarith [h.D_lower]))

theorem Local.A_delta (h : Local t x y) : ‖A t x y - 1‖ ≤ 4*t*‖S x y‖ := by
  have hid : A t x y - 1 = -(t:ℂ)*S x y / D t x y := by
    rw [A,Zp,div_div_eq_mul_div,div_sub_one h.D_ne]
    unfold D S
    ring
  rw [hid,norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg h.nonneg]
  apply (div_le_iff₀ (by linarith [h.D_lower] : 0 < ‖D t x y‖)).mpr
  have ht := h.nonneg
  calc
    _ = 4*t*‖S x y‖*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.D_lower (by positivity)

theorem odd_lower (ht : t ≤ 1/3) : 1/3 ≤ ‖1-2*(t:ℂ)‖ := by
  rw [show 1-2*(t:ℂ)=((1-2*t:ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  linarith

theorem Local.R₁_delta (h : Local t x y) (ht : t ≤ 1/3) :
    ‖R₁ t x y - 1‖ ≤ 36*t^2*‖S x y‖ := by
  have ho := odd_lower ht
  have hn : 1-2*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : R₁ t x y - 1 =
      (t:ℂ)^2*S x y*(1-(1-(t:ℂ))*(x*y)) / ((1-2*(t:ℂ))*D t x y) := by
    rw [R₁,A,Zp,div_div_eq_mul_div]
    rw [one_add_div hn,div_mul_div_comm,div_sub_one (mul_ne_zero hn h.D_ne)]
    unfold D S
    ring
  rw [he,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h.nonneg,
    norm_mul]
  have hd : 1/3*(1/4) ≤ ‖1-2*(t:ℂ)‖*‖D t x y‖ :=
    mul_le_mul ho h.D_lower (by norm_num) (norm_nonneg _)
  apply (div_le_iff₀ (by linarith)).mpr
  have hh : ‖1-(1-(t:ℂ))*(x*y)‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,norm_mul]
    have hxy := (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right
    have h1 : ‖1-(t:ℂ)‖ ≤ 2 := by simpa using (h.denom (a := 1) (by simp)).2
    linarith [mul_le_of_le_one_right (norm_nonneg (1-(t:ℂ))) hxy]
  calc
    _ ≤ t^2*‖S x y‖*3 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 36*t^2*‖S x y‖*(1/3*(1/4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)


theorem Local.R₂_delta (h : Local t x y) (g : Local t z w) (ht : t ≤ 1/3) :
    ‖R₂ t x y z w - 1‖ ≤ 352*t^2*(‖S x y‖+‖S z w‖) := by
  have he : R₂ t x y z w - 1 =
      (R₁ t x y-1)*A t z w + A t x y*(R₁ t z w-1) -
      (A t x y-1)*(A t z w-1) := by
    unfold R₂ R₁
    ring
  have ht₀ := h.nonneg
  rw [he]
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ 36*t^2*‖S x y‖*8 + 8*(36*t^2*‖S z w‖) + 4*t*‖S x y‖*(4*t*4) := by
      gcongr
      · exact h.R₁_delta ht
      · exact g.A_bound
      · exact h.A_bound
      · exact g.R₁_delta ht
      · exact h.A_delta
      · exact g.A_delta.trans (by gcongr; exact g.S_bound)
    _ ≤ _ := by
      linarith only [show 0 ≤ t^2 * ‖S z w‖ by positivity]

theorem Local.AA_delta (h : Local t x y) (g : Local t z w) :
    ‖A t x y*A t z w-1‖ ≤ 32*t*(‖S x y‖+‖S z w‖) := by
  rw [show A t x y*A t z w-1 = (A t x y-1)*A t z w + (A t z w-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have ht := h.nonneg
  exact (add_le_add (mul_le_mul h.A_delta g.A_bound (norm_nonneg _) (by positivity))
    g.A_delta).trans (by linarith only [show 0 ≤ t*‖S z w‖ by positivity])

/-- Normalization for a compulsory prime in the exceptional kernel. -/
def star (t : ℝ) (x y : ℂ) := (t:ℂ)*B x y/(1-2*(t:ℂ))*A t x y

theorem Local.star_bound (h : Local t x y) (ht : t ≤ 1/3) :
    ‖star t x y‖ ≤ 72*t := by
  have hb : ‖B x y‖ ≤ 3 := by
    have hxy : ‖x*y‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right
    unfold B
    exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (x*y) x,h.left,h.right])
  have ht₀ := h.nonneg
  rw [star,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht₀]
  calc
    _ ≤ t*3/(1/3)*8 := by
      gcongr
      · exact odd_lower ht
      · exact h.A_bound
    _ = _ := by ring

end SpectralChen.Mellin
