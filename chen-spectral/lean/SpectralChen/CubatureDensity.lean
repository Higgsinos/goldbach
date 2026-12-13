import SpectralChen.CubatureSort
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# The six-term density on a tetrahedron

The entries in W may be rounded up at the vertices, after the sum over
orderings. Each of the two affine denominators must be positive there.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature

def order : Fin 6 → Triple → Triple :=
  ![id, ab, bc, ab ∘ bc, bc ∘ ab, ab ∘ bc ∘ ab]

theorem sum_order {R : Type} [AddCommMonoid R] (F : Triple → R) (p : Triple) :
    (∑ k, F (order k p)) = six F p := by
  simp [Fin.sum_univ_succ, order, six, add_assoc]

def first (p : Triple) := 1 - p.1
def second (p : Triple) := 1 - p.1 - p.2.1
def residual (p : Triple) := 1 - p.1 - p.2.1 - p.2.2

def safe (p : Triple) :=
  ∀ k, 0 < first (order k p) ∧ 0 < second (order k p)

def density (p : Triple) := 1 / (first p * second p)

def W := six density

theorem W_pos {p : Triple} (h : safe p) : 0 < W p := by
  rw [W, ← sum_order]
  exact Finset.sum_pos (fun k _ => one_div_pos.mpr (mul_pos (h k).1 (h k).2))
    Finset.univ_nonempty

abbrev Vert := Fin 4

def point (v : Vert → Triple) (l : Vert → ℝ) : Triple :=
  (blend l (fun i => (v i).1), blend l (fun i => (v i).2.1), blend l (fun i => (v i).2.2))

theorem order_point (v : Vert → Triple) (l : Vert → ℝ) (k : Fin 6) :
    order k (point v l) = point (fun i => order k (v i)) l := by
  fin_cases k <;> rfl

theorem blend_const {l : Vert → ℝ} (h : Barycentric l) (c : ℝ) :
    blend l (fun _ => c) = c := by
  rw [blend, ← Finset.sum_mul, h.total, one_mul]

theorem blend_sub (l f g : Vert → ℝ) :
    blend l (fun i => f i - g i) = blend l f - blend l g := by
  simp only [blend, mul_sub, Finset.sum_sub_distrib]

theorem point_first (v : Vert → Triple) {l : Vert → ℝ} (h : Barycentric l) :
    first (point v l) = blend l (fun i => first (v i)) := by
  simp only [first, point, blend_sub, blend_const h]

theorem point_second (v : Vert → Triple) {l : Vert → ℝ} (h : Barycentric l) :
    second (point v l) = blend l (fun i => second (v i)) := by
  simp only [second, point, blend_sub, blend_const h]

theorem point_residual (v : Vert → Triple) {l : Vert → ℝ} (h : Barycentric l) :
    residual (point v l) = blend l (fun i => residual (v i)) := by
  simp only [residual, point, blend_sub, blend_const h]

theorem safe_point {v : Vert → Triple} (hv : ∀ i, safe (v i)) {l : Vert → ℝ}
    (h : Barycentric l) : safe (point v l) := by
  intro k
  rw [order_point, point_first _ h, point_second _ h]
  exact ⟨h.pos (fun i => (hv i k).1),h.pos (fun i => (hv i k).2)⟩

theorem W_upper {v : Vert → Triple} (hv : ∀ i, safe (v i)) {l : Vert → ℝ}
    (h : Barycentric l) (w : Vert → ℝ) (hw : ∀ i, W (v i) ≤ w i) :
    W (point v l) ≤ blend l w := by
  let P := fun k (j : Fin 2) (i : Vert) =>
    if j = 0 then first (order k (v i)) else second (order k (v i))
  have hp (k j i) : 0 < P k j i := by
    unfold P
    split
    · exact (hv i k).1
    · exact (hv i k).2
  have he (k i) : (∏ j, P k j i) = first (order k (v i)) * second (order k (v i)) := by
    simp [P, Fin.prod_univ_two]
  have hq (k) : (∏ j, blend l (P k j)) =
      first (order k (point v l)) * second (order k (point v l)) := by
    rw [order_point, point_first _ h, point_second _ h]
    simp [P, Fin.prod_univ_two]
  have H := upper_density h P hp w (fun i => by
    simp_rw [he]
    specialize hw i
    rw [W, ← sum_order] at hw
    exact hw)
  simp_rw [hq] at H
  rw [W, ← sum_order]
  exact H

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Wave Shape Cubature

def meanAt (p : Triple) := mean p.1 p.2.1 p.2.2

theorem mean_perm (x y z x' y' z' : ℝ)
    (h : ([x,y,z] : List ℝ).Perm [x',y',z']) :
    mean x y z = mean x' y' z' := by
  have he := h.sum_eq
  simp only [List.sum_cons, List.sum_nil, add_zero] at he
  unfold mean
  rw [show 1-x-y-z = 1-x'-y'-z' by linarith]
  apply integral_congr_ae
  filter_upwards with w
  have hp (l : List ℝ) : (x::y::z::l).Perm (x'::y'::z'::l) := h.append_right l
  simp only [fiberCharge, conditioned, markedWave, X, diff_perm _ (hp _)]

theorem mean_ab (p : Triple) : meanAt (ab p) = meanAt p :=
  mean_perm _ _ _ _ _ _ (List.Perm.swap _ _ _)

theorem mean_bc (p : Triple) : meanAt (bc p) = meanAt p :=
  mean_perm _ _ _ _ _ _ (List.Perm.cons _ (List.Perm.swap _ _ _))

theorem mean_order (k : Fin 6) (p : Triple) :
    meanAt (order k p) = meanAt p := by
  fin_cases k <;> simp [order,mean_ab,mean_bc]

theorem ordered_eq {p : Triple} (h : safe p) :
    orderedCharge p = ENNReal.ofReal (W p * meanAt p) := by
  rw [orderedCharge, ← sum_order, W, ← sum_order, Finset.sum_mul]
  have hp (k) : 0 ≤ density (order k p) * meanAt p :=
    mul_nonneg (one_div_pos.mpr (mul_pos (h k).1 (h k).2)).le (mean_nonneg _ _ _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hp k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mean_order k p]
  rfl

end SpectralChen.Endpoint
