import SpectralChen.CubatureMoments
import SpectralChen.EndpointHigh

/-!
# Cubic moments and the interpolated third-layer upper bound
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

abbrev Corner := Fin 3

def multiplicity (i j k : Corner) : ℝ :=
  (1 + (if i = j then 1 else 0) + (if i = k then 1 else 0)) *
    (1 + if j = k then 1 else 0)

def cubeP (i j k q : Corner) := pairP j k q + if q = i then 1 else 0

theorem cube_prod (i j k : Corner) :
    (∏ q, ((cubeP i j k q).factorial : ℝ)) = multiplicity i j k := by
  have he (q : Corner) : ((cubeP i j k q).factorial : ℝ) =
      (if q = i then (1 + (pairP j k i : ℝ)) else 1) * ((pairP j k q).factorial : ℝ) := by
    unfold cubeP
    by_cases hq : q = i
    · subst q
      rw [ite_eq_left (Eq.refl i), Nat.factorial_succ]
      simp [add_comm]
    · simp [hq]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, pair_product]
  simp [pairP,multiplicity,add_assoc]

theorem cube_eq (i j k : Corner) :
    (fun r => coord 2 r i * (coord 2 r j * coord 2 r k)) = monomial (cubeP i j k) := by
  have he := pair_eq j k
  ext r
  rw [show coord 2 r j * coord 2 r k = _ from congrFun he r]
  simp only [monomial, cubeP, pow_add, Finset.prod_mul_distrib]
  simp [coord,mul_comm]

theorem triangle_cube (i j k : Corner) :
    Integrable (fun r => coord 2 r i * (coord 2 r j * coord 2 r k)) (uniform 2) ∧
    (∫ r, coord 2 r i * (coord 2 r j * coord 2 r k) ∂uniform 2) = multiplicity i j k / 60 := by
  have hp : (∑ q, cubeP i j k q) = 3 := by simp [cubeP,pairP,Finset.sum_add_distrib]
  rw [cube_eq,uniform_monomial,cube_prod,hp]
  exact ⟨uniform_monomial_integrable _,by norm_num [Nat.factorial]; ring⟩

def bilinear (i : Corner) (g h : Corner → ℝ) :=
  (((∑ j, g j) + g i) * ((∑ j, h j) + h i) + (∑ j, g j * h j) + g i * h i) / 60

theorem multiplicity_sum (i : Corner) (g h : Corner → ℝ) :
    (∑ j, ∑ k, (g j*h k) * (multiplicity i j k / 60)) = bilinear i g h := by
  have he (j) : (∑ k, (g j*h k) * (multiplicity i j k / 60)) =
      (g j * (∑ k, h k) + g j * h i + g j * h j +
        (if i = j then g j * (∑ k, h k) + 2 * g j * h j else 0)) / 60 := by
    have hr (k) : g j*h k * (multiplicity i j k / 60) =
        (g j*h k * (1 + if i = j then 1 else 0) + (if i = k then g j*h k else 0) +
          (if j = k then g j*h k * (1 + 2 * if i = j then 1 else 0) else 0)) / 60 := by
      unfold multiplicity
      by_cases hj : j = k
      · subst k
        split_ifs <;> ring
      · simp only [hj,ite_false]
        split_ifs <;> ring
    simp_rw [hr]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp
    split_ifs <;> ring
  simp_rw [he]
  simp only [bilinear, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp
  ring

theorem triangle_one (i : Corner) (g h : Corner → ℝ) :
    Integrable (fun r => coord 2 r i * (blend (coord 2 r) g * blend (coord 2 r) h)) (uniform 2) ∧
    (∫ r, coord 2 r i * (blend (coord 2 r) g * blend (coord 2 r) h) ∂uniform 2) = bilinear i g h := by
  let F := fun j k r => (g j*h k) * (coord 2 r i * (coord 2 r j * coord 2 r k))
  have hf (j k) : Integrable (F j k) (uniform 2) := (triangle_cube i j k).1.const_mul _
  have hg (j) : Integrable (fun r => ∑ k, F j k r) (uniform 2) :=
    integrable_finsetSum _ fun k _ => hf j k
  have he (r) : coord 2 r i * (blend (coord 2 r) g * blend (coord 2 r) h) =
      ∑ j, ∑ k, F j k r := by
    rw [blend,blend,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold F; ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hg j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j), ← multiplicity_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_finsetSum _ (fun k _ => hf j k)]
    exact Finset.sum_congr rfl fun k _ => by
      unfold F
      rw [integral_const_mul,(triangle_cube i j k).2]

theorem triangle_weighted (w g h : Corner → ℝ) :
    Integrable (fun r => blend (coord 2 r) w *
      (blend (coord 2 r) g * blend (coord 2 r) h)) (uniform 2) ∧
    (∫ r, blend (coord 2 r) w * (blend (coord 2 r) g * blend (coord 2 r) h) ∂uniform 2) =
      blend w (fun i => bilinear i g h) := by
  have he (r) : blend (coord 2 r) w * (blend (coord 2 r) g * blend (coord 2 r) h) =
      ∑ i, w i * (coord 2 r i * (blend (coord 2 r) g * blend (coord 2 r) h)) := by
    rw [blend,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi (i) := (triangle_one i g h).1.const_mul (w i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,(triangle_one i g h).2]

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Cubature Wave

def tangentData (t : ℝ) (g h : Corner → ℝ) (i : Corner) :=
  tangentU limitRatio t * g i + h i

def triangleCap (t : ℝ) (w g h : Corner → ℝ) :=
  tangentH limitRatio t * blend w (fun i =>
    bilinear i (tangentData t g h) (tangentData t g h))

theorem tangent_blend (t : ℝ) (g h l : Corner → ℝ) :
    blend l (tangentData t g h) =
      tangentU limitRatio t * blend l g + blend l h := by
  simp only [blend,tangentData,Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def triangleCost (p : Corner → Corner → ℝ) (g h l : Corner → ℝ) :=
  1 / (∏ j, blend l (p j)) * charge limitRatio (blend l g) (blend l h)

theorem triangle_upper (p : Corner → Corner → ℝ) (g h w : Corner → ℝ)
    (hp : ∀ i j, 0 < p j i) (hw : ∀ i, 1 / (∏ j, p j i) ≤ w i) {t : ℝ} (ht : 0 < t) :
    0 ≤ triangleCap t w g h ∧
    (∫⁻ r, ENNReal.ofReal (triangleCost p g h (coord 2 r)) ∂uniform 2) ≤
      ENNReal.ofReal (triangleCap t w g h) := by
  let d := tangentData t g h
  let F := fun r => tangentH limitRatio t *
    (blend (coord 2 r) w * (blend (coord 2 r) d * blend (coord 2 r) d))
  obtain ⟨hi,he⟩ := triangle_weighted w d d
  have hi' : Integrable F (uniform 2) := hi.const_mul _
  have he' : (∫ r, F r ∂uniform 2) = triangleCap t w g h := by
    unfold F
    rw [integral_const_mul,he]
    rfl
  have hmain : ∀ᵐ r ∂uniform 2, 0 ≤ F r ∧ triangleCost p g h (coord 2 r) ≤ F r := by
    filter_upwards [coord_barycentric 2] with r hr
    have hu : 0 < (1 : ℝ) / ∏ j, blend (coord 2 r) (p j) :=
      one_div_pos.mpr (Finset.prod_pos (fun j _ => hr.pos (fun i => hp i j)))
    have hb : 1 / (∏ j, blend (coord 2 r) (p j)) ≤ blend (coord 2 r) w :=
      (reciprocal_product hr p (fun j i => hp i j)).trans
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hr.nonneg i))
    have hq : triangleCost p g h (coord 2 r) ≤ F r := by
      refine (mul_le_mul hb (tangent_charge limitRatio_ge ht _ _)
        (charge_pos _ _) (hu.le.trans hb)).trans_eq ?_
      unfold F d
      rw [tangent_blend]
      ring
    exact ⟨(mul_nonneg hu.le (charge_pos _ _)).trans hq,hq⟩
  have hn : 0 ≤ᵐ[uniform 2] F := hmain.mono fun _ hh => hh.1
  rw [← he',ofReal_integral_eq_lintegral_ofReal hi' hn]
  exact ⟨integral_nonneg_of_ae hn,lintegral_mono_ae
    (hmain.mono fun _ hh => ENNReal.ofReal_le_ofReal hh.2)⟩

end SpectralChen.Endpoint
