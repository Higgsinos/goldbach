import SpectralChen.AbsoluteMeshCone

/-! The two polynomial constraints imply the clipped row test. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Absolute.Mesh
open Shape Endpoint Cubature Cubature.Rule Endpoint.Dual

private theorem dominates {a b u g : ℝ} (hg : 0 ≤ g)
    (hl : 584*u^2*a^2 + 25*u^4 ≤ 3000*a^3*b)
    (hr : 3000*a^3*b ≤ 584*g*a^2+25*g^2) : u^2 ≤ g := by
  by_contra! h
  have h₁ : g^2 < (u^2)^2 := pow_lt_pow_left₀ h hg (by decide)
  linarith only [h₁,hl,hr,mul_lt_mul_of_pos_left h (show 0 < 1 by norm_num),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg a)]

private theorem first_lower {a b u A B : ℝ}
    (ha : a^2 = 600000^2 * Wave.a * A^2)
    (hb : a*b = 600000^2 * Wave.a * (A*B))
    (hl : 584*u^2*a^2 + 25*u^4 ≤ 3000*a^3*b) :
    u^2 ≤ 600000^2 * firstMass Wave.limitRatio A B := by
  let r := max (B/A) 0
  let y := response Wave.limitRatio r
  have hy : 0 ≤ y := response_nonneg Wave.limitRatio_ge (le_max_right _ _)
  have he : Wave.limitRatio*y + y^2*(5/6) = r :=
    response_eq Wave.limitRatio_ge (le_max_right _ _)
  have ht : a*b ≤ a^2*r := by
    rw [ha,hb,mul_assoc _ (A^2),show A^2*r = max (A*B) 0 from scaled_positive_part A B]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by have := Wave.a_pos; positivity)
  have h₁ : 600000^2 * firstMass Wave.limitRatio A B = 10*a^2*y := by
    rw [ha]
    change 600000^2 * (A^2*y) = _
    unfold Wave.a; ring
  rw [h₁]
  apply dominates (by positivity) hl
  norm_num [Wave.limitRatio,Wave.c] at he
  rw [← he] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg a)]

private theorem maximize {g d u v : ℝ} (h : u^2 ≤ g) (_hd : 0 < d)
    (he : v^2*d + u^4 ≤ u^2*d) :
    v^2*d ≤ min g (d/2)*d - (min g (d/2))^2 := by
  rcases le_total g (d/2) with h₁|h₁
  · rw [min_eq_left h₁]
    have hp : 0 ≤ d-g-u^2 := by linarith
    linarith only [he,mul_nonneg (sub_nonneg.mpr h) hp]
  rw [min_eq_right h₁]
  linarith only [he,sq_nonneg (d/2-u^2)]

theorem witness_phi {a b d u v A B D : ℝ}
    (h : Feasible a b d u v)
    (ha : a^2 = 600000^2 * Wave.a * A^2)
    (hb : a*b = 600000^2 * Wave.a * (A*B))
    (hd : d^2 = 600000^2 * (63/20) * D^2) :
    (v/600000)^2 ≤ Phi Wave.limitRatio A B D := by
  have hu := first_lower ha hb h.left
  let g := firstMass Wave.limitRatio A B
  have hg : 0 ≤ g := mul_nonneg (sq_nonneg _)
    (response_nonneg Wave.limitRatio_ge (le_max_right _ _))
  rcases eq_or_ne D 0 with hD|hD
  · rw [hD] at hd
    have h₀ := h.right
    rw [hd] at h₀
    have huz : u = 0 := by
      by_contra he
      linarith only [h₀,pow_pos (lt_of_le_of_ne h.hu (Ne.symm he)) 4]
    have hvz := le_antisymm (h.hvu.trans_eq huz) h.hv
    simp [Phi,hD,hvz,show 0 ≤ firstMass Wave.limitRatio A B from hg]
  have he : v^2*(600000^2*D^2)+u^4 ≤ u^2*(600000^2*D^2) := by
    have he := h.right
    rw [hd] at he
    linarith only [he]
  have hh := maximize hu (by positivity) he
  change _ ≤ min g (D^2/2) - (min g (D^2/2))^2 / D^2
  rw [show 600000^2*D^2/2 = 600000^2*(D^2/2) by ring,
    ← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 600000^2)] at hh
  change v^2 * (600000^2*D^2) ≤ 600000^2*min g (D^2/2) * (600000^2*D^2) -
    (600000^2*min g (D^2/2))^2 at hh
  field_simp
  apply (le_div_iff₀ (sq_pos_of_ne_zero hD)).mpr
  linarith only [hh]

end SpectralChen.Absolute.Mesh

