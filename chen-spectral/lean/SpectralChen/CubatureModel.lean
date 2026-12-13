import SpectralChen.CubatureScore

/-!
# Polynomial form of the dual integrand

Grid alignment makes every truncated affine function linear on a triangle.
No sign claim is needed for the dual quadratic chosen on that triangle.
-/

noncomputable section
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Rule Wave

def Cell.valid (c : Cell) :=
  (c.s = 1 ∧ 0 ≤ c.x ∧ 0 ≤ c.y ∧ 0 ≤ c.z ∨
    c.s = -1 ∧ 1 ≤ c.x ∧ 1 ≤ c.y ∧ 1 ≤ c.z) ∧ c.x+c.y+c.z+c.s = 20

theorem up_valid {i j : ℕ} (hi : i < 20) (hj : j < 20-i) : (up i j).valid := by
  simp only [Cell.valid,up]
  exact ⟨Or.inl ⟨trivial,by omega,by omega,by omega⟩,by ring⟩

theorem down_valid {i j : ℕ} (hi : i < 20) (hj : j < 19-i) : (down i j).valid := by
  simp only [Cell.valid,down]
  exact ⟨Or.inr ⟨trivial,by omega,by omega,by omega⟩,by ring⟩

def quad (q : Q) (l : Corner → ℝ) :=
  q.zz*l 2*l 2 + q.yz*l 1*l 2 + q.yy*l 1*l 1 +
  q.xz*l 0*l 2 + q.xy*l 0*l 1 + q.xx*l 0*l 0

def G (u : ℝ) := 43*ramp (7-u) + 7*ramp (7-u)^2 - 20*ramp (3-u)
def D (u : ℝ) := G u - G (20-u)
def F (x y z : ℝ) := 584 - D x - D y - D z

def X (c : Cell) (l : Corner → ℝ) := c.x + c.s*l 0
def Y (c : Cell) (l : Corner → ℝ) := c.y + c.s*l 1
def Z (c : Cell) (l : Corner → ℝ) := c.z + c.s*l 2

def model (c : Cell) (q : Q) (l : Corner → ℝ) :=
  8*(scale:ℝ) * F (X c l) (Y c l) (Z c l) * quad q l -
    X c l * Y c l * Z c l * (quad q l * quad q l)

theorem bary_sum {l : Corner → ℝ} (hl : Barycentric l) : l 0 + l 1 + l 2 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hl.total

theorem bary_le {l : Corner → ℝ} (hl : Barycentric l) (i : Corner) : l i ≤ 1 := by
  rw [← hl.total]
  exact Finset.single_le_sum (fun j _ => hl.nonneg j) (Finset.mem_univ _)

theorem coord_poly (a b : ℤ) (i : Corner) :
    Poly 1 (fun l => (a:ℝ) + b*l i) :=
  (Poly.const _).add ((Poly.coord i).scale _)

theorem ramp_poly (a b : ℤ) (hb : b = 1 ∨ b = -1) (i : Corner) :
    Poly 1 (fun l => ramp ((a:ℝ) + b*l i)) := by
  rcases hb with rfl|rfl
  · by_cases h : 0 ≤ a
    · refine (coord_poly a 1 i).congr fun l hl => (ramp_pos ?_).symm
      exact add_nonneg (by exact_mod_cast h) (mul_nonneg (by norm_num) (hl.nonneg i))
    · refine (Poly.const 0).congr fun l hl => (ramp_neg ?_).symm
      have ha : (a:ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
      push_cast
      linarith [bary_le hl i]
  · by_cases h : 1 ≤ a
    · refine (coord_poly a (-1) i).congr fun l hl => (ramp_pos ?_).symm
      have ha : (1:ℝ) ≤ a := by exact_mod_cast h
      push_cast
      linarith [bary_le hl i]
    · refine (Poly.const 0).congr fun l hl => (ramp_neg ?_).symm
      have ha : (a:ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
      push_cast
      linarith [hl.nonneg i]

theorem G_poly (a b : ℤ) (hb : b = 1 ∨ b = -1) (i : Corner) :
    Poly 2 (fun l => G ((a:ℝ) + b*l i)) := by
  have hr (n : ℤ) : Poly 1 (fun l => ramp ((n:ℝ) - (a + b*l i))) := by
    refine (ramp_poly (n-a) (-b) (by omega) i).congr ?_
    intro l _
    push_cast
    ring_nf
  have h₁ : Poly 1 (fun l => ramp (7 - (a + b*l i))) := by simpa using hr 7
  have h₂ : Poly 1 (fun l => ramp (3 - (a + b*l i))) := by simpa using hr 3
  exact (((h₁.weaken (by decide : 1 ≤ 2)).scale _).add (h₁.sq.scale _)).sub
    ((h₂.weaken (by decide : 1 ≤ 2)).scale _)

theorem D_poly (a b : ℤ) (hb : b = 1 ∨ b = -1) (i : Corner) :
    Poly 2 (fun l => D ((a:ℝ) + b*l i)) := by
  refine ((G_poly a b hb i).sub (G_poly (20-a) (-b) (by omega) i)).congr ?_
  intro l _
  unfold D
  push_cast
  ring_nf

theorem quad_poly (q : Q) : Poly 2 (quad q) := by
  have h (a : ℤ) (i j : Corner) : Poly 2 (fun l => a * l i * l j) :=
    ((Poly.coord i).scale _).mul (Poly.coord j)
  exact (((((h q.zz 2 2).add (h q.yz 1 2)).add (h q.yy 1 1)).add
    (h q.xz 0 2)).add (h q.xy 0 1)).add (h q.xx 0 0)

theorem model_poly {c : Cell} (hc : c.valid) (q : Q) : Poly 7 (model c q) := by
  have hs : c.s = 1 ∨ c.s = -1 := hc.1.imp And.left And.left
  have hf : Poly 2 (fun l => F (X c l) (Y c l) (Z c l)) :=
    (((Poly.const 584).sub (D_poly c.x c.s hs 0)).sub (D_poly c.y c.s hs 1)).sub
      (D_poly c.z c.s hs 2)
  have hp : Poly 3 (fun l => X c l * Y c l * Z c l) :=
    ((coord_poly c.x c.s 0).mul (coord_poly c.y c.s 1)).mul (coord_poly c.z c.s 2)
  exact (((hf.scale _).mul (quad_poly q)).weaken (by decide : 2+2 ≤ 7)).sub
    (hp.mul ((quad_poly q).mul (quad_poly q)))

end SpectralChen.Endpoint.Dual
