import SpectralChen.CubatureReading

/-!
# Rounding each of the six reciprocal products upwards
-/

noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Wave

private theorem roundup (n d : ℕ) (h : 0 < d) :
    n ≤ ((n + (d-1))/d)*d := by
  have hp := Nat.mod_lt (n+(d-1)) h
  have he := Nat.mod_add_div (n+(d-1)) d
  rw [mul_comm]
  omega

theorem term {x y : ℕ} (h : x+y < D) :
    0 < 1 - (x:ℝ)/D ∧ 0 < 1 - (x:ℝ)/D - (y:ℝ)/D ∧
    1 / ((1 - (x:ℝ)/D)*(1 - (x:ℝ)/D - (y:ℝ)/D)) ≤ P.term x y / (scale:ℝ) := by
  have h₁ : x < D := by omega
  have e₁ : 1 - (x:ℝ)/D = ((D-x:ℕ):ℝ)/D := by
    rw [Nat.cast_sub h₁.le,sub_div,div_self Dpos.ne']
  have e₂ : 1 - (x:ℝ)/D - (y:ℝ)/D = ((D-(x+y):ℕ):ℝ)/D := by
    rw [Nat.cast_sub h.le,Nat.cast_add,sub_div,div_self Dpos.ne',add_div,sub_add_eq_sub_sub]
  have hx : (0:ℝ) < ((D-x:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h₁
  have hy : (0:ℝ) < ((D-(x+y):ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  rw [e₂,e₁]
  refine ⟨div_pos hx Dpos,div_pos hy Dpos,?_⟩
  have ht : (D:ℝ)*D*scale ≤ P.term x y * (((D-x:ℕ):ℝ)*((D-(x+y):ℕ):ℝ)) := by
    exact_mod_cast roundup (D*D*scale) ((D-x)*(D-(x+y)))
      (Nat.mul_pos (Nat.sub_pos_of_lt h₁) (Nat.sub_pos_of_lt h))
  have hd := Dpos
  have hs := Spos
  field_simp
  linarith only [ht]

theorem rounding {p : P} (h : Ordered p) (hp : p.y + p.z < D) :
    safe p.real ∧ W p.real ≤ p.w / (scale:ℝ) := by
  obtain ⟨hxy,hyz,_⟩ := h
  have xy := term (show p.x+p.y < D by omega)
  have xz := term (show p.x+p.z < D by omega)
  have yx := term (show p.y+p.x < D by omega)
  have yz := term hp
  have zx := term (show p.z+p.x < D by omega)
  have zy := term (show p.z+p.y < D by omega)
  constructor
  · intro i
    fin_cases i
    · exact ⟨xy.1,xy.2.1⟩
    · exact ⟨yx.1,yx.2.1⟩
    · exact ⟨xz.1,xz.2.1⟩
    · exact ⟨zx.1,zx.2.1⟩
    · exact ⟨yz.1,yz.2.1⟩
    · exact ⟨zy.1,zy.2.1⟩
  simp only [P.w,Int.cast_add,Int.cast_natCast,Nat.cast_add,add_div]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add xy.2.2 yx.2.2) xz.2.2) zx.2.2) yz.2.2) zy.2.2

def T.wt (v : T) (i : Vert) := (v.atV i).w / (scale:ℝ)

theorem regular {v : T} (hv : Domain v) (ha : AffineData v.real)
    (h : v.all (fun p => decide (p.y + p.z < D)) = true) :
    Active v.real v.wt := by
  have he (i : Vert) := rounding (hv.ordered i) (of_decide_eq_true (v.at_all _ h i))
  exact ⟨ha,fun i => (he i).1,fun i => (he i).2,hv.lengths,hv.interior⟩

end SpectralChen.Endpoint.Mesh
