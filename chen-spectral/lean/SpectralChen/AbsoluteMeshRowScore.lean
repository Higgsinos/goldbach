import SpectralChen.AbsoluteMeshScore

/-! Integer lower witnesses for the row. The square roots only produce
candidate values. Each candidate is validated by polynomial inequalities. -/
namespace SpectralChen.Absolute.Mesh
open Cubature Cubature.Rule Endpoint.Dual

def samples (c : Cell) : ℤ × ℤ × ℤ :=
  let f := fun t => x1 1 t c.x c.y c.z
  (10000 * f 6,10000 * f 24,10000 * (2*f 6 + f 9 + 2*f 12))

def root (n : ℤ) : ℤ := n.toNat.sqrt
def witness (p : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  let a := p.1
  let b := p.2.1
  let d := p.2.2
  let e := root (146^2 * a^4 + 18750*a^3*b)
  let u := root (min (6*(e-146*a*a)/75) (10*d*d/63))
  (u,root (u*u+(-63*u^4)/(20*d*d)))

def test (p : ℤ × ℤ × ℤ) (uv : ℤ × ℤ) :=
  let a := p.1
  let b := p.2.1
  let d := p.2.2
  let u := uv.1
  let v := uv.2
  decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ u ∧ 0 ≤ v ∧ v ≤ u ∧
    584*u^2*a^2 + 25*u^4 ≤ 3000*a^3*b ∧ 20*v^2*d^2 + 63*u^4 ≤ 20*u^2*d^2)

def vertex (c : Cell) : Corner → Cell :=
  ![⟨c.x+c.s,c.y,c.z,0⟩,⟨c.x,c.y+c.s,c.z,0⟩,⟨c.x,c.y,c.z+c.s,0⟩]

def data (c : Cell) (i : Corner) := samples (vertex c i)
def proposal (c : Cell) (i : Corner) := witness (data c i)
def passed (c : Cell) (i : Corner) := test (data c i) (proposal c i)
def count (c : Cell) := (proposal c 0).2 + (proposal c 1).2 + (proposal c 2).2
def volumeNum (c : Cell) :=
  60*c.x*c.y*c.z + 20*c.s*(c.x*c.y+c.x*c.z+c.y*c.z) + 5*(c.x+c.y+c.z) + c.s

def rowScore (c : Cell) :=
  if passed c 0 && passed c 1 && passed c 2 && decide (0 < volumeNum c) then
    400 * (count c)^2 / volumeNum c
  else 0

end SpectralChen.Absolute.Mesh

