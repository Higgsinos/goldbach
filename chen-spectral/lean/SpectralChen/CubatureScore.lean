import SpectralChen.CubatureRule

/-!
# Integer arithmetic of a quadratic minorant on a side-twenty grid

The six integers in Q specify a quadratic in barycentric coordinates.
They are arbitrary witnesses. All evaluations use the scaled signed
weights of the twenty-node identity.
-/

namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Rule

structure Q where
  zz : ℤ
  yz : ℤ
  yy : ℤ
  xz : ℤ
  xy : ℤ
  xx : ℤ

def scale : ℕ := 1000000

def Q.eval (q : Q) (x y z : ℤ) :=
  q.zz*z*z + q.yz*y*z + q.yy*y*y + q.xz*x*z + q.xy*x*y + q.xx*x*x

structure Cell where
  x : ℤ
  y : ℤ
  z : ℤ
  s : ℤ

def up (i j : ℕ) : Cell := ⟨i,j,19-(i:ℤ)-j,1⟩
def down (i j : ℕ) : Cell := ⟨(i:ℤ)+1,(j:ℤ)+1,19-(i:ℤ)-j,-1⟩

def part (d t : ℤ) :=
  let e := max (7*d-t) 0
  let c := max (3*d-t) 0
  43*d*e + 7*(e*e) - 20*d*c

def delta (d t : ℤ) := part d t - part d (20*d-t)

def value (d x y z : ℤ) :=
  584*(d*d) - delta d x - delta d y - delta d z

def nodeScore (c : Cell) (q : Q) (m : Node) : ℤ :=
  let d := (m.d : ℤ)
  let x := c.x*d + c.s*m.x
  let y := c.y*d + c.s*m.y
  let z := c.z*d + c.s*m.z
  let p := q.eval m.x m.y m.z
  let f := value d x y z
  m.weight * (8*scale*f*p*(d*d*d) - x*y*z*(p*p))

def score (c : Cell) (q : Q) : ℤ := (nodes.map (nodeScore c q)).sum

def row (n : ℕ) (f : ℕ → ℤ) := (List.range n |>.map f).sum

def total (g h : ℕ → ℕ → Q) :=
  row 20 (fun i => row (20-i) (fun j => score (up i j) (g i j)) +
    row (19-i) (fun j => score (down i j) (h i j)))

end SpectralChen.Endpoint.Dual
