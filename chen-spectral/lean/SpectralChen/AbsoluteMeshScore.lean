import SpectralChen.CubatureScore

/-! A side-sixty triangular grid. Every integer score is computed directly
from the coordinates of its triangle. The row witness uses only the
vertices. The column uses a slope selected at the barycentre, followed
by the signed twenty-node identity. -/
namespace SpectralChen.Absolute.Mesh
open Cubature Cubature.Rule Endpoint.Dual

def up60 (i j : ℕ) : Cell := ⟨i,j,59-(i:ℤ)-j,1⟩
def down60 (i j : ℕ) : Cell := ⟨(i:ℤ)+1,(j:ℤ)+1,59-(i:ℤ)-j,-1⟩

def line (f : Cell → ℤ) (i : ℕ) :=
  row (60-i) (fun j => f (up60 i j)) + row (59-i) (fun j => f (down60 i j))

def sum60 (f : Cell → ℤ) := row 60 (line f)

/-- Single-coordinate ramp differences at a scaled cubature node. -/
def part1 (d t x : ℤ) := max (t*d-x) 0 - max (t*d-(60*d-x)) 0
def part2 (d t x : ℤ) := max (t*d-x) 0 ^ 2 - max (t*d-(60*d-x)) 0 ^ 2
def x1 (d t x y z : ℤ) := t*d - part1 d t x - part1 d t y - part1 d t z
def x2 (d t x y z : ℤ) := (t*d)^2 - part2 d t x - part2 d t y - part2 d t z

/-- Both values use the common scale 18000 times the square root of c. -/
def readings (d x y z : ℤ) : ℤ × ℤ :=
  let u := d * x1 d 9 x y z
  (300*u, 129*d*x1 d 21 x y z + 7*x2 d 21 x y z - 60*u)

def slope (c : Cell) : ℤ :=
  let p := readings 3 (3*c.x+c.s) (3*c.y+c.s) (3*c.z+c.s)
  min 4000 (max (-10000) ((-1000 * p.1) / (p.2-p.1)))

def inv (x s : ℤ) := max 0 (300000 / (3*x+s))

structure Tangent where
  a : ℤ
  b : ℤ
  c : ℤ

def tangent (c : Cell) : Tangent := ⟨inv c.x c.s,inv c.y c.s,inv c.z c.s⟩
def safe (c : Cell) (w : Tangent) :=
  decide (w.a*c.x+w.b*c.y+w.c*c.z+max (w.a*c.s) (max (w.b*c.s) (w.c*c.s)) ≤ 400000)

def localScore (c : Cell) (w : Tangent) (t : ℤ) (m : Node) :=
  let d : ℤ := m.d
  let x := c.x*d + c.s*m.x
  let y := c.y*d + c.s*m.y
  let z := c.z*d + c.s*m.z
  let p := readings d x y z
  let line := 400000*d - w.a*x - w.b*y - w.c*z
  let q := 300*p.1+700*p.2
  let r := 1000*p.1+t*(p.2-p.1)
  m.weight * (d*d) * line * (q*q-r*r)

def sumNodes (c : Cell) (w : Tangent) (t : ℤ) :=
  w.a*w.b*w.c*(nodes.map (localScore c w t)).sum

def columnScore (c : Cell) :=
  let w := tangent c
  if safe c w then max 0 (sumNodes c w (slope c)) else 0


end SpectralChen.Absolute.Mesh

