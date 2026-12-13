import SpectralChen.CubatureChecks

/-!
# A binary certificate for disjoint tetrahedra

A branch separates its children by a plane. At a leaf, every inherited
half-space is tested on the four vertices, and strictly at the center.
The slab tests on the thirteen unoriented normals certify affinity.
-/

namespace SpectralChen.Endpoint.Mesh

structure Plane where
  x : ℤ
  y : ℤ
  z : ℤ
  d : ℤ

def Plane.neg (f : Plane) : Plane := ⟨-f.x,-f.y,-f.z,-f.d⟩

def Plane.eval (f : Plane) (p : P) := f.x * p.x + f.y * p.y + f.z * p.z + f.d

def boundaries : List Plane :=
  [⟨1,0,0,0⟩,⟨-1,1,0,0⟩,⟨0,-1,1,0⟩,⟨-1,-1,-1,D⟩]

def T.all (v : T) (f : P → Bool) : Bool :=
  f v.a && f v.b && f v.c && f v.d

def T.fits (v : T) (f : Plane) :=
  v.all (fun p => decide (0 ≤ f.eval p)) && decide (0 < v.sum f.eval)

def T.slab (v : T) (x y z : ℤ) :=
  let f : Plane := ⟨x,y,z,0⟩
  let k := (v.sum f.eval / (4 * (lo:ℤ))) * lo
  v.all fun p => decide (k ≤ f.eval p ∧ f.eval p ≤ k + lo)

def T.aligned (v : T) :=
  v.slab 1 0 0 && v.slab 0 1 0 && v.slab 0 0 1 &&
  v.slab 1 1 0 && v.slab 1 (-1) 0 && v.slab 1 0 1 && v.slab 1 0 (-1) &&
  v.slab 0 1 1 && v.slab 0 1 (-1) &&
  v.slab 1 1 1 && v.slab 1 1 (-1) && v.slab 1 (-1) 1 && v.slab 1 (-1) (-1)

def diff (p q : P) : Plane :=
  ⟨(p.x:ℤ) - q.x,(p.y:ℤ) - q.y,(p.z:ℤ) - q.z,0⟩

def T.det (v : T) :=
  let r := diff v.a v.d
  let s := diff v.b v.d
  let t := diff v.c v.d
  (r.x * (s.y * t.z - s.z * t.y) + r.y * (s.z * t.x - s.x * t.z) +
    r.z * (s.x * t.y - s.y * t.x)).natAbs

def T.ok (v : T) (path : List Plane) (k j : ℕ) :=
  path.all v.fits && boundaries.all v.fits && v.aligned && decide (0 < v.det) &&
  if k = 0 then
    decide (v.cross (fun _ => 1) j j * v.length (fun _ => 1) =
      v.mass (fun _ => 1) j * v.mass (fun _ => 1) j ∧ (j = lo ∨ j = hi))
  else decide (0 < j) && v.all (fun p => decide (p.y + p.z < D))

def T.score (v : T) (k j : ℕ) : ℤ := if k = 0 then 0 else v.cap k j

inductive Tree
  | leaf (v : T) (k j : ℕ)
  | branch (f : Plane) (left right : Tree)

def Tree.valid (path : List Plane) : Tree → Bool
  | .leaf v k j => v.ok path k j
  | .branch f l r => l.valid (f :: path) && r.valid (f.neg :: path)

def Tree.size : Tree → ℕ
  | .leaf v _ _ => v.det
  | .branch _ l r => l.size + r.size

def Tree.charge : Tree → ℤ
  | .leaf v k j => v.det * v.score k j
  | .branch _ l r => l.charge + r.charge

def Chunk (path : List Plane) (n : ℕ) (q : ℤ) :=
  ∃ tree : Tree, tree.valid path = true ∧ tree.size = n ∧ tree.charge = q

theorem join {path : List Plane} (f : Plane) {n m : ℕ} {p q : ℤ}
    (l : Chunk (f :: path) n p) (r : Chunk (f.neg :: path) m q) :
    Chunk path (n+m) (p+q) := by
  obtain ⟨a,ha,rfl,rfl⟩ := l
  obtain ⟨b,hb,rfl,rfl⟩ := r
  exact ⟨.branch f a b, by simp [Tree.valid,ha,hb], rfl, rfl⟩

end SpectralChen.Endpoint.Mesh
