import SpectralChen.CubatureGrid

/-!
# Algebra of the homogeneous upper certificates on the ten-grid

A form of degree n is specified by its coefficient of x^i y^j z^(n-i-j).
Only coefficients with i+j at most n are inspected. Multiplication by a
linear form requires three shifts.
-/

namespace SpectralChen.Endpoint.Upper

structure Lin where
  x : ℤ
  y : ℤ
  z : ℤ

def Lin.nn (p : Lin) := 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z

def Lin.zero (p : Lin) := p.x = 0 ∧ p.y = 0 ∧ p.z = 0

def unity : Lin := ⟨1,1,1⟩

abbrev Form := ℕ → ℕ → ℤ

def step (n : ℕ) (p : Lin) (R : Form) : Form := fun i j =>
  (if i = 0 then 0 else p.x * R (i-1) j) +
  (if j = 0 then 0 else p.y * R i (j-1)) +
  (if i+j ≤ n then p.z * R i j else 0)

def full (c : ℤ) : Form := fun _ _ => c

def add (f g : Form) : Form := fun i j => f i j + g i j

def power (p : Lin) (n : ℕ) (c : ℤ) : Form :=
  match n with
  | 0 => full c
  | k+1 => step k p (power p k c)

def right (A B : Lin) : Form :=
  let L₁ := add (power A 1 (-26302249)) (power B 1 3809835)
  let L₂ := add (power A 2 96901298) (step 1 B L₁)
  let L₃ := add (power A 3 515544464) (step 2 B L₂)
  step 7 unity (step 6 unity (step 5 unity (step 4 unity (step 3 B L₃))))

structure Cell where
  x : ℤ
  y : ℤ
  z : ℤ
  s : ℤ

def up (i j : ℕ) : Cell := ⟨i,j,9-(i:ℤ)-j,1⟩
def down (i j : ℕ) : Cell := ⟨(i:ℤ)+1,(j:ℤ)+1,9-(i:ℤ)-j,-1⟩

def Cell.X (c : Cell) : Lin := ⟨c.x+c.s,c.x,c.x⟩
def Cell.Y (c : Cell) : Lin := ⟨c.y,c.y+c.s,c.y⟩
def Cell.Z (c : Cell) : Lin := ⟨c.z,c.z,c.z+c.s⟩

def ramp (t x : ℤ) := max (t-x) 0 - max (t-(10-x)) 0

def read (t x y z : ℤ) := t - ramp t x - ramp t y - ramp t z

def Cell.signal (c : Cell) (t : ℤ) : Lin :=
  ⟨read t (c.x+c.s) c.y c.z,read t c.x (c.y+c.s) c.z,read t c.x c.y (c.z+c.s)⟩

def left (c : Cell) (A : Lin) (p : Form) : Form :=
  step 7 A (step 6 A (step 5 c.Z (step 4 c.Y (step 3 c.X p))))

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ

def Cubic.form (q : Cubic) : Form
  | 0, 0 => q.a
  | 0, 1 => q.b
  | 0, 2 => q.c
  | 0, _ => q.d
  | 1, 0 => q.e
  | 1, 1 => q.f
  | 1, _ => q.g
  | 2, 0 => q.h
  | 2, _ => q.i
  | _, _ => q.j

def Cubic.score (q : Cubic) : ℤ :=
  6*(q.a+q.d+q.j) + 2*(q.b+q.c+q.e+q.g+q.h+q.i) + q.f

def test (c : Cell) (q : Cubic) :=
  let A := c.signal 1
  let B := c.signal 4
  A.nn ∧ B.nn ∧
  (∀ i j : Fin 4, 0 ≤ q.form i.val j.val) ∧
  (B.zero ∨ ∀ i j : Fin 9, i.val+j.val ≤ 8 →
    right A B i.val j.val ≤ left c A q.form i.val j.val)

instance (p : Lin) : Decidable p.nn := by unfold Lin.nn; infer_instance
instance (p : Lin) : Decidable p.zero := by unfold Lin.zero; infer_instance
instance (c : Cell) (q : Cubic) : Decidable (test c q) := by unfold test; dsimp only; infer_instance

end SpectralChen.Endpoint.Upper
