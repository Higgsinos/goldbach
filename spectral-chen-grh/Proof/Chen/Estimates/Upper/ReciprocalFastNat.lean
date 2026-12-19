import Mathlib

/-! Exact natural-number prices in units 2⁻⁵². The input parameters are
the upper endpoint, Z and Y in units 1/128. -/
namespace SignedReflection.Reciprocal.Window.Fast

def D : ℕ := 2^52

def num (n d : ℕ) : ℕ :=
  2*n*((105*d^4 + 35*n^2*d^2 + 21*n^4)*(d^2-n^2) + 15*n^6)
def den (n d : ℕ) : ℕ := 105*d^5*(d^2-n^2)
def p (a b : ℕ) := num (b-a) (b+a)
def q (a b : ℕ) := den (b-a) (b+a)
def up (a b : ℕ) := a/b+1
def logval (a b : ℕ) := up (D*p a b) (q a b)
def kern (a t m : ℕ) := up (D*m*2*p a (a+t)) ((2*a+t)*q a (a+t))

def branch (l r a c m : ℕ) :=
  let u := p l r
  let v := q l r
  let t := c*u - (r-l)*v
  up (D*m*2*u*u*p (a*u) (a*u+t)) (v*(2*a*u+t)*q (a*u) (a*u+t))

def W (h y : ℕ) := h-2*y
def A (y : ℕ) := 80*(y-2)
def Z (z : ℕ) := 80*z
def U (h y : ℕ) := 80*W h y+320
def C (h y : ℕ) := U h y-7168
def J (h z y : ℕ) := 10*(W h y-188-z)
def x (h z y i : ℕ) := Z z+i*J h z y
def step (h z y i : ℕ) :=
  branch (x h z y i) (x h z y (i+1)) (A y) (C h y) 10240
def part (h z y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => part h z y i + step h z y i

def θ (h z y : ℕ) :=
  up (kern (A y) (C h y-Z z) 10240) 500 +
  part h z y 8 +
  branch (8*x h z y 8) (8*(80*W h y)) (15*A y) (8*U h y) (15*10240)

def S (h z y : ℕ) := up D 500 + logval z (2*z) + logval (2*z) (W h y)
def M (h z y : ℕ) :=
  up ((10*h-896)*θ h z y) 5120 + up (3*h*24*S h z y) (2*27*(y-2)*1000000)

end SignedReflection.Reciprocal.Window.Fast
