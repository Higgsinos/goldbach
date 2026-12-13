import SpectralChen.CubatureVolume
import SpectralChen.CubatureAffinity

/-!
# Integer arithmetic for the three marked lengths

Coordinates have denominator 7680. Density values and the final two
support values are rounded upwards with a common factor of one trillion.
A positive integer k chooses the tangent at k/8192.
-/

namespace SpectralChen.Endpoint.Mesh
open Shape

def D : ℕ := 7680
def scale : ℕ := 1000000000000
def K : ℕ := 8192

structure P where
  x : ℕ
  y : ℕ
  z : ℕ

def P.rem (p : P) := D - (p.x + p.y + p.z)
def P.offset (p : P) (i : Mask) :=
  (if i.1 then p.x else 0) + (if i.2.1 then p.y else 0) + (if i.2.2 then p.z else 0)

def P.clip (p : P) (t : ℕ) (i : Mask) :=
  let h := t - p.offset i
  p.rem - (p.rem - h)

def alt (f : Mask → ℤ) :=
  f (false,false,false) + f (true,true,false) + f (true,false,true) + f (false,true,true) -
  (f (true,false,false) + f (false,true,false) + f (false,false,true) + f (true,true,true))

def P.M (p : P) (t : ℕ) := alt fun i => p.clip t i

def P.G (p : P) (t u : ℕ) :=
  alt fun i => alt fun j =>
    ((p.clip t i - (p.clip t i - p.clip u j) : ℕ) : ℤ)

def P.R (p : P) (t u : ℕ) :=
  alt fun i => alt fun j =>
    ((p.clip t i + p.clip u j - p.rem : ℕ) : ℤ)

def P.term (x y : ℕ) :=
  let d := (D-x)*(D-(x+y))
  (D*D*scale + (d-1)) / d

def P.w (p : P) : ℤ :=
  ↑(term p.x p.y + term p.y p.x + term p.x p.z + term p.z p.x +
    term p.y p.z + term p.z p.y)

structure T where
  a : P
  b : P
  c : P
  d : P

def T.sum (v : T) (f : P → ℤ) := f v.a + f v.b + f v.c + f v.d

def T.cent (v : T) (p : P) := p.w + v.sum P.w

def T.mass (v : T) (w : P → ℤ) (t : ℕ) := v.sum fun p => w p * p.M t
def T.length (v : T) (w : P → ℤ) := v.sum fun p => w p * p.rem
def T.cross (v : T) (w : P → ℤ) (t u : ℕ) := v.sum fun p => w p * p.G t u
def T.reflected (v : T) (w : P → ℤ) (t u : ℕ) := v.sum fun p => w p * p.R t u

def T.even (v : T) (t u : ℕ) :=
  (v.cross v.cent t u - v.reflected v.cent t u) * v.length v.cent

def T.odd (v : T) (t u : ℕ) :=
  (v.cross v.cent t u + v.reflected v.cent t u) * v.length v.cent -
    2 * v.mass v.cent t * v.mass v.cent u

def lo := D / 10
def hi := 2 * D / 5

def uTop (k : ℤ) := 3*k*(75*k*k + 225*k*K + 292*K*K)
def uBot (k : ℤ) := 750*K*K*(k+K)
def hTop (k : ℤ) := 28125*(K:ℤ)*K*(k+K)*(k+K)
def hBot (k : ℤ) := 6*k*(k+2*K)*(75*k+146*K)*(75*k+146*K)

def numer (k : ℤ) (q : ℕ → ℕ → ℤ) :=
  hTop k * (uTop k * uTop k * q lo lo + 2 * uTop k * uBot k * q lo hi +
    uBot k * uBot k * q hi hi)

def denom (k s : ℤ) := hBot k * uBot k * uBot k * 4 * s * D

def up (n d : ℤ) := -((-n) / d)

def T.cap (v : T) (k j : ℕ) :=
  up (numer k v.even) (denom k (v.length v.cent)) +
  up (numer j v.odd) (denom j (v.length v.cent))

def T.skip (v : T) (t : ℕ) :=
  let w := fun _ : P => (1:ℤ)
  v.cross w t t * v.length w = v.mass w t * v.mass w t

end SpectralChen.Endpoint.Mesh
