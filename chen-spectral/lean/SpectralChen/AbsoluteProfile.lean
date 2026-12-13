import SpectralChen.MellinBridge

/-!
# Auxiliary measurements of the signed cross moment

A three-step profile on the first coordinate supplies a comparison
square of norm one. The residuals Q and R act on the second coordinate.
-/

noncomputable section
namespace SpectralChen.Absolute
open Wave

def D (l : List ℝ) : ℝ :=
  (2*X l a + X l c + 2*X l (1/5)) / Real.sqrt (63/20)

def D2 : Matrix.Sample := fun N m => D (Wave.lengths N m)^2

def Q (u v : ℝ) := (0.3*u + 0.7*v)^2

def R (u v : ℝ) :=
  max (min (u-10*(v-u)) (u+4*(v-u))) 0 ^ 2 +
    max (min (-u+10*(v-u)) (-u-4*(v-u))) 0 ^ 2

def J (l : List ℝ) := Q (U l) (V l) - R (U l) (V l)

end SpectralChen.Absolute
