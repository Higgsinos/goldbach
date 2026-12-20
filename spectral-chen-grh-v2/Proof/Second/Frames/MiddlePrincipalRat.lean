import Second.Frames.MiddlePrincipalGrid
import Chen.Estimates.Upper.ReciprocalFastLog

/-! Exact rational bounds for the elementary sharper principal kernel.
Rounding takes place after each nonnegative quadrature panel. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 1500000
open SignedReflection.Reciprocal.Window
open SignedReflection.Reciprocal.Window.Fast (D D_pos Ulog ratio_log)

def meanChordsRat (v : ℚ) := min (0.758*v/1.5) (min (0.687+(0.142/3)*v) 0.829)
def shrinkRat (b : ℚ) := (1-25/(12*b))/(1-79/(105*b))
def shiftedRat (b v : ℚ) := v-shrinkRat b*meanChordsRat v
def UlogRat (z : ℚ) := 2*(z+z^3/3+z^5/5+z^7/(7*(1-z^2)))
def kernelRat (b A v : ℚ) :=
  let x:=shiftedRat b v
  2*UlogRat (x/(2*A+x))/(2*A+x)

theorem meanChordsRat_cast (v : ℚ) : (meanChordsRat v:ℝ)=meanChords (v:ℝ) := by
  unfold meanChordsRat meanChords
  simp only [Rat.cast_min]
  push_cast
  ring

theorem shrinkRat_cast (b : ℚ) : (shrinkRat b:ℝ)=shrink (b:ℝ) := by
  unfold shrinkRat shrink
  push_cast
  ring

theorem shiftedRat_cast (b v : ℚ) : (shiftedRat b v:ℝ)=shiftedArg (b:ℝ) (v:ℝ) := by
  unfold shiftedRat shiftedArg
  push_cast
  rw [shrinkRat_cast,meanChordsRat_cast]

theorem UlogRat_cast (z : ℚ) : (UlogRat z:ℝ)=Ulog (z:ℝ) := by
  unfold UlogRat Ulog
  push_cast
  ring

theorem kernelRat_upper {b A v : ℚ} (hb : 42≤(b:ℝ)) (hA : 0<(A:ℝ)) (hv : 0≤(v:ℝ)) :
    K (A:ℝ) (shiftedArg (b:ℝ) (v:ℝ))≤(kernelRat b A v:ℝ) := by
  let x:=shiftedArg (b:ℝ) (v:ℝ)
  have hx : 0≤x := (shiftedArg_bounds hb hv).1
  have hlog:=ratio_log hA (show (A:ℝ)≤(A:ℝ)+x by linarith)
  have he : ((A:ℝ)+x)/(A:ℝ)=1+x/(A:ℝ) := by field_simp [hA.ne'] <;> ring
  have he' : ((A:ℝ)+x-(A:ℝ))/((A:ℝ)+x+(A:ℝ))=x/(2*(A:ℝ)+x) := by congr 1 <;> ring
  rw [he,he'] at hlog
  unfold kernelRat
  push_cast
  rw [UlogRat_cast]
  push_cast
  rw [shiftedRat_cast]
  change K (A:ℝ) x≤2*Ulog (x/(2*(A:ℝ)+x))/(2*(A:ℝ)+x)
  rw [K,ite_eq_left hx]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ)≤2)) (by positivity)

def ratUpper (q : ℚ) : ℕ := ⌈(SignedReflection.Reciprocal.Window.Fast.D:ℚ)*q⌉₊

theorem ratUpper_read (q : ℚ) : (q:ℝ)≤(ratUpper q:ℝ)/SignedReflection.Reciprocal.Window.Fast.D := by
  have h := Nat.le_ceil ((SignedReflection.Reciprocal.Window.Fast.D:ℚ)*q)
  have h' : ((SignedReflection.Reciprocal.Window.Fast.D:ℝ)*(q:ℝ))≤(ratUpper q:ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ D_pos).mpr
  rw [mul_comm]
  exact h'

def panelRat (w : ℚ) (i : ℕ) := 9.875+(w-9.875)*(i:ℚ)/256

theorem panelRat_cast (w : ℚ) (i : ℕ) : (panelRat w i:ℝ)=principalPanel (w:ℝ) i := by
  unfold panelRat principalPanel
  push_cast
  ring

def ratioUpper (a b : ℚ) := UlogRat ((b-a)/(b+a))

theorem ratioUpper_read {a b : ℚ} (ha : 0<(a:ℝ)) (hab : (a:ℝ)≤(b:ℝ)) :
    log ((b:ℝ)/a)≤(ratioUpper a b:ℝ) := by
  unfold ratioUpper
  push_cast
  rw [UlogRat_cast]
  push_cast
  exact ratio_log ha hab

end
end Second.Frames


