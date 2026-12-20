import Second.Frames.MiddlePrincipalRat
import Chen.Estimates.Middle.ReciprocalSmallMain
import Chen.Estimates.Middle.ReciprocalTinyMain

/-! Integer reading of the refined short-variable principal price. Each
panel has its own upward integer rounding and the existing true short
prime bin mass is used unchanged. -/
open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames
noncomputable section
open SignedReflection.Reciprocal.Window
open SignedReflection.Reciprocal.Window.Fast
open SignedReflection.Reciprocal.Window.Fast.Core
open SignedReflection.Reciprocal
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Targets
open SpectralChen.Resolvent.Finite (lower prec prec_pos lower_le inverse_bound)

def bRat (h : ℕ) : ℚ := (h:ℚ)/128
def aRat (y : ℕ) : ℚ := ((y:ℚ)-2)/128
def wRat (h y : ℕ) : ℚ := ((h:ℚ)-2*y)/128

def shortKernelRat (h y : ℕ) (t : ℚ) := kernelRat (bRat h) (aRat y) (bRat h-2*aRat y-t)
def earlyKernelInt (h y j : ℕ) := ratUpper (shortKernelRat h y ((j:ℚ)/32))
def tailKernelRat (h y j : ℕ) := shortKernelRat h y (panelRat (wRat h y) j)
def tailPanelInt (h y j : ℕ) :=
  ratUpper (tailKernelRat h y j*ratioUpper (panelRat (wRat h y) j) (panelRat (wRat h y) (j+1)))
def tailAtomInt (h y : ℕ) := ratUpper (0.002*shortKernelRat h y 9.875)
def kernelPriceInt (h z y : ℕ) :=
  SignedReflection.Reciprocal.Small.bill z (earlyKernelInt h y) 128 SignedReflection.Reciprocal.Small.bins+
  tailAtomInt h y + ∑ j∈range 256,tailPanelInt h y j

theorem bRat_cast {d : Cell} {h z y : ℕ} (f : Fits d h z y) : (bRat h:ℝ)=d.b := by rw [f.hb]; simp [bRat]
theorem aRat_cast {d : Cell} {h z y : ℕ} (f : Fits d h z y) : (aRat y:ℝ)=d.Y-d.h := by
  rw [f.hy,f.hh]
  unfold aRat
  push_cast
  ring
theorem wRat_cast {d : Cell} {h z y : ℕ} (f : Fits d h z y) : (wRat h y:ℝ)=w₀ d := by
  rw [w₀,f.hb,f.hy]
  unfold wRat
  push_cast
  ring

theorem shortKernelRat_read {d : Cell} {h z y : ℕ} (f : Fits d h z y) (g : Tiny h z y) {t : ℚ} (ht : (t:ℝ)≤w₀ d) :
    sharperKernel d (d.Y-d.h) (t:ℝ)≤(shortKernelRat h y t:ℝ) := by
  have hb:=g.toCore.hi f
  have ha :=g.toCore.r_low f
  rw [g.toCore.r_eq f] at ha
  have hv : 0≤d.b-2*(d.Y-d.h)-(t:ℝ) := by unfold w₀ at ht; linarith [d.hpos]
  have h :=kernelRat_upper (b:=bRat h) (A:=aRat y) (v:=bRat h-2*aRat y-t)
    (by rwa [bRat_cast f]) (by rw [aRat_cast f]; linarith)
    (by push_cast; rw [bRat_cast f,aRat_cast f]; exact hv)
  unfold sharperKernel shortKernelRat
  push_cast at h
  rw [bRat_cast f,aRat_cast f] at h
  exact h

theorem kernelPriceInt_read {d : Cell} {h z y N : ℕ} (f : Fits d h z y) (g : Tiny h z y) (G : GRH) :
    (∑ q∈d.short N,sharperKernel d (d.Y-d.h) (log q)/q)≤(kernelPriceInt h z y:ℝ)/Fast.D := by
  let v (j : ℕ):ℝ := (tailKernelRat h y j:ℚ)
  have hex:=g.extent f
  have hu (j : ℕ) (hz : z≤4*j) (hj : j<316) :
      sharperKernel d (d.Y-d.h) ((j:ℝ)/32)≤(earlyKernelInt h y j:ℝ)/Fast.D := by
    have hh : (j:ℝ)<316 := by exact_mod_cast hj
    have ht:(j:ℝ)/32≤w₀ d := by linarith [hex.2]
    refine (show sharperKernel d (d.Y-d.h) ((j:ℝ)/32)≤(shortKernelRat h y ((j:ℚ)/32):ℝ) from ?_).trans (ratUpper_read _)
    simpa using shortKernelRat_read f g (t:=(j:ℚ)/32) (by simpa using ht)
  have hv (j : ℕ) (hj : j<256) : sharperKernel d (d.Y-d.h) (principalPanel (w₀ d) j)≤v j := by
    have h :=shortKernelRat_read f g (t:=panelRat (wRat h y) j) (by rw [panelRat_cast,wRat_cast f]; exact principalPanel_high hex.2 hj.le)
    rw [panelRat_cast,wRat_cast f] at h
    exact h
  have hg := middleKernel_price d G g f (N:=N) rfl (earlyKernelInt h y) v hu hv
  have ha : (0.002:ℝ)*sharperKernel d (d.Y-d.h) 9.875≤(tailAtomInt h y:ℝ)/Fast.D := by
    have hh :=shortKernelRat_read f g (t:=9.875) (by exact_mod_cast hex.2)
    have he :=mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤0.002)
    refine he.trans ?_
    unfold tailAtomInt
    have h:=ratUpper_read (0.002*shortKernelRat h y 9.875)
    push_cast at h
    exact h
  have hpanel (j : ℕ) (hj : j∈range 256) : v j*log (principalPanel (w₀ d) (j+1)/principalPanel (w₀ d) j)≤(tailPanelInt h y j:ℝ)/Fast.D := by
    have h1 : 0<(panelRat (wRat h y) j:ℝ) := by rw [panelRat_cast,wRat_cast f]; linarith [principalPanel_low hex.2 j]
    have h2 : (panelRat (wRat h y) j:ℝ)≤(panelRat (wRat h y) (j+1):ℝ) := by rw [panelRat_cast,panelRat_cast,wRat_cast f]; exact principalPanel_mono hex.2 (Nat.le_succ j)
    have hh:=ratioUpper_read h1 h2
    rw [panelRat_cast,panelRat_cast,wRat_cast f] at hh
    have ha :=g.toCore.radius_pos
    rw [g.toCore.r_eq f] at ha
    have hv0 : 0≤v j := (K_pos ha _).trans (hv j (mem_range.mp hj))
    refine (mul_le_mul_of_nonneg_left hh hv0).trans ?_
    unfold tailPanelInt
    have hh :=ratUpper_read (tailKernelRat h y j*ratioUpper (panelRat (wRat h y) j) (panelRat (wRat h y) (j+1)))
    push_cast at hh
    exact hh
  have hsum :=sum_le_sum hpanel
  rw [←sum_div,←Nat.cast_sum] at hsum
  unfold kernelPriceInt
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div]
  linarith only [hg,ha,hsum]

end
end Second.Frames

