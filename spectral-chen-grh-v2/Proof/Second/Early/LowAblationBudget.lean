import Second.Early.Cert02.G0
import Second.Early.LowAblationKernel

namespace Second.Early.LowAblation
open Finset SignedReflection.Reciprocal.Micro

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def baseCost : ℕ :=
  2*(lossFee02 Cert02.G0.row1+restoreFee02 Cert02.G0.row1+tailBook02 Cert02.G0.row1+100)+
    listOrdinary02 Cert02.G0.row1+listSquare02 Cert02.G0.row1

def charged (f : ℕ) : ℕ := 10000*(baseCost+2*f)+23*2*scale02

def target : ℕ := 10000*2*scale02

def margin (f : ℕ) : ℤ := (target:ℤ)-(charged f:ℤ)

private theorem collectCost (D R T F A Q : ℕ) :
    2*(D+R+T+100)+A+Q+2*F=2*(D+R+T+F+100)+A+Q := by omega

theorem signed_charged_lt : charged Cert02.G0.row1.reflection<target := by
  rw [charged,baseCost,target,collectCost]
  exact of_decide_eq_true Cert02.G0.checked1
theorem lower_charged_gt : target<charged 597054772 := by decide +kernel
theorem charged_mono {a b : ℕ} (h : a≤b) : charged a≤charged b := by
  unfold charged
  gcongr

theorem baseCost_read : baseCost=18856952482 := by decide +kernel

theorem signed_margin_read : margin Cert02.G0.row1.reflection=480999600000 := by
  unfold margin charged target
  rw [baseCost_read]
  decide +kernel

theorem lower_margin_read : margin 597054772 = -970620260000 := by
  unfold margin charged target
  rw [baseCost_read]
  decide +kernel
end Second.Early.LowAblation
