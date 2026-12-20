import Second.Early.LowAblationConvolution
import Second.Early.LowAblationBudget
import Second.Early.LowAblationKey

namespace Second.Early.LowAblation
open Finset SignedReflection.Reciprocal.Micro

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Downward normalization is sufficient for the failure comparison.
The directed upper price of the absolute envelope is at least this
integer floor. -/
def lowerPrice (x : ℕ) : ℕ :=
  6*5650*(28*E^4+1280165*x)/(1600*1280165*E^2*vbase 38)

theorem lowerPrice_mono {x y : ℕ} (h : x≤y) : lowerPrice x≤lowerPrice y := by
  unfold lowerPrice
  gcongr

theorem partial_lower_price : lowerPrice partialPay=597054772 := by
  rw [partialPay_read]
  decide +kernel

theorem partial_charged_gt : target<charged (lowerPrice partialPay) := by
  rw [partial_lower_price]
  exact lower_charged_gt
theorem ablation_margin_of_pay {x : ℕ} (h : partialPay≤x) :
    margin (lowerPrice x)<0 := by
  have hfee := lowerPrice_mono h
  have hneg := partial_charged_gt.trans_le (charged_mono hfee)
  unfold margin
  exact sub_neg.mpr (by exact_mod_cast hneg)

/-- For this actual finite cell the same ordinary costs and the same
window normalization give opposite certificate signs. The second
price includes merely a single phase of the absolute-value envelope,
so adding the other phases cannot repair that budget. -/
theorem cell_margin_sign_change :
    0 < margin Cert02.G0.row1.reflection ∧ margin (lowerPrice fullPay)<0 := by
  refine ⟨?_,ablation_margin_of_pay partialPay_le⟩
  rw [signed_margin_read]
  decide
theorem higher_absolute_price_fails {f : ℕ} (h : lowerPrice fullPay≤f) :
    margin f<0 := by
  have hneg := cell_margin_sign_change.2
  have hc := charged_mono h
  unfold margin at hneg ⊢
  exact lt_of_le_of_lt
    (sub_le_sub_left (by exact_mod_cast hc) _) hneg

theorem cell_margin_sign_change_with_packet :
    (packets[33]?).map (fun p=>(p.r.lo,p.r.hi,p.z,p.y,p.d,p.r.m,p.minN,p.c)) =
      some (25*Cert02.G0.row1.left,25*(Cert02.G0.row1.left+1),
        152,303,904,Cert02.G0.row1.reflection,1280165,24) ∧
      0 < margin Cert02.G0.row1.reflection ∧ margin (lowerPrice fullPay)<0 :=
  ⟨packet_key,cell_margin_sign_change⟩

end Second.Early.LowAblation
