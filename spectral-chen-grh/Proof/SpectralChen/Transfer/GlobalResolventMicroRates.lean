import SpectralChen.Transfer.GlobalResolventMicroReplay
import SpectralChen.Transfer.GlobalResolventMicroMark

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)
variable {N q b k hi iz : ℕ} {I : List ℕ} {z t : ℝ} {mark : Bool}

theorem rounded (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ (ceilQuot a b:ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have he : a ≤ ceilQuot a b*b := by
    unfold ceilQuot
    have := Nat.mod_add_div (a+(b-1)) b
    have := Nat.mod_lt (a+(b-1)) hb
    rw [mul_comm _ b]
    omega
  exact_mod_cast he

def shiftC (mark : Bool) : ℝ := if mark then -0.207 else 0.542

theorem fee_coeff (I : List ℕ) (mark : Bool) :
    6*1.00001*2^I.length*(eta*((if mark then 1 else 0) + (gate I:ℝ)/128) + shiftC mark) ≤
      ((primeFee mark I).a:ℝ)/S ∧
    6*1.00001*2^I.length*(eta*32) ≤ ((primeFee mark I).c:ℝ)/S := by
  have hs := scale_pos
  constructor
  · unfold primeFee
    simp only
    apply le_trans _ (div_le_div_of_nonneg_right (rounded _ (by decide)) hs.le)
    cases mark <;> norm_num [shiftC,eta] <;> field_simp <;> linarith
  · unfold primeFee
    simp only
    apply le_trans _ (div_le_div_of_nonneg_right (rounded _ (by decide)) hs.le)
    unfold eta
    push_cast
    exact le_of_eq (by field_simp; ring)

theorem fee_price (T : Table) (I : List ℕ) (k : ℕ) :
    raw I.length (shiftC T.mark) (T.H/32) (gate I/64) (k*(1/64)) ≤
      (primeFee T.mark I).amount T.m k := by
  have ht : T.H/(32:ℝ)/2 - k*(1/64) ≤ (if T.mark then (1:ℝ) else 0)+32*rem T.m k := by
    have h₁ : (T.m:ℝ) ≤ ((T.m-k:ℕ):ℝ) + k := by exact_mod_cast (show T.m ≤ T.m-k+k by omega)
    unfold rem
    unfold Table.m at *
    split <;> simp_all only [ite_true,ite_false,Bool.false_eq_true,not_true_eq_false]
    · have hh : (T.H:ℝ) ≤ ((T.H-64:ℕ):ℝ)+64 := by
        exact_mod_cast (show T.H ≤ T.H-64+64 by omega)
      linarith only [h₁,hh]
    · linarith only [h₁]
  have he : 0 ≤ eta := by unfold eta; norm_num
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht he)
      (show 0 ≤ (6:ℝ)*1.00001*2^I.length by positivity)
  obtain ⟨ha,hc⟩ := fee_coeff I T.mark
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ rem T.m k by unfold rem; positivity)
  have hb : (6:ℝ)*1.00001*2^I.length*
        (eta*(T.H/32/2-k*(1/64)+(gate I:ℝ)/64/2)+shiftC T.mark) ≤
      ((primeFee T.mark I).a:ℝ)/S + (primeFee T.mark I).c/(S:ℝ)*rem T.m k := by
    linarith only [ha,hm,hh]
  unfold raw Fee.amount
  rw [show -(k*(1/(64:ℝ))) = -(k:ℝ)/64 by ring]
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  have h0 : (primeFee T.mark I).b = 0 := rfl
  have h1 : (primeFee T.mark I).d = 0 := rfl
  have h2 : (primeFee T.mark I).e = 0 := rfl
  have h3 : (primeFee T.mark I).f = 0 := rfl
  simp only [h0,h1,h2,h3,Nat.cast_zero]
  exact le_of_eq (by ring)

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.fee_price
