import Chen.Estimates.Early.ReciprocalMicroOuter
import Chen.Estimates.Early.ReciprocalMicroGeometry
import Chen.Estimates.Early.ReciprocalMicroCurve
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {c : Cell} {p q r s z y d D N w C T H : ℕ}

def ramp (y j : ℕ) : ℕ := if y+j < 834 then min 4 (j+1) else 4
def upperR (y j : ℕ) : ℕ := ramp y j * longPrice 1 (y+j)

lemma ramp_error (hc : GridBox c z y d 4) (j : ℕ) :
    (ramp y j:ℝ) * mass c.long y j - upperR y j ≤ variance c.long y 4 j := by
  unfold variance ramp upperR longPrice feeAt
  by_cases h : y+j < 834
  · have hs : Above c.long y := fun p hp => ⟨(hc.long_spec hp).1,(hc.long_spec hp).2.1⟩
    have hm := mass_bound (by have := hc.ylow;omega) h hs
    have ht : (1:ℝ) ≤ (↑(min 4 (j+1):ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ min 4 (j+1))
    simp only [ramp,h,ite_true,Nat.cast_mul,Nat.cast_one,one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hm)]
  · simp [ramp,h]

lemma ramp_ok (hc : GridBox c z y d 4) (hr : r ∈ c.long) :
    c.G (log r)*4 ≤ ramp y (bin r-y) := by
  unfold ramp
  have ht := (hc.long_spec hr).2.1
  have h := (c.G_bounds (log r)).2
  split
  · rw [Nat.cast_min,Nat.cast_add,Nat.cast_sub ht,Nat.cast_one,Nat.cast_ofNat]
    refine le_min (by linarith) ?_
    have h1 := (bin_log (hc.long_spec hr).1).2
    have hw : c.h = 1/16 := by have he:=hc.width; push_cast at he; linarith
    unfold Cell.G
    rw [hw]
    apply le_trans (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (le_trans (min_le_right _ _) (min_le_left _ _))) (by norm_num : (0:ℝ) ≤ 4))
    rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    apply max_le <;> linarith [hc.Y,show (y:ℝ) ≤ bin r by exact_mod_cast ht]
  · push_cast; linarith

lemma upper_weighted (G : GRH) (hc : GridBox c z y d 4)
    (f : ℕ → ℕ) (fz : f 0 = 0) (hk : k ≤ d-z-2*y) :
    (∑ p ∈ c.long, (E:ℝ)/p * c.G (log p) * f (k-(bin p-y))) ≤
      (quote (upperR y) f (d-z-2*y) 4 (834-y) k:ℝ)/4 := by
  have ha : Above c.long y := fun p hp => ⟨(hc.long_spec hp).1,(hc.long_spec hp).2.1⟩
  have hb : ∀ p ∈ c.long, bin p-y < d-z-2*y := by
    intro p hp
    have := hc.long_spec hp
    omega
  let Δ := fun i => (ramp y i:ℝ)*mass c.long y i - upperR y i
  have hv := variation_bound (d:=Δ) (J:=834-y) f fz
    (by norm_num : (0:ℝ) ≤ (4:ℕ)*18000000)
    (fun a b hab _ => (sum_le_sum fun i _ => ramp_error hc i).trans
      (discrepancy G ha (by have := hc.ylow; omega) 4 a b hab)) hk
  simp only [Δ,sub_mul,sum_sub_distrib] at hv
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),sum_mul]
  apply le_trans (b:=∑ p ∈ c.long, (E:ℝ)/p * (feeAt 1 (bin p):ℝ) *
    ((ramp y (bin p-y):ℝ) * f (k-(bin p-y))))
  · refine sum_le_sum fun p hp => ?_
    simp only [feeAt,ite_self,Nat.cast_one,mul_one]
    have hh := mul_le_mul_of_nonneg_left (ramp_ok hc hp) (by positivity :
      (0:ℝ) ≤ (E:ℝ)/p * f (k-(bin p-y)))
    linarith
  rw [mass_fiber ha hb 1 (fun i => (ramp y i:ℝ)*f (k-i))]
  simp only [feeAt,ite_self,Nat.cast_one,one_mul,quote,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
    Nat.cast_ofNat]
  rw [add_comm]
  apply le_trans _ (sub_le_iff_le_add.mp hv)
  refine sum_le_sum fun i _ => le_of_eq ?_
  ring

lemma window_up {u : ℕ} (h : Prices C u T w) (hk : k < 1024) :
    upcost (lane32 w) k ≤ 1481481482 := by
  have hm : ∀ i < 1024, lane32 w i ≤ 1481481482 ∧
      (i<T → lane32 w i ≤ lane32 w (i+1)) ∧ (T ≤ i → lane32 w (i+1) ≤ lane32 w i) := by
    intro i hi
    have hx := h.check ⟨i,hi⟩
    change windowCheck C u T w i = true at hx
    simp only [windowCheck,Bool.and_eq_true,decide_eq_true_eq] at hx
    exact ⟨hx.1.1,hx.1.2.2⟩
  suffices he : ∀ j < 1024, upcost (lane32 w) j ≤ lane32 w (min j T) from
    (he k hk).trans (hm _ (by omega)).1
  intro j hj
  induction j with
  | zero => simp [upcost,vec]
  | succ j ih =>
    specialize ih (by omega)
    rw [show upcost (lane32 w) (j+1) = upcost (lane32 w) j +
      (lane32 w (j+1)-lane32 w j) by simp [upcost,vec]]
    obtain ⟨_,hr,hf⟩ := hm j (by omega)
    by_cases h : j<T
    · rw [min_eq_left (by omega : j+1 ≤ T)]
      rw [min_eq_left h.le] at ih
      omega
    · rw [min_eq_right (by omega : T ≤ j+1),Nat.sub_eq_zero_of_le (hf (by omega)),add_zero]
      rwa [min_eq_right (by omega : T ≤ j)] at ih

end SignedReflection.Reciprocal.Micro
