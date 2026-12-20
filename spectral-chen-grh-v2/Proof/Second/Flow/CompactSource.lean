import Second.Flow.CompactCompute
import Second.Flow.ParameterBounds

namespace Second.Flow.Compact

open Real Finset
open SpectralChen.Resolvent.Finite (inverse_bound expUnit_pos)
open scoped Classical
noncomputable section

lemma squares_ge_precision (n x : ℕ) (hx : T ≤ x) :
    T ≤ SpectralChen.Resolvent.Finite.squares n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    apply ih
    have hp : 0 < T := by decide
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact Nat.mul_le_mul hx hx

lemma expLower_pos (a b : ℕ) : 0 < expLower a b := by
  have hp : 0 < T := by decide
  exact hp.trans_le (squares_ge_precision 72 _ (Nat.le_add_right _ _))

lemma fastRate_bound {k : ℕ} (hk : 0 < k) :
    exp (-(1/(k:ℝ))) ≤ fastRate k/(E:ℝ) := by
  rw [le_div_iff₀ expUnit_pos,mul_comm]
  exact inverse_bound hk (le_ceilNat_mul (E*T) (expLower 1 k) (expLower_pos 1 k))

lemma fastVal_bound {k : ℕ} (hk : 0 < k) (i : ℕ) :
    exp (-((i:ℝ)/k)) ≤ fastVal k i/(E:ℝ) := by
  induction i with
  | zero => simp [fastVal,expUnit_pos.ne']
  | succ i ih =>
    rw [show -(((↑(i+1):ℕ):ℝ)/(k:ℝ)) = -((i:ℝ)/k)+ -(1/(k:ℝ)) by push_cast; ring,exp_add]
    calc
      _ ≤ (fastVal k i/(E:ℝ))*(fastRate k/(E:ℝ)) :=
        mul_le_mul ih (fastRate_bound hk) (exp_pos _).le (by positivity)
      _ ≤ _ := by
        have h := ceilNat_le_real (fastRate k*fastVal k i) E (by exact_mod_cast expUnit_pos)
        push_cast at h
        rw [fastVal]
        apply le_of_mul_le_mul_right _ expUnit_pos
        convert h using 1 <;> field_simp [expUnit_pos.ne',priceScale_real_pos.ne'] <;> ring

lemma fastArray_size (k n : ℕ) : (fastArray k n).size = n := by induction n <;> simp [fastArray, *]

lemma fastArray_read (k n i : ℕ) (hi : i < n) :
    (fastArray k n)[i]?.getD 0 = fastVal k i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [fastArray,Array.getElem?_push,fastArray_size]
    by_cases he : i=n
    · subst i
      simp only [if_true,Option.getD_some]
      cases n with
      | zero => simp [fastVal]
      | succ m =>
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        have hlt : m < m+1 := by omega
        have hh := ih m hlt
        have hget : (fastArray k (m+1))[m]?.getD E = fastVal k m := by
          rw [Array.getElem?_eq_getElem (by simpa [fastArray_size] using hlt)] at hh ⊢
          exact hh
        rw [hget,fastVal]
    · have hlt : i<n := by omega
      simpa [he] using ih i hlt

lemma sourceTop_read {H k nu i : ℕ} (hk : 0 < k) (hi : 2*i ≤ H*k) :
    (sourceTop H k nu i:ℝ)/(193000*64*k) =
      601/1000+(50/193:ℝ)*((H:ℝ)/2-(i:ℝ)/k+((headGates[nu]?.getD 0:ℕ):ℝ)/64) := by
  unfold sourceTop
  push_cast [Nat.cast_sub hi]
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  field_simp [hk0]
  ring

lemma sourcePrice_bound {H k nu i f : ℕ} (hk : 0 < k) (hi : 2*i ≤ H*k)
    (hf : exp (-((i:ℝ)/k)) ≤ (f:ℝ)/E) :
    (1000002/1000000:ℝ)*6*exp (-((i:ℝ)/k))*(2:ℝ)^nu*
      (601/1000+(50/193:ℝ)*((H:ℝ)/2-(i:ℝ)/k+((headGates[nu]?.getD 0:ℕ):ℝ)/64)) ≤
      (sourcePrice H k nu i f).c1/(S:ℝ) := by
  have htop := sourceTop_read (H := H) (k := k) (nu := nu) (i := i) hk hi
  rw [←htop]
  have htop0 : 0 ≤ (sourceTop H k nu i:ℝ)/(193000*64*k) := by positivity
  have hh := ceilNat_le_real (6*1000010*2^nu*S*sourceTop H k nu i*f)
    (10^6*193000*64*k*E) (by exact Nat.mul_pos (by positivity) (by decide))
  push_cast at hh
  calc
    _ ≤ (1000010/1000000:ℝ)*6*((f:ℝ)/E)*(2:ℝ)^nu*((sourceTop H k nu i:ℝ)/(193000*64*k)) := by
      gcongr <;> norm_num
    _ ≤ _ := by
      unfold sourcePrice
      apply le_of_mul_le_mul_right _ priceScale_real_pos
      convert hh using 1 <;> field_simp [expUnit_pos.ne',priceScale_real_pos.ne'] <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cap_valid (r : ι → ℝ) (hr : ∀ p, 0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460)
    (H c η x β : ℝ) (a : ι → ℝ) (ha : ∀ p, a p ≤ 1) :
    SupportBound r H η c 10000000 x β (-1) (compactC r symbol) a (cap.eval β) := by
  have h := compact_negative_cap r hr symbol hv hcard H η c x β a ha
  have hrnd := ceilNat_le_real (10005*S) 10000 (by norm_num)
  push_cast at hrnd
  intro T hT R lam hlam
  apply (h T hT R lam hlam).trans
  unfold cap AffineNat.eval
  norm_num only [Nat.cast_zero,mul_zero,add_zero,zero_div]
  rw [le_div_iff₀ priceScale_real_pos]
  linarith only [hrnd]

/-- Inserting a short source uses its total spectral cost, rounded upwards to
the source gate, and a directed integer exponential price. -/
lemma source_valid (r : ι → ℝ) (hr : ∀ p, 0 < r p) (symbol : Bool)
    (hv : (1/1000:ℝ) ≤ vacant r ∅) (hcard : (Fintype.card ι:ℝ) ≤ exp 460)
    (H k nu i f : ℕ) (hk : 0 < k) (hi : 2*i ≤ H*k)
    (I : Finset ι) (hI : I.card=nu)
    (hgate : cost r I ≤ ((headGates[nu]?.getD 0:ℕ):ℝ)/32)
    (hindex : ceilNat (k*(headGates[nu]?.getD 0)) 32 ≤ i)
    (hf : exp (-((i:ℝ)/k)) ≤ (f:ℝ)/E) (b : Bool) :
    AffineValid r H (50/193) (601/1000) 10000000 (compactC r symbol) (maskAmplitude I) k b i
      (sourcePrice H k nu i f) := by
  have hceil := ceilNat_le_real (k*(headGates[nu]?.getD 0)) 32 (by norm_num)
  push_cast at hceil
  have hidx : (ceilNat (k*(headGates[nu]?.getD 0)) 32:ℝ) ≤ i := by exact_mod_cast hindex
  have hcost : cost r I ≤ (i:ℝ)/k := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hceil,hidx,mul_le_mul_of_nonneg_right hgate (show 0 ≤ (k:ℝ) by positivity)]
  have hi' : (i:ℝ)/k ≤ (H:ℝ)/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show i*2≤H*k by omega)
  intro β hβ hb
  have h := compact_short_price r hr symbol hv hcard H (50/193) (601/1000) ((i:ℝ)/k) β I hβ hcost
    (signValue b) (by simp [signValue_abs])
  have hprice := sourcePrice_bound (nu:=nu) hk hi hf
  intro S hS R lam hlam
  apply (h S hS R lam hlam).trans
  rw [hI]
  have he : β*(1000002/1000000)*6*exp (-((i:ℝ)/k))*2^nu*(601/1000+(50/193:ℝ)*(H/2-(i:ℝ)/k+cost r I/2)) = β*((1000002/1000000)*6*exp (-((i:ℝ)/k))*2^nu*(601/1000+(50/193:ℝ)*(H/2-(i:ℝ)/k+cost r I/2))) := by ring
  rw [he]
  change _ ≤ 0/(priceScale:ℝ)+β*((sourcePrice H k nu i f).c1/(priceScale:ℝ))
  rw [zero_div,zero_add]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  apply le_trans _ hprice
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hgate]

end
end Second.Flow.Compact
