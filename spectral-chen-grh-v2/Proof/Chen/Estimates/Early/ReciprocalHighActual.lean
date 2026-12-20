import Chen.Estimates.Early.ReciprocalHighKernel
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {c : Cell} {p q r s z y d D N w C T H : ℕ}

/-- The variation error only charges short primes in the actual range. -/
def upperQ (z a i : ℕ) := if i < a then raw (z+i) else 0

lemma high_short {s : Finset ℕ} {r f : ℕ → ℕ} (l J : ℕ)
    (hs : safe (upperQ z a) r f a b n) (fz : f 0 = 0)
    (hk : k < n) (hb : k ≤ b) (hz : 96 ≤ z) (ha : a+z ≤ 834 ∨ a=0)
    (ht : Above s z) (hm : ∀ p ∈ s, bin p-z < a) :
    ∑ q ∈ s, (E:ℝ)/q * quote r f b l J (k-(bin q-z)) ≤
      ↑(total (upperQ z a) r f a b n l J k) := by
  have he := mass_fiber ht hm 1 (fun i => quote r f b l J (k-i))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at he
  rw [he]
  refine le_trans ?_ (Nat.cast_le.mpr (total_le l J hs fz hk hb))
  rw [Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_mul, upperQ, ite_eq_left (mem_range.mp hi)]
  exact mul_le_mul_of_nonneg_right (mass_bound hz (by have := mem_range.mp hi; omega) ht)
    (by positivity)

def upperSafe (z y d : ℕ) :=
  safe (upperQ z (d-2*y-8-z)) (upperR y) (upperFn y (d-z-2*y))
    (d-2*y-8-z) (d-z-2*y) (d-z-2*y+1)
def upperPay (z y d D : ℕ) :=
  total (upperQ z (d-2*y-8-z)) (upperR y) (upperFn y (d-z-2*y))
    (d-2*y-8-z) (d-z-2*y) (d-z-2*y+1) 4 (834-y) (D-z-2*y)

lemma upper_actual (G : GRH) (hc : GridBox c z y d 4)
    (hw : Window c N D 5 w43) (hn : 0 < N) (hd : D ≤ d)
    (hu : d-z-2*y < 1024) (hcap : vec 1 (upperR y) (d-z-2*y) * (1024*2^32)<R)
    (hsafe : upperSafe z y d) :
    c.L N (fun _ => 1) ≤ c.b/4 * ((N:ℝ)/E^3 * ((upperPay z y d D:ℝ)/(16*E))) := by
  have gh : Above (c.short N) z :=
    fun p hp => ⟨(hc.short_spec hp).1,(hc.short_spec hp).2.1⟩
  have gm : ∀ p ∈ c.short N, bin p-z < d-2*y-8-z := by
    intro p hp
    have := hc.short_spec hp
    omega
  have hz := hc.zlow
  have he := high_short 4 (834-y) (r:=upperR y) (f:=upperFn y (d-z-2*y)) (n:=d-z-2*y+1)
    (k:=D-z-2*y) (b:=d-z-2*y) hsafe (upper_zero hcap) (by omega) (by omega) (by omega)
    (by have := hc.qhi; omega) gh gm
  rw [Cell.L_eq]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg c.bpos.le (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤ 16*E))
    (by positivity : (0:ℝ) ≤ N/(E:ℝ)^3))
  rw [sum_div,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have gq := hc.short_spec hq
  have hdq := high_double G hc hw hn hd hu hcap hq
  rw [show D-z-2*y-(bin q-z) = D-bin q-2*y by omega,mul_div_assoc ((E:ℝ)/q)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdq (show (0:ℝ) ≤ E/q by positivity))
    (show (0:ℝ) ≤ N/(E:ℝ)^3 by positivity))
  apply le_of_eq
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have h1 := gq.1.pos
  have h2 := (hc.long_spec hr).1.pos
  have h3 := (hc.long_spec hs).1.pos
  have h4 := E_pos
  unfold highTerm
  rw [show arg N q r s*c.W (arg N q r s) =
    ((q:ℝ)*r*s/N)*c.W ((↑(q*r*s:ℕ):ℝ)/N) by simp [arg]]
  field_simp
end SignedReflection.Reciprocal.Micro
