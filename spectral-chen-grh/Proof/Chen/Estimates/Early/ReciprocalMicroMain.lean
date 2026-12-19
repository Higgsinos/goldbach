import Chen.Estimates.Early.ReciprocalMicroDouble
import Chen.Estimates.Early.ReciprocalMicroRows
import SpectralChen.Reflection.GlobalOrderedEarlyScore
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {c : Cell} {p q r s z y d l D u N w C T H : ℕ}

def mainQ (z i : ℕ) := raw (z+i)
def mainR (y j : ℕ) := longPrice 2 (y+j)
def mainSafe (z y d n H : ℕ) := safe (mainQ z) (mainR y) (atN R H) (d-2*y-2-z) (d-z-2*y) n
def mainPay (z y d n H D : ℕ) :=
  total (mainQ z) (mainR y) (atN R H) (d-2*y-2-z) (d-z-2*y) n 2 (834-y) (D-z-2*y)

lemma actual (G : GRH) (hc : GridBox c z y d 1)
    (hw : Window c N D u w) (hn : 0 < N) (hd : D ≤ d) (hc' : d ≤ z + 1668)
    (h : Curve y w n H) (hk : d-z-2*y < n) (hu : d-z-2*y < 512)
    (hp : mainSafe z y d n H) :
    c.L N (test N) ≤ c.b/4 * ((N:ℝ)/E^3 * ((score N:ℝ)/15 * mainPay z y d n H D)) := by
  have gh : Above (c.short N) z :=
    fun p hp => ⟨(hc.short_spec hp).1,(hc.short_spec hp).2.1⟩
  have gm : ∀ p ∈ c.short N, bin p-z < d-2*y-2-z := by
    intro p hp
    have := hc.short_spec hp
    omega
  have hz := hc.zlow
  have he := short_cost 2 (834-y) (r:=mainR y) (f:=atN R H) (n:=n)
    (k:=D-z-2*y) (b:=d-z-2*y) hp h.zero (by omega) (by omega) (by omega)
    (by have := hc.qhi; omega) gh gm
  rw [Cell.L_eq]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg c.bpos.le (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ score N/15))
    (by positivity : (0:ℝ) ≤ N/(E:ℝ)^3))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have gq := hc.short_spec hq
  have hdq := double_inner G hc hw hn hd hc' h hk hu hq
  rw [show D-z-2*y-(bin q-z) = D-bin q-2*y by omega]
  apply le_trans (b:= (N:ℝ)/E^3 * ((E:ℝ)/q *
      ∑ r ∈ c.long, ∑ s ∈ c.long, (E:ℝ)/r * atom c N q r s))
  · apply le_of_eq
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have h1 := gq.1.pos
    have h2 := (hc.long_spec hr).1.pos
    have h3 := (hc.long_spec hs).1.pos
    have h4 := E_pos
    unfold atom
    rw [show arg N q r s*c.W (arg N q r s) =
      ((q:ℝ)*r*s/N)*c.W ((↑(q*r*s:ℕ):ℝ)/N) by simp [arg]]
    field_simp
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdq (show (0:ℝ) ≤ E/q by positivity))
      (show (0:ℝ) ≤ N/(E:ℝ)^3 by positivity)).trans_eq ?_
    unfold mainR; ring
end SignedReflection.Reciprocal.Micro
