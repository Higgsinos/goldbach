import Chen.Estimates.Early.ReciprocalMicroOuter
import Chen.Estimates.Early.ReciprocalMicroInner
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {c : Cell} {p q r s z y d l D u N w C T H : ℕ}

lemma split_double (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i)
    (hz : ∀ i ∈ s, ∀ j ∈ s, 834 ≤ bin i → 834 ≤ bin j → f i j = 0) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) =
      ∑ i ∈ s, (feeAt 2 (bin i):ℝ) * ∑ j ∈ s.filter (fun p => bin p < 834), f i j := by
  let p := fun i => bin i < 834
  let a := s.filter p
  let b := s.filter fun i => ¬p i
  have part (g : ℕ → ℝ) : (∑ i ∈ s, g i) = (∑ i ∈ a, g i)+(∑ i ∈ b, g i) :=
    (sum_filter_add_sum_filter_not s p g).symm
  have lhs : (∑ i ∈ s, ∑ j ∈ s, f i j) =
      (∑ i ∈ a, ∑ j ∈ a, f i j) + 2 * (∑ i ∈ b, ∑ j ∈ a, f i j) := by
    rw [part]
    simp_rw [part (f _),sum_add_distrib]
    have h0 : (∑ i ∈ b, ∑ j ∈ b, f i j) = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      obtain ⟨hj,hb'⟩ := mem_filter.mp hj
      exact hz i hi j hj (le_of_not_gt hb) (le_of_not_gt hb')
    have hc : (∑ i ∈ a, ∑ j ∈ b, f i j) = ∑ i ∈ b, ∑ j ∈ a, f i j := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hf i j
    rw [hc,h0]
    ring
  rw [lhs,part,mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by
      have h : bin i < 834 := (mem_filter.mp hi).2
      simp [feeAt,h,a,p]
  · exact sum_congr rfl fun i hi => by
      have h : ¬bin i < 834 := (mem_filter.mp hi).2
      simp [feeAt,h,a,p]

lemma double_inner (G : GRH) (hc : GridBox c z y d 1)
    (hw : Window c N D u w) (hn : 0 < N) (hd : D ≤ d) (hc' : d ≤ z + 1668)
    (h : Curve y w n H) (hk : d-z-2*y < n) (hu : d-z-2*y < 512)
    (hq : q ∈ c.short N) :
    (∑ r ∈ c.long, ∑ s ∈ c.long, (E:ℝ)/r * atom c N q r s) ≤
      (score N:ℝ)/15 * quote (fun j => longPrice 2 (y+j)) (atN R H)
        (d-z-2*y) 2 (834-y) (D-bin q-2*y) := by
  have hh := hc.short_spec hq
  have hsym : ∀ r s, (E:ℝ)/r * atom c N q r s = (E:ℝ)/s * atom c N q s r := by
    intro r s
    unfold atom arg
    rw [mul_right_comm q r s]
    ring
  have hzero : ∀ r ∈ c.long, ∀ s ∈ c.long, 834 ≤ bin r → 834 ≤ bin s →
      (E:ℝ)/r * atom c N q r s = 0 := by
    intro r hr s hs hr' hs'
    have he := outside hw hn hh.1 (hc.long_spec hr).1 (hc.long_spec hs).1 (by omega)
    simp [atom,he]
  rw [split_double c.long (fun r s => (E:ℝ)/r * atom c N q r s) hsym hzero]
  have ha : Above c.long y := fun p hp => ⟨(hc.long_spec hp).1,(hc.long_spec hp).2.1⟩
  have hb : ∀ p ∈ c.long, bin p-y < d-z-2*y := by
    intro p hp
    have := hc.long_spec hp
    omega
  have he := weighted G ha (by have := hc.ylow; omega) hb 2 (atN R H) h.zero
    (by omega : D-bin q-2*y ≤ d-z-2*y)
  have he' : (∑ r ∈ c.long, (E:ℝ)/r * feeAt 2 (bin r) *
      atN R H (D-bin q-2*y-(bin r-y))) ≤
      ↑(quote (fun j => longPrice 2 (y+j)) (atN R H)
        (d-z-2*y) 2 (834-y) (D-bin q-2*y)) := by
    simpa only [quote,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using he
  apply le_trans _ (mul_le_mul_of_nonneg_left he' (by positivity : (0:ℝ) ≤ (score N:ℝ)/15))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [←mul_sum]
  have heq : D-bin q-2*y-(bin r-y) = D-bin q-bin r-y := by have := hc.long_spec hr;omega
  rw [heq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (inner hc hw hn h (by omega) (by omega) hq hr) (by positivity))
    (by positivity))
  exact le_of_eq (by ring)

end SignedReflection.Reciprocal.Micro
