import Chen.Estimates.Common.ReciprocalPolynomial
import Chen.Estimates.Common.ReciprocalMainGrid
import SpectralChen.Reflection.GlobalOrderedInfinite
import SpectralChen.Reflection.GlobalOrderedReflection

/-! A symmetric alternative to the principal integral in (T4) for the
infinite range. Sharing the coefficient between the two long primes
reduces each inner sum to a polynomial Mangoldt moment. -/
noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

variable {N q r s : ℕ} {X : ℝ}
set_option maxHeartbeats 800000

def scale (N q r : ℕ) : ℝ := (N:ℝ)/(q*r)

lemma scale_pos (hn : 0 < N) (hq : q.Prime) (hr : r.Prime) :
    0 < scale N q r := by
  have := hq.pos
  have := hr.pos
  unfold scale
  positivity

lemma scale_eq (hn : 0 < N) (hq : q.Prime) (hr : r.Prime) (s : ℕ) :
    (s:ℝ) / scale N q r = (q:ℝ)*r*s/N := by
  have := hq.pos
  have := hr.pos
  unfold scale
  field_simp

lemma test_formula (hx : 0 < X) (hs : s.Prime) (h : (s:ℝ) ≤ X) :
    test X s = log s * (((s:ℝ)/X + 1/6000)*(1-(s:ℝ)/X)) := by
  rw [test,ite_eq_left h,thetaWeight,ite_eq_left ⟨hs,by simpa only [Nat.dvd_one] using hs.ne_one⟩,
    polyWin]
  field_simp

private lemma log_loss (x : ℝ) (hx : 0 < x) : -log x * x ≤ 1/2 := by
  have h := log_le_sub_one_of_pos (show 0 < 1/(2*x) by positivity)
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) hx.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul,sub_mul,div_mul_eq_mul_div,one_mul,show x/(2*x) = 1/2 by field_simp] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right (show log 2 ≤ 1 by
    linarith only [log_two_lt_d9]) hx.le]

private lemma split_weight (b z y x : ℝ) (hx : 0 < x) (hx' : x ≤ 1)
    (hz : 1500 ≤ z) (hy : 1500 ≤ y) (he : b = z + y - log x) :
    b * (x*(1-x)) ≤ y*((x+1/6000)*(1-x)) + z*((x+1/6000)*(1-x)) := by
  rw [he]
  have h : -log x*x ≤ (y+z)/6000 := by linarith only [log_loss x hx,hz,hy]
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx')]

lemma symmetric (d : Cell) (hn : 0 < N) (hq : q.Prime) (hb : 0 ≤ B (log N) q)
    (hr : r.Prime) (hs : s.Prime) (hrL : 1500 ≤ log r) (hsL : 1500 ≤ log s) :
    B (log N) q * (d.G (log r) * d.G (log s) * d.W ((q:ℝ)*r*s/N)) ≤
      test (scale N q r) s + test (scale N q s) r := by
  let x := (q:ℝ)*r*s/N
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : 0 < x := by unfold x; positivity
  have hw : d.G (log r) * d.G (log s) * d.W x ≤ w x :=
    (mul_le_of_le_one_left (d.W_bounds x).1
      ((mul_le_of_le_one_right (d.G_bounds _).1 (d.G_bounds _).2).trans
        (d.G_bounds _).2)).trans (d.W_bounds x).2
  apply le_trans (mul_le_mul_of_nonneg_left hw hb)
  rw [w]
  split
  · rename_i ht
    have hx₁ : (s:ℝ)/scale N q r = x := scale_eq hn hq hr s
    have hx₂ : (r:ℝ)/scale N q s = x := by
      rw [scale_eq hn hq hs]
      unfold x
      ring
    have h₁ := scale_pos hn hq hr
    have h₂ := scale_pos hn hq hs
    rw [test_formula h₁ hs ((div_le_one h₁).mp (hx₁.le.trans ht.2)),
      test_formula h₂ hr ((div_le_one h₂).mp (hx₂.le.trans ht.2)),hx₁,hx₂]
    apply split_weight _ _ _ _ hx ht.2 hrL hsL
    unfold B x
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  · rw [mul_zero]
    exact add_nonneg (test_nonneg _ _) (test_nonneg _ _)

lemma row_bound (g : GRH) (hn : 0 < N) (hL : 4600 ≤ log N) (hq : q.Prime)
    (hlog : log q ≤ log N / 3) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (scale N q r) s) ≤
      1.00052/6 * ((N:ℝ)/q) *
        (log ((B (log N) q - A (log N))/A (log N)) + 1/1000000000) := by
  let a := A (log N)
  let b := B (log N) q - a
  let T := S.filter fun r : ℕ => log r ≤ b
  have ha : 400 ≤ a := by unfold a A; linarith
  have hab : a ≤ b := by unfold b B a A; linarith
  have hlow : ∀ s ∈ S, exp a < (s:ℝ) := fun s h =>
    (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
  have hsum : (∑ r ∈ T, 1/(r:ℝ)) ≤ log (b/a) + 1/1000000000 := by
    have hh := t2 g (by linarith) hab T (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hlow p h).le,
        (log_le_iff_le_exp (by exact_mod_cast (hs p h).1.pos)).mp h'⟩)
    linarith only [hh,endpoint_small (by linarith : 200 ≤ a),endpoint_small (by linarith : 200 ≤ b)]
  have hdel : (∑ r ∈ S, ∑ s ∈ S, test (scale N q r) s) =
      ∑ r ∈ T, ∑ s ∈ S, test (scale N q r) s := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r hr hr'
    have hor : b < log r := lt_of_not_ge (fun h => hr' (mem_filter.mpr ⟨hr,h⟩))
    have h₀ := hq.pos
    have h₁ := (hs r hr).1.pos
    have hX := scale_pos hn hq (hs r hr).1
    have hx : scale N q r < exp a := by
      apply (log_lt_iff_lt_exp hX).mp
      rw [scale,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
      unfold b B at hor
      linarith only [hor]
    exact sum_eq_zero fun s h => by rw [test,ite_eq_right (hx.trans (hlow s h)).not_ge]
  rw [hdel]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ 1.00052/6 * ((N:ℝ)/q)))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp := (hs r (mem_filter.mp hr).1).1
  refine (test_sum g ha (scale_pos hn hq hp) S hlow).trans_eq ?_
  unfold scale
  have := hp.pos
  have := hq.pos
  field_simp

end SignedReflection.Reciprocal.Main
