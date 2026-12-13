import SpectralChen.EndpointPair

/-!
# Rational primitives for an absolute moment on the two-factor layer

At the three negative logarithmic coefficients we round the logarithm up.
At the other five coefficients we round down.
-/

noncomputable section
namespace SpectralChen.Absolute.PairBound
open Endpoint.Pair Real Wave

def piece1 := primitive (-0.9604) 1.28772 (-0.027889) 0 0.027889 0 (11/140)
def piece2 := primitive 195.0396 166.48772 166.382111 0 (-166.382111) (11/140) (3/20)
def piece3 := primitive 195.0396 (-197.82588) 54.656991 (-3.801924) (-3.421539) (3/20) 0.166
def piece4 := primitive (-0.9604) 0.97412 0.046991 0.000576 0.000961 0.166 (7/20)
def piece5 := primitive 0 0 0 0.06220036 0.06220036 (7/20) (1/2)

private theorem log_lower {x a b : ℝ} (hx : 0 ≤ x) (hu : x < 1)
    (he : (1+x)/(1-x) = a)
    (hb : b ≤ 2*(x+x^3/3+x^5/5+x^7/7+x^9/9)) : b ≤ log a := by
  have h := Real.sum_range_le_log_div hx hu 5
  rw [he] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h,hb]

private theorem log_upper {x a b : ℝ} (hx : 0 ≤ x) (hu : x < 1)
    (he : (1+x)/(1-x) = a)
    (hb : 2*(x+x^3/3+x^5/5+x^7/7+x^9/(1-x^2)) ≤ b) : log a ≤ b := by
  have h := Real.log_div_le_sum_range_add hx hu 4
  rw [he] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h,hb]

private theorem log0 : 0.0818300182 ≤ log (140/129) :=
  log_lower (x := 11/269) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log1 : log (129/119) ≤ 0.0806889114 :=
  log_upper (x := 5/124) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log2 : log (83/75) ≤ 0.101352495 :=
  log_upper (x := 4/79) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log3 : log (425/417) ≤ 0.0190029472 :=
  log_upper (x := 4/421) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log4 : 0.7459429502 ≤ log (175/83) :=
  log_lower (x := 46/129) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log5 : 0.2492610394 ≤ log (417/325) :=
  log_lower (x := 46/371) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log6 : 0.3566749429 ≤ log (10/7) :=
  log_lower (x := 3/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log7 : 0.2623642644 ≤ log (13/10) :=
  log_lower (x := 3/23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem numerical :
    0.626331 ≤ piece1/c + piece2/c + piece3/c + piece4/c + piece5/c := by
  norm_num [piece1,piece2,piece3,piece4,piece5,primitive,c]
  linarith only [log0,log1,log2,log3,log4,log5,log6,log7]

end SpectralChen.Absolute.PairBound
