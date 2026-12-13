import SpectralChen.EndpointBounds

/-!
# A global quartic majorant for the row penalty

The two contact parameters in the response variable are 1/4 and 7/10.
The final coefficients have a common scale of one billion and are all
rounded towards positive infinity.
-/

noncomputable section
namespace SpectralChen.Endpoint.Upper
open Wave

def hermite (r : ℝ) :=
  247662914519497612175/480390988603711731909*r +
  1692002418820250442550000/17461091523438179460851029*r^2 -
  1377797981604410000000000/52383274570314538382553087*r^3 +
  199571592500000000000000/52383274570314538382553087*r^4

def factor (z : ℝ) :=
  169092407599375000000/1441172965811135195727 +
  12868193323152109375000000/157149823710943615147659261*z +
  29218528464453125000000000/1414348413398492536328933349*z^2 +
  7795765332031250000000000/4243045240195477608986800047*z^3

theorem contact (z : ℝ) :
    hermite (limitRatio*z + z^2*(5/6)) - (z + z^2*(5/6)) =
    z * (z-1/4)^2 * (z-7/10)^2 * factor z := by
  unfold hermite factor limitRatio c
  ring

def quartic (A B : ℝ) :=
  B * (515544464 * A^3 + B * (96901298 * A^2 + B * (-26302249 * A + 3809835 * B)))

theorem majorant {r : ℝ} (hr : 0 ≤ r) :
    1000000000 * penalty limitRatio r ≤ quartic 1 r := by
  have h₁ : penalty limitRatio r ≤ hermite r := by
    apply sub_nonneg.mp
    have he := contact (response limitRatio r)
    rw [response_eq limitRatio_ge hr] at he
    have hp := response_nonneg limitRatio_ge hr
    rw [penalty,he]
    unfold factor
    positivity
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000000000)).trans ?_
  unfold hermite quartic
  linarith only [hr,sq_nonneg r,pow_nonneg hr 3,pow_nonneg hr 4]

theorem charge_bound {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) :
    1000000000 * charge limitRatio A B * A^2 ≤ quartic A B := by
  have he := mul_le_mul_of_nonneg_right (majorant (div_nonneg hb ha.le)) (pow_nonneg ha.le 4)
  rw [charge,max_eq_left (div_nonneg hb ha.le)]
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · ring
  · unfold quartic
    field_simp

end SpectralChen.Endpoint.Upper
