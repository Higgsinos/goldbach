import Second.Frames.MiddleMomentProduct

/-! The homogeneous degree-three polynomials used to read the exact
positive quotient-block moments. Their monotonicity is purely scalar. -/
namespace Second.Frames
open Real

def triplePolynomial (a b c x y z : ℝ) (i : ℕ) : ℝ :=
  if i=0 then a*x^2 else if i=1 then b*x^2+2*a*x*y else c*x^2+4*b*x*y+2*a*x*z+2*a*y^2

theorem triplePolynomial_mono {a b c x y z A B C X Y Z : ℝ} {i : ℕ} (hi : i≤2)
    (ha : a≤A) (hb : b≤B) (hc : c≤C) (hx : x≤X) (hy : y≤Y) (hz : z≤Z)
    (ha0 : 0≤a) (hb0 : 0≤b) (hc0 : 0≤c) (hx0 : 0≤x) (hy0 : 0≤y) (hz0 : 0≤z) :
    triplePolynomial a b c x y z i≤triplePolynomial A B C X Y Z i := by
  have hA:=ha0.trans ha
  have hB:=hb0.trans hb
  have hC:=hc0.trans hc
  have hX:=hx0.trans hx
  have hY:=hy0.trans hy
  have hZ:=hz0.trans hz
  have hxx:=pow_le_pow_left₀ hx0 hx 2
  have hyy:=pow_le_pow_left₀ hy0 hy 2
  have haXX:=mul_le_mul ha hxx (sq_nonneg _) hA
  have hbXX:=mul_le_mul hb hxx (sq_nonneg _) hB
  have hcXX:=mul_le_mul hc hxx (sq_nonneg _) hC
  have hAx:=mul_le_mul ha hx hx0 hA
  have hBx:=mul_le_mul hb hx hx0 hB
  have hAxy:=mul_le_mul hAx hy hy0 (mul_nonneg hA hX)
  have hBxy:=mul_le_mul hBx hy hy0 (mul_nonneg hB hX)
  have hAxz:=mul_le_mul hAx hz hz0 (mul_nonneg hA hX)
  have hAyy:=mul_le_mul ha hyy (sq_nonneg _) hA
  interval_cases i
  · exact haXX
  · unfold triplePolynomial
    simp only [show (1:ℕ)≠0 by decide,ite_false,ite_true]
    nlinarith only [hbXX,hAxy]
  · unfold triplePolynomial
    simp only [show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
    nlinarith only [hcXX,hBxy,hAxz,hAyy]

theorem triplePolynomial_scale (a b c x y z S : ℝ) {i : ℕ} (hi : i≤2) :
    triplePolynomial (a/S) (b/S) (c/S) (x/S) (y/S) (z/S) i=triplePolynomial a b c x y z i/S^3 := by
  by_cases hS:S=0
  · simp [hS,triplePolynomial]
  · interval_cases i <;> unfold triplePolynomial <;> simp only [ite_true,ite_false,show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide] <;> field_simp [hS] <;> ring

end Second.Frames


