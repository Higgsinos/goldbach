import SpectralChen.Transfer.GlobalResolventMicroIterate

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
variable {p : Row} {I : List ℕ} {m : ℕ} {x y : ℝ}

def price (p : Row) : Tariff :=
  ⟨p.hi/400,p.deficit/10^9,p.t/10^9,p.s/10^9,p.o/10^9⟩

theorem price_nn (p : Row) : (price p).Nonneg := by
  constructor <;> unfold price <;> simp only <;> positivity

theorem roots (h : coeffCheck p = true) :
    √(price p).S ≤ (short p:ℝ)/S ∧
    √(price p).W * exp (-((gap p:ℝ)/800)/2) ≤ (space p:ℝ)/S := by
  simp only [coeffCheck,decide_eq_true_eq] at h
  have hS := scale_pos
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    change (p.s:ℝ)/10^9 ≤ _
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h.2.1
  have hprec := prec_pos
  have he := lower_le (gap p) (by decide : 0 < 1600)
  have hb : (p.o:ℝ)*(S*(prec:ℝ))^2 ≤ ((space p:ℝ)*lower (gap p) 1600)^2*10^9 := by
    exact_mod_cast h.2.2
  have hw : √((p.o:ℝ)/10^9) * (S*prec:ℝ) ≤ (space p:ℝ)*lower (gap p) 1600 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hb
  have hh := hw.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  change √((p.o:ℝ)/10^9) * _ ≤ _
  rw [show -((gap p:ℝ)/800)/2 = -((gap p:ℝ)/↑(1600:ℕ)) by push_cast; ring,exp_neg]
  field_simp at hh ⊢
  linarith only [hh]

theorem polynomial (p : Row) (x : ℝ) :
    (price p).moment (32*x) =
      eval3 (poly0 p.deficit p.t) (poly1 p.deficit p.t) (poly2 p.t) x / 10^21 := by
  unfold Tariff.moment SpectralChen.Intervals.Rows.Ordered.Moment.price
    price eval3 poly0 poly1 poly2
  push_cast
  ring

def pref (p : Row) (I : List ℕ) (m : ℕ) : ℝ :=
  1.00001*1.5*(price p).H/(v I*(m/(S:ℝ)))

def factor (p : Row) (I : List ℕ) := 100001*3*p.hi*vDen I*S
def divisor (I : List ℕ) (m : ℕ) := 100000*2*400*vNum I*m*10^21

theorem project (p : Row) (hm : 0 < m) (ho : ∀ q ∈ I, 3 ≤ q)
    (a b c w : ℕ) (hx : 0 ≤ x) :
    pref p I m * (eval3 a b c x / 10^21) * ((w:ℝ)/S) ≤
      eval3 (ceilQuot (factor p I*w*a) (divisor I m))
        (ceilQuot (factor p I*w*b) (divisor I m))
        (ceilQuot (factor p I*w*c) (divisor I m)) x / S := by
  obtain ⟨hn,hd,hv⟩ := ratio ho
  have hs := scale_pos
  have hpos : 0 < divisor I m := by unfold divisor; positivity
  have h₀ := rounded (factor p I*w*a) hpos
  have h₁ := rounded (factor p I*w*b) hpos
  have h₂ := rounded (factor p I*w*c) hpos
  apply le_trans _ (div_le_div_of_nonneg_right (add_le_add
    (add_le_add h₀ (mul_le_mul_of_nonneg_right h₁ hx))
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) hs.le)
  unfold pref factor divisor eval3 price
  rw [hv]
  push_cast
  exact le_of_eq (by field_simp; ring)

theorem origin {d : ℕ} (h : coeffCheck p = true) (hm : 0 < m)
    (ho : ∀ q ∈ I, 3 ≤ q) (hx : 0 ≤ x) :
    pref p I m * term (price p) ((gap p:ℝ)/800) (32*x) y d ≤
      (startFee p m I).eval (x+log d/32) (1/√d) y := by
  have hx' := add_nonneg hx (div_nonneg (log_natCast_nonneg d) (by norm_num : (0:ℝ) ≤ 32))
  let X := x + log d/32
  have ht : 0 ≤ (price p).moment (32*X) :=
    (price_nn _).positive (mul_nonneg (by norm_num) hx')
  have hpf : 0 ≤ pref p I m := by
    obtain ⟨_,_,hv⟩ := ratio ho
    unfold pref price
    rw [hv]
    positivity
  have hbound (w : ℕ) := project p hm ho (poly0 p.deficit p.t) (poly1 p.deficit p.t)
    (poly2 p.t) w hx'
  rw [←polynomial] at hbound
  have hm' := mul_nonneg hpf ht
  have h₀ := (mul_le_mul_of_nonneg_left (roots h).1 hm').trans (hbound (short p))
  have h₁ := (mul_le_mul_of_nonneg_left (roots h).2 hm').trans (hbound (space p))
  have he := add_le_add (mul_le_mul_of_nonneg_right h₀ (exp_pos (-y)).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ 1/√d)) (exp_pos (-y/2)).le)
  apply le_trans _ he
  unfold term
  rw [show 32*x+log d = 32*X by unfold X; ring]
  exact le_of_eq (by unfold X; ring)

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.origin
