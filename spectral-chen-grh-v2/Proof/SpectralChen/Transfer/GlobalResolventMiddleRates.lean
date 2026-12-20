import SpectralChen.Transfer.GlobalResolventMiddleSpectrum
import SpectralChen.Transfer.GlobalResolventMiddleOpening
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open Real Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)

def RefPay (H u m a b : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  let f := 2^(rest I).length * vDen I * 100001 * 3 * H * S * poly u
  let d := vNum I * 100000 * 2 * m * 1000000000
  f*a ≤ A*d ∧ f*b ≤ B*d

variable {n K k x y r t H u A B m a b j : ℕ} {I : List ℕ} {G σ μ : ℝ}

theorem moment_poly (u : ℕ) : moment u = (poly u:ℝ)/1000000000 := by
  unfold moment poly SpectralChen.Intervals.Rows.Ordered.Moment.price
  push_cast
  ring

def prefactor (H u μ : ℝ) (I : List ℕ) :=
  2^(rest I).length / v I * (1.00001 * (1.5 * H / μ * moment u))

theorem product_factor (ho : ∀ p ∈ I, 3 ≤ p) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ)
    (h : 2^(rest I).length * vDen I * 100001 * 3 * H * S * poly u * a ≤
      A * (vNum I * 100000 * 2 * m * 1000000000)) :
    prefactor H u μ I * (a/(S:ℝ)) ≤ A/(S:ℝ) := by
  have h' : (2:ℝ)^(rest I).length * vDen I * 100001 * 3 * H * S * poly u * a ≤
      (A:ℝ) * (vNum I * 100000 * 2 * m * 1000000000) := by exact_mod_cast h
  obtain ⟨hn,hd,hv⟩ := ratio ho
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold prefactor
  rw [moment_poly,hv]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hμ)
      (by positivity)) (by positivity)) (by positivity)) (by positivity))
  field_simp
  linarith only [h']

theorem gap_factor {d : ℕ} (hd : 0 < d) (hg : j/(d:ℝ) ≤ G)
    (h : 12*(S*prec)^2 ≤ 100*(b*lower j (2*d))^2) :
    √0.12 * exp (-G/2) ≤ b/(S:ℝ) := by
  have h' : 12*((S:ℝ)*prec)^2 ≤ 100*((b:ℝ)*lower j (2*d))^2 := by exact_mod_cast h
  have he : √0.12 * ((S:ℝ)*prec) ≤ (b:ℝ) * lower j (2*d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.12)]
    linarith only [h']
  have hb : (b:ℝ)*lower j (2*d) ≤ (b:ℝ)*(prec*exp (G/2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (lower_le j (by positivity : 0 < 2*d)).trans
    apply mul_le_mul_of_nonneg_left _ prec_pos.le
    rw [exp_le_exp,Nat.cast_mul,Nat.cast_ofNat,show (j:ℝ)/(2*d) = (j/(d:ℝ))/2 by ring]
    exact div_le_div_of_nonneg_right hg (by norm_num)
  rw [show -G/2 = -(G/2) by ring,exp_neg,←div_eq_mul_inv,div_le_div_iff₀
    (exp_pos _) scale_pos]
  apply le_of_mul_le_mul_right _ prec_pos
  linarith only [he,hb]

def productPrice (w H u σ G μ : ℝ) : Price := fun I k =>
  2^(rest I).length / v I * debit H σ G μ u (k*w)

theorem major_product {g₀ d : ℕ} (K H u : ℕ) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ) (hσ : σ * (S:ℝ)^2 ≤ (a:ℝ)^2)
    (hd : 0 < d) (hg : g₀/(d:ℝ) ≤ G)
    (hb : 12*(S*prec)^2 ≤ 100*(b*lower g₀ (2*d))^2) :
    Major K (productPrice (1/K) H u σ G μ) (RefPay H u m a b) := by
  intro I A B ho hp k
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  obtain ⟨hn,hd',hv⟩ := ratio ho
  have hnn : 0 ≤ prefactor H u μ I := by
    have hM := moment_nonneg (show 0 ≤ (u:ℝ) by positivity)
    unfold prefactor
    rw [hv]
    positivity
  have hx : √σ ≤ a/(S:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow]
    exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr hσ⟩
  have hA := (mul_le_mul_of_nonneg_left hx hnn).trans (product_factor ho hm hμ hp.1)
  have hB := (mul_le_mul_of_nonneg_left (gap_factor hd hg hb) hnn).trans
    (product_factor ho hm hμ hp.2)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hA (exp_pos _).le)
    (mul_le_mul_of_nonneg_right hB (exp_pos _).le))
  unfold productPrice debit prefactor
  rw [show -(G+ k*(1/(K:ℝ)))/2 = -G/2 + -(k*(1/(K:ℝ)))/2 by ring,exp_add]
  exact le_of_eq (by ring)

end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.product_factor
#print axioms SpectralChen.Resolvent.Finite.Middle.gap_factor
