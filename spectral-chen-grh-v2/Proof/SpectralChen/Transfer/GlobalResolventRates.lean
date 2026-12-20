import SpectralChen.Transfer.GlobalResolventExpTable
import SpectralChen.Transfer.GlobalResolventHeadPrime
import SpectralChen.Clocks.GlobalLaneRun

/-! Pure integer tests for the coefficients in the two initial prices. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)

def vNum (I : List ℕ) : ℕ := (I.map (fun p : ℕ => p-2)).prod
def vDen (I : List ℕ) : ℕ := (I.map (fun p : ℕ => p-1)).prod

def polynomial (H : ℕ) := 259*(12+5*H)^2 + 12960*(12+5*H) + 188400

def PrimePay (H : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  S * 6 * 100001 * 2^I.length * (25000*H + 601*193) ≤ A * (100000*193000)

def ProductPay (H m a b : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  let f := 2^I.length * vDen I * 100001 * 3 * H * S * polynomial H
  let d := vNum I * 100000 * 2 * m * 400000
  f*a ≤ A*d ∧ f*b ≤ B*d

variable {n K k x y r t H A B m a b j : ℕ} {I : List ℕ} {G σ μ : ℝ}

theorem scale_pos : 0 < (S:ℝ) := Nat.cast_pos.mpr spos

theorem ratio (ho : ∀ p ∈ I, 3 ≤ p) :
    0 < vNum I ∧ 0 < vDen I ∧ v I = (vNum I:ℝ)/vDen I := by
  induction I with
  | nil => simp [v,vNum,vDen]
  | cons p I ih =>
    obtain ⟨h₁,h₂,hv⟩ := ih fun p hp => ho p (List.mem_cons_of_mem _ hp)
    have h := ho p List.mem_cons_self
    have hn : vNum (p::I) = (p-2)*vNum I := by simp [vNum]
    have hd : vDen (p::I) = (p-1)*vDen I := by simp [vDen]
    rw [hn,hd]
    refine ⟨Nat.mul_pos (by omega) h₁,Nat.mul_pos (by omega) h₂,?_⟩
    have hp : (3:ℝ) ≤ p := by exact_mod_cast h
    have hp' : 0 < (p:ℝ)-1 := by linarith
    rw [v,hv,g,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 2 ≤ p by omega),
      Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one,Nat.cast_ofNat]
    field_simp
    ring

theorem moment_poly (H : ℕ) : moment H = (polynomial H:ℝ)/400000 := by
  unfold moment polynomial SpectralChen.Intervals.Rows.Ordered.Moment.price
  push_cast
  ring

theorem prime_factor (h : PrimePay H I A B) :
    6*1.00001*2^I.length * (eta*((H:ℝ)/2)+0.601) ≤ A/(S:ℝ) := by
  have hr : (S:ℝ) * 6 * 100001 * 2^I.length * (25000*H + 601*193) ≤
      (A:ℝ) * (100000*193000) := by
    unfold PrimePay at h
    exact_mod_cast h
  unfold eta
  rw [le_div_iff₀ scale_pos]
  linarith only [hr]

def prefactor (H μ : ℝ) (I : List ℕ) :=
  2^I.length / v I * (1.00001 * (1.5 * H / μ * moment H))

theorem product_factor (ho : ∀ p ∈ I, 3 ≤ p) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ)
    (h : 2^I.length * vDen I * 100001 * 3 * H * S * polynomial H * a ≤
      A * (vNum I * 100000 * 2 * m * 400000)) :
    prefactor H μ I * (a/(S:ℝ)) ≤ A/(S:ℝ) := by
  have h' : (2:ℝ)^I.length * vDen I * 100001 * 3 * H * S * polynomial H * a ≤
      (A:ℝ) * (vNum I * 100000 * 2 * m * 400000) := by exact_mod_cast h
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
    (h : 2*(S*prec)^2 ≤ (b*lower j (2*d))^2) :
    √2 * exp (-G/2) ≤ b/(S:ℝ) := by
  have h' : 2*((S:ℝ)*prec)^2 ≤ ((b:ℝ)*lower j (2*d))^2 := by exact_mod_cast h
  have he : √2 * ((S:ℝ)*prec) ≤ (b:ℝ) * lower j (2*d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact h'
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

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.product_factor
#print axioms SpectralChen.Resolvent.Finite.gap_factor
