import Second.Rows.Majorant
import Second.Rows.CommonTransfer

/-! Small positive resolvent strengths on the finite short and middle
ranges. Their complete pair and BBH corrections are controlled by the
actual dimension and pointwise row weights. -/
noncomputable section
namespace Second.Rows
open Finset Real
open scoped Classical

theorem F_ge_small {h : ℝ} {k : ℕ} (hh : 64 ≤ h) : -(1/1000000:ℝ) ≤ lowF (h*k) := by
  by_cases hk : k = 0
  · norm_num [hk,low_zero]
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hs : 64 ≤ h*k := hh.trans (by simpa using mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ h))
    let s := h*(k:ℝ)
    have hs' : 64 ≤ s := hs
    have h1 : 0 < s-1 := by linarith
    have h0 : 0 < s := by linarith
    have hd : 0 < 1+16*s*(s-1)*(s-1/2)^2 := by positivity
    have hsq : (63:ℝ)^2 ≤ (s-1/2)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hp := mul_le_mul (show (64:ℝ) ≤ s by linarith) hsq (by positivity) h0.le
    have hp2 : (1000000:ℝ) ≤ 16*s*(s-1/2)^2 := by nlinarith only [hp]
    have hp3 := mul_le_mul_of_nonneg_right hp2 h1.le
    change -(1/1000000:ℝ) ≤ (1-s)/(1+16*s*(s-1)*(s-1/2)^2)
    apply (le_div_iff₀ hd).2
    nlinarith only [hp3]

theorem kappa_le_twice {θ : ℝ} (ht : 0 ≤ θ) : kappa θ ≤ 2*θ := by
  unfold kappa cPlus deltaSq
  have h : 0 < 1+4*θ := by positivity
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  rw [show (1/2+θ)*(8*θ/(1+4*θ)) = ((1/2+θ)*(8*θ))/(1+4*θ) by ring]
  apply (div_le_iff₀ h).2
  nlinarith [sq_nonneg θ]

def shortTheta (B : ℝ) (N : ℕ) (b : ℝ) : ℝ := B/(10000*(N:ℝ)*b)

theorem shortTheta_range {B b : ℝ} {N : ℕ} (hN : 0 < N) (hb : 14 ≤ b)
    (hB : 0 < B) (hBN : B ≤ (N:ℝ)/6) :
    0 < shortTheta B N b ∧ shortTheta B N b ≤ 1/15000 := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hb' : 0 < b := by linarith
  unfold shortTheta
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left hb hn.le
    nlinarith only [h,hBN,hn]

namespace Cell
variable {N : ℕ} (c : Cell N)

def massCap : ℝ := (N:ℝ)*c.b/(4*c.Bstar)

theorem weightMass_cap (hb : 0 < c.b) :
    c.average (fun _ => 1) ≤ c.massCap := by
  unfold average massCap
  have hs : (∑ t ∈ sample N, weight N t*1) ≤ (N:ℝ)*(c.b/4) := by
    calc
      _ ≤ ∑ t ∈ sample N, c.b/4 := by
        apply sum_le_sum
        intro t ht
        simp only [mul_one]
        linarith [(weight_bounds ht).2,c.log_le_b]
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have hc : (sample N).card ≤ N := (card_le_card (filter_subset _ _)).trans (by simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  exact (div_le_div_of_nonneg_right hs c.positiveNorm.le).trans_eq (by ring)

theorem average_upper_constant {A : ℝ} (hb : 0 < c.b) (hA : 0 ≤ A) (f : ℕ → ℝ)
    (hf : ∀ t ∈ sample N, f t ≤ A) : c.average f ≤ A*c.massCap := by
  have hs :
      c.average f ≤ A*c.average (fun _ => 1) := by
    unfold average
    rw [← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ c.positiveNorm.le
    refine sum_le_sum fun t ht => ?_
    rw [mul_one,mul_comm A]
    exact mul_le_mul_of_nonneg_left (hf t ht) (weight_bounds ht).1
  exact hs.trans (mul_le_mul_of_nonneg_left (c.weightMass_cap hb) hA)

theorem average_lower_constant {A : ℝ} (hb : 0 < c.b) (hA : 0 ≤ A) (f : ℕ → ℝ)
    (hf : ∀ t ∈ sample N, -A ≤ f t) : -A*c.massCap ≤ c.average f := by
  have h := c.average_upper_constant hb hA (fun t => -f t) (fun t ht => by linarith [hf t ht])
  have he : c.average (fun t => -f t) = -c.average f := by
    unfold average
    simp only [mul_neg, sum_neg_distrib,neg_div]
  rw [he] at h
  linarith

theorem reflected_weight_cap (hb : 0 < c.b) {t : ℕ} (ht : t ∈ sample N) :
    reflectedWeight N t c.b ≤ c.b/4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := (mem_sample.mp ht).1; omega)
  let x : ℝ := ((N-t:ℕ):ℝ)/N
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast Nat.sub_le N t)
  have hw : 0 ≤ w x := by unfold w; positivity
  have hw' : w x ≤ 1/4 := by unfold w; nlinarith [sq_nonneg (x-1/2)]
  have hp : 0 ≤ (x+x^2/2+x^3/3+x^4/4)/c.b := by positivity
  unfold reflectedWeight W
  change c.b*(w x*(1-(x+x^2/2+x^3/3+x^4/4)/c.b)) ≤ c.b/4
  calc
    _ ≤ c.b*w x := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw (sub_le_self _ hp)) hb.le
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hw' hb.le]

theorem G₃_crude (hb : 0 < c.b) :
    c.G₃ ≤ c.massCap/3 := by
  unfold G₃ massCap
  have hs : (∑ t ∈ sample N, reflectedWeight N t c.b/6*gOrders (N-t) c.Z c.M c.Y) ≤
      (N:ℝ)*(c.b/12) := by
    calc
      _ ≤ ∑ t ∈ sample N, c.b/12 := by
        refine sum_le_sum fun t ht => ?_
        have hgo : gOrders (N-t) c.Z c.M c.Y ≤ 2 := by unfold gOrders; split_ifs <;> norm_num
        have hgo' : (gOrders (N-t) c.Z c.M c.Y:ℝ) ≤ 2 := by exact_mod_cast hgo
        have hw := c.reflected_weight_cap hb ht
        have h := mul_le_mul (show reflectedWeight N t c.b/6 ≤ c.b/24 by linarith)
          hgo' (Nat.cast_nonneg _) (by positivity)
        linarith only [h]
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have hc : (sample N).card ≤ N := (card_le_card (filter_subset _ _)).trans (by simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  exact (div_le_div_of_nonneg_right hs c.positiveNorm.le).trans_eq (by ring)

theorem short_theta_mass (hN : 0 < N) (hb : 0 < c.b)
    (hθeq : c.θ = shortTheta c.Bstar N c.b) : c.θ*c.massCap = 1/40000 := by
  rw [hθeq]
  unfold shortTheta massCap
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hn,hb.ne',c.positiveNorm.ne']
  <;> ring

/-- The entire additional pair and BBH price is below .00210 on a short
cell. This inequality uses actual mode masses, irrespective of the
signs of the individual paired spectral responses. -/
theorem short_positive_count (hN : 0 < N) (hb : 0 < c.b)
    (hθeq : c.θ = shortTheta c.Bstar N c.b)
    (hC : ∀ t ∈ sample N, 0 ≤ c.Cmass t ∧ c.Cmass t ≤ 81)
    (hB : ∀ t ∈ sample N, 0 ≤ c.Bmass t ∧ c.Bmass t ≤ 81)
    (hgap : 0.00210 < c.average c.FF - c.average (fun t => c.J t*c.VV t) -
      (1+2*c.θ)*c.F₃) : 0 < SignedReflection.Rj N 1 + SignedReflection.Rj N 2 := by
  have hpairC : -(81*(1/1000000:ℝ))*c.massCap ≤
      c.average (fun t => c.Cmass t*c.FF t) := by
    apply c.average_lower_constant hb (by norm_num)
    intro t ht
    have hF := F_ge_small (k:=K (N-t) c.Z) c.height_bound
    have h1 := mul_le_mul_of_nonneg_left hF (hC t ht).1
    have h2 := mul_le_mul_of_nonpos_right (hC t ht).2 (by norm_num : -(1/1000000:ℝ) ≤ 0)
    unfold FF
    linarith only [h1,h2]
  have hpairB : c.average (fun t => c.Bmass t*c.VV t) ≤ 81*c.massCap := by
    apply c.average_upper_constant hb (by norm_num)
    intro t ht
    have hV := (le_abs_self _).trans (V_abs_le_one (k:=K (N-t) c.Z) c.height_bound)
    exact (mul_le_of_le_one_right (hB t ht).1 hV).trans (hB t ht).2
  have hmB := c.average_upper_constant hb (A:=81) (by norm_num) c.Bmass (fun t ht => (hB t ht).2)
  have hG := c.G₃_crude hb
  have hθ := c.theta_nonneg
  have hk : 0 ≤ kappa c.θ := (parameter_bounds hθ c.theta_max).2.2.2.2
  have hm : 0 ≤ c.massCap := by unfold massCap; have := c.positiveNorm; positivity
  have hκ := kappa_le_twice hθ
  have hcost := c.short_theta_mass hN hb hθeq
  have hh0 : 0 < c.h := by linarith [c.height_bound]
  have heh : eh c.h ≤ 1/1000000 := by
    unfold eh
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤64) c.height_bound 4
    nlinarith only [hp]
  have heh0 : 0 ≤ eh c.h := by unfold eh; positivity
  have hC' := mul_le_mul_of_nonneg_left hpairC hk
  have hC'' := mul_le_mul_of_nonpos_right hκ (show -(81*(1/1000000:ℝ))*c.massCap ≤ 0 by nlinarith)
  have hB' := mul_le_mul_of_nonneg_left hpairB (show 0 ≤ (503/500:ℝ)*c.θ by positivity)
  have hB'' := mul_le_mul_of_nonneg_left hmB (show 0 ≤ (503/500:ℝ)*c.θ*eh c.h by positivity)
  have hB''' := mul_le_mul_of_nonneg_right heh (show 0 ≤ (503/500:ℝ)*c.θ*(81*c.massCap) by positivity)
  have hG' := mul_le_mul_of_nonneg_left hG (show 0 ≤ 6*c.θ by positivity)
  apply c.positive_count_real_weight hb
  have h := c.lower_observed
  nlinarith only [hgap,hC',hC'',hB',hB'',hB''',hG',hcost,h]

end Cell
end Second.Rows

