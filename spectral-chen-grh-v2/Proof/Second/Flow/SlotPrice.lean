import Second.Flow.ClockBlock
import SpectralChen.Transfer.GlobalResolventExpTable
import SpectralChen.Clocks.GlobalLaneGuard

namespace Second.Flow

open scoped BigOperators
open Real
noncomputable section

abbrev expLower := SpectralChen.Resolvent.Finite.lower
abbrev expPrecision := SpectralChen.Resolvent.Finite.prec
abbrev expUnit := SpectralChen.Resolvent.Finite.expUnit

def ordinaryU : ℝ := 4989/5000

def singletonMass (p : ℕ) : ℕ := ceilNat (priceScale*5000) (4989*(p-2))

def singletonAttenuation (p j k : ℕ) : ℕ :=
  ceilNat ((5000+4989*(p-2))*expPrecision*priceScale) (5000*expLower j k)

lemma singletonMass_bound (p : ℕ) (hp : 3 ≤ p) :
    ((p:ℝ)-2)⁻¹/ordinaryU ≤ singletonMass p/(priceScale:ℝ) := by
  have h := ceilNat_le_real (priceScale*5000) (4989*(p-2)) (by omega : 0<4989*(p-2))
  push_cast at h
  rw [Nat.cast_sub (by omega)] at h
  rw [le_div_iff₀ priceScale_real_pos]
  unfold ordinaryU singletonMass
  convert h using 1
  field_simp
  ring

lemma singletonAttenuation_bound (p j k : ℕ) (hp : 3 ≤ p) (hk : 0 < k)
    (hlower : 0 < expLower j k) :
    (1+ordinaryU*((p:ℝ)-2))*Real.exp (-(j:ℝ)/k) ≤ singletonAttenuation p j k/(priceScale:ℝ) := by
  have h := le_ceilNat_mul ((5000+4989*(p-2))*expPrecision*priceScale) (5000*expLower j k) (by omega : 0<5000*expLower j k)
  have hcast : (5000+4989*((p:ℝ)-2))*expPrecision*priceScale ≤ singletonAttenuation p j k*(5000*expLower j k) := by
    simpa [singletonAttenuation,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ p)] using (show ((↑((5000+4989*(p-2))*expPrecision*priceScale):ℝ)) ≤ ↑(ceilNat ((5000+4989*(p-2))*expPrecision*priceScale) (5000*expLower j k)*(5000*expLower j k)) by exact_mod_cast h)
  have ht := SpectralChen.Resolvent.Finite.lower_le j hk
  have hE := mul_le_mul_of_nonneg_left ht (show 0 ≤ (singletonAttenuation p j k:ℝ)*5000 by positivity)
  rw [show -(j:ℝ)/k = -((j:ℝ)/k) by ring,exp_neg,←div_eq_mul_inv,le_div_iff₀ priceScale_real_pos]
  rw [show (1+ordinaryU*((p:ℝ)-2))/Real.exp ((j:ℝ)/k)*priceScale =
      ((1+ordinaryU*((p:ℝ)-2))*priceScale)/Real.exp ((j:ℝ)/k) by ring]
  apply (div_le_iff₀ (exp_pos _)).mpr
  unfold ordinaryU
  apply le_of_mul_le_mul_right _ (SpectralChen.Resolvent.Finite.prec_pos)
  nlinarith only [hcast,hE]

def coarseMass (M : ℕ) : ℕ := ceilNat (M*5000) 4989

def alphaPrice (M : ℕ) : ℕ := SpectralChen.Lanes.price (coarseMass M)

lemma coarseMass_bound (M : ℕ) : (M/(priceScale:ℝ))/ordinaryU ≤ coarseMass M/(priceScale:ℝ) := by
  have h := ceilNat_le_real (M*5000) 4989 (by norm_num)
  push_cast at h
  rw [le_div_iff₀ priceScale_real_pos]
  unfold ordinaryU coarseMass
  convert h using 1
  field_simp [priceScale_real_pos.ne']
  <;> ring

lemma alphaPrice_bound (M : ℕ) (hcheck : 2*priceScale*coarseMass M+(alphaPrice M)^2 ≤ 2*priceScale*alphaPrice M) :
    Real.exp ((M/(priceScale:ℝ))/ordinaryU)-1 ≤ alphaPrice M/(priceScale:ℝ) := by
  have h := SpectralChen.Lanes.exp_price (m := coarseMass M) (a := alphaPrice M) hcheck
  have hmono : Real.exp ((M/(priceScale:ℝ))/ordinaryU)-1 ≤ Real.exp (coarseMass M/(priceScale:ℝ))-1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (coarseMass_bound M)) 1
  exact hmono.trans h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma weighted_slot_coarse (r : ι → ℝ) (hr : ∀ p, 0 < r p) (w : ι → ℝ)
    {u d d0 M : ℝ} (hu : 0 < u) (hu' : (1/2:ℝ) ≤ u) (hd : d0 ≤ d)
    (hw : ∀ p, 0 ≤ w p) (hshift : ∀ p, 0 < w p → Real.log (r p+2) ≤ d0)
    (hmass : (∑ p, w p*(r p)⁻¹) ≤ M) :
    (∑ p, influence r u w p*attenuation r p u d) ≤ (M/u)*(u*Real.exp (d0-d)) := by
  have hterm : ∀ p : ι, influence r u w p*attenuation r p u d ≤ influence r u w p*(u*Real.exp (d0-d)) := by
    intro p
    by_cases h : w p=0
    · simp [influence,h]
    · have hp : 0 < w p := lt_of_le_of_ne (hw p) (Ne.symm h)
      have he : r p+2 ≤ Real.exp d0 := by
        rw [← Real.exp_log (by linarith [hr p] : 0 < r p+2)]
        exact Real.exp_le_exp.mpr (hshift p hp)
      have hb : 1+u*r p ≤ u*Real.exp d0 := by nlinarith [mul_le_mul_of_nonneg_left he hu.le]
      apply mul_le_mul_of_nonneg_left _ (influence_nonneg r p (hr p) hu w (hw p))
      unfold attenuation
      rw [show d0-d=d0+(-d) by ring,Real.exp_add,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have hsum : (∑ p, influence r u w p) ≤ M/u := by
    unfold influence
    simp_rw [div_eq_mul_inv,←mul_assoc]
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hmass (inv_nonneg.mpr hu.le)
  calc
    _ ≤ ∑ p, influence r u w p*(u*Real.exp (d0-d)) := Finset.sum_le_sum (fun p _ => hterm p)
    _ = (∑ p, influence r u w p)*(u*Real.exp (d0-d)) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)

lemma weighted_slot_exact (r : ι → ℝ) (hr : ∀ p, 0 < r p) (w : ι → ℝ)
    {u d M W : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hw : ∀ p, 0 ≤ w p)
    (hmass : (∑ p, w p*(r p)⁻¹) ≤ M)
    (hcount : (∑ p, w p*(r p)⁻¹*(r p+1)) ≤ W) :
    (∑ p, influence r u w p*attenuation r p u d) ≤
      Real.exp (-d)*(W+(1/u-1)*M) := by
  have hcoeff : 0 ≤ 1/u-1 := by rw [sub_nonneg,le_div_iff₀ hu,one_mul]; exact hu'
  calc
    _ = Real.exp (-d)*((∑ p, w p*(r p)⁻¹*(r p+1))+(1/u-1)*(∑ p, w p*(r p)⁻¹)) := by
      rw [mul_add]
      simp_rw [Finset.mul_sum]
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      unfold influence attenuation
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hcount (mul_le_mul_of_nonneg_left hmass hcoeff)) (Real.exp_pos _).le

end
end Second.Flow
