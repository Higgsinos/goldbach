import Second.Frames.MiddleNormalize

/-! The same actual divisor set controls the finite trace correction and
ordinary inactive credit. Its cardinality is bounded by the logarithm
of the fixed even target. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem divisors_card_log {N : ℕ} (hN : 0<N) {Z : ℝ} (hZ : 0<Z) (P : Finset ℕ)
    (hP : P⊆N.primeFactors) (hgt : ∀ p∈P,exp Z<(p:ℝ)) :
    (P.card:ℝ)≤log N/Z := by
  have hprod : (∏ p∈P,p)∣N := (prod_dvd_prod_of_subset _ _ (fun p=>p) hP).trans N.prod_primeFactors_dvd
  have hp : (exp Z)^P.card≤(N:ℝ) := by
    refine (show (exp Z)^P.card≤∏ p∈P,(p:ℝ) by rw [←prod_const]; exact prod_le_prod₀ (fun _ _=>by positivity) (fun p hp=>(hgt p hp).le)).trans ?_
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hN hprod
  rw [←exp_nat_mul] at hp
  have hh :=(le_log_iff_exp_le (by exact_mod_cast hN : (0:ℝ)<N)).mpr hp
  exact (le_div_iff₀ hZ).mpr hh

theorem divisors_reciprocal_log {N : ℕ} (hN : 0<N) {Z : ℝ} (hZ : 0<Z) (P : Finset ℕ)
    (hP : P⊆N.primeFactors) (hgt : ∀ p∈P,exp Z<(p:ℝ)) {b : ℝ} (hb : log N≤b) :
    (∑ p∈P,1/((p:ℝ)-1))≤b/(Z*(exp Z-1)) := by
  have hz : 1<exp Z := one_lt_exp_iff.mpr hZ
  have hc := divisors_card_log hN hZ P hP hgt
  calc
    _ ≤ ∑ p∈P,1/(exp Z-1) := sum_le_sum (fun p hp=>div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [hgt p hp]))
    _ = (P.card:ℝ)/(exp Z-1) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (b/Z)/(exp Z-1) := div_le_div_of_nonneg_right (hc.trans (div_le_div_of_nonneg_right hb hZ.le)) (by linarith)
    _ = _ := by rw [div_div]

theorem inactiveMark_bound {N : ℕ} (hN : 0<N) {Z Y b : ℝ} (hZ : 0<Z) (hb : log N≤b) :
    Second.Early.inactiveMark N Z Y≤b/(Z*(exp Z-1)) := by
  let P:=Second.Early.inactiveBand N Z Y
  have hP : P⊆N.primeFactors := by
    intro p hp
    obtain ⟨_,hpr,hd,_,_⟩:=mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpr,hd,hN.ne'⟩
  have hgt : ∀ p∈P,exp Z<(p:ℝ) := by
    intro p hp
    obtain ⟨_,hpr,_,h,_⟩:=mem_filter.mp hp
    exact (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : (0:ℝ)<p)).mp h
  exact divisors_reciprocal_log hN hZ P hP hgt hb

theorem tailLoss_bound {N U : ℕ} (hN : 0<N) {Z b : ℝ} (hZ : 0<Z) (hb : log N≤b)
    (hcap : b/(Z*(exp Z-1))<1) :
    tailLoss N (exp Z) U≤1/(1-b/(Z*(exp Z-1))) := by
  let T:=middleTail N (exp Z) U
  have hP : T⊆N.primeFactors := fun p hp=>(mem_filter.mp (mem_filter.mp hp).1).1
  have hgt : ∀ p∈T,exp Z<(p:ℝ) := fun p hp=>(mem_filter.mp hp).2.1
  have hsum:=divisors_reciprocal_log hN hZ T hP hgt hb
  have h3 : ∀ p∈T,3≤p := by intro p hp; have h:=(middleDivisors_prime (mem_filter.mp hp).1).2; omega
  have hprod:=removedProduct_additive h3
  have hpos : 0<1-b/(Z*(exp Z-1)) := sub_pos.mpr hcap
  have hbnd : 1-b/(Z*(exp Z-1))≤removedProduct T := by linarith only [hprod,hsum]
  unfold tailLoss
  rw [←removedProduct_inv h3,←one_div]
  exact div_le_div_of_nonneg_left zero_le_one hpos hbnd

theorem middle_credit_absorb {x T d : ℝ} (hT : 0≤T) (hT' : T≤0.30) (hd : 0≤d) (hd' : d≤0.30)
    (hx : x≤1/(1-d)) : x*T≤T+d/2 := by
  refine (mul_le_mul_of_nonneg_right hx hT).trans ?_
  have hden : 0<1-d := by linarith
  rw [one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ hden]
  have h :=mul_nonneg hd (show 0≤(1-d)/2-T by linarith)
  nlinarith only [h]

end
end Second.Frames

