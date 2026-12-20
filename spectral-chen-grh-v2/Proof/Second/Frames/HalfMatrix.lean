import Second.Frames.HalfRectangles
import Second.Frames.TraceConstants

/-! Summing the entire Gram error on the half-line. The l and sqrt(l)
terms in the source estimate are combined before taking the squared trace. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier

theorem level_union_upper {K N U : ℕ} {d e : Finset ℕ}
    (hd : d∈labels K N U) (he : e∈labels K N U) :
    level (d∪e) ≤ U^2 := by
  have h1 := label_level_le hd
  have h2 := label_level_le he
  have h3 : 0 < level (d∩e) := label_level_pos (labels_of_subset hd inter_subset_left)
  have hh : level (d∪e)*level (d∩e)=level d*level e := prod_union_inter
  calc
    _ ≤ level (d∪e)*level (d∩e) := Nat.le_mul_of_pos_right _ h3
    _ = _ := hh
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul h1 h2

theorem half_log_modulus {N : ℕ} (hL : 4600 ≤ log N)
    {d e : Finset ℕ} (hd : d∈labels 15 N (halfU (log N)))
    (he : e∈labels 15 N (halfU (log N))) :
    log ((15*level (d∪e):ℕ):ℝ) ≤ log N/2 := by
  let L := log N
  have hl : (level (d∪e):ℝ) ≤ (halfU L:ℝ)^2 := by
    exact_mod_cast (level_union_upper hd he)
  have hpos : 0 < (level (d∪e):ℝ) := by
    have hd' : d∈labels (level halfBase) N (halfU L) := by rwa [halfBase_level]
    have he' : e∈labels (level halfBase) N (halfU L) := by rwa [halfBase_level]
    have hp := union_primes hd' he'
    exact_mod_cast (level_pos hp)
  have hh := (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤15)).trans_lt
    (half_modulus_bound L hL)
  rw [← exp_nat_mul] at hh
  have hlog := (log_lt_iff_lt_exp (by positivity : 0 < 15*(level (d∪e):ℝ))).mpr hh
  push_cast
  norm_num at hlog
  linarith

theorem half_price {L x : ℝ} (hL : 4600 ≤ L) (hx : 0≤x) (hx' : x≤L/2) :
    Moment.price (33+1*x) 1 ≤ L^2 := by
  have h1 : 0≤33+x := by linarith
  have h2 : 33+x ≤ 0.51*L := by linarith
  have h3 := pow_le_pow_left₀ h1 h2 2
  unfold Moment.price
  nlinarith only [h2,h3,hL,show 4600*L ≤ L^2 by nlinarith]

theorem halfU_square_ge (L : ℝ) (hL : 4600 ≤ L) : exp (L/3) ≤ (halfU L:ℝ)^2 := by
  have hsmall : exp (L/6) + 1 ≤ exp (0.2425*L) := by
    have hh : 2 ≤ exp ((0.2425-1/6)*L) := by linarith [add_one_le_exp ((0.2425-1/6)*L)]
    calc
      _ ≤ 2*exp (L/6) := by linarith [one_le_exp_iff.mpr (by linarith : 0≤L/6)]
      _ ≤ exp ((0.2425-1/6)*L)*exp (L/6) := by gcongr
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hl : exp (L/6) ≤ (halfU L:ℝ) := by
    unfold halfU
    have h := Nat.lt_floor_add_one (exp (0.2425*L))
    linarith
  have hp := pow_le_pow_left₀ (exp_pos _).le hl 2
  rw [← exp_nat_mul] at hp
  norm_num at hp
  convert hp using 1 <;> ring

theorem half_error_entry (f : AsymFrame) {N Q : ℕ} (hN : 0 < N) (hL : 4600 ≤ log N)
    (hf : f.primes) (ha : 0≤f.a) (ha' : f.a≤1/4) (hb : f.kernel.b=log N)
    (hodd : ∀ q∈f.short, Odd q) (hQ : ∀ q∈f.short,q≤Q)
    (hmass : mass f.short ≤ 2) (hspacing : spacing f.short Q ≤ 4*exp (log N/3))
    (hunit : ∀ i∈f.sample,(prod i).Coprime 15)
    (ht : ∀ m : ℕ, ∀ (hm : NeZero m), (m:ℝ)≤15*(halfU (log N):ℝ)^2 →
      @AsymFrame.T5all f m 1 33)
    {d e : Finset ℕ} (hd : d∈labels 15 N (halfU (log N)))
    (he : e∈labels 15 N (halfU (log N))) :
    |f.jointGram N halfBase d e - (if d=e then f.principalOrdered N d else 0)| ≤
      6*(log N)^3 * exp (-0.015*log N) * singleWeight d e *
        √(6*(level (d∪e):ℝ)/(halfU (log N):ℝ)^2) := by
  let L := log N
  let U := halfU L
  let l := level (d∪e)
  have hu : 0 < (U:ℝ) := by exact_mod_cast (show 0<U from by have := halfU_ge L hL; omega)
  have hd' : d ∈ labels (level halfBase) N U := by rwa [halfBase_level]
  have he' : e ∈ labels (level halfBase) N U := by rwa [halfBase_level]
  have hl : 0 < l := level_pos (union_primes hd' he')
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hle : (l:ℝ)≤(U:ℝ)^2 := by exact_mod_cast level_union_upper hd he
  letI : NeZero (level halfBase*l) := ⟨mul_ne_zero (by rw [halfBase_level]; decide) hl.ne'⟩
  have hcap : ((level halfBase*l:ℕ):ℝ) ≤ 15*(U:ℝ)^2 := by
    push_cast
    rw [halfBase_level]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hmat := f.concrete_matrix_bound_all hN hf ha halfBase_primes hd' he'
    (halfAlpha_pos N) hodd hQ (by simpa [halfBase_level] using hunit)
    (by norm_num : 0≤(1:ℝ)) (by norm_num : 0≤(33:ℝ))
    (ht (level halfBase*l) inferInstance hcap)
  have hlog : log ((level halfBase*l:ℕ):ℝ) ≤ L/2 := by
    rw [halfBase_level]
    exact half_log_modulus hL hd he
  have hp := half_price hL (log_natCast_nonneg (level halfBase*l)) hlog
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hcost : f.cost l Q ≤ √(6*(U:ℝ)^2/(l:ℝ)) := by
    unfold AsymFrame.cost
    apply Real.sqrt_le_sqrt
    have hh1 := div_le_div_of_nonneg_right hspacing hl'.le
    have heY := halfU_square_ge L hL
    have h2 := mul_le_mul_of_nonneg_left heY (by norm_num : (0:ℝ)≤4)
    have h3 := mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ)≤2)
    calc
      _ ≤ 2+4*exp (L/3)/(l:ℝ) := add_le_add hmass hh1
      _ = (2*(l:ℝ)+4*exp (L/3))/(l:ℝ) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h2,h3]) hl'.le
  have hφ : ((l.totient):ℝ) ≤ l := by exact_mod_cast Nat.totient_le l
  have hS : 0≤ singleWeight d e := by unfold singleWeight colH; exact prod_nonneg fun p hp => by unfold localH; positivity
  have hprice_nonneg : 0≤Moment.price (33+1*log ((level halfBase*l:ℕ):ℝ)) 1 := by
    have := log_natCast_nonneg (level halfBase*l)
    unfold Moment.price
    positivity
  have hN6 : 0 ≤ (N:ℝ)/6 := by positivity
  refine hmat.trans ?_
  rw [show (2:ℝ)^halfBase.card = 4 by rw [halfBase_card]; norm_num, hb]
  change 4*singleWeight d e * (f.a*L*(l.totient:ℝ)*f.cost l Q*
    (√(N:ℝ)*Moment.price (33+1*log ((level halfBase*l:ℕ):ℝ)) 1))/((N:ℝ)/6) ≤
      6*L^3*exp (-0.015*L)*singleWeight d e*√(6*(l:ℝ)/(U:ℝ)^2)
  have hbound :
      4*singleWeight d e * (f.a*L*(l.totient:ℝ)*f.cost l Q *
        (√(N:ℝ)*Moment.price (33+1*log ((level halfBase*l:ℕ):ℝ)) 1)) / ((N:ℝ)/6) ≤
        4*singleWeight d e * ((1/4)*L*(l:ℝ)*√(6*(U:ℝ)^2/(l:ℝ)) *
          (√(N:ℝ)*L^2)) / ((N:ℝ)/6) := by
    have hL0 : 0≤L := by dsimp [L]; linarith
    have hcost0 : 0≤f.cost l Q := sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_right ha' hL0
    have h2 := mul_le_mul h1 hφ (Nat.cast_nonneg _) (by positivity : (0:ℝ)≤1/4*L)
    have h3 := mul_le_mul h2 hcost hcost0 (by positivity : (0:ℝ)≤(1/4)*L*l)
    have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left hp (sqrt_nonneg (N:ℝ)))
      (mul_nonneg (sqrt_nonneg (N:ℝ)) hprice_nonneg) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity : 0≤4*singleWeight d e)) hN6
  refine hbound.trans ?_
  have hidentity : (l:ℝ)*√(6*(U:ℝ)^2/(l:ℝ)) = (U:ℝ)^2*√(6*(l:ℝ)/(U:ℝ)^2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hu.ne',hl'.ne']
  rw [show 4*singleWeight d e*((1/4)*L*(l:ℝ)*√(6*(U:ℝ)^2/(l:ℝ))*(√(N:ℝ)*L^2))/((N:ℝ)/6) =
    6*L^3*singleWeight d e*((l:ℝ)*√(6*(U:ℝ)^2/(l:ℝ)))/√(N:ℝ) by
      have hs := Real.sq_sqrt hN'.le
      field_simp [(Real.sqrt_pos.2 hN').ne',hN'.ne']
      rw [hs]]
  rw [hidentity]
  have hUexp : (U:ℝ)^2/√(N:ℝ) ≤ exp (-0.015*L) := by
    have hh := pow_le_pow_left₀ hu.le (halfU_le_exp L) 2
    rw [← exp_nat_mul] at hh
    rw [show √(N:ℝ)=exp (L/2) by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
      rw [Real.sq_sqrt hN'.le, pow_two, ← exp_add, show L/2+L/2=L by ring]
      exact (exp_log hN').symm]
    refine (div_le_div_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
    rw [← exp_sub]; congr 1; push_cast; ring
  calc
    _ = 6*L^3 * ((U:ℝ)^2/√(N:ℝ))*singleWeight d e*√(6*(l:ℝ)/(U:ℝ)^2) := by ring
    _ ≤ _ := by gcongr <;> positivity

end
end Second.Frames




