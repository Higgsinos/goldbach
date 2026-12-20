import Second.Frames.TraceCancellation
import Second.Frames.HalfMatrix

/-! On the half-line the possible prime factors of N above the cutoff
cost at most a fixed small multiplicative loss. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows
open SignedReflection.Targets

theorem densityProduct_additive {P : Finset ℕ} (hP : ∀ p∈P, 2≤p) :
    1-(∑ p∈P,1/(p:ℝ)) ≤ densityProduct P := by
  induction P using Finset.induction_on with
  | empty => simp [densityProduct]
  | @insert p S hp ih =>
    have h2 := hP p (mem_insert_self p S)
    have hS : ∀ q∈S, 2≤q := fun q hq => hP q (mem_insert_of_mem hq)
    have hs : (2:ℝ)≤p := by exact_mod_cast h2
    have hnon : 0≤1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have hsum : 0≤∑ q∈S,1/(q:ℝ) := sum_nonneg fun _ _ => by positivity
    have h := mul_le_mul_of_nonneg_left (ih hS) hnon
    unfold densityProduct at *
    rw [sum_insert hp,prod_insert hp]
    nlinarith only [h,mul_nonneg (show 0≤1/(p:ℝ) by positivity) hsum]

theorem tail_prime_card (N : ℕ) (hN : 0<N) (hL : 4600≤log N) :
    ((15*N).primeFactors \ primeSet (exp (0.089*log N))).card ≤ 12 := by
  let L := log N
  let z := exp (0.089*L)
  let D := (15*N).primeFactors \ primeSet z
  have hz : 1≤z := one_le_exp_iff.mpr (by dsimp [L]; linarith)
  have hgt (p : ℕ) (hp : p∈D) : z < p := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h1
    have hnot : ¬p≤⌊z⌋₊ := fun h => h2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hpr⟩)
    exact (Nat.floor_lt (by linarith : 0≤z)).mp (lt_of_not_ge hnot)
  have hprod : (∏ p∈D,p) ∣ 15*N :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) sdiff_subset).trans (15*N).prod_primeFactors_dvd
  have hle : (∏ p∈D,(p:ℝ)) ≤ (15*N:ℕ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos (by decide) hN) hprod)
  have hpows : z^D.card ≤ ∏ p∈D,(p:ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by linarith) (fun p hp => (hgt p hp).le)
  change D.card≤12
  by_contra! h
  have hcard : 13 ≤ D.card := by omega
  have hcontr := (pow_le_pow_right₀ hz hcard).trans (hpows.trans hle)
  unfold z at hcontr
  rw [← exp_nat_mul] at hcontr
  have hlog := (le_log_iff_exp_le (by positivity : 0<((15*N:ℕ):ℝ))).mpr hcontr
  rw [Nat.cast_mul, log_mul (by norm_num) (by exact_mod_cast hN.ne')] at hlog
  have hh : log (15:ℝ) ≤ 14 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<15)]
  dsimp [L] at hlog
  norm_num at hlog
  linarith

theorem tail_density (N : ℕ) (hN : 0<N) (hL : 4600≤log N) :
    0.999 ≤ densityProduct ((15*N).primeFactors \ primeSet (exp (0.089*log N))) := by
  let z := exp (0.089*log N)
  let D := (15*N).primeFactors \ primeSet z
  have hz : 12000≤z := by
    have hh : (2:ℝ)^20 ≤ exp (20:ℝ) := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith [exp_one_gt_d9] : (2:ℝ)≤exp 1) 20
      rw [← exp_nat_mul] at h
      norm_num at h
      norm_num
      exact h
    exact (by norm_num : (12000:ℝ)≤2^20) |>.trans (hh.trans (exp_le_exp.mpr (by linarith)))
  have hgt (p : ℕ) (hp : p∈D) : z < p := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h1
    have hnot : ¬p≤⌊z⌋₊ := fun h => h2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hpr⟩)
    exact (Nat.floor_lt (by linarith : 0≤z)).mp (lt_of_not_ge hnot)
  have hs : (∑ p∈D,1/(p:ℝ)) ≤ 12/z := by
    refine (sum_le_sum (fun p hp => one_div_le_one_div_of_le (by linarith : 0<z) (hgt p hp).le)).trans ?_
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tail_prime_card N hN hL) (by linarith)
  have hs' : (∑ p∈D,1/(p:ℝ))≤0.001 := hs.trans
    ((div_le_iff₀ (by linarith : 0<z)).mpr (by linarith))
  have hbound := densityProduct_additive (P := D) (fun p hp => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).two_le)
  change 0.999 ≤ densityProduct D
  linarith

theorem halfU_log_lower (L : ℝ) (hL : 4600≤L) :
    0.242*L ≤ log (halfU L)-1 := by
  have hU := halfU_ge L hL
  have hU' : 0<(halfU L:ℝ) := by exact_mod_cast (show 0<halfU L by omega)
  have hhalf : exp (0.2425*L)/2 ≤ (halfU L:ℝ) := by
    have hpos : 2≤ exp (0.2425*L) := by linarith [add_one_le_exp (0.2425*L)]
    have hh := Nat.lt_floor_add_one (exp (0.2425*L))
    change exp (0.2425*L)<(halfU L:ℝ)+1 at hh
    linarith
  have hh := log_le_log (by positivity : 0< exp (0.2425*L)/2) hhalf
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hh
  linarith [Real.log_two_lt_d9]

theorem halfU_ge_z (L : ℝ) (hL : 4600≤L) :
    exp (0.089*L) ≤ (halfU L:ℝ) := by
  have hh := halfU_square_ge L hL
  have he : exp (L/3) = (exp (L/6))^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [he] at hh
  have h := le_of_pow_le_pow_left₀ (by decide : 2≠0) (Nat.cast_nonneg _) hh
  exact (exp_le_exp.mpr (by linarith : 0.089*L≤L/6)).trans h

theorem half_trace_ratio (g : GRH) (N : ℕ) (hN : 0<N) (heven : 2∣N)
    (hL : 4600≤log N) :
    baseAlpha halfBase N /
      (V N (exp (0.089*log N))*columnMass (labels 15 N (halfU (log N))) colH) ≤
      1.80*0.089/0.242 := by
  let L := log N
  let Z := 0.089*L
  let z := exp Z
  let U := halfU L
  let α := baseAlpha halfBase N
  let ρ := densityProduct (15*N).primeFactors
  let E := traceEuler (eligible 15 N U)
  let G := columnMass (labels 15 N U) colH
  have hL0 : 0<L := by dsimp [L]; linarith
  have hz : 5≤z := by dsimp [z,Z,L]; linarith [add_one_le_exp (0.089*log N)]
  have hU : 1≤U := (by decide : 1≤15).trans (halfU_ge L hL)
  have htrace : ρ*E*(log U-1) ≤ G :=
    column_trace_lower (Nat.mul_pos (by decide) hN) (dvd_mul_of_dvd_right heven 15)
      (by decide) (by decide) hU
  have hρ : 0≤ρ := densityProduct_nonneg (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hE : 0<E := traceEuler_pos (fun p hp => (mem_filter.mp hp).2.2.1)
  have htr : ρ*E*(0.242*L) ≤ G :=
    (mul_le_mul_of_nonneg_left (halfU_log_lower L hL) (mul_nonneg hρ hE.le)).trans htrace
  have hnorm := densityProduct_tail N hN z hz (halfU_ge_z L hL) heven
  have hden : 1 ≤ 1.795*Z*densityProduct (primeSet z) :=
    density_lower g Z (by dsimp [Z,L]; linarith)
  have htail : 0.999 ≤ densityProduct ((15*N).primeFactors \ primeSet z) :=
    tail_density N hN hL
  have hα := halfAlpha_pos N
  have hV := V_pos N z
  have hG : 0<G := columnMass_pos 15 N hU
  have hh : 1 ≤ (1.80*Z)*densityProduct (primeSet z)*densityProduct ((15*N).primeFactors \ primeSet z) := by
    have hd' : 0≤densityProduct (primeSet z) := densityProduct_nonneg (fun p hp => (mem_filter.mp hp).2.two_le)
    have he : 0≤Z := by dsimp [Z,L]; linarith
    have h1 : 1.795*Z*densityProduct (primeSet z) ≤
        1.80*Z*densityProduct (primeSet z)*0.999 := by
      have hh := mul_le_mul_of_nonneg_right (show 1.795*Z ≤ 1.80*Z*0.999 by nlinarith) hd'
      linarith only [hh]
    exact hden.trans (h1.trans (mul_le_mul_of_nonneg_left htail (mul_nonneg (by positivity : 0≤1.80*Z) hd')))
  have hnrm : α ≤ 1.80*Z*V N z*ρ*E := by
    have h := mul_le_mul_of_nonneg_left hh hα.le
    have h' := mul_le_mul_of_nonneg_left hnorm (by positivity : 0≤1.80*Z)
    dsimp [α,ρ,E] at *
    nlinarith only [h,h']
  have hchain : α*(0.242*L) ≤ (1.80*Z*V N z)*G := by
    calc
      _ ≤ (1.80*Z*V N z*ρ*E)*(0.242*L) := mul_le_mul_of_nonneg_right hnrm (by positivity)
      _ = (1.80*Z*V N z)*(ρ*E*(0.242*L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htr (by positivity)
  change α/(V N z*G) ≤ _
  apply (div_le_iff₀ (mul_pos hV hG)).mpr
  apply le_of_mul_le_mul_right _ (show 0<0.242*L by positivity)
  refine hchain.trans_eq ?_
  unfold Z
  ring

end
end Second.Frames



