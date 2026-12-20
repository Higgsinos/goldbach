import Second.Frames.CompactProducts
import Second.Frames.HalfTrace

/-! Finite trace normalization at the actual cutoff. The extra prime
factors of N have a product bounded by N itself. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows
open SignedReflection.Targets

def compactOddSet : Finset ℕ := insert 3 (insert 5 compactPrimes)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem compactOddSet_info : ∀ p∈compactOddSet,p.Prime ∧ 3≤p ∧ p≤299 := by
  intro p hp
  simp only [compactOddSet,compactPrimes,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem compactOddSet_euler : (1.514:ℝ)≤traceEuler compactOddSet := by
  norm_num [compactOddSet,compactPrimes,traceEuler,traceLocal]

theorem compact_density_lower {Z : ℝ} (hZ : 0<Z) (hz : 299≤exp Z)
    (hv : 0.738/Z≤V 1 (exp Z)) :
    1≤1.79*Z*densityProduct (primeSet (exp Z)) := by
  have hsmall : compactOddSet⊆oddSet (exp Z) := by
    intro p hp
    obtain ⟨hpr,h3,h299⟩:=compactOddSet_info p hp
    have hle : (p:ℝ)≤exp Z := (by exact_mod_cast h299 : (p:ℝ)≤299).trans hz
    exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),hpr⟩⟩
  have he : (1.514:ℝ)≤traceEuler (oddSet (exp Z)) := compactOddSet_euler.trans (by
    unfold traceEuler
    exact prod_le_prod_of_subset_of_one_le₀ hsmall
      (fun p hp=>by linarith [traceLocal_nonneg (compactOddSet_info p hp).2.1])
      (fun p hp _=>by
        have hpr := (mem_filter.mp (mem_erase.mp hp).2).2
        have h3 : 3≤p := by have h2:=hpr.two_le; have hne:=(mem_erase.mp hp).1; omega
        linarith [traceLocal_nonneg h3]))
  have hprod:=mul_le_mul hv he (by norm_num : (0:ℝ)≤1.514) (V_pos 1 (exp Z)).le
  rw [V_one_euler (exp Z) (by linarith)]
  have hZV:=mul_le_mul_of_nonneg_left hprod (by positivity : 0≤(1.79*Z)/2)
  have hc : 1≤(1.79*Z)/2*(0.738/Z*1.514) := by field_simp [hZ.ne']; norm_num
  linarith only [hc,hZV]

theorem compact_tail_card (N : ℕ) (hN : 0<N) {Z : ℝ} (hZ : 0<Z) (hz : 5≤exp Z)
    (hb : log N≤12*Z) : ((15*N).primeFactors\primeSet (exp Z)).card≤12 := by
  let z:=exp Z
  let D:=(15*N).primeFactors\primeSet z
  have hl (p : ℕ) (hp : p∈D) : z<(p:ℝ) := by
    obtain ⟨h1,h2⟩:=mem_sdiff.mp hp
    have hpr:=Nat.prime_of_mem_primeFactors h1
    have hh : ¬p≤⌊z⌋₊ := fun h=>h2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hpr⟩)
    exact (Nat.floor_lt (exp_pos Z).le).mp (lt_of_not_ge hh)
  have hsub : D⊆N.primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hd := (D_prime_iff hN hpr).mp (mem_sdiff.mp hp).1
    rcases hd with h|h
    · have hh : p=3∨p=5 := by simpa [halfBase] using h
      have hgt:=hl p hp
      change 5≤z at hz
      rcases hh with rfl|rfl <;> norm_num at hgt <;> linarith
    · exact Nat.mem_primeFactors.mpr ⟨hpr,h,hN.ne'⟩
  have hprod : (∏ p∈D,p)∣N := (prod_dvd_prod_of_subset _ _ (fun p=>p) hsub).trans N.prod_primeFactors_dvd
  have hpowers : z^D.card≤(N:ℝ) := by
    refine (show z^D.card≤∏ p∈D,(p:ℝ) from by rw [←prod_const]; exact prod_le_prod₀ (fun _ _=>by positivity) (fun p hp=>(hl p hp).le)).trans ?_
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hN hprod
  change D.card≤12
  by_contra! hh
  have hcard : 13≤D.card := by omega
  have h := (pow_le_pow_right₀ (show 1≤z by linarith) hcard).trans hpowers
  unfold z at h
  rw [←exp_nat_mul] at h
  have hh := (le_log_iff_exp_le (by exact_mod_cast hN : 0<(N:ℝ))).mpr h
  norm_num at hh
  linarith

theorem compact_tail_density (N : ℕ) (hN : 0<N) {Z : ℝ} (hZ : 0<Z)
    (hz : 19000≤exp Z) (hb : log N≤12*Z) :
    0.99936≤densityProduct ((15*N).primeFactors\primeSet (exp Z)) := by
  let z:=exp Z
  let D:=(15*N).primeFactors\primeSet z
  have hl (p : ℕ) (hp : p∈D) : z<(p:ℝ) := by
    obtain ⟨h1,h2⟩:=mem_sdiff.mp hp
    have hpr:=Nat.prime_of_mem_primeFactors h1
    have hh : ¬p≤⌊z⌋₊ := fun h=>h2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hpr⟩)
    exact (Nat.floor_lt (exp_pos Z).le).mp (lt_of_not_ge hh)
  have hs : (∑ p∈D,1/(p:ℝ))≤12/z := by
    refine (sum_le_sum (fun p hp=>one_div_le_one_div_of_le (exp_pos Z) (hl p hp).le)).trans ?_
    rw [sum_const,nsmul_eq_mul,←div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast compact_tail_card N hN hZ (by linarith) hb) (exp_pos Z).le
  have ht : 12/z≤0.00064 := (div_le_iff₀ (exp_pos Z)).mpr (by linarith)
  have hh := densityProduct_additive (P:=D) (fun p hp=>(Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).two_le)
  change 0.99936≤densityProduct D
  linarith only [hs,ht,hh]

theorem compact_trace_ratio {N U : ℕ} (hN : 0<N) (heven : 2∣N)
    {Z : ℝ} (hZ : 0<Z) (hz : 19000≤exp Z) (hb : log N≤12*Z)
    (hU : 16000000≤U) (hUz : exp Z≤U)
    (hv : 0.738/Z≤V 1 (exp Z)) :
    baseAlpha halfBase N/(V N (exp Z)*columnMass (labels 15 N U) colH)≤
      (1.322/0.738)*Z/(log U+2.03) := by
  let z:=exp Z
  let α:=baseAlpha halfBase N
  let ρ:=densityProduct (15*N).primeFactors
  let E:=traceEuler (eligible 15 N U)
  let G:=columnMass (labels 15 N U) colH
  have hU1 : 1≤U := by omega
  have hP : ∀ p∈eligible 15 N U,p.Prime ∧ 7≤p ∧ p≤U := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1,eligible_ge_seven (by decide) (by decide) hp,by simpa using (mem_filter.mp hp).1⟩
  have htr : ρ*E*(log U+2.03)≤G :=
    column_trace_compact (Nat.mul_pos (by decide) hN) (dvd_mul_of_dvd_right heven 15)
      (by decide) (by decide) hU (compact_loss_total (by omega) hP) (traceRoot_total (by omega) hP)
  have hnorm:=densityProduct_tail N hN z (by linarith) hUz heven
  have hden:=compact_density_lower hZ (by linarith) hv
  have htail:=compact_tail_density N hN hZ hz hb
  have hα:=halfAlpha_pos N
  have hV:=V_pos N z
  have hG : 0<G := columnMass_pos 15 N hU1
  have hA : 1≤(1.322/0.738)*Z*densityProduct (primeSet z)*densityProduct ((15*N).primeFactors\primeSet z) := by
    have hd : 0≤densityProduct (primeSet z) := densityProduct_nonneg (fun p hp=>(mem_filter.mp hp).2.two_le)
    have he : 1.79*Z≤(1.322/0.738)*Z*0.99936 := by linarith
    exact hden.trans ((by
      have hh:=mul_le_mul_of_nonneg_right he hd
      nlinarith only [hh] : 1.79*Z*densityProduct (primeSet z)≤(1.322/0.738)*Z*densityProduct (primeSet z)*0.99936).trans
      (mul_le_mul_of_nonneg_left htail (by positivity)))
  have hnorm' : α≤(1.322/0.738)*Z*V N z*ρ*E := by
    have h:=mul_le_mul_of_nonneg_left hA hα.le
    have h' :=mul_le_mul_of_nonneg_left hnorm (by positivity : 0≤(1.322/0.738)*Z)
    dsimp [α,ρ,E] at *
    nlinarith only [h,h']
  have hl : 0<log U+2.03 := by linarith [log_natCast_nonneg U]
  have hchain : α*(log U+2.03)≤((1.322/0.738)*Z*V N z)*G := by
    calc
      _ ≤ ((1.322/0.738)*Z*V N z*ρ*E)*(log U+2.03) := mul_le_mul_of_nonneg_right hnorm' hl.le
      _ = ((1.322/0.738)*Z*V N z)*(ρ*E*(log U+2.03)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htr (by positivity)
  change α/(V N z*G)≤_
  rw [div_le_div_iff₀ (mul_pos hV hG) hl]
  exact hchain.trans_eq (by ring)

end
end Second.Frames



