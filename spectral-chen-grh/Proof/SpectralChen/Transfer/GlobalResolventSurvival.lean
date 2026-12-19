import SpectralChen.Transfer.GlobalResolventReflectCap

/-! Deletion of forced misses above z. Counting all distinct prime
divisors of Nu costs at most 4 log N, sufficient on the half-line. -/
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows.Quadratic (prime_divisor_count)
open SpectralChen.Intervals.Rows (V)
open Finset Real

def deleted (P : List ℕ) (N : ℕ) := P.toFinset.filter fun p => p ∣ N

theorem deleted_eq {P : List ℕ} (hd : P.Nodup) (N : ℕ) :
    prob N P * ∏ p ∈ deleted P N, (1-g p) = v P := by
  induction P with
  | nil => simp [prob,independent_mask hd,deleted,v]
  | cons p P ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have hx : p ∉ deleted P N := by simp [deleted,hn]
    rw [prob_cons hd,v,←ih ht]
    have he : deleted (p::P) N = if p ∣ N then insert p (deleted P N) else deleted P N := by
      simp [deleted,filter_insert]
    rw [he]
    by_cases hp : p ∣ N <;> simp [hp,prod_insert hx] <;> ring

private theorem product_lower {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ p ∈ S, r+1 ≤ (p:ℝ)) :
    1 - (S.card:ℝ)/r ≤ ∏ p ∈ S, (1-g p) := by
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hh := h p (mem_insert_self ..)
    have hl : 1/r ≥ g p := one_div_le_one_div_of_le hr0 (by linarith)
    have hu : g p ≤ 1 := hl.trans ((div_le_one hr0).mpr hr)
    have ht := ih fun q hq => h q (mem_insert_of_mem hq)
    have hn' : 0 ≤ (S.card:ℝ)/r := by positivity
    have hp : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu),mul_nonneg hp hn',hl]

private theorem cutoff_growth {L : ℝ} (hl : 4600 ≤ L) :
    5000*L+1 ≤ exp (0.089*L) := by
  have h : (2:ℝ)^20 ≤ exp (0.049*L) := by
    have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) h2 20).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [hl]
  rw [show 0.089*L = 0.049*L+0.04*L by ring,exp_add]
  apply le_trans _ (mul_le_mul h (add_one_le_exp (0.04*L)) (by linarith) (exp_pos _).le)
  norm_num
  linarith only [hl]

theorem omitted_product {N u : ℕ} {S : Finset ℕ} (hl : 4600 ≤ log N)
    (hu : 0 < u) (hn : u < N)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ p ∣ N*u ∧ exp (0.089 * log N) < (p:ℝ)) :
    0.9992 ≤ ∏ p ∈ S, (1-g p) := by
  have hN : 0 < N := by omega
  have hsub : S ⊆ (N*u).primeFactors := fun p h =>
    (hp p h).1.mem_primeFactors (hp p h).2.1 (Nat.mul_pos hN hu).ne'
  have hc := prime_divisor_count (Nat.mul_pos hN hu)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hc
  have hc' : (S.card:ℝ) ≤ 4*log N := by
    have he : (S.card:ℝ) ≤ (N*u).primeFactors.card := by exact_mod_cast card_le_card hsub
    linarith only [he,hc,log_le_log (by positivity : (0:ℝ) < u)
      (by exact_mod_cast hn.le : (u:ℝ) ≤ N)]
  apply le_trans _ (product_lower (r:=5000*log N) (by linarith)
    (fun p h => (cutoff_growth hl).trans (hp p h).2.2.le))
  have hx : (S.card:ℝ)/(5000*log N) ≤ 0.0008 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith only [hc'])
  linarith only [hx]


theorem reflected_survival {c : Cell} {N : ℕ} {P Q : List ℕ}
    (hl : 4600 ≤ log N) (hz : c.Z = 0.089 * log N)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (0.19*log N))
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.001 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp (0.19*log N) :=
      exp_le_exp.mpr (by linarith only [hl,hz])
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hm : 0.9992 ≤ ∏ p ∈ U \ T, (1-g p) := by
    apply omitted_product hl hs.1 hu
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,_⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    refine ⟨hpr,hd,?_⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := by rw [Cell.z,hz]; exact hle
    have hpn : ¬ p ∣ N := fun hd' => ht (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hsmall p).mpr ⟨hpr,h3,hz'⟩),hd'⟩)
    have hpu := (hpr.dvd_mul.mp hd).resolve_left hpn
    have hpd : p ∣ Cell.P c.z := dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hpr,h3⟩)
    exact hpr.ne_one ((hs.2.of_dvd_left hpu).eq_one_of_dvd (hpd.trans (dvd_mul_left _ _)))
  have hv : prob N (Q ++ seven) = V N c.z := by
    have h := reference_value (N:=N) (q:=1) hQ hsmall
    simpa [primeReference,prob] using h
  have hq := prob_range (N:=N) hQ (fun p hp => ((hsmall p).mp hp).2.1)
  have hp := prob_range (N:=N*prod a) hP (fun p hp => ((hbig p).mp hp).2.1)
  have ht := deleted_eq hQ N
  rw [hv] at ht
  have ht' : 0 ≤ ∏ p ∈ T, (1-g p) :=
    prod_nonneg (fun p h => sub_nonneg.mpr (g_pos ((hsmall p).mp
      (List.mem_toFinset.mp (mem_filter.mp h).1)).2.1).2.le)
  have hmul : 1 ≤ 1.001 * ∏ p ∈ U \ T, (1-g p) := by linarith only [hm]
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]

end SpectralChen.Resolvent
#print axioms SpectralChen.Resolvent.reflected_survival
