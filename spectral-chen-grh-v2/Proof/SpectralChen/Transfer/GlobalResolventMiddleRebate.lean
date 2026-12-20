import SpectralChen.Prime.GlobalMiddleOmit

/-! Credit the omitted divisors of N to the marked prime sum. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real


def inactive (N : ℕ) (Z Y : ℝ) :=
  (SpectralChen.Intervals.Rows.band N (exp Z) (exp Y)).filter (fun p => p ∣ N)
def rebate (N : ℕ) (Z Y : ℝ) :=
  ∑ p ∈ inactive N Z Y, 1 / ((p:ℝ)-1)
def refined (N : ℕ) (Z Y : ℝ) :=
  1 + 1.1*exp (-Z) + 1.25*rebate N Z Y

theorem rebate_nonneg (N : ℕ) (Z Y : ℝ) : 0 ≤ rebate N Z Y := by
  refine sum_nonneg fun p h => ?_
  have hpr := (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.1
  have h' : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
  exact div_nonneg zero_le_one (sub_nonneg.mpr h'.le)

private theorem lower_product {A : Finset ℕ} (h : ∀ p ∈ A, 3 ≤ p) :
    1 - ∑ p ∈ A, g p ≤ ∏ p ∈ A, (1-g p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hn ih =>
    have ho := g_pos (h p (mem_insert_self ..))
    have h' : ∀ q ∈ A, 3 ≤ q := fun q hm => h q (mem_insert_of_mem hm)
    have hs := sum_nonneg (s:=A) fun q hm => (g_pos (h' q hm)).1.le
    rw [sum_insert hn,prod_insert hn]
    linarith only [mul_nonneg ho.1.le hs,
      mul_le_mul_of_nonneg_left (ih h') (sub_nonneg.mpr ho.2.le)]

private theorem combine {x e r : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.12)
    (he : 0 ≤ e) (hev : e ≤ 0.008) (hr : x ≤ r) :
    1 ≤ (1 + 1.1*e + 1.25*r) * (1 - (x + 1.01*e)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 1.25)) (1+1.1*e))
    (by linarith : 0 ≤ 1-(x+1.01*e)))
  nlinarith only [hx,he,mul_le_mul_of_nonneg_left hu hx,
    mul_le_mul_of_nonneg_left hev hx,mul_le_mul_of_nonneg_left hev he]

theorem refined_omit {b Z Y : ℝ} {N q : ℕ} {A : Finset ℕ}
    (hz : 4.875 ≤ Z) (hb : b ≤ 67) (hy : Y < log N)
    (hn : 0 < N) (hN : log N ≤ b) (hq : Nat.Prime q)
    (hp : ∀ p ∈ A, p.Prime ∧ p ∣ N*q ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp Y) :
    1 ≤ refined N Z Y * ∏ p ∈ A, (1-g p) := by
  have h₀ := (log_natCast_nonneg N).trans hN
  have hZ : 0 < Z := by linarith
  have hsub : A.erase q ⊆ N.primeFactors := by
    intro p h
    obtain ⟨hne,ha⟩ := mem_erase.mp h
    obtain ⟨hpr,hdiv,_⟩ := hp p ha
    have hpn := (hpr.dvd_mul.mp hdiv).resolve_right
      (mt (Nat.prime_dvd_prime_iff_eq hpr hq).mp hne)
    exact hpr.mem_primeFactors hpn hn.ne'
  have hd : (∏ p ∈ A.erase q, p) ∣ N :=
    (prod_dvd_prod_of_subset _ _ (fun t : ℕ => t) hsub).trans (Nat.prod_primeFactors_dvd N)
  have hc : exp ((A.erase q).card * Z) ≤ exp b := by
    rw [exp_nat_mul,←Finset.prod_const]
    apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos Z).le)
      (fun p h => (hp p (mem_of_mem_erase h)).2.2.1.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans
      ((log_le_iff_le_exp (by positivity : 0 < (N:ℝ))).mp hN)
  have ht : ((A.erase q).card:ℝ) ≤ b/Z := (le_div_iff₀ hZ).mpr (exp_le_exp.mp hc)

  have hel : 130 ≤ exp Z := by
    have hu := log_bound (a:=39) (b:=8) (x:=130) (by decide) (by decide) (by decide +kernel)
    norm_num at hu
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<130)).mp (by linarith)
  have h3 : ∀ p ∈ A, 3 ≤ p := by
    intro p hm
    have h' : (3:ℝ) ≤ p := by linarith only [hel,(hp p hm).2.2.1]
    exact_mod_cast h'
  have hb' : ((A.erase q).card:ℝ) ≤ 14 := ht.trans ((div_le_iff₀ hZ).mpr (by linarith))
  have hg (p : ℕ) (hm : p ∈ A) : g p ≤ 1 / (exp Z - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith only [(hp p hm).2.2.1])
  have hsum : ∑ p ∈ A.erase q, g p ≤ 0.12 := by
    apply le_trans (sum_le_sum (fun p hm => hg p (mem_of_mem_erase hm)))
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hx : 0 ≤ ∑ p ∈ A.erase q, g p :=
    sum_nonneg fun p hm => (g_pos (h3 p (mem_of_mem_erase hm))).1.le
  have hinc : A.erase q ⊆ inactive N Z Y := by
    intro p hm
    obtain ⟨hpr,_,hlo,hhi⟩ := hp p (mem_of_mem_erase hm)
    have hl : (p:ℝ) < N := hhi.trans_lt ((lt_log_iff_exp_lt (by positivity)).mp hy)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by exact_mod_cast hl),hpr,hlo⟩,hhi⟩,Nat.dvd_of_mem_primeFactors (hsub hm)⟩
  have hr : ∑ p ∈ A.erase q, g p ≤ rebate N Z Y := by
    apply sum_le_sum_of_subset_of_nonneg hinc
    intro p hm _
    have hpr := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).2.1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpr.one_lt.le))
  have hev : exp (-Z) ≤ 0.008 := by
    rw [exp_neg,← one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  have hdel : ∑ p ∈ A, g p ≤ (∑ p ∈ A.erase q, g p) + 1.01*exp (-Z) := by
    by_cases hm : q ∈ A
    · rw [← sum_erase_add _ _ hm]
      apply add_le_add le_rfl ((hg q hm).trans ?_)
      rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (exp_pos _)]
      linarith
    · rw [erase_eq_of_notMem hm]
      exact le_add_of_nonneg_right (by positivity)
  have hpos : 0 ≤ refined N Z Y := by
    have := rebate_nonneg N Z Y
    unfold refined
    positivity
  exact (combine hx hsum (exp_pos _).le hev hr).trans
    (mul_le_mul_of_nonneg_left ((sub_le_sub_left hdel 1).trans (lower_product h3)) hpos)
theorem refined_survival {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 4.875 ≤ c.Z)
    (hb : c.b ≤ 67) (hy : c.Y < log N) (hh : 0 ≤ c.h) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (refined N c.Z c.Y * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp ξ :=
      exp_le_exp.mpr hlo
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hmul : 1 ≤ refined N c.Z c.Y * ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hN : 0 < N := by omega
    apply refined_omit hz hb hy hN hl (mem_filter.mp hq).2.1
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,hle'⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    have hlong (r : ℕ) (hr : r ∈ c.long) : ¬p ∣ r := by
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hr).2.1).mp hdiv
      exact ((hle'.trans (exp_le_exp.mpr hhi)).trans_lt (c.long_gt hr)).ne
        (congrArg Nat.cast he)
    have hdiv : p ∣ N*a.1 := by
      have h' := hd
      rw [Cell.prod,←mul_assoc,←mul_assoc] at h'
      exact (hpr.dvd_mul.mp ((hpr.dvd_mul.mp h').resolve_right (hlong _ hs'))).resolve_right
        (hlong _ hr)
    refine ⟨hpr,hdiv,?_,hle'.trans (exp_le_exp.mpr (by linarith only [hhi,hh]))⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := hle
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
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]


end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.refined_survival
