import SpectralChen.Transfer.GlobalResolventSurvival
import SpectralChen.Transfer.GlobalResolventExpTable

/-! Each omitted coordinate either divides N or is the short prime.
Only a single extra coordinate is charged to the product. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real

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



def surcharge (b Z : ℝ) := 1 + (b/Z + 2) * exp (-Z)

theorem surcharge_ok {b Z : ℝ} (hz : 6.25 ≤ Z) (hb : b ≤ 106) (hl : 0 ≤ b) :
    (b/Z + 2)^2 ≤ exp Z ∧ 0 ≤ surcharge b Z := by
  have hZ : 0 < Z := by linarith
  have hh : b/Z ≤ 17 := (div_le_iff₀ hZ).mpr (by linarith)
  have he : 361 ≤ exp Z := by
    have hu := log_bound (a:=25) (b:=4) (x:=361) (by decide) (by decide) (by decide +kernel)
    norm_num at hu
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<361)).mp (by linarith)
  refine ⟨?_,by unfold surcharge; positivity⟩
  have hs : b/Z+2 ≤ 19 := by linarith
  exact (pow_le_pow_left₀ (by positivity) hs 2).trans (by norm_num; exact he)

theorem net_omit {b Z : ℝ} {N q : ℕ} {A : Finset ℕ} (hz : 6.25 ≤ Z) (hb : b ≤ 106)
    (hn : 0 < N) (hN : log N ≤ b) (hq : Nat.Prime q)
    (hp : ∀ p ∈ A, p.Prime ∧ p ∣ N*q ∧ exp Z < (p:ℝ)) :
    1 ≤ surcharge b Z * ∏ p ∈ A, (1-g p) := by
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
      (fun p h => (hp p (mem_of_mem_erase h)).2.2.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans
      ((log_le_iff_le_exp (by positivity : 0 < (N:ℝ))).mp hN)
  have ht : ((A.erase q).card:ℝ) ≤ b/Z := (le_div_iff₀ hZ).mpr (exp_le_exp.mp hc)
  have hk : (A.card:ℝ) ≤ b/Z+1 := by
    have hh : A.card ≤ (A.erase q).card + 1 := by
      by_cases hh : q ∈ A
      · rw [card_erase_add_one hh]
      · simp [erase_eq_of_notMem hh]
    exact (Nat.cast_le.mpr hh).trans (by push_cast; exact add_le_add ht le_rfl)
  have he : 2 ≤ exp Z := by linarith only [hz,add_one_le_exp Z]
  obtain ⟨hbudget,hs⟩ := surcharge_ok hz hb h₀
  have hve : 0 < exp Z - 1 := by linarith
  have hv := product_lower (r:=exp Z-1) (show 1 ≤ exp Z-1 by linarith)
    (S:=A) (fun p h => by linarith only [(hp p h).2.2])
  have hh := sub_le_sub_left (div_le_div_of_nonneg_right hk hve.le) 1
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh.trans hv) hs)
  rw [surcharge,exp_neg]
  generalize b / Z = t at hbudget ⊢
  field_simp
  nlinarith only [hbudget]

theorem reflected_survival {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 6.25 ≤ c.Z)
    (hb : c.b ≤ 106) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (surcharge c.b c.Z * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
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
  have hmul : 1 ≤ surcharge c.b c.Z * ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hN : 0 < N := by omega
    apply net_omit hz hb hN hl (mem_filter.mp hq).2.1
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
    refine ⟨hpr,hdiv,?_⟩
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
#print axioms SpectralChen.Resolvent.Finite.Middle.reflected_survival
