import SpectralChen.Transfer.GlobalResolventFiniteCap

/-! The empty-prefix estimate for an arbitrary prime modulus, including
a square mark. The actual and reference terms are controlled separately.
All sublists, including those that contain 3, are allowed. -/

noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Quadratic (star_nonneg starPrimes starWeight)
open SpectralChen.Intervals.Rows (V)
open Finset Real

variable {N q : ℕ} {z key : ℝ} {P I J A : List ℕ}

theorem prime_mask {N q : ℕ} {z : ℝ} {J : List ℕ} (I : List ℕ) (hN : 0 < N) (hq : 0 < q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p) :
    0 ≤ primeRows N z q (joint N I J) ∧
    primeRows N z q (joint N I J) ≤ 1.5*log N * (1 / q.totient) * (J.map g).prod := by
  have ht : 0 ≤ primeRows N z q (joint N I J) ∧
      primeRows N z q (joint N I J) ≤ primeRows N z q (bits N J) := by
    have hu : ∀ n ∈ range N,
        let a := if q ∣ N-n then starWeight N (starPrimes N z q) n / ((N:ℝ)/6) else 0
        0 ≤ a * joint N I J (residue N n) ∧ a * joint N I J (residue N n) ≤
          a * bits N J (residue N n) := by
      intro n hn
      have hn' := mem_range.mp hn
      have hw := div_nonneg (star_nonneg (starPrimes N z q) hn')
        (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
      simp only [joint,mask_value _ hn',bits,hit_prod hn' hJ hp ha]
      split_ifs <;> simp [hw]
    exact ⟨sum_nonneg (fun n hn => (hu n hn).1),sum_le_sum (fun n hn => (hu n hn).2)⟩
  refine ⟨ht.1,ht.2.trans ((primeRows_hits_cap hN hq hc hJ hp ha).trans ?_)⟩
  have hj := list_primes_pos hp
  have hq' := Nat.totient_pos.mpr hq
  have hφ : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hg := prod_nat_g ho
  have hℓ := log_natCast_nonneg N
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hφ hℓ,
    mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg q) hℓ)]

theorem finite_prime_cap
    (hN : 0 < N) (hq : 0 < q) (hL : 1 ≤ log N)
    (hP : (P ++ seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hpr : ∀ p ∈ P ++ seven, q.Coprime p)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Lattice (primeSample N z q P key (primeReference P q)) 1
      1.0005 (1.5 * log N) (P ++ seven) := by
  have hv : prob N (P ++ seven) = V N z := by
    have h := reference_value (N:=N) (q:=1) hP hcover
    simpa [primeReference,prob] using h
  have ho : ∀ p ∈ P ++ seven, 3 ≤ p := fun p hp => ((hcover p).mp hp).2.1
  have hu := prob_range (N:=N) hP ho
  rw [hv] at hu
  have hpv := hu.2.2
  have hp : ∀ p ∈ P ++ seven, Nat.Prime p := fun p hm => ((hcover p).mp hm).1
  have hu' : unitPrice (primeSample N z q P key (primeReference P q)) 1 =
      1/(q.totient:ℝ) := by simp [unitPrice,primeSample,Sample.M]
  refine ⟨hL,(one_le_div hpv).mpr hu.1,by norm_num,hq,ho,
    by linarith only [hL],?_,?_,?_⟩
  · simp only [Sample.lam,Sample.L,primeSample]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  · intro J I A he ha hact
    rw [hu']
    have hs := ha.trans (show J.Sublist (P ++ seven) by rw [he]; exact List.sublist_append_left _ _)
    exact prime_mask I hN hq (list_coprime fun p hm => hpr p (hs.subset hm))
      (hP.sublist hs) (fun p hm => hp p (hs.subset hm)) hact (fun p hm => ho p (hs.subset hm))
  · intro J I A he ha hact
    rw [hu']
    have hd : (J ++ I).Nodup := he ▸ hP
    have hodd : ∀ p ∈ J ++ I, 3 ≤ p := by rw [← he]; exact ho
    have hmass := prob_prefix (N:=N) hd hodd
    rw [←he,hv] at hmass
    have hhalf := prob_range (N:=N) (hd.sublist (List.sublist_append_right J I))
      (fun p hm => hodd p (by simp [hm]))
    have href : primeReference P q (joint N I A) =
        (1/(q.totient:ℝ)) * (prob N I * (A.map g).prod) := by
      rw [primeReference,LinearMap.smul_apply,smul_eq_mul,he]
      exact congrArg (fun x : ℝ => 1/(q.totient:ℝ)*x) (mixed_hits hd ha hact)
    have hg := g_product_pos (A:=A) (fun p hm => hodd p (by simp [ha.subset hm]))
    have hpos := hhalf.2.2.trans_le hhalf.1
    change 0 ≤ primeReference P q (joint N I A) ∧
      primeReference P q (joint N I A) ≤ _ ∧ primeReference P q (joint N I A) ≤ _
    rw [href]
    refine ⟨by positivity,mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hg.le hhalf.2.1) (by positivity),?_⟩
    rw [←mul_assoc,mul_comm (1/(q.totient:ℝ))]
    apply mul_le_mul_of_nonneg_right _ hg.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change prob N I ≤ V N z / v (P ++ seven) * v I
    rw [div_mul_eq_mul_div,le_div_iff₀ hpv]
    exact hmass

theorem prime_seed {r t h : ℝ}
    (hc : Lattice (primeSample N z q P key (primeReference P q)) 1
      1.0005 (1.5 * log N) (P ++ seven)) (hr : log N ≤ r) :
    Covers (primeSample N z q P key (primeReference P q)) 1 t h (P ++ seven) []
      (fun _ => (2*r,1.0005)) := by
  apply hc.seed
  have hL : 1 ≤ log N := hc.large
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.finite_prime_cap
#print axioms SpectralChen.Resolvent.Finite.prime_seed
