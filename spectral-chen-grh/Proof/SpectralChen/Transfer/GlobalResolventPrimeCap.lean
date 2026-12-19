import SpectralChen.Transfer.GlobalResolventCap
import SpectralChen.Prime.GlobalPrimeHits

noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows (V)
open Real Finset

theorem prod_nat_g {A : List ℕ} (ha : ∀ p ∈ A, 3 ≤ p) :
    1 ≤ (A.prod:ℝ) * (A.map g).prod := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have h : (3:ℝ) ≤ p := by exact_mod_cast ha p List.mem_cons_self
    rw [List.map_cons,List.prod_cons,List.prod_cons,Nat.cast_mul,mul_mul_mul_comm]
    have h1 : 1 ≤ (p:ℝ)*g p := by
      unfold g
      rw [← mul_div_assoc,mul_one]
      exact (one_le_div (by linarith)).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 (ih fun a h => ha a (List.mem_cons_of_mem _ h))

theorem cap_small {D : Sample} {I : List ℕ} (hL : 1 ≤ D.L)
    (hmin : 3 ≤ D.L * v (I ++ seven)) :
    2.5 * D.lam 1 * (9*D.L) ≤ 0.005 * v (I ++ seven) := by
  have h : 0 < D.L := by linarith
  unfold Sample.lam
  field_simp
  linarith only [hmin]

theorem v_mono {J I : List ℕ} (ho : ∀ p ∈ J ++ I, 3 ≤ p) :
    v (J ++ I) ≤ v I := by
  have hv (A : List ℕ) (h : ∀ p ∈ A, 3 ≤ p) : 0 ≤ v A := by
    induction A with
    | nil => simp [v]
    | cons p A ih =>
      rw [v]
      exact mul_nonneg (sub_nonneg.mpr (g_pos (h p List.mem_cons_self)).2.le)
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [List.cons_append] at ho ⊢
    have ht : ∀ q ∈ J ++ I, 3 ≤ q := fun q hq => ho q (List.mem_cons_of_mem _ hq)
    rw [v]
    exact le_trans (mul_le_of_le_one_left (hv _ ht)
      (sub_le_self _ (g_pos (ho p List.mem_cons_self)).1.le)) (ih ht)

theorem masked_rows {N q : ℕ} {z : ℝ} {J : List ℕ} (I : List ℕ) (hN : 0 < N) (hq : 0 < q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p) :
    0 ≤ primeRows N z q (Sample.mixed N I J) ∧
    primeRows N z q (Sample.mixed N I J) ≤ 9*log N * (1 / q.totient) * (J.map g).prod := by
  have ht : 0 ≤ primeRows N z q (Sample.mixed N I J) ∧
      primeRows N z q (Sample.mixed N I J) ≤ primeRows N z q (bits N J) := by
    have hu : ∀ n ∈ range N,
        let a := if q ∣ N-n then starWeight N (starPrimes N z q) n / ((N:ℝ)/6) else 0
        0 ≤ a * Sample.mixed N I J (residue N n) ∧
          a * Sample.mixed N I J (residue N n) ≤ a * bits N J (residue N n) := by
      intro n hn
      have hn' := mem_range.mp hn
      have hw := div_nonneg (star_nonneg (starPrimes N z q) hn')
        (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
      simp only [Sample.mixed,mask_value _ hn',bits,hit_prod hn' hJ hp ha]
      split_ifs <;> simp [hw]
    exact ⟨sum_nonneg (fun n hn => (hu n hn).1),sum_le_sum (fun n hn => (hu n hn).2)⟩
  refine ⟨ht.1,ht.2.trans ((primeRows_hits_cap hN hq hc hJ hp ha).trans ?_)⟩
  have hj := list_primes_pos hp
  have hq' := Nat.totient_pos.mpr hq
  have hφ : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hg := prod_nat_g ho
  have hℓ := log_natCast_nonneg N
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hφ hℓ,
    mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg q) hℓ),
    mul_nonneg (Nat.cast_nonneg q) hℓ]

theorem prime_lattice {N q : ℕ} {z key : ℝ} {P J I A : List ℕ}
    (hN : 0 < N) (hq : 0 < q) (hL : 1 ≤ log N)
    (hP : (P ++ seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hpr : ∀ p ∈ P, 9 ≤ p ∧ q.Coprime p)
    (hmin : 3 ≤ log N * v (P ++ seven))
    (hIJ : P = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ N) :
    -(primeSample N z q P key (primeReference P q)).E I A ≤ 1.005 * v (I ++ seven) := by
  have hfull : P ++ seven = J ++ (I ++ seven) := by simp [hIJ]
  have hv : prob N (P ++ seven) = V N z := by
    have h := reference_value (N:=N) (q:=1) hP hcover
    simpa [primeReference,prob] using h
  have ho : ∀ p ∈ P ++ seven, 3 ≤ p := fun p hp => ((hcover p).mp hp).2.1
  have hu := prob_range (N:=N) hP ho
  rw [hv] at hu
  have hpv := hu.2.2
  have hnd : (J ++ (I ++ seven)).Nodup := hfull ▸ hP
  have hodd : ∀ p ∈ J ++ (I ++ seven), 3 ≤ p := by rw [← hfull]; exact ho
  have hmass := prob_prefix (N:=N) hnd hodd
  rw [← hfull,hv] at hmass
  have hhalf := prob_range (N:=N)
    (hnd.sublist (List.sublist_append_right J (I ++ seven)))
    (fun p hp => hodd p (by simp [hp]))
  have hmin' : 3 ≤ log N * v (I ++ seven) := by
    rw [hfull] at hmin
    exact hmin.trans (mul_le_mul_of_nonneg_left (v_mono hodd) (log_natCast_nonneg N))
  have hmem (p : ℕ) (hp : p ∈ A) : p ∈ P := by simp [hIJ,ha.subset hp]
  have hA (p : ℕ) (hp : p ∈ A) := hpr p (hmem p hp)
  have href (K : List ℕ) (hk : K.Sublist A) :
      primeReference P q (Sample.mixed N I K) =
        (1/(q.totient:ℝ)) * (prob N (I ++ seven) * (K.map g).prod) := by
    rw [primeReference,LinearMap.smul_apply,smul_eq_mul,hfull]
    exact congrArg (fun x : ℝ => 1/(q.totient:ℝ)*x)
      (mixed_hits hnd (hk.trans ha) (fun p hp => hact p (hk.subset hp)))
  apply Sample.LatticeBounds.lattice (k:=9*log N)
  refine ⟨hL,(one_le_div hpv).mpr hu.1,hq,fun p hp => (hA p hp).1,
    by linarith only [hL],cap_small hL hmin',?_,?_,?_⟩
  · intro K hk
    have hn := hP.sublist ((hk.trans ha).trans (show J.Sublist (P ++ seven) by
      rw [hfull]; exact List.sublist_append_left _ _))
    exact masked_rows I hN hq (list_coprime fun p hp => (hA p (hk.subset hp)).2)
      hn (fun p hp => ((hcover p).mp (by simp [hmem p (hk.subset hp)])).1)
      (fun p hp => hact p (hk.subset hp)) (fun p hp => by
        have := (hA p (hk.subset hp)).1; omega)
  · intro K hk
    change 0 ≤ primeReference P q (Sample.mixed N I K) ∧
      primeReference P q (Sample.mixed N I K) ≤ 1/(q.totient:ℝ) * (K.map g).prod
    rw [href K hk]
    have hg := g_product_pos (A:=K) (fun p hp => by
      have := (hA p (hk.subset hp)).1; omega)
    have hpos := hhalf.2.2.trans_le hhalf.1
    exact ⟨by positivity,mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hg.le hhalf.2.1) (by positivity)⟩
  · change primeReference P q (Sample.mixed N I A) ≤
      V N z / v (P ++ seven) * v (I ++ seven) * (1 / q.totient) * (A.map g).prod
    rw [href A (List.Sublist.refl _),←mul_assoc,mul_comm (1/(q.totient:ℝ))]
    have hg := g_product_pos (A:=A) (fun p hp => by have := (hA p hp).1; omega)
    apply mul_le_mul_of_nonneg_right _ hg.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hpv]
    exact hmass

end SpectralChen.Resolvent
#print axioms SpectralChen.Resolvent.prime_lattice
