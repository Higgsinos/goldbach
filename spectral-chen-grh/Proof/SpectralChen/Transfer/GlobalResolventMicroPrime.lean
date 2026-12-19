import SpectralChen.Transfer.GlobalResolventFiniteRoot
import SpectralChen.Transfer.GlobalResolventLowerPrice
import Chen.GRH.TrueMicro

/-! The short windows have fewer than seven small primes. The signed
sample can use its exact list without appending the usual first seven. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows (V B B_pos V_pos)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Finset SignedStep Real
variable {P I J A : List ℕ} {N q k : ℕ} {z t w : ℝ} {U : Bounds}

def primeReference (P : List ℕ) (q : ℕ) : Average :=
  (1 / (q.totient:ℝ)) • independent P

theorem reference_value {P : List ℕ} {N q : ℕ} {z : ℝ} (hP : P.Nodup)
    (hc : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    primeReference P q (prefixMask N P) = V N z / q.totient := by
  have hfin : P.toFinset.filter (fun p => ¬ p ∣ N) =
      (range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) := by
    ext p
    simp only [mem_filter,List.mem_toFinset,hc,mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpr,h3,hz⟩,hd⟩
      exact ⟨Nat.le_floor hz,hpr,h3,hd⟩
    · rintro ⟨hp,hpr,h3,hd⟩
      have hz : 0 ≤ z := by
        by_contra! h
        rw [Nat.floor_of_nonpos h.le] at hp
        omega
      exact ⟨⟨hpr,h3,(Nat.cast_le.mpr hp).trans (Nat.floor_le hz)⟩,hd⟩
  rw [primeReference,LinearMap.smul_apply,smul_eq_mul,independent_mask hP,hfin,
      mul_comm,←div_eq_mul_one_div]
  rfl



def data (N : ℕ) (z : ℝ) (q : ℕ) (P : List ℕ) : Sample :=
  ⟨N,q,false,0,V N z / v P,primeRows N z q,primeReference P q,P⟩

theorem finite_prime_cap
    (hN : 0 < N) (hq : 0 < q) (hL : 1 ≤ log N)
    (hP : P.Nodup)
    (hcover : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hpr : ∀ p ∈ P, q.Coprime p)
    (hmin : 3 ≤ log N * v P) :
    Lattice (data N z q P) 1
      1.001 (1.5 * log N) P := by
  have hv : prob N P = V N z := by
    have h := reference_value (N:=N) (q:=1) hP hcover
    simpa [primeReference,prob] using h
  have ho : ∀ p ∈ P, 3 ≤ p := fun p hp => ((hcover p).mp hp).2.1
  have hu := prob_range (N:=N) hP ho
  rw [hv] at hu
  have hpv := hu.2.2
  have hp : ∀ p ∈ P, Nat.Prime p := fun p hm => ((hcover p).mp hm).1
  have hu' : unitPrice (data N z q P) 1 =
      1/(q.totient:ℝ) := by simp [unitPrice,data,Sample.M]
  refine ⟨hL,(one_le_div hpv).mpr hu.1,by norm_num,hq,ho,
    by linarith only [hL],?_,?_,?_⟩
  · simp only [Sample.lam,Sample.L,data]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  · intro J I A he ha hact
    rw [hu']
    have hs := ha.trans (show J.Sublist P by rw [he]; exact List.sublist_append_left _ _)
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
    change prob N I ≤ V N z / v P * v I
    rw [div_mul_eq_mul_div,le_div_iff₀ hpv]
    exact hmass

theorem prime_seed {r t h : ℝ}
    (hc : Lattice (data N z q P) 1
      1.001 (1.5 * log N) P) (hr : log N ≤ r) :
    Covers (data N z q P) 1 t h P []
      (fun _ => (2*r,1.001)) := by
  apply hc.seed
  have hL : 1 ≤ log N := hc.large
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]



theorem prime_identity (hn : 4 ≤ N) (he : Even N) (hq : 0 < q)
    (hP : P.Nodup)
    (hcover : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    starred N z q * (q.totient : ℝ) = B .first N z *
      (1 + value (data N z q P) 1 P []) := by
  have hv := (prob_range (N:=N) hP (fun p hp => ((hcover p).mp hp).2.1)).2.2
  have hV := V_pos N z
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfac : (data N z q P).factor [] =
      q.totient / ((V N z / v P) * (1:ℝ)) * 1 := rfl
  simp only [value,E,SignedStep.measure,hfac]
  simp only [data,mul_one,LinearMap.sub_apply,packet,B]
  rw [primeRows_root he hcover,reference_value hP hcover]
  field_simp
  ring

theorem prime_reading (hn : 4 ≤ N) (he : Even N) (hq : 0 < q)
    (hP : P.Nodup)
    (hcover : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : Covers (data N z q P) 1 t w [] P U)
    (hk : k*w ≤ t - log q) :
    B .first N z * (1 - (U k).2) / q.totient ≤ starred N z q ∧
    starred N z q ≤ B .first N z * (1 + (U k).1) / q.totient := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_iff₀ hφ,le_div_iff₀ hφ,prime_identity hn he hq hP hcover]
  obtain ⟨hu,hd⟩ := hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,data] using hk)
  have h := (B_pos hn .first z).le
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hd]) h,
    mul_le_mul_of_nonneg_left (by linarith only [hu]) h⟩



variable {D : Sample} {ε : ℝ}

theorem packet_price (hL : 21 ≤ D.L) (hd : A.Nodup) (ho : ∀ p ∈ A, 3 ≤ p)
    (hp : ∀ J, J.Nodup → J ⊆ A → (∀ p ∈ J, ¬p ∣ D.N) →
        |(D.μ - D.μ₀) (joint D.N I J)| ≤ ε) (he : 0 ≤ ε) :
    |(D.μ-D.μ₀) (fun ω => prefixMask D.N I ω * packet (hit D.N) g D.lam 1 A ω)| ≤
      1.00001 * ε := by
  have hf : ModulusCost (fun _ => ε) :=
    ⟨fun _ => he,fun _ _ _ => le_rfl,fun _ _ h =>
      mul_le_of_le_one_left he (g_pos h).2.le⟩
  have h : ProductBound D.N (restrictBy (D.μ-D.μ₀) (prefixMask D.N I)) A
      (fun _ => ε) := hp
  have h' := h.packet_bound (I:=[]) (J:=[]) hf D (by linarith) (by simp) ho
    (by simpa using hd) (by simp) 1
  simp only [prefixMask,bits,List.map_nil,List.prod_nil,mul_one,List.length_nil,
    pow_zero,one_mul,restrictBy_apply] at h'
  have hlam : D.lam 1 ≤ 0.0000025 := by
    have h1 : 0 < D.L := by linarith only [hL]
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL]
  exact h'.trans (mul_le_mul_of_nonneg_right (by linarith only [hlam]) he)



end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.prime_reading
