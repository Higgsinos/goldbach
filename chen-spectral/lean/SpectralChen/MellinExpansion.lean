import SpectralChen.MellinFour
import SpectralChen.Progressions

/-! # Exact finite Euler products over a squarefree modulus -/
noncomputable section
namespace SpectralChen.Mellin
open Wave

variable {Q q r : ℕ}

lemma sf_dvd (h : Squarefree Q) (hq : q ∈ Q.divisors) : Squarefree q :=
  h.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq)

lemma expand_product (h : Squarefree Q) (F G : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors, (F p + G p) =
      ∑ q ∈ Q.divisors, (∏ p ∈ q.primeFactors, F p) *
        (∏ p ∈ Q.primeFactors \ q.primeFactors, G p) := by
  rw [Finset.prod_add]
  have hs (s) (hs : s ∈ Q.primeFactors.powerset) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp))
  refine Finset.sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ hs ?_ ?_
  · intro s hs
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.mem_powerset.mp hs)
    exact Nat.mem_divisors.mpr ⟨hd.trans Q.prod_primeFactors_dvd,h.ne_zero⟩
  · exact fun _ hd => Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h.ne_zero)
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree (sf_dvd h hd)
  · intro s ht
    rw [hs s ht]

lemma expand_one (h : Squarefree Q) (F : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors, (1 + F p) =
      ∑ q ∈ Q.divisors, ∏ p ∈ q.primeFactors, F p := by
  simpa only [add_comm _ (1:ℂ),Finset.prod_const_one,mul_one] using
    expand_product h F (fun _ => 1)

lemma expand_forced (h : Squarefree Q) (hr : r ∣ Q) (F : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors, (if p ∣ r then F p else 1+F p) =
      ∑ q ∈ Q.divisors, if r ∣ q then ∏ p ∈ q.primeFactors, F p else 0 := by
  have hs := h.squarefree_of_dvd hr
  let G (p : ℕ) : ℂ := if p ∣ r then 0 else 1
  have he (p : ℕ) : (if p ∣ r then F p else 1+F p) = F p + G p := by
    unfold G
    split <;> simp [add_comm]
  simp_rw [he]
  rw [expand_product h F G]
  apply Finset.sum_congr rfl
  intro q hq
  have ht := (sf_dvd h hq).ne_zero
  split
  · rename_i hd
    rw [Finset.prod_eq_one (f := G) (by
      intro p hp
      obtain ⟨hp',hp''⟩ := Finset.mem_sdiff.mp hp
      exact ite_eq_right (fun hpr => hp'' ((Nat.prime_of_mem_primeFactors hp').mem_primeFactors
        (dvd_trans hpr hd) ht))),mul_one]
  · rename_i hd
    have hn : ¬r.primeFactors ⊆ q.primeFactors := by
      rw [← Nat.prod_primeFactors_dvd_iff ht,Nat.prod_primeFactors_of_squarefree hs]
      exact hd
    obtain ⟨p,hp,hnp⟩ := Finset.not_subset.mp hn
    have hp' := Finset.mem_sdiff.mpr ⟨Nat.primeFactors_mono hr h.ne_zero hp,hnp⟩
    rw [Finset.prod_eq_zero hp' (show G p = 0 from ite_eq_left (Nat.dvd_of_mem_primeFactors hp)),
      mul_zero]

lemma expand_complement (h : Squarefree Q) (hq : q ∈ Q.divisors) (F : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors \ q.primeFactors, (1 + F p) =
      ∑ l ∈ Q.divisors, if l.Coprime q then ∏ p ∈ l.primeFactors, F p else 0 := by
  let G (p : ℕ) : ℂ := if p ∈ q.primeFactors then 0 else F p
  have he : ∏ p ∈ Q.primeFactors \ q.primeFactors, (1+F p) =
      ∏ p ∈ Q.primeFactors, (1+G p) := by
    apply Eq.trans (b := ∏ p ∈ Q.primeFactors \ q.primeFactors, (1+G p))
    · exact Finset.prod_congr rfl (fun _ hp => by unfold G; rw [ite_eq_right (Finset.mem_sdiff.mp hp).2])
    · apply Finset.prod_subset (Finset.sdiff_subset)
      intro p hp hn
      simp only [G,ite_true,add_zero,show p ∈ q.primeFactors from by
        by_contra hc
        exact hn (Finset.mem_sdiff.mpr ⟨hp,hc⟩)]
  rw [he,expand_one h]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [← Nat.disjoint_primeFactors (sf_dvd h hl).ne_zero (sf_dvd h hq).ne_zero]
  split
  · rename_i hd
    exact Finset.prod_congr rfl (fun _ hp => ite_eq_right (Finset.disjoint_left.mp hd hp))
  · rename_i hd
    obtain ⟨p,hp,hpq⟩ := Finset.not_disjoint_iff.mp hd
    exact Finset.prod_eq_zero hp (ite_eq_left hpq)

lemma expand_two (h : Squarefree Q) (F G : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors, (1+(F p+G p)) =
      ∑ q ∈ Q.divisors, (∏ p ∈ q.primeFactors, G p) *
        (∑ l ∈ Q.divisors, if l.Coprime q then ∏ p ∈ l.primeFactors, F p else 0) := by
  simp_rw [show ∀ p, 1+(F p+G p) = G p + (1+F p) by intro; ring]
  rw [expand_product h G (fun p => 1+F p)]
  exact Finset.sum_congr rfl fun q hq => by rw [expand_complement h hq]

lemma product_cast (h : Squarefree Q) : ∏ p ∈ Q.primeFactors, (p:ℂ) = Q := by
  rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree h]

lemma totient_cast (h : Squarefree Q) : ∏ p ∈ Q.primeFactors, ((p:ℂ)-1) = Q.totient := by
  have ht := congrArg (fun q : ℚ => (q:ℂ)) (Nat.totient_eq_mul_prod_factors Q)
  push_cast at ht
  rw [ht,← product_cast h,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [mul_sub,mul_one,mul_inv_cancel₀ hn]

end SpectralChen.Mellin
