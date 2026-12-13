import SpectralChen.MellinCoefficient

/-! # Exhausting the admissible squarefree divisors by finite sets of primes -/
noncomputable section
namespace SpectralChen.Mellin
open Filter Wave SpectralChen.Matrix

abbrev Primes := Finset Nat.Primes
def selected (N : ℕ) (S : Primes) := (S.image (fun p => p.val)).filter (fun p => ¬p ∣ N)
def modulus (N : ℕ) (S : Primes) := ∏ p ∈ selected N S, p

variable {N q : ℕ} {S : Primes}

lemma selected_prime (N : ℕ) (S : Primes) : ∀ p ∈ selected N S, Nat.Prime p := by
  intro p hp
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
  exact t.prop

lemma modulus_sf (N : ℕ) (S : Primes) : Squarefree (modulus N S) :=
  squarefree_subproduct (selected_prime N S)

lemma selected_eq (N : ℕ) (S : Primes) : (modulus N S).primeFactors = selected N S :=
  Nat.primeFactors_prod (selected_prime N S)

lemma modulus_cp (hN : N ≠ 0) (S : Primes) : (modulus N S).Coprime N := by
  rw [← Nat.disjoint_primeFactors (modulus_sf N S).ne_zero hN,selected_eq,Finset.disjoint_left]
  exact fun _ hp hn => (Finset.mem_filter.mp hp).2 (Nat.dvd_of_mem_primeFactors hn)

lemma modulus_member (hq : Squarefree q) (hc : q.Coprime N) :
    ∀ᶠ S : Primes in atTop, q ∈ (modulus N S).divisors := by
  have hh : ∀ᶠ S : Primes in atTop, ∀ p ∈ q.primeFactors, p ∈ selected N S := by
    apply (eventually_all_finset _).mpr
    intro p hp
    let t : Nat.Primes := ⟨p,Nat.prime_of_mem_primeFactors hp⟩
    filter_upwards [eventually_ge_atTop ({t} : Primes)] with S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,hS (Finset.mem_singleton_self _),rfl⟩,
      coprime_skip hc t.prop (Nat.dvd_of_mem_primeFactors hp)⟩
  filter_upwards [hh] with S hS
  have hn := (modulus_sf N S).ne_zero
  refine Nat.mem_divisors.mpr ⟨?_,hn⟩
  have ht : q.primeFactors ⊆ (modulus N S).primeFactors := by
    rw [selected_eq]
    exact fun p hp => hS p hp
  simpa only [Nat.prod_primeFactors_of_squarefree hq] using
    (Nat.prod_primeFactors_dvd_iff hn).mpr ht

lemma ready (b : Band) (N : ℕ) :
    ∀ᶠ S : Primes in atTop, b.mods N ⊆ (modulus N S).divisors := by
  have hh : ∀ᶠ S : Primes in atTop, ∀ q ∈ b.mods N, q ∈ (modulus N S).divisors := by
    apply (eventually_all_finset _).mpr
    intro q hq
    exact modulus_member (Band.mem.mp hq).2.1 (Band.mem.mp hq).2.2.1
  exact hh.mono fun _ h _ hp => h _ hp

lemma outside {b : Band} (hN : 1 < N) (hb : b.size ≤ 1)
    (hq : q ∈ (modulus N S).divisors) (hn : q ∉ b.mods N) : b.cf N q = 0 := by
  by_contra ht
  obtain ⟨hs,hl⟩ := Cut.coeff_support ht
  have hp := Nat.pos_of_mem_divisors hq
  apply hn
  refine Band.mem.mpr ⟨⟨hp,?_⟩,hs,(modulus_cp (by omega : N ≠ 0) S).of_dvd_left
    (Nat.dvd_of_mem_divisors hq),hl⟩
  have hx : len N q < 1 := hl.trans_le hb
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hy := (div_lt_one hL).mp hx
  have hh : (q:ℝ) < N := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hy
  exact_mod_cast hh.le

lemma prime_reindex (N : ℕ) (S : Primes) (F : ℕ → ℂ) :
    ∏ p ∈ S, (if p.val ∣ N then (1:ℂ) else F p) =
      ∏ p ∈ (modulus N S).primeFactors, F p := by
  rw [selected_eq,selected,Finset.prod_filter,Finset.prod_image
    (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective).injOn]
  exact Finset.prod_congr rfl (fun _ _ => by simp)

lemma prime_star_reindex {r : ℕ} (hc : r.Coprime N) (S : Primes) (s t : ℝ) :
    ∏ p ∈ S, rawStar N r (shift N s) (shift N t) p =
      ∏ p ∈ (modulus N S).primeFactors, (if p ∣ r then
        Bp p (shift N s) (shift N t)/((p:ℂ)-1) else 1+Bp p (shift N s) (shift N t)/((p:ℂ)-1)) := by
  rw [← prime_reindex]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p.val ∣ r
  · simp [rawStar,h,coprime_skip hc p.prop h]
  · simp [rawStar,raw₁,h]

end SpectralChen.Mellin
