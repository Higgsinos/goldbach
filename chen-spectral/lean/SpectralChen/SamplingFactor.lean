import SpectralChen.SamplingPool
import SpectralChen.FactorCount

/-! # Exact logarithmic sampling of squarefree factorizations

A mark on a prime divisor p of m contributes log p / log m. Summing over
the marks removes the choice of a distinguished prime without a factorial.
-/
noncomputable section
namespace SpectralChen.Sampling
open Real Finset
open scoped Classical

theorem pool_zero (N d : ℕ) : pool 0 N d = lastPrimes N d := by
  ext m
  simp only [pool,lastPrimes,mem_filter,zero_add,← prime_iff_length]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by simp [Nat.primeFactorsList_prime h.2.1],h.2⟩⟩

private lemma perm_mul {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (p*m).primeFactorsList.Perm (p :: m.primeFactorsList) := by
  simpa only [Nat.primeFactorsList_prime hp,List.singleton_append] using
    Nat.perm_primeFactorsList_mul hp.ne_zero hm.ne'

theorem pool_perm {n N d p m : ℕ} (hp : p ∈ options N d) (hm : m ∈ pool n N (d*p)) :
    (p*m).primeFactorsList.Perm (p :: m.primeFactorsList) ∧ p*m ∈ pool (n+1) N d := by
  obtain ⟨hpI,hpr,hpc⟩ := mem_filter.mp hp
  have hd : 0 < d := by
    by_contra! h
    have hd : d = 0 := by omega
    simp [height,hd] at hpI
  obtain ⟨hmI,hnd,hl,hc,hlow,hhigh⟩ := mem_filter.mp hm
  have hm0 : 0 < m := (mem_Icc.mp hmI).1
  have he := perm_mul hpr hm0
  rw [← mul_assoc,Nat.coprime_mul_iff_right] at hc
  rw [mul_assoc] at hlow hhigh
  have hpm : 0 < p*m := Nat.mul_pos hpr.pos hm0
  have hu : p*m ≤ d*(p*m) := Nat.le_mul_of_pos_left _ hd
  refine ⟨he,mem_filter.mpr ⟨mem_Icc.mpr ⟨hpm,by omega⟩,he.nodup_iff.mpr ?_,
    he.length_eq.trans (by simp [hl]),Nat.coprime_mul_iff_left.mpr ⟨hpc,hc.1⟩,hlow,hhigh⟩⟩
  refine List.nodup_cons.mpr ⟨fun h => ?_,hnd⟩
  exact hpr.coprime_iff_not_dvd.mp hc.2.symm ((Nat.mem_primeFactorsList hm0.ne').mp h).2

private lemma pool_div {n N d p m : ℕ} (hd : 0 < d) (hm : m ∈ pool (n+1) N d)
    (hp : p ∈ m.primeFactors) : p ∈ options N d ∧ m/p ∈ pool n N (d*p) := by
  obtain ⟨hmI,hnd,hl,hc,hlow,hhigh⟩ := mem_filter.mp hm
  obtain ⟨hpr,hdv,hm0⟩ := Nat.mem_primeFactors.mp hp
  have hp0 := hpr.pos
  have hm1 := Nat.pos_of_ne_zero hm0
  have hpm := Nat.le_of_dvd hm1 hdv
  have hu := Nat.div_pos hpm hp0
  have he : m.primeFactorsList.Perm (p :: (m/p).primeFactorsList) := by
    simpa only [Nat.mul_div_cancel' hdv] using perm_mul hpr hu
  obtain ⟨hnp,hn⟩ := List.nodup_cons.mp (he.nodup_iff.mp hnd)
  have hlen := he.length_eq
  rw [List.length_cons] at hlen
  have hpc : (m/p).Coprime p := (hpr.coprime_iff_not_dvd.mpr fun hh =>
    hnp ((Nat.mem_primeFactorsList hu.ne').mpr ⟨hpr,hh⟩)).symm
  have hmc : (m/p).Coprime (N*d) := hc.of_dvd_left (Nat.div_dvd_of_dvd hdv)
  have hpd : p*d ≤ N := by
    have := Nat.mul_le_mul_left d hpm
    rw [mul_comm p]
    omega
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0,Nat.le_floor ?_⟩,hpr,hc.of_dvd_left hdv⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hu,(Nat.div_le_self _ _).trans (mem_Icc.mp hmI).2⟩,
      hn,by omega,?_,?_⟩⟩
  · exact (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr (by exact_mod_cast hpd)
  · rw [← mul_assoc,Nat.coprime_mul_iff_right]
    exact ⟨hmc,hpc⟩
  · rw [mul_assoc d p,Nat.mul_div_cancel' hdv]
    exact ⟨hlow,hhigh⟩

theorem pool_reindex (n : ℕ) {N d : ℕ} (hd : 0 < d) (W : ℕ → ℕ → ℝ) :
    (∑ p ∈ options N d, ∑ u ∈ pool n N (d*p), W p (p*u)) =
      ∑ m ∈ pool (n+1) N d, ∑ p ∈ m.primeFactors, W p m := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1*x.2,x.1⟩) (fun y _ => ⟨y.2,y.1/y.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨p,u⟩ h
    obtain ⟨hp,hu⟩ := mem_sigma.mp h
    have hpr : p.Prime := (mem_filter.mp hp).2.1
    have hu0 : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
    exact mem_sigma.mpr ⟨(pool_perm hp hu).2,Nat.mem_primeFactors.mpr
      ⟨hpr,dvd_mul_right _ _,(Nat.mul_pos hpr.pos hu0).ne'⟩⟩
  · intro y hy
    obtain ⟨hm,hp⟩ := mem_sigma.mp hy
    exact mem_sigma.mpr (pool_div hd hm hp)
  · rintro ⟨p,u⟩ h
    have hpr : p.Prime := (mem_filter.mp (mem_sigma.mp h).1).2.1
    change (⟨p,p*u/p⟩ : Σ _ : ℕ, ℕ) = ⟨p,u⟩
    rw [Nat.mul_div_cancel_left _ hpr.pos]
  · rintro ⟨m,p⟩ h
    have hdv : p ∣ m := (Nat.mem_primeFactors.mp (mem_sigma.mp h).2).2.1
    change (⟨p*(m/p),p⟩ : Σ _ : ℕ, ℕ) = ⟨m,p⟩
    rw [Nat.mul_div_cancel' hdv]

theorem pool_rec (n : ℕ) {N d : ℕ} (hN : 1 < N) (hd : 0 < d) (F : ℕ → ℝ) :
    (∑ p ∈ options N d, bias p * (normFactor N (d*p) *
      ∑ u ∈ pool n N (d*p), F (p*u) / log (↑(p*u:ℕ)))) =
      normFactor N d * ∑ m ∈ pool (n+1) N d, F m := by
  let W (p m : ℕ) := log p * (normFactor N d * F m / log m)
  refine Eq.trans (b := ∑ p ∈ options N d, ∑ u ∈ pool n N (d*p), W p (p*u)) ?_ ?_
  · apply sum_congr rfl
    intro p hp
    have hpr : p.Prime := (mem_filter.mp hp).2.1
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    have hn0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro u _
    unfold W bias normFactor
    rw [Nat.cast_mul d]
    field_simp [hp0,hn0]
  rw [pool_reindex n hd W,mul_sum]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hmI,hnd,hl,_⟩ := mem_filter.mp hm
  have h₁ : 1 < m := by
    have := (mem_Icc.mp hmI).1
    by_contra! h
    have he : m = 1 := by omega
    simp [he] at hl
  have hs := (Nat.squarefree_iff_nodup_primeFactorsList (by omega : m ≠ 0)).mpr hnd
  have hlog : log m ≠ 0 := (log_pos (by exact_mod_cast h₁)).ne'
  unfold W
  rw [← sum_mul,← log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs,mul_div_cancel₀ _ hlog]

end SpectralChen.Sampling
