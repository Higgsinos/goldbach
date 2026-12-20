import Second.Frames.TraceNormalize

/-! Exact cancellation of the base mask and the restricted trace
normalization at each prime up to the physical cutoff. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows

def vlocal (p : ℕ) : ℝ := 1-1/((p:ℝ)-1)
def dlocal (p : ℕ) : ℝ := 1-1/(p:ℝ)

theorem halfBase_subset (z : ℝ) (hz : 5 ≤ z) : halfBase ⊆ primeSet z := by
  intro p hp
  have hh : p=3 ∨ p=5 := by simpa [halfBase] using hp
  have hle : (p:ℝ)≤z := by rcases hh with rfl|rfl <;> norm_num <;> linarith
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),halfBase_primes p hp⟩

theorem D_prime_iff {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    p ∈ (15*N).primeFactors ↔ p ∈ halfBase ∨ p ∣ N := by
  rw [Nat.mem_primeFactors]
  have hdiv : p ∣ 15 ↔ p∈halfBase := by
    rw [show (15:ℕ)=3*5 by decide,hp.dvd_mul]
    have h3 : p ∣ 3 ↔ p=3 := Nat.prime_dvd_prime_iff_eq hp Nat.prime_three
    have h5 : p ∣ 5 ↔ p=5 := Nat.prime_dvd_prime_iff_eq hp (by decide)
    simp [h3,h5,halfBase]
  simp [hp,hp.dvd_mul,hdiv,hN.ne']

theorem baseAlpha_reindex (N : ℕ) {z : ℝ} (hz : 5 ≤ z) :
    baseAlpha halfBase N = ∏ p∈primeSet z,
      (if p∈halfBase ∧ ¬p∣N then vlocal p else 1) := by
  unfold baseAlpha
  have he : (primeSet z).filter (fun p => p∈halfBase) = halfBase := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right,fun hp => ⟨halfBase_subset z hz hp,hp⟩⟩
  conv_lhs => rw [← he,prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases hb : p∈halfBase
  · simp only [ite_eq_left hb,true_and]
    have hpr := halfBase_primes p hb
    have hu : IsUnit (N : ZMod p) ↔ ¬p∣N := by
      rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hpr.coprime_iff_not_dvd]
    unfold maskAlpha vlocal
    simp only [hu,hb,true_and]
  · simp [hb]

theorem V_reindex (N : ℕ) (z : ℝ) :
    V N z = ∏ p∈primeSet z, (if 3≤p ∧ ¬p∣N then vlocal p else 1) := by
  unfold V primeSet
  have he : ((range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬p∣N)) =
      (((range (⌊z⌋₊+1)).filter Nat.Prime).filter (fun p => 3≤p ∧ ¬p∣N)) := by
    ext p
    simp [and_assoc]
  rw [he,prod_filter]
  rfl

theorem cancellation (N : ℕ) (hN : 0 < N) (heven : 2 ∣ N)
    {z : ℝ} (hz : 5 ≤ z) :
    V N z * densityProduct (primeSet z ∩ (15*N).primeFactors) *
       traceEuler (primeSet z \ (15*N).primeFactors) =
        baseAlpha halfBase N * densityProduct (primeSet z) := by
  let P := primeSet z
  let D := (15*N).primeFactors
  rw [V_reindex,baseAlpha_reindex N hz]
  unfold densityProduct traceEuler
  have hi : P∩D = P.filter (·∈D) := by ext p; simp
  have hd : P\D = P.filter (·∉D) := by ext p; simp
  change (∏ p∈P,_) * (∏ p∈P∩D,_) * (∏ p∈P\D,_) = (∏ p∈P,_)*(∏ p∈P,_)
  rw [hi,hd,prod_filter,prod_filter,← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hpr := (mem_filter.mp hp).2
  have hD : p∈D ↔ p∈halfBase ∨ p∣N := D_prime_iff hN hpr
  have h2 := hpr.two_le
  by_cases hb : p∈halfBase
  · have h3 : 3≤p := by
      have he : p=3∨p=5 := by simpa [halfBase] using hb
      omega
    have hD' : p∈D := hD.2 (Or.inl hb)
    by_cases hn : p∣N <;> simp [hb,hn,hD',h3] <;> ring
  · by_cases hn : p∣N
    · have hD' : p∈D := hD.2 (Or.inr hn)
      simp [hb,hn,hD']
    · have hD' : p∉D := fun h => (hD.1 h).elim hb hn
      have h3 : 3≤p := by
        by_contra! hh
        have he : p=2 := by omega
        exact hn (he ▸ heven)
      simp [hb,hn,hD',h3, vlocal]
      simpa only [one_div] using (prime_density_local h3).symm

theorem densityProduct_tail (N : ℕ) (hN : 0 < N) (z : ℝ) (hz : 5 ≤ z)
    {U : ℕ} (hU : z ≤ U) (heven : 2∣N) :
    baseAlpha halfBase N*densityProduct (primeSet z)*
        densityProduct ((15*N).primeFactors \ primeSet z) ≤
      V N z * densityProduct (15*N).primeFactors * traceEuler (eligible 15 N U) := by
  let P := primeSet z
  let D := (15*N).primeFactors
  have hsub : P\D ⊆ eligible 15 N U := by
    intro p hp
    obtain ⟨hp',hnd⟩ := mem_sdiff.mp hp
    have hpr := (mem_filter.mp hp').2
    have hpn : ¬p∣15*N := fun hd => hnd (Nat.mem_primeFactors.mpr
      ⟨hpr,hd,Nat.mul_ne_zero (by decide) hN.ne'⟩)
    have h3 : 3≤p := by
      have h2 := hpr.two_le
      by_contra! h
      have he : p=2 := by omega
      exact hpn (he ▸ dvd_mul_of_dvd_right heven 15)
    have hle : (p:ℝ)≤z := (Nat.le_floor_iff (by linarith : 0≤z)).mp
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp').1))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hle.trans hU)),
      hpr,h3,hpn⟩
  have hE : traceEuler (P\D) ≤ traceEuler (eligible 15 N U) := by
    unfold traceEuler
    apply prod_le_prod_of_subset_of_one_le₀ hsub
    · intro p hp
      linarith [traceLocal_nonneg (mem_filter.mp (hsub hp)).2.2.1]
    · intro p hp _
      linarith [traceLocal_nonneg (mem_filter.mp hp).2.2.1]
  have hD : densityProduct D = densityProduct (P∩D)*densityProduct (D\P) := by
    unfold densityProduct
    rw [← prod_union]
    · congr 1
      ext p
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    · exact disjoint_left.mpr (by simp +contextual)
  have hV := V_pos N z
  have hd : 0 ≤ densityProduct D := densityProduct_nonneg
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [← cancellation N hN heven hz]
  calc
    _ = V N z * densityProduct D * traceEuler (P\D) := by rw [hD]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (mul_nonneg hV.le hd)

end
end Second.Frames



