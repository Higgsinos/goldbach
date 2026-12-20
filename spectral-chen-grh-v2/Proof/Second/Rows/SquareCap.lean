import Second.Rows.StarMarks
import Second.Rows.Activation

/-! The square modulus at the short endpoints. A complete six-step
cycle contributes one admissible class, or two when 3 divides N. The
virtual-coordinate normalization compensates exactly for the latter. -/
noncomputable section
set_option maxHeartbeats 1400000
namespace Second.Rows
open Finset Real
open scoped Classical
open Second.Flow Second.Rows.ActualDensity

theorem star_coprime_low {N t p : ℕ} {Z : ℝ} (hp : p.Prime) (hZ : log p ≤ Z)
    (hw : starWeight N Z t ≠ 0) : t.Coprime p := by
  unfold starWeight at hw
  split at hw
  · contradiction
  rename_i hdel
  have hpow : IsPrimePow t := by
    by_contra hp'
    simp [vonWeighted,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp'] at hw
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff t).mp hpow
  rw [Nat.pow_minFac hk.ne',hq.minFac_eq] at hdel
  exact ((Nat.coprime_primes hq hp).mpr (fun he => hdel (Or.inl (he.symm ▸ hZ)))).pow_left _

theorem virtualSurvival_le_one (N : ℕ) (Z : ℝ) : virtualSurvival N Z ≤ 1 := by
  unfold virtualSurvival
  apply le_trans (b:=∏ _p ∈ (univ : Finset (I Z)),(1:ℝ))
  swap
  · simp
  apply prod_le_prod₀
  · intro p hp
    split
    · norm_num
    · exact (local_weight_pos _ _ (r_pos Z p) false).le
  · intro p hp
    split
    · exact le_rfl
    · unfold Second.Flow.weight
      simp only [Bool.false_eq_true,ite_false]
      exact (div_le_one (by positivity [r_pos Z p])).mpr (by linarith)

theorem three_mem_low {Z : ℝ} (hZ : log 3 ≤ Z) : (3:ℕ) ∈ lowPrimes Z := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),by decide,by decide⟩
  exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<3)).mp hZ

theorem virtualSurvival_le_half {N : ℕ} {Z : ℝ} (hZ : log 3 ≤ Z) (hN : 3 ∣ N) :
    virtualSurvival N Z ≤ 1/2 := by
  let p : I Z := ⟨3,three_mem_low hZ⟩
  unfold virtualSurvival
  rw [← mul_prod_erase _ _ (mem_univ p)]
  have hp : (if active N Z p then 1 else Second.Flow.weight (r Z) p false) = (1/2:ℝ) := by
    simp [p,active,hN,r,Second.Flow.weight]
    norm_num
  rw [hp]
  apply mul_le_of_le_one_right (by norm_num)
  apply le_trans (b:=∏ _q ∈ (univ.erase p),(1:ℝ))
  swap
  · simp
  apply prod_le_prod₀
  · intro q hq
    split
    · norm_num
    · exact (local_weight_pos _ _ (r_pos Z q) false).le
  · intro q hq
    split
    · exact le_rfl
    · unfold Second.Flow.weight
      simp only [Bool.false_eq_true,ite_false]
      exact (div_le_one (by positivity [r_pos Z q])).mpr (by linarith)

def squareClasses (N : ℕ) : ℕ := if 3 ∣ N then 2 else 1

theorem survival_class_bound {N : ℕ} {Z : ℝ} (hZ : log 3 ≤ Z) :
    (squareClasses N:ℝ)*vacant (r Z) ∅ ≤ activeSurvival N Z := by
  unfold squareClasses
  rw [survival_factor]
  have ha := activeSurvival_pos N Z
  split
  · rename_i h
    have hh := mul_le_mul_of_nonneg_left (virtualSurvival_le_half hZ h) ha.le
    push_cast
    linarith only [hh]
  · have hh := mul_le_mul_of_nonneg_left (virtualSurvival_le_one N Z) ha.le
    simpa using hh

theorem V_le_zero_indicator {h : ℝ} (hh : 64 ≤ h) (k : ℕ) :
    lowV (h*k) ≤ if k=0 then 1 else 0 := by
  by_cases hk : k=0
  · simp [hk,low_zero.2]
  · rw [ite_eq_right hk]
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h0 : 0 ≤ h := by linarith
    have hmul : h ≤ h*k := by simpa using mul_le_mul_of_nonneg_left hk' h0
    exact (low_large (hh.trans hmul)).2.2.le

def squareSupport (N q : ℕ) (Z : ℝ) : Finset ℕ :=
  (range N).filter fun t => q^2 ∣ N-t ∧ starWeight N Z t ≠ 0 ∧ K (N-t) Z=0

theorem no_low_three {m : ℕ} {Z : ℝ} (hm : 0 < m) (hZ : log 3 ≤ Z) (hK : K m Z=0) :
    ¬ 3 ∣ m := by
  intro hd
  have hp : Nat.Prime 3 := by decide
  have h3 := hp.mem_primeFactors hd hm.ne'
  have hmem : (3:ℕ) ∈ low m Z := mem_filter.mpr ⟨h3,hZ⟩
  unfold K at hK
  exact (card_pos.mpr ⟨3,hmem⟩).ne' hK

theorem square_quotient_residue {N q t : ℕ} {Z : ℝ} (hN : Even N)
    (hZ : log 3 ≤ Z) (hq : q.Prime) (hqZ : Z<log q)
    (ht : t ∈ squareSupport N q Z) :
    let m := (N-t)/(q^2)
    m%6=1 ∨ m%6=5 := by
  obtain ⟨ht,hdiv,hw,hK⟩ := mem_filter.mp ht
  have hlt := mem_range.mp ht
  have hM : 0 < N-t := by omega
  have h3 := no_low_three hM hZ hK
  have htodd : ¬2 ∣ N-t := by
    intro hd
    have hcop := (star_support hlt hw).2
    exact (by decide : (2:ℕ) ≠ 1) ((hcop.of_dvd_left hd).eq_one_of_dvd (even_iff_two_dvd.mp hN))
  have hm := Nat.mul_div_cancel' hdiv
  have h2 : ¬2 ∣ (N-t)/(q^2) := by
    intro hd
    obtain ⟨k,hk⟩ := hd
    apply htodd
    refine ⟨q^2*k,?_⟩
    rw [← hm,hk]
    ring
  have h3' : ¬3 ∣ (N-t)/(q^2) := by
    intro hd
    obtain ⟨k,hk⟩ := hd
    apply h3
    refine ⟨q^2*k,?_⟩
    rw [← hm,hk]
    ring
  change (N-t)/(q^2)%6=1 ∨ (N-t)/(q^2)%6=5
  omega

theorem square_quotient_class {N q t : ℕ} {Z : ℝ} (hN : Even N)
    (hZ : log 3 ≤ Z) (hq : q.Prime) (hqZ : Z<log q) (h3N : ¬3 ∣ N)
    (ht : t ∈ squareSupport N q Z) :
    (N-t)/(q^2)%3 ≠ N%3 := by
  obtain ⟨ht,hdiv,hw,hK⟩ := mem_filter.mp ht
  have hlt := mem_range.mp ht
  have htc := star_coprime_low (by decide : Nat.Prime 3) hZ hw
  have hnot : ¬3 ∣ t := by
    intro hd
    exact (by decide : (3:ℕ) ≠ 1) ((htc.symm.of_dvd_right hd).eq_one_of_dvd (dvd_refl 3))
  have hqnot : ¬3 ∣ q := by
    intro hd
    have he := (Nat.dvd_prime hq).mp hd
    rcases he with he|he
    · omega
    · rw [← he] at hqZ
      exact hqZ.not_ge hZ
  have hqmod : q^2%3=1 := by
    rw [pow_two,Nat.mul_mod]
    have hh : q%3=1 ∨ q%3=2 := by omega
    rcases hh with h|h <;> simp [h]
  have hm := Nat.mul_div_cancel' hdiv
  have hh := congrArg (fun x : ℕ => x%3) hm
  rw [Nat.mul_mod,hqmod,one_mul,Nat.mod_mod] at hh
  intro he
  rw [he] at hh
  omega

theorem squareSupport_card {N q : ℕ} {Z : ℝ} (hN : Even N)
    (hZ : log 3 ≤ Z) (hq : q.Prime) (hqZ : Z<log q) :
    (squareSupport N q Z).card ≤ squareClasses N*(N/(q^2*6)+1) := by
  let S := squareSupport N q Z
  let M := fun t : ℕ => (N-t)/(q^2)
  let f := fun t : ℕ => if 3 ∣ N then 2*(M t/6)+(if M t%6=1 then 0 else 1) else M t/6
  let n := N/(q^2*6)+1
  have hupper (t : ℕ) (ht : t ∈ S) : M t/6<n := by
    unfold M n
    rw [Nat.div_div_eq_div_mul]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le _ _))
  have hres (t : ℕ) (ht : t ∈ S) : M t%6=1 ∨ M t%6=5 :=
    square_quotient_residue hN hZ hq hqZ ht
  have hmod (t : ℕ) (ht : t ∈ S) (hn : ¬3 ∣ N) : M t%3 ≠ N%3 :=
    square_quotient_class hN hZ hq hqZ hn ht
  have hcard : S.card ≤ (range (squareClasses N*n)).card := by
    apply card_le_card_of_injOn f
    · intro t ht
      have hh := hupper t ht
      unfold f squareClasses
      split
      · split <;> apply mem_range.mpr <;> omega
      · simp only [one_mul]
        exact mem_range.mpr hh
    · intro t ht u hu he
      have ht' := (mem_filter.mp ht).2.1
      have hu' := (mem_filter.mp hu).2.1
      have htlt := mem_range.mp (mem_filter.mp ht).1
      have hult := mem_range.mp (mem_filter.mp hu).1
      have htm : q^2*M t=N-t := Nat.mul_div_cancel' ht'
      have hum : q^2*M u=N-u := Nat.mul_div_cancel' hu'
      have htr := hres t ht
      have hur := hres u hu
      have hM : M t = M u := by
        change f t=f u at he
        unfold f at he
        split at he
        · split at he <;> split at he <;> omega
        · rename_i hn
          have htmod := hmod t ht hn
          have humod := hmod u hu hn
          omega
      rw [hM,hum] at htm
      omega
  simpa [S,n] using hcard

theorem square_star_mass {N q : ℕ} {Z h : ℝ} (hN : Even N)
    (hZ : log 3 ≤ Z) (hq : q.Prime) (hqZ : Z<log q) (hh : 64 ≤ h) :
    starProgression N Z (q^2) (fun t => lowV (h*K (N-t) Z)) ≤ (squareClasses N:ℝ)*((N:ℝ)/(q^2*6)+1)*(log N/4) := by
  have hcap (t : ℕ) (ht : t ∈ range N) :
      (if q^2 ∣ N-t then starWeight N Z t*lowV (h*K (N-t) Z) else 0) ≤ if t ∈ squareSupport N q Z then log N/4 else 0 := by
    have hstar := star_bounds (Z:=Z) (mem_range.mp ht)
    have hv := V_le_zero_indicator hh (K (N-t) Z)
    have hcap := (hstar.2.trans (vonWeighted_bounds (mem_range.mp ht)).2)
    by_cases hq' : q^2 ∣ N-t
    · rw [ite_eq_left hq']
      by_cases hw : starWeight N Z t=0
      · simp [squareSupport,hw]
      · by_cases hK : K (N-t) Z=0
        · have ht' : t ∈ squareSupport N q Z := mem_filter.mpr ⟨ht,hq',hw,hK⟩
          rw [ite_eq_left hK] at hv
          rw [ite_eq_left ht']
          exact (mul_le_of_le_one_right hstar.1 hv).trans hcap
        · have ht' : t∉squareSupport N q Z := fun h => hK (mem_filter.mp h).2.2.2
          rw [ite_eq_right hK] at hv
          rw [ite_eq_right ht']
          exact mul_nonpos_of_nonneg_of_nonpos hstar.1 hv
    · rw [ite_eq_right hq']
      split <;> positivity
  have hsum := sum_le_sum hcap
  have he : (∑ t ∈ range N,if t ∈ squareSupport N q Z then log N/4 else 0) =
      (squareSupport N q Z).card*(log N/4) := by
    have hsub : (range N).filter (fun t => t ∈ squareSupport N q Z) = squareSupport N q Z := by
      ext t
      simp [squareSupport]
    rw [← sum_filter,hsub,sum_const,nsmul_eq_mul]
  unfold starProgression
  rw [he] at hsum
  have hc := squareSupport_card hN hZ hq hqZ
  have hc' : ((squareSupport N q Z).card:ℝ) ≤ (squareClasses N:ℝ)*((N:ℝ)/(q^2*6)+1) := by
    have h : ((squareSupport N q Z).card:ℝ) ≤ (squareClasses N*(N/(q^2*6)+1):ℕ) := by exact_mod_cast hc
    push_cast at h
    have hdiv : ((N/(q^2*6):ℕ):ℝ) ≤ (N:ℝ)/(q^2*6) := by
      have hh := (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=q^2*6))
      push_cast at hh
      exact hh
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl) (by positivity))
  exact hsum.trans (mul_le_mul_of_nonneg_right hc' (by positivity))

theorem Cell.square_star_cap {N q : ℕ} (c : Cell N)
    (hN : Even N) (hNpos : 0 < N) (hZ : log 3 ≤ c.Z)
    (hq : q.Prime) (hqZ : c.Z<log q)
    (hB : c.Bstar = (N:ℝ)/6*activeSurvival N c.Z) :
    c.starNormProgression c.VV (q^2) ≤ (log N/4)/(vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1))) + 2*(log N/4)/c.Bstar := by
  have hn : (0:ℝ)<N := by exact_mod_cast hNpos
  have hp : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have hmass := square_star_mass hN hZ hq hqZ c.height_bound
  have hcl : (squareClasses N:ℝ) ≤ 2 := by unfold squareClasses; split <;> norm_num
  have hsurv := survival_class_bound (N:=N) hZ
  have hv : 0<vacant (r c.Z) ∅ := by
    rw [survival_factor N c.Z]
    exact mul_pos (activeSurvival_pos N c.Z) (virtualSurvival_pos N c.Z)
  have ha := activeSurvival_pos N c.Z
  unfold Cell.starNormProgression
  refine (div_le_div_of_nonneg_right hmass c.positiveNorm.le).trans ?_
  have hc₁ : (squareClasses N:ℝ)*((N:ℝ)/((q:ℝ)^2*6))*(log N/4)/c.Bstar ≤ (log N/4)/(vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1))) := by
    rw [hB]
    have h0 := mul_le_mul_of_nonneg_right hsurv (show 0 ≤ (q:ℝ)*((q:ℝ)-1) by positivity)
    have hq' : (q:ℝ)*((q:ℝ)-1) ≤ (q:ℝ)^2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hq' ha.le
    have h2 : (squareClasses N:ℝ)*vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1)) ≤ activeSurvival N c.Z*(q:ℝ)^2 := h0.trans h1
    have hc₂ := mul_le_mul_of_nonneg_right h2 (show 0 ≤ log N/4 by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have he : (squareClasses N:ℝ)*((N:ℝ)/((q:ℝ)^2*6))*(log N/4)*
        (vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1))) =
        ((squareClasses N:ℝ)*vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1))*(log N/4))*
          ((N:ℝ)/((q:ℝ)^2*6)) := by ring
    rw [he]
    refine (mul_le_mul_of_nonneg_right hc₂ (by positivity)).trans_eq ?_
    field_simp
  have hc₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcl
    (show 0 ≤ log N/4 by positivity)) c.positiveNorm.le
  push_cast
  rw [show (squareClasses N:ℝ)*((N:ℝ)/((q:ℝ)^2*6)+1)*(log N/4)/c.Bstar =
      (squareClasses N:ℝ)*((N:ℝ)/((q:ℝ)^2*6))*(log N/4)/c.Bstar +
      (squareClasses N:ℝ)*(log N/4)/c.Bstar by ring]
  exact add_le_add hc₁ hc₂

end Second.Rows




