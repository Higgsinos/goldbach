import Second.Rows.Marks
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A single loss for returning from the deleted Mangoldt rows to the
actual primes. The bound holds for signed observables as well. -/
noncomputable section
namespace Second.Rows

open Finset ArithmeticFunction
open scoped Classical

def vonWeighted (N t : ℕ) : ℝ := Λ t * w ((t:ℝ)/N)

def starWeight (N : ℕ) (Z : ℝ) (t : ℕ) : ℝ :=
  if Real.log t.minFac ≤ Z ∨ t.minFac ∣ N then 0 else vonWeighted N t

def starWeightQ (N : ℕ) (Z : ℝ) (Q t : ℕ) : ℝ :=
  if t.minFac ∣ Q then 0 else starWeight N Z t

def physicalWeight (N t : ℕ) : ℝ := if t ∈ sample N then weight N t else 0

theorem kernel_bounds {N t : ℕ} (ht : t < N) : 0 ≤ w ((t:ℝ)/N) ∧ w ((t:ℝ)/N) ≤ 1/4 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hle : (t:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast ht.le)
  unfold w
  exact ⟨by positivity,by nlinarith [sq_nonneg ((t:ℝ)/N-1/2)]⟩

theorem vonWeighted_bounds {N t : ℕ} (ht : t < N) :
    0 ≤ vonWeighted N t ∧ vonWeighted N t ≤ Real.log N/4 := by
  have hh := kernel_bounds ht
  have hlog : Real.log t ≤ Real.log N := by
    by_cases h : t = 0
    · simp [h,Real.log_natCast_nonneg N]
    · exact Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast ht.le)
  unfold vonWeighted
  refine ⟨mul_nonneg vonMangoldt_nonneg hh.1,?_⟩
  calc
    _ ≤ Λ t * (1/4) := mul_le_mul_of_nonneg_left hh.2 vonMangoldt_nonneg
    _ ≤ _ := by linarith [vonMangoldt_le_log (n:=t)]

theorem vonWeighted_prime {N t : ℕ} (hp : t.Prime) :
    vonWeighted N t = weight N t := by rw [vonWeighted,vonMangoldt_apply_prime hp,weight]

theorem star_bounds {N t : ℕ} {Z : ℝ} (ht : t < N) :
    0 ≤ starWeight N Z t ∧ starWeight N Z t ≤ vonWeighted N t := by
  unfold starWeight
  split
  · exact ⟨le_refl _,(vonWeighted_bounds ht).1⟩
  · exact ⟨(vonWeighted_bounds ht).1,le_refl _⟩

/-- In a progression, deleting bases dividing its modulus has already
been accomplished by the deletion of the bases dividing N. -/
theorem star_modulus_eq {N t Q : ℕ} {Z : ℝ} (ht : t ≤ N) (hQ : Q ∣ N-t) :
    starWeightQ N Z Q t = starWeight N Z t := by
  unfold starWeightQ
  split_ifs with h
  · have h1 := Nat.minFac_dvd t
    have h2 := dvd_trans h hQ
    have h3 := dvd_add h1 h2
    rw [Nat.add_sub_of_le ht] at h3
    simp [starWeight,h3]
  · rfl

def baseMass (N p : ℕ) : ℝ :=
  ∑ t ∈ range N, if t.minFac = p then vonWeighted N t else 0

theorem baseMass_log {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    baseMass N p ≤ Real.log N/4 := by
  let T := (range N).filter fun t => t.minFac = p ∧ IsPrimePow t
  have hpow := Nat.pow_log_le_self p hN.ne'
  have hsub : T ⊆ (p^Nat.log p N).divisors := by
    intro t ht
    obtain ⟨ht,he,htp⟩ := mem_filter.mp ht
    have he' := htp.minFac_pow_factorization_eq
    rw [he] at he'
    have hle : p^t.factorization p ≤ N := he'.le.trans (mem_range.mp ht).le
    refine Nat.mem_divisors.mpr ⟨?_,pow_ne_zero _ hp.ne_zero⟩
    rw [← he']
    exact pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hle)
  have hsum :
      baseMass N p = ∑ t ∈ T, vonWeighted N t := by
    unfold baseMass T
    rw [sum_filter]
    apply sum_congr rfl
    intro t ht
    by_cases h : IsPrimePow t
    · simp [h]
    · simp [h,vonWeighted,vonMangoldt_eq_zero_iff.mpr h]
  rw [hsum]
  calc
    _ ≤ ∑ t ∈ (p^Nat.log p N).divisors, Λ t * (1/4) := by
      refine (sum_le_sum (fun t ht => ?_)).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      exact mul_le_mul_of_nonneg_left (kernel_bounds (mem_range.mp (mem_filter.mp ht).1)).2 vonMangoldt_nonneg
    _ = Real.log ((p^Nat.log p N : ℕ):ℝ)/4 := by rw [← sum_mul,vonMangoldt_sum]; ring
    _ ≤ _ := by
      have hlog := Real.log_le_log (by
        exact_mod_cast pow_pos hp.pos (Nat.log p N) : (0:ℝ) < ((p^Nat.log p N:ℕ):ℝ))
        (by exact_mod_cast hpow : ((p^Nat.log p N:ℕ):ℝ) ≤ N)
      linarith

theorem higher_base {N t : ℕ} (ht : t < N) (hp : IsPrimePow t) (hn : ¬t.Prime) :
    t.minFac.Prime ∧ 1 ≤ t.minFac ∧ t.minFac ≤ Nat.sqrt N := by
  obtain ⟨p,k,hpr,hk,rfl⟩ := (isPrimePow_nat_iff t).mp hp
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hk1 : k = 1 := by omega
    exact hn (by simpa [hk1] using hpr)
  rw [Nat.pow_minFac hk.ne',hpr.minFac_eq]
  refine ⟨hpr,hpr.one_lt.le,Nat.le_sqrt'.mpr ?_⟩
  exact (Nat.pow_le_pow_right hpr.pos hk2).trans ht.le

def higherMass (N : ℕ) : ℝ :=
  ∑ t ∈ range N, if t.Prime then 0 else vonWeighted N t

theorem higherMass_bound {N : ℕ} (hN : 0 < N) :
    higherMass N ≤ (Nat.sqrt N:ℝ)*(Real.log N/4) := by
  let P := (Icc 1 (Nat.sqrt N)).filter Nat.Prime
  have hP : P.card ≤ Nat.sqrt N := (card_filter_le _ _).trans (by simp)
  calc
    higherMass N ≤ ∑ p ∈ P, baseMass N p := by
      unfold higherMass baseMass
      rw [sum_comm]
      refine sum_le_sum fun t ht => ?_
      by_cases hp : t.Prime
      · rw [ite_eq_left hp]
        exact sum_nonneg fun p hq => by split <;> linarith [(vonWeighted_bounds (mem_range.mp ht)).1]
      · rw [ite_eq_right hp]
        by_cases hpp : IsPrimePow t
        · have ⟨hpr,hlo,hhi⟩ := higher_base (mem_range.mp ht) hpp hp
          have hmem : t.minFac ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,hhi⟩,hpr⟩
          simp only [sum_ite_eq,ite_eq_left hmem]
          exact le_rfl
        · simp [vonWeighted,vonMangoldt_eq_zero_iff.mpr hpp]
    _ ≤ ∑ p ∈ P, Real.log N/4 := sum_le_sum fun p hp => baseMass_log hN (mem_filter.mp hp).2
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by positivity)

theorem weight_error_point {N t : ℕ} {Z : ℝ} (ht : t < N) (h53 : Real.log 53 ≤ Z) :
    |physicalWeight N t-starWeight N Z t| ≤
      (if t.Prime then 0 else vonWeighted N t) +
      (if t ∈ Icc 1 ⌊Real.exp Z⌋₊ then Real.log N/4 else 0) +
      (if t = N-1 then Real.log N/4 else 0) := by
  have hb := vonWeighted_bounds ht
  have hs := star_bounds (Z:=Z) ht
  have hlog0 : 0 ≤ Real.log N/4 := by positivity
  have hA : 0 ≤ (if t ∈ Icc 1 ⌊Real.exp Z⌋₊ then Real.log N/4 else 0) := by
    split <;> first | assumption | exact le_rfl
  have hB : 0 ≤ (if t = N-1 then Real.log N/4 else 0) := by split <;> first | assumption | exact le_rfl
  by_cases hp : t.Prime
  · have hprim := vonWeighted_prime (N:=N) hp
    unfold physicalWeight starWeight
    rw [hp.minFac_eq,hprim,ite_eq_left hp]
    by_cases hd : t ∣ N
    · have hn : t ∉ sample N := fun h => (mem_sample.mp h).2.2.2.1 hd
      rw [ite_eq_right hn,ite_eq_left (Or.inr hd),sub_self,abs_zero,zero_add]
      exact add_nonneg hA hB
    · by_cases hsmall : Real.log t ≤ Z
      · have hti : t ∈ Icc 1 ⌊Real.exp Z⌋₊ := by
          refine mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor ?_⟩
          exact (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hsmall
        simp [hsmall,hti]
        split
        · have hw : 0 ≤ weight N t := hprim ▸ hb.1
          rw [abs_of_nonneg hw]
          linarith only [hprim ▸ hb.2,hB]
        · simp
          linarith only [hlog0,hB]
      · have h53t : 53 < t := by
          by_contra! hn
          have ht' := Real.log_le_log (by exact_mod_cast hp.pos : 0 < (t:ℝ)) (show (t:ℝ) ≤ 53 by exact_mod_cast hn)
          exact hsmall (ht'.trans h53)
        simp only [hsmall,hd,or_self,ite_false]
        by_cases hrow : t ∈ sample N
        · rw [ite_eq_left hrow,sub_self,abs_zero]
          linarith only [hA,hB]
        · have he : t = N-1 := by
            have hn : ¬2 ≤ N-t := fun h => hrow (mem_sample.mpr ⟨ht,hp,h53t,hd,h⟩)
            omega
          rw [ite_eq_right hrow,zero_sub,abs_neg,abs_of_nonneg (hprim ▸ hb.1),ite_eq_left he]
          linarith only [hprim ▸ hb.2,hA]
  · have hn : t ∉ sample N := fun h => hp (mem_sample.mp h).2.1
    rw [physicalWeight,ite_eq_right hn,ite_eq_right hp,zero_sub,abs_neg,abs_of_nonneg hs.1]
    linarith only [hs.2,hA,hB]

theorem restoration_mass {N : ℕ} {Z : ℝ} (hN : 0 < N) (h53 : Real.log 53 ≤ Z) :
    ∑ t ∈ range N, |physicalWeight N t-starWeight N Z t| ≤
      (Real.log N/4)*((Nat.sqrt N:ℝ)+Real.exp Z+1) := by
  have hsum := sum_le_sum (s:=range N) fun t ht => weight_error_point (mem_range.mp ht) h53
  simp only [sum_add_distrib] at hsum
  have hsmall : (∑ t ∈ range N, if t ∈ Icc 1 ⌊Real.exp Z⌋₊ then Real.log N/4 else 0)
      ≤ Real.exp Z*(Real.log N/4) := by
    rw [← sum_filter]
    have hsub : ((range N).filter fun t => t ∈ Icc 1 ⌊Real.exp Z⌋₊) ⊆ Icc 1 ⌊Real.exp Z⌋₊ :=
      fun t ht => (mem_filter.mp ht).2
    have hc := card_le_card hsub
    have hcard : (((range N).filter fun t => t ∈ Icc 1 ⌊Real.exp Z⌋₊).card:ℝ) ≤ Real.exp Z := by
      rw [Nat.card_Icc] at hc
      simp at hc
      simpa only [mem_Icc] using ((Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le))
    simpa [sum_const,nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right hcard (show 0 ≤ Real.log N/4 by positivity)
  have hend : (∑ t ∈ range N, if t = N-1 then Real.log N/4 else 0) ≤ Real.log N/4 := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  have hh := higherMass_bound hN
  unfold higherMass at hh
  linarith only [hsum,hsmall,hend,hh]

/-- Arbitrarily signed bounded observables are restored with one absolute
discrepancy payment across the whole sample. -/
theorem restoration_observable {N : ℕ} {Z A : ℝ} (hN : 0 < N) (h53 : Real.log 53 ≤ Z)
    (hA : 0 ≤ A) (f : ℕ → ℝ) (hf : ∀ t ∈ range N, |f t| ≤ A) :
    |(∑ t ∈ sample N, weight N t*f t) - ∑ t ∈ range N, starWeight N Z t*f t| ≤
      A*(Real.log N/4)*((Nat.sqrt N:ℝ)+Real.exp Z+1) := by
  have hs : (∑ t ∈ sample N, weight N t*f t) =
      ∑ t ∈ range N, physicalWeight N t*f t := by
    unfold sample physicalWeight
    rw [sum_filter]
    apply sum_congr rfl
    intro t ht
    simp only [mem_sample,mem_range.mp ht,true_and]
    split <;> simp
  rw [hs,← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ range N, |physicalWeight N t*f t-starWeight N Z t*f t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ range N, A*|physicalWeight N t-starWeight N Z t| := by
      apply sum_le_sum
      intro t ht
      rw [← sub_mul,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hf t ht) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (restoration_mass hN h53) hA

end Second.Rows


