import Chen.GRH.TrueProgression
import SpectralChen.Samples.GlobalLocalSample
import SpectralChen.Samples.GlobalSevenScale

/-! Actual primitive character estimates on every partial prefix.
The optional mark may have multiplicity two. -/
noncomputable section
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SignedReflection.Targets
open Finset Real
open scoped Classical

variable {N q b d : ℕ} {z : ℝ} {P J I K : List ℕ}

theorem band (G : GRH) [NeZero d]
    (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (h : (d:ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z b) :
    Band N d (starWeight N (starPrimes N z b)) ((N:ℝ)/6)
      (√N * (eta * log d + 0.601)) := by
  intro χ
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr hc)
  rw [induced_star he]
  have hstar := G.quadratic_star hL hz b hf χ.primitiveCharacter_isPrimitive
  have hstar' : ‖starQ N (starPrimes N z b) χ.primitiveCharacter -
      centerTerm N χ.conductor‖ ≤ √N * (eta * log d + 0.601) := by
    apply hstar.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C eta delta
    split <;> linarith only [hlog]
  by_cases hh : χ = 1 <;>
    simpa [hh, centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one] using hstar'

structure Base (N q b : ℕ) (z : ℝ) (P : List ℕ) : Prop where
  hn : 0 < N
  low : 42 ≤ log N
  top : z ≤ exp (log N/10)
  nodup : (P ++ seven).Nodup
  cover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z
  positive : 0 < q
  unit : N.Coprime q
  rad : b ∣ q
  single : ∀ p, p.Prime → p ∣ q → p = b
  clear : ∀ p ∈ P ++ seven, q.Coprime p

theorem Base.arith (B : Base N q b z P) (hj : J ⊆ P ++ seven) :
    (∀ p ∈ J, Nat.Prime p) ∧ q.Coprime J.prod ∧
    (∀ p, Nat.Prime p → p ∣ J.prod → p ∈ starPrimes N z b) := by
  have hh : ∀ p ∈ J, Nat.Prime p := fun p h => ((B.cover p).mp (hj h)).1
  refine ⟨hh,list_coprime (fun p h => B.clear p (hj h)),?_⟩
  intro p hp hd
  have hv := ((B.cover p).mp (hj (prime_of_list_dvd hp hh hd))).2.2
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hv)),hp⟩))

theorem Base.slice (B : Base N q b z P) (G : GRH)
    (hR : P ++ seven = K ++ I) (hJ : J.Nodup) (hs : J ⊆ K) (ha : ∀ p ∈ J, ¬ p ∣ N)
    (h : ((I.prod*(q*J.prod):ℕ):ℝ) ≤ √N) :
    |(SpectralChen.Resolvent.primeRows N z q - primeReference P q) (joint N I J)| ≤
       2^I.length * v I * (6/√N * (eta * log ((I.prod*(q*J.prod):ℕ):ℝ) + 0.601)) := by
  have hk : J ⊆ P ++ seven := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj,hej⟩ := B.arith hk
  obtain ⟨hip,hqi,hei⟩ := B.arith hi
  have hd := B.nodup
  rw [hR] at hd
  obtain ⟨_,hid,hdis⟩ := List.nodup_append.mp hd
  have hh : ∀ p ∈ I, Nat.Prime p ∧ 3 ≤ p ∧ p.Coprime (q * J.prod) := by
    intro p hp
    refine ⟨hip p hp,((B.cover p).mp (hi hp)).2.1, Nat.coprime_mul_iff_right.mpr
        ⟨(B.clear p (hi hp)).symm,head_coprime (hip p hp) ?_ hj⟩⟩
    exact fun h' => hdis p (hs h') p hp rfl
  have hne := Nat.mul_pos B.positive (list_primes_pos hj)
  have hne' := Nat.mul_pos (list_primes_pos hip) hne
  have : NeZero (q * J.prod) := ⟨hne.ne'⟩
  have : NeZero (I.prod*(q*J.prod)) := ⟨hne'.ne'⟩
  have he : ∀ p, Nat.Prime p → p ∣ I.prod*(q*J.prod) → p ∈ starPrimes N z b := by
    intro p hp hv
    rcases hp.dvd_mul.mp hv with hd | hd
    · exact hei p hp hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr (B.single p hp hd),hp⟩)
    · exact hej p hp hd
  have hc := Nat.coprime_mul_iff_right.mpr ⟨B.unit,list_coprime (J:=J)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  have het : 0 ≤ eta := by unfold eta; norm_num
  have hll := log_natCast_nonneg (I.prod*(q*J.prod))
  have hw := (band G B.low B.top h he).masked_ap hid hh (by positivity)
    (star_support he) hc
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : 0 < (J.prod.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (list_primes_pos hj))
  have heq : 1/(q.totient:ℝ) * (prob N I * (J.map g).prod) =
      (prob N I * ((N:ℝ)/6) / (q*J.prod).totient) / ((N:ℝ)/6) := by
    rw [Nat.totient_mul hqj,Nat.cast_mul,← totient_list hJ hj]
    field_simp
  rw [LinearMap.sub_apply,joint_observation B.unit B.rad hqj hJ hj ha,
    joint_reference hR B.nodup hJ hs ha,heq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  have hsqrt : 0 < √N := by positivity
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le]

#print axioms Base.slice
end SignedReflection.Packets.FinitePrime
