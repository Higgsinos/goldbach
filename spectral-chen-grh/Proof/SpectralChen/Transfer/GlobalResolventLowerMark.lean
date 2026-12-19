import SpectralChen.Transfer.GlobalResolventLowerLadder

noncomputable section
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SignedReflection.Targets
open Finset Real
open scoped Classical

variable {N q b d : ℕ} {z : ℝ} {P J I K : List ℕ}

theorem marked_band (G : GRH) [NeZero d]
    (hD : 3 ≤ log d) (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (h : (d:ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z b) :
    Band N d (starWeight N (starPrimes N z b)) ((N:ℝ)/6)
      (√N * (eta * log d - 0.061)) := by
  intro χ
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr hc)
  rw [induced_star he]
  have hstar := G.quadratic_star hL hz b hf χ.primitiveCharacter_isPrimitive
  have hstar' : ‖starQ N (starPrimes N z b) χ.primitiveCharacter -
      centerTerm N χ.conductor‖ ≤ √N * (eta * log d - 0.061) := by
    apply hstar.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C eta delta
    split
    · rename_i he
      rw [he,Nat.cast_one,log_one]
      linarith only [hD]
    · linarith only [hlog]
  by_cases hh : χ = 1 <;>
    simpa [hh, centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one] using hstar'

theorem Base.marked_slice (B : Base N q b z P) (G : GRH) (hm : 3 ≤ log q)
    (hR : P ++ seven = K ++ I) (hJ : J.Nodup) (hs : J ⊆ K) (ha : ∀ p ∈ J, ¬ p ∣ N)
    (h : ((I.prod*(q*J.prod):ℕ):ℝ) ≤ √N) :
    |(SpectralChen.Resolvent.primeRows N z q - primeReference P q) (joint N I J)| ≤
       2^I.length * v I * (6/√N * (eta * (log ((q*J.prod:ℕ):ℝ) + log I.prod/2) - 0.061)) := by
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
  have hqm : 3 ≤ log ((q*J.prod:ℕ):ℝ) := by
    rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr B.positive.ne')
      (Nat.cast_ne_zero.mpr (list_primes_pos hj).ne')]
    linarith only [hm,log_natCast_nonneg J.prod]
  let e := √N * (eta * log ((q*J.prod:ℕ):ℝ) - 0.061)
  let f := √N * eta
  have hp : 0 ≤ e := by
    apply mul_nonneg (sqrt_nonneg _)
    unfold eta
    linarith only [hqm]
  have hladd : ∀ m, m ∣ I.prod →
      Band N (m*(q*J.prod)) (starWeight N (starPrimes N z b)) ((N:ℝ)/6) (e+f*log m) := by
    intro m hmd
    have hmp := Nat.pos_of_dvd_of_pos hmd (list_primes_pos hip)
    have hm' : m*(q*J.prod) ∣ I.prod*(q*J.prod) := Nat.mul_dvd_mul hmd (dvd_refl _)
    have : NeZero (m*(q*J.prod)) := ⟨(Nat.mul_pos hmp hne).ne'⟩
    have hlog : log ((m*(q*J.prod):ℕ):ℝ) = log m + log ((q*J.prod:ℕ):ℝ) := by
      rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    apply (marked_band G (d:=m*(q*J.prod)) (by linarith only [hlog,hqm,log_natCast_nonneg m]) B.low B.top
      ((Nat.cast_le.mpr (Nat.le_of_dvd hne' hm')).trans h)
      (fun p hp hd => he p hp (hd.trans hm'))).widen
    rw [hlog]
    exact le_of_eq (by unfold e f; ring)
  have hw := (Band.ladder hid hh hp (show 0 ≤ f by unfold f; positivity)
    hladd (star_support he)).ap_bound hc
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
  unfold e f
  field_simp
  rw [Real.sq_sqrt hn.le]
  <;> ring

#print axioms Base.marked_slice
end SignedReflection.Packets.FinitePrime
