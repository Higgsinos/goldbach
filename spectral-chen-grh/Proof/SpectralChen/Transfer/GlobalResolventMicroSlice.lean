import SpectralChen.Transfer.GlobalResolventMicroPrime

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {P I J K A : List ℕ} {N q b k : ℕ} {z t h r l c : ℝ}

def weights (N q b : ℕ) (z : ℝ) (n : ℕ) :=
  if q ∣ N - n then starWeight N (starPrimes N z b) n else 0

structure Base (N q b : ℕ) (z : ℝ) (P : List ℕ) : Prop where
  hn : 0 < N
  low : 21 ≤ log N
  top : z ≤ 240
  nodup : P.Nodup
  cover : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z
  positive : 0 < q
  unit : N.Coprime q
  rad : b ∣ q
  single : ∀ p, p.Prime → p ∣ q → p = b
  clear : ∀ p ∈ P, q.Coprime p

theorem Base.arith (B : Base N q b z P) (hj : J ⊆ P) :
    (∀ p ∈ J, Nat.Prime p) ∧ q.Coprime J.prod ∧
    (∀ p, Nat.Prime p → p ∣ J.prod → p ∈ starPrimes N z b) := by
  have hh : ∀ p ∈ J, Nat.Prime p := fun p h => ((B.cover p).mp (hj h)).1
  refine ⟨hh,list_coprime (fun p h => B.clear p (hj h)),?_⟩
  intro p hp hd
  have hv := ((B.cover p).mp (hj (prime_of_list_dvd hp hh hd))).2.2
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hv)),hp⟩))


theorem Base.density (B : Base N q b z P) : 1 ≤ (data N z q P).C * (data N z q P).M := by
  have hv : prob N P = V N z := by
    have h := reference_value (N:=N) (q:=1) B.nodup B.cover
    simpa [primeReference,prob] using h
  have hu := prob_range (N:=N) B.nodup (fun p hp => ((B.cover p).mp hp).2.1)
  rw [hv] at hu
  change 1 ≤ V N z / v P * 1
  rw [mul_one]
  exact (one_le_div hu.2.2).mpr hu.1


theorem joint_reference {P : List ℕ} (hR : P = K ++ I)
    (hd : P.Nodup) (hJ : J.Nodup) (hs : J ⊆ K)
    (ha : ∀ p ∈ J, ¬p ∣ N) (q : ℕ) :
    primeReference P q (joint N I J) =
      1/(q.totient:ℝ) * (prob N I * (J.map g).prod) := by
  obtain ⟨J',hj,hk⟩ := List.subperm_of_subset hJ hs
  have hact : ∀ p ∈ J', ¬p ∣ N := fun p hp => ha p (hj.mem_iff.mp hp)
  have hh : joint N I J = joint N I J' := by
    funext ω
    unfold joint bits
    rw [(hj.map (fun p => hit N p ω)).prod_eq]
  rw [hh,primeReference,LinearMap.smul_apply,smul_eq_mul,hR]
  unfold joint
  rw [hR] at hd
  rw [mixed_hits hd hk hact,(hj.map g).prod_eq]



def Uniform (N q b : ℕ) (z c : ℝ) :=
  0 ≤ eta * log q + c ∧
  ∀ d : ℕ, ∀ [NeZero d], q.Coprime d → ((q*d:ℕ):ℝ) ≤ √N →
    (∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z b) →
    Band N d (weights N q b z) ((N:ℝ)/6/q.totient) (√N*(eta*log ((q*d:ℕ):ℝ)+c))

theorem Base.slice (B : Base N q b z P) (G : Uniform N q b z c)
    (hR : P = K ++ I) (hJ : J.Nodup) (hs : J ⊆ K) (ha : ∀ p ∈ J, ¬ p ∣ N)
    (h : ((I.prod*(q*J.prod):ℕ):ℝ) ≤ √N) :
    |(primeRows N z q - primeReference P q) (joint N I J)| ≤
       2^I.length * v I * (6/√N * (eta * (log ((q*J.prod:ℕ):ℝ) + log I.prod/2) + c)) := by
  have hk : J ⊆ P := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : I ⊆ P := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj,hej⟩ := B.arith hk
  obtain ⟨hip,hqi,hei⟩ := B.arith hi
  have hd := B.nodup
  rw [hR] at hd
  obtain ⟨_,hid,hdis⟩ := List.nodup_append.mp hd
  have hh : ∀ p ∈ I, Nat.Prime p ∧ 3 ≤ p ∧ p.Coprime J.prod := by
    intro p hp
    refine ⟨hip p hp,((B.cover p).mp (hi hp)).2.1,head_coprime (hip p hp) ?_ hj⟩
    exact fun h' => hdis p (hs h') p hp rfl
  have hne := list_primes_pos hj
  have hne' := Nat.mul_pos (list_primes_pos hip) hne
  have : NeZero J.prod := ⟨hne.ne'⟩
  have hq := B.positive
  have he : ∀ p, Nat.Prime p → p ∣ I.prod*J.prod → p ∈ starPrimes N z b := by
    intro p hp hv
    exact (hp.dvd_mul.mp hv).elim (hei p hp) (hej p hp)
  have hc := list_coprime (J:=J) (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)
  have het : 0 ≤ eta := by unfold eta; norm_num
  let e := √N * (eta * log ((q*J.prod:ℕ):ℝ) + c)
  let f := √N * eta
  have hp : 0 ≤ e := by
    unfold e
    apply mul_nonneg (sqrt_nonneg _)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith only [G.1,mul_nonneg het (log_natCast_nonneg J.prod)]
  have hsup : Support N (I.prod*J.prod) (weights N q b z) := by
    intro n hn hw
    exact star_support he n hn (fun e => hw (by simp [weights,e]))
  have hladd : ∀ m, m ∣ I.prod →
      Band N (m*J.prod) (weights N q b z) ((N:ℝ)/6/q.totient) (e+f*log m) := by
    intro m hmd
    have hmp := Nat.pos_of_dvd_of_pos hmd (list_primes_pos hip)
    have hm' : m*J.prod ∣ I.prod*J.prod := Nat.mul_dvd_mul hmd (dvd_refl _)
    have : NeZero (m*J.prod) := ⟨(Nat.mul_pos hmp hne).ne'⟩
    have hlog : log ((q*(m*J.prod):ℕ):ℝ) = log m + log ((q*J.prod:ℕ):ℝ) := by
      rw [mul_left_comm q m,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    have hq' : q.Coprime (m*J.prod) :=
      Nat.coprime_mul_iff_right.mpr ⟨hqi.of_dvd_right hmd,hqj⟩
    rw [mul_left_comm I.prod q] at h
    apply (G.2 _ hq' ((Nat.cast_le.mpr (Nat.mul_le_mul_left q
      (Nat.le_of_dvd hne' hm'))).trans h) (fun p hp hd => he p hp (hd.trans hm'))).widen
    rw [hlog]
    exact le_of_eq (by unfold e f; ring)
  have hw := (Band.ladder hid hh hp (show 0 ≤ f by unfold f; positivity) hladd hsup).ap_bound hc
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : 0 < (J.prod.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hne)
  have heq : 1/(q.totient:ℝ) * (prob N I * (J.map g).prod) =
      (prob N I * ((N:ℝ)/6/q.totient) / J.prod.totient) / ((N:ℝ)/6) := by
    rw [← totient_list hJ hj]
    field_simp
  have hap : ap N (q*J.prod) (masked N I (starWeight N (starPrimes N z b))) =
      ap N J.prod (masked N I (weights N q b z)) := by
    unfold ap
    refine sum_congr rfl fun n _ => ?_
    have hm : q * J.prod ∣ N-n ↔ q ∣ N-n ∧ J.prod ∣ N-n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => hqj.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases h₁ : q ∣ N-n <;> by_cases h₂ : J.prod ∣ N-n <;> simp [hm,h₁,h₂,masked,weights]
  rw [LinearMap.sub_apply,joint_observation B.unit B.rad hqj hJ hj ha,hap,
    joint_reference hR B.nodup hJ hs ha,heq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  have hsqrt : 0 < √N := by positivity
  apply le_of_eq
  unfold e f
  field_simp
  rw [Real.sq_sqrt hn.le]
  <;> ring

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Base.slice
