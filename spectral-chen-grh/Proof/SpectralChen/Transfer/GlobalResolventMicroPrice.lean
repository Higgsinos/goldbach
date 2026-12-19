import SpectralChen.Transfer.GlobalResolventMicroSlice

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite SpectralChen.SignedStep
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Quadratic.Local
open Real

variable {N q b k : ℕ} {z c t h l r : ℝ} {P J I K A : List ℕ}

def raw (j : ℕ) (c r l x : ℝ) :=
  6 * 1.00001 * 2^j * (eta * (r/2 - x + l/2) + c) * exp (-x)

theorem Base.price (B : Base N q b z P) (G : Uniform N q b z c)
    (hR : P = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hl : log I.prod ≤ l) (hk : l ≤ k*h)
    (hfit : Fits (data N z q P) t h A k) :
    |value (data N z q P) 1 I A| ≤ raw I.length c r l (k*h) := by
  let D := data N z q P
  have hsub : A ⊆ P := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hsi : I ⊆ P := by rw [hR]; exact List.subset_append_right _ _
  have hpa := (B.arith hsub).1
  have hpi := (B.arith hsi).1
  have hamp := list_primes_pos hpa
  have hi := list_primes_pos hpi
  have hm := Nat.mul_pos B.positive hamp
  have hd := B.nodup
  rw [hR] at hd
  have hv := (prob_range (N:=N) (List.nodup_append.mp hd).2.1
    (fun p h' => ((B.cover p).mp (hsi h')).2.1)).2.2
  have hf : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hfit
    rw [logProduct_eq D B.positive hpa] at hfit
    exact hfit
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hf]
  have hshift := shift_scale B.hn hm ht hf
  have het : 0 ≤ eta := by unfold eta; norm_num
  have hlq : log q ≤ log ((q*A.prod:ℕ):ℝ) := by
    rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr B.positive.ne') (by positivity)]
    linarith only [log_natCast_nonneg A.prod]
  have hb : 0 ≤ eta * (r/2-k*h+l/2) + c := by
    unfold eta
    have h₀ := G.1
    unfold eta at h₀
    linarith only [hlq,h₀,hfe,ht,hr,hl,log_natCast_nonneg I.prod]
  apply lift_price (D:=D) B.hn B.density hpa hv hshift hb
  have had := (List.nodup_append.mp hd).1.sublist ha
  have hL : 21 ≤ D.L := B.low
  apply packet_price hL had (fun p h' => ((B.cover p).mp (hsub h')).2.1) _ (by positivity)
  intro J hJ hs hact
  have hjs : J ⊆ K := List.Subset.trans hs ha.subset
  have hjp := (B.arith (List.Subset.trans hs hsub)).1
  have hj := Nat.mul_pos B.positive (list_primes_pos hjp)
  obtain ⟨L,hperm,hsub'⟩ := List.subperm_iff.mp (List.subperm_of_subset hJ hs)
  have hdv : J.prod ∣ A.prod := by rw [← hperm.prod_eq]; exact hsub'.prod_dvd_prod
  have hmn := Nat.mul_le_mul_left q (Nat.le_of_dvd hamp hdv)
  have hlog := log_le_log (Nat.cast_pos.mpr hj : (0:ℝ) < ↑(q*J.prod)) (Nat.cast_le.mpr hmn)
  obtain ⟨hcap,hcut⟩ := SignedReflection.Packets.FinitePrime.cutoff B.hn hj hi ht (hlog.trans hfe) hl hk
  apply (B.slice G hR hJ hjs hact hcap).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog,hfe,ht,hr,hl]) het


theorem plain (G : GRH)
    (hL : 21 ≤ log N) (hu : log N ≤ 43) (hz : z ≤ 240) (hn : 0 < N) :
    Uniform N 1 1 z 0.542 := by
  refine ⟨by norm_num,?_⟩
  intro d inst _ h he
  rw [one_mul] at h
  suffices hx :
    Band N d (starWeight N (starPrimes N z 1)) ((N:ℝ)/6)
      (√N * (eta * log d + 0.542)) by
    rw [show weights N 1 1 z = starWeight N (starPrimes N z 1) by ext n; simp [weights]]
    simpa using hx
  intro χ
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr hc)
  rw [induced_star he]
  have hstar := G.quadratic_star_micro hL hu hz 1 (by simpa using Real.one_le_sqrt.mpr (show (1:ℝ) ≤ N by exact_mod_cast hn)) hf χ.primitiveCharacter_isPrimitive
  have hstar' : ‖starQ N (starPrimes N z 1) χ.primitiveCharacter -
      centerTerm N χ.conductor‖ ≤ √N * (eta * log d + 0.542) := by
    apply hstar.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C eta delta
    split <;> linarith only [hlog]
  by_cases hh : χ = 1 <;>
    simpa [hh, centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one] using hstar'

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Base.price
