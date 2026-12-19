import SpectralChen.Transfer.GlobalResolventLowerMark

noncomputable section
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite SpectralChen.SignedStep
open SignedReflection.Targets
open Real

variable {N q b k : ℕ} {z key t h l r : ℝ} {P J I K A : List ℕ}

def marked_raw (j : ℕ) (r l x : ℝ) :=
  6 * 1.00001 * 2^j * (eta * (r/2 - x + l/2) - 0.061) * exp (-x)

theorem Base.marked_price (B : Base N q b z P) (G : GRH) (hq : 3 ≤ log q)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hl : log I.prod ≤ l) (hk : l ≤ k*h)
    (hfit : Fits (data N q z key P) t h A k) :
    |value (data N q z key P) 1 I A| ≤ marked_raw I.length r l (k*h) := by
  let D := data N q z key P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hsi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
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
  have hb : 0 ≤ eta * (r/2-k*h+l/2) - 0.061 := by
    unfold eta
    linarith only [hlq,hq,hfe,ht,hr,hl,log_natCast_nonneg I.prod]
  apply lift_price (D:=D) B.hn B.density hpa hv hshift hb
  have had := (List.nodup_append.mp hd).1.sublist ha
  have hL : 42 ≤ D.L := B.low
  apply packet_price hL had (fun p h' => ((B.cover p).mp (hsub h')).2.1) _ (by positivity)
  intro J hJ hs hact
  have hjs : J ⊆ K := List.Subset.trans hs ha.subset
  have hjp := (B.arith (List.Subset.trans hs hsub)).1
  have hj := Nat.mul_pos B.positive (list_primes_pos hjp)
  obtain ⟨L,hperm,hsub'⟩ := List.subperm_iff.mp (List.subperm_of_subset hJ hs)
  have hdv : J.prod ∣ A.prod := by rw [← hperm.prod_eq]; exact hsub'.prod_dvd_prod
  have hmn := Nat.mul_le_mul_left q (Nat.le_of_dvd hamp hdv)
  have hlog := log_le_log (Nat.cast_pos.mpr hj : (0:ℝ) < ↑(q*J.prod)) (Nat.cast_le.mpr hmn)
  obtain ⟨hcap,hcut⟩ := cutoff B.hn hj hi ht (hlog.trans hfe) hl hk
  apply (B.marked_slice G hq hR hJ hjs hact hcap).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub _ le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog,hfe,ht,hr,hl]) het


end SignedReflection.Packets.FinitePrime
#print axioms SignedReflection.Packets.FinitePrime.Base.marked_price
