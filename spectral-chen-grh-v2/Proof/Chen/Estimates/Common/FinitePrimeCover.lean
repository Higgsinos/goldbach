import Chen.Estimates.Common.FinitePrimeSlice
import SpectralChen.Samples.GlobalLocalPrice

/-! Root prices for a finite grid. The price can be read at any
prefix whose log product fits the same half-level as the row. -/
noncomputable section
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite SpectralChen.SignedStep
open SignedReflection.Targets
open Real

variable {N q b k : ℕ} {z key t h l r : ℝ} {P J I K A : List ℕ}

abbrev data (N q : ℕ) (z key : ℝ) (P : List ℕ) :=
  primeSample N z q P key (primeReference P q)

theorem Base.density (B : Base N q b z P) : 1 ≤ (data N q z key P).C * (data N q z key P).M := by
  have hv : prob N (P ++ seven) = V N z := by
    have h := reference_value (N:=N) (q:=1) B.nodup B.cover
    simpa [primeReference,prob] using h
  have hu := prob_range (N:=N) B.nodup (fun p hp => ((B.cover p).mp hp).2.1)
  rw [hv] at hu
  change 1 ≤ V N z / v (P ++ seven) * 1
  rw [mul_one]
  exact (one_le_div hu.2.2).mpr hu.1

theorem cutoff {m : ℕ} (hn : 0 < N) (hm : 0 < m) (hi : 0 < I.prod)
    (ht : t ≤ log N / 2) (hf : log m ≤ t-k*h)
    (hl : log I.prod ≤ l) (hk : l ≤ k*h) :
    ((I.prod*m:ℕ):ℝ) ≤ √N ∧ log ((I.prod*m:ℕ):ℝ) ≤ t - k*h + l := by
  have hh : log ((I.prod*m:ℕ):ℝ) ≤ t - k*h + l := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith only [hf,hl]
  refine ⟨?_,hh⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt (by positivity)]
  linarith only [hh,hk,ht]

def raw (j : ℕ) (r l x : ℝ) :=
  6 * 1.00001 * 2^j * (eta * (r/2 - x + l) + 0.601) * exp (-x)

theorem Base.price (B : Base N q b z P) (G : GRH)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hl : log I.prod ≤ l) (hk : l ≤ k*h)
    (hfit : Fits (data N q z key P) t h A k) :
    |value (data N q z key P) 1 I A| ≤ raw I.length r l (k*h) := by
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
  have hlr : 0 ≤ r/2-k*h+l := by
    linarith only [log_natCast_nonneg (q*A.prod),hfe,ht,hr,hl,log_natCast_nonneg I.prod]
  have hb : 0 ≤ eta * (r/2-k*h+l) + 0.601 := by positivity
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
  apply (B.slice G hR hJ hjs hact hcap).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith only [hcut,ht,hr]) het

theorem Base.improve (B : Base N q b z P) (G : GRH)
    (hR : P ++ seven = K ++ I) (ht : t ≤ log N / 2) (hr : log N ≤ r)
    (hl : log I.prod ≤ l) {X Y : SpectralChen.SignedStep.Bounds}
    (hX : Covers (data N q z key P) 1 t h K I X)
    (hp : ∀ k : ℕ, l ≤ k*h → raw I.length r l (k*h) ≤ (Y k).1 ∧
      raw I.length r l (k*h) ≤ (Y k).2)
    (he : ∀ k : ℕ, k*h < l → X k ≤ Y k) :
    Covers (data N q z key P) 1 t h K I (X ⊓ Y) := by
  apply hX.inf
  intro A ha hact k hk
  rcases le_or_gt l (k*h) with h | h
  · have hh := B.price G hR ha ht hr hl h hk
    exact ⟨(le_abs_self _).trans (hh.trans (hp k h).1),
      (neg_le_abs _).trans (hh.trans (hp k h).2)⟩
  · obtain ⟨hu,hd⟩ := hX A ha hact k hk
    exact ⟨hu.trans (he k h).1,hd.trans (he k h).2⟩

#print axioms Base.price
#print axioms Base.improve
end SignedReflection.Packets.FinitePrime
