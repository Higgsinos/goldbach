import Chen.Tail.HalfPrimeSpectrum
import SpectralChen.Samples.GlobalSpacingPrice
import SpectralChen.Transfer.GlobalResolventTrace
import SpectralChen.Reflection.GlobalOrderedGRH

/-!
# The reflected spectrum on the unbounded interval

The short-prime second moment is taken at the actual modulus before
any estimate for omitted factors. Each divisor used by the signed
expansion lies at or below the square root of N.
-/
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset

variable {N : ℕ} {A J : List ℕ} {C : ℝ}

def spanR (N : ℕ) := 0.19 * log N

theorem spanR_ge (hL : 4600 ≤ log N) : 200 ≤ spanR N := by
  unfold spanR
  linarith only [hL]

def productData (N : ℕ) (hL : 4600 ≤ log N) (C : ℝ) : Sample :=
  reflectedSample (Cell.infinite (log N) hL) N (P (spanR N))
    (key (spanR N) (P (spanR N))) C

theorem product_divisor {r : ℝ} (hr : 15 ≤ r) (hd : J.Nodup)
    (hj : J ⊆ P r ++ seven) :
    J.prod ∣ Cell.P (exp r) := by
  have e : J.prod = ∏ p ∈ J.toFinset, p := by
    clear hj
    induction J with
    | nil => simp
    | cons p J ih =>
      obtain ⟨h,hn⟩ := List.nodup_cons.mp hd
      rw [List.prod_cons, List.toFinset_cons,prod_insert (by simpa using h),ih hn]
  rw [e]
  apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
  intro p hp
  obtain ⟨h,h',h''⟩ := (mem_P_seven hr).mp (hj (List.mem_toFinset.mp hp))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor h'')),h,h'⟩

theorem product_monomials (G : GRH) (hL : 4600 ≤ log N)
    (ha : A.Sublist (P (spanR N))) (hm : (A.prod:ℝ) * seven.prod ≤ √N) (C : ℝ) :
    ProductBound N ((productData N hL C).μ - (productData N hL C).μ₀)
      (A ++ seven) (spacingPrice N) := by
  have hr : 15 ≤ spanR N := by linarith only [spanR_ge hL]
  have hsub := (ha.append_right seven).subset
  have hpr : ∀ p ∈ A ++ seven, Nat.Prime p :=
    fun _ hp => ((mem_P_seven hr).mp (hsub hp)).1
  intro J hJ hjs hactive
  have hp : ∀ p ∈ J, Nat.Prime p := fun p h => hpr p (hjs h)
  have hjp := List.Subset.trans hjs hsub
  have hdiv := product_divisor hr hJ hjp
  have hcap : (J.prod:ℝ) ≤ √N := by
    have hd := Nat.le_of_dvd (list_primes_pos hpr) (dvd_prod_subset hJ hjs)
    have hj := (Nat.cast_le (α:=ℝ)).mpr hd
    rw [List.prod_append,Nat.cast_mul] at hj
    exact hj.trans hm
  have hc : N.Coprime J.prod := list_coprime fun p h =>
    ((hp p h).coprime_iff_not_dvd.mpr (hactive p h)).symm
  have h := Cell.infinite_error G.complete hL hdiv hc hcap
  change |(reflection (Cell.infinite (log N) hL) N -
    reflectedRef (Cell.infinite (log N) hL) N (P (spanR N))) (bits N J)| ≤ _
  rw [reflected_trace (P_seven_nodup _) hJ hjp hp hactive,abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)/6)]
  exact h

theorem product_spectrum (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N)
    (hC : 1 ≤ C) (ha : A.Sublist (P (spanR N)))
    (hs : 1 ≤ ((productData N hL C).node [] A).1) :
    |((productData N hL C).node [] A).2| ≤ base ((productData N hL C).node [] A).1 := by
  let D := productData N hL C
  have hp : ∀ p ∈ A, Nat.Prime p := fun p h => (mem_P.mp (ha.subset h)).1
  have hr := spanR_ge hL
  have hk : 3*v seven ≤ D.key := by rw [v_seven]; exact (P_base G hr).le
  have hm := list_primes_pos hp
  have htime := seven_time D A hk hs
  rw [Sample.time,logProduct_eq D (show 0 < D.Q from Nat.zero_lt_one) hp] at htime
  have ht : 3*(D.node [] A).1 ≤ 0.485*log N - log A.prod := by
    change 3*(D.node [] A).1 ≤ 0.485*log N - log (↑(1*A.prod:ℕ):ℝ) at htime
    rwa [one_mul] at htime
  obtain ⟨hprice,hmod⟩ := product_seven_scale (by omega : 0 < N) hm hL hs ht
  have hmono := product_monomials G hL ha hmod C
  have hnd := (P_seven_nodup _).sublist (ha.append_right seven)
  have hrow := hmono.seven_bound (spacing_cost N) D hL
    (fun p h => p_odd p (ha.subset h)) hnd (List.Subset.refl _)
  have hCM : 0.2814 ≤ D.C * D.M := by
    change (0.2814:ℝ) ≤ C * 0.2814
    linarith only [hC]
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hCM]) hp
  have hf : D.factor A ≤ (A.prod:ℝ)/0.2814 := by
    rw [show D.Q = 1 from rfl,one_mul] at hfc
    exact hfc.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hCM)
  change |D.E [] A / (1.005 * v seven)| ≤ base (D.node [] A).1
  have hv7 : 0 < v seven := by rw [v_seven]; norm_num
  rw [abs_div,abs_of_pos (by positivity : 0 < 1.005 * v seven),
    Sample.E,SpectralChen.SignedStep.measure,abs_mul,abs_of_nonneg hfn]
  exact (div_le_div_of_nonneg_right (mul_le_mul hf hrow (abs_nonneg _) (by positivity))
    (by positivity)).trans hprice

#print axioms SpectralChen.Intervals.Rows.Ordered.Cell.infinite_error
#print axioms product_monomials
#print axioms product_spectrum
end SignedReflection.Packets.HalfLine
