import Chen.GRH.TrueProgression
import Chen.Estimates.Common.ReciprocalPrimes
import SpectralChen.Samples.GlobalSevenScale
import SpectralChen.Samples.GlobalSignedAmplitude
import Mathlib.Data.List.Perm.Subperm

/-!
# A3 at the actual first seven coordinates

The expansion is taken at the common scale before using a pointwise
bound. For every active subproduct the character modulus divides
Q A P₇. A factor of 128 is affordable here without normalizing by the
density of the seven-coordinate mask.
-/
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real

variable {N q m : ℕ} {A J : List ℕ}

theorem dvd_prod_subset (hd : J.Nodup) (hs : J ⊆ A) : J.prod ∣ A.prod := by
  obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hd hs)
  rw [← hk.prod_eq]
  exact hj.prod_dvd_prod

def rad (N : ℕ) : ℝ := 0.089 * log N
def primeData (N q : ℕ) : Sample :=
  primeSample N (exp (rad N)) q (P (rad N)) (key (rad N) (P (rad N)))
    (primeReference (P (rad N)) q)

theorem rad_ge (hL : 4600 ≤ log N) : 200 ≤ rad N := by
  unfold rad
  linarith only [hL]

theorem p_odd {r : ℝ} : ∀ p ∈ P r, 3 ≤ p := by
  intro p hp
  exact le_trans (by decide) (mem_P.mp hp).2.1

theorem pA (hL : 4600 ≤ log N) (ha : A.Sublist (P (rad N))) :
    (A ++ seven).Nodup ∧ A ++ seven ⊆ P (rad N) ++ seven ∧
    ∀ p ∈ A ++ seven, Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (rad N) := by
  have h := ha.append_right seven
  exact ⟨(P_seven_nodup _).sublist h,h.subset,
    fun _ hp => (mem_P_seven (by linarith only [rad_ge hL] : 15 ≤ rad N)).mp (h.subset hp)⟩

def Mark (N q : ℕ) : Prop := (q = 1 ∨ q.Prime ∧ exp (rad N) < (q:ℝ)) ∧ N.Coprime q

theorem Mark.pos (h : Mark N q) : 0 < q := by
  rcases h.1 with rfl | h
  · decide
  · exact h.1.pos

theorem Mark.coprime_list (h : Mark N q)
    (hp : ∀ p ∈ J, Nat.Prime p ∧ (p:ℝ) ≤ exp (rad N)) : q.Coprime J.prod := by
  rcases h.1 with rfl | h
  · exact Nat.coprime_one_left _
  exact list_coprime fun p h' => (Nat.coprime_primes h.1 (hp p h').1).mpr
    (fun he => h.2.not_ge (he.symm ▸ (hp p h').2))

theorem prime_monomials (G : GRH) (hL : 4600 ≤ log N)
    (hq : Mark N q) (ha : A.Sublist (P (rad N)))
    (hm : ((q*A.prod:ℕ):ℝ) * seven.prod ≤ √N) :
    MonomialBound N ((primeData N q).μ - (primeData N q).μ₀)
      (A ++ seven) (log N / √N) := by
  obtain ⟨_,hsub,hp⟩ := pA hL ha
  intro J hJ hjs hactive
  have hp' : ∀ p ∈ J, Nat.Prime p ∧ (p:ℝ) ≤ exp (rad N) :=
    fun p h => ⟨(hp p (hjs h)).1,(hp p (hjs h)).2.2⟩
  have hcap : ((q*J.prod:ℕ):ℝ) ≤ √N := by
    have hz := list_primes_pos (J:=A++seven) fun p h => (hp p h).1
    have hd := Nat.le_of_dvd hz (dvd_prod_subset hJ hjs)
    have hx := Nat.mul_le_mul_left q hd
    rw [List.prod_append,← mul_assoc] at hx
    have hj := (Nat.cast_le (α:=ℝ)).mpr hx
    rw [Nat.cast_mul (q * A.prod)] at hj
    exact hj.trans hm
  have hh : exp (rad N) ≤ exp (log N / 10) :=
    exp_le_exp.mpr (by unfold rad; linarith only [hL])
  exact G.joint_hits (by linarith only [hL]) hh (hq.1.imp_right And.left) hq.2
    (P_seven_nodup _) hJ (List.Subset.trans hjs hsub) hp' hactive
    (hq.coprime_list hp') hcap

theorem prime_spectrum (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N)
    (hq : Mark N q) (ha : A.Sublist (P (rad N)))
    (hs : 1 ≤ ((primeData N q).node [] A).1) :
    |((primeData N q).node [] A).2| ≤ base ((primeData N q).node [] A).1 := by
  let D := primeData N q
  have hd := pA hL ha
  have hp : ∀ p ∈ A, Nat.Prime p := fun p h => (mem_P.mp (ha.subset h)).1
  have hr := rad_ge hL
  have hk : 3*v seven ≤ D.key := by rw [v_seven]; exact (P_base G hr).le
  have hv := v_pos (p_odd (r:=rad N))
  have hC : 1 ≤ D.C * D.M := by
    change 1 ≤ V N (exp (rad N)) / v (P (rad N) ++ seven) * 1
    rw [mul_one]
    exact (one_le_div hv).mpr (v_le_V (by linarith only [hr]) N)
  have hm := Nat.mul_pos hq.pos (list_primes_pos hp)
  have htime := seven_time D A hk hs
  rw [Sample.time,logProduct_eq D (show 0 < D.Q from hq.pos) hp] at htime
  have ht : 3*(D.node [] A).1 ≤ 0.496*log N - log ((q*A.prod:ℕ):ℝ) := htime
  obtain ⟨hprice,hmod⟩ := prime_seven_scale (by omega : 0 < N) hm hL hs ht
  have hmono := prime_monomials G hL hq ha hmod
  have hε : 0 ≤ log N / √N := div_nonneg (log_natCast_nonneg _) (sqrt_nonneg _)
  have hrow := hmono.seven_bound hε D hL
    (fun p h => p_odd p (ha.subset h)) hd.1 (List.Subset.refl _)
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hC]) hp
  have hf : D.factor A ≤ ((q*A.prod:ℕ):ℝ) :=
    hfc.trans (div_le_self (by positivity) hC)
  change |D.E [] A / (1.005 * v seven)| ≤ base (D.node [] A).1
  have hv7 : 0 < v seven := by rw [v_seven]; norm_num
  rw [abs_div,abs_of_pos (by positivity : 0 < 1.005 * v seven),
    Sample.E,SpectralChen.SignedStep.measure,abs_mul,abs_of_nonneg hfn]
  exact (div_le_div_of_nonneg_right (mul_le_mul hf hrow (abs_nonneg _) (by positivity))
    (by positivity)).trans hprice

#print axioms prime_monomials
#print axioms prime_spectrum
end SignedReflection.Packets.HalfLine
