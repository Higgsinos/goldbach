import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The factor spaces use each distinct prime once. The completed
sample consists of actual prime rows, before any low-prime response. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical

def sample (N : ℕ) : Finset ℕ :=
  (range N).filter fun t => t.Prime ∧ 53 < t ∧ ¬ t ∣ N ∧ 2 ≤ N-t

theorem mem_sample {N t : ℕ} :
    t ∈ sample N ↔ t < N ∧ t.Prime ∧ 53 < t ∧ ¬ t ∣ N ∧ 2 ≤ N-t := by
  simp [sample]

theorem sample_coprime {N t : ℕ} (ht : t ∈ sample N) : (N-t).Coprime N := by
  obtain ⟨hlt,hp,_,hd,_⟩ := mem_sample.mp ht
  exact (Nat.coprime_self_sub_left hlt.le).mpr (hp.coprime_iff_not_dvd.mpr hd)

/-- Every prime coordinate of a completed row is odd and active. -/
theorem factor_active {N t q : ℕ} (hN : Even N) (ht : t ∈ sample N)
    (hq : q ∈ (N-t).primeFactors) : q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ N := by
  have hpr := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hnd : ¬ q ∣ N := fun h => hpr.ne_one ((sample_coprime ht).of_dvd_left hd |>.eq_one_of_dvd h)
  refine ⟨hpr,?_,hnd⟩
  rintro rfl
  exact hnd (even_iff_two_dvd.mp hN)

def low (m : ℕ) (Z : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun q => Real.log q ≤ Z

def bandC (m : ℕ) (Z M : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun q => Z < Real.log q ∧ Real.log q ≤ M

def bandB (m : ℕ) (M Y : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun q => M < Real.log q ∧ Real.log q ≤ Y

def bandH (m : ℕ) (Y : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun q => Y < Real.log q

def K (m : ℕ) (Z : ℝ) := (low m Z).card
def ellC (m : ℕ) (Z M : ℝ) := (bandC m Z M).card
def ellB (m : ℕ) (M Y : ℝ) := (bandB m M Y).card
def ellH (m : ℕ) (Y : ℝ) := (bandH m Y).card

theorem factor_partition (m : ℕ) {Z M Y : ℝ} (hZM : Z ≤ M) (hMY : M ≤ Y) :
    K m Z + ellC m Z M + ellB m M Y + ellH m Y = m.primeFactors.card := by
  classical
  unfold K ellC ellB ellH low bandC bandB bandH
  simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  by_cases hZ : Real.log q ≤ Z
  · simp [hZ, not_lt.mpr hZ, not_lt.mpr (hZ.trans hZM),
        not_lt.mpr (hZ.trans (hZM.trans hMY))]
  by_cases hM : Real.log q ≤ M
  · simp [hZ, not_le.mp hZ, hM, not_lt.mpr hM, not_lt.mpr (hM.trans hMY)]
  by_cases hY : Real.log q ≤ Y
  · simp [hZ, hM, not_le.mp hM, hY, not_lt.mpr hY]
  · simp [hZ,hM,hY,not_le.mp hY]

theorem prime_log_sum_le {m : ℕ} (hm : 2 ≤ m) :
    (∑ q ∈ m.primeFactors, Real.log q) ≤ Real.log m := by
  have hdiv := Nat.prod_primeFactors_dvd m
  have hprod : 0 < ∏ q ∈ m.primeFactors, q :=
    Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  have hle := Nat.le_of_dvd (show 0 < m by omega) hdiv
  have hreal : (0 : ℝ) < (↑(∏ q ∈ m.primeFactors, q) : ℝ) := by exact_mod_cast hprod
  have hreal' : (↑(∏ q ∈ m.primeFactors, q) : ℝ) ≤ m := by exact_mod_cast hle
  have h := Real.strictMonoOn_log.monotoneOn hreal (show (m:ℝ) ∈ Set.Ioi 0 by
    change 0 < (m:ℝ)
    exact_mod_cast (show 0 < m by omega)) hreal'
  rw [Nat.cast_prod, Real.log_prod (fun q hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)] at h
  exact h

theorem bounded_factor_count {m : ℕ} {Z M Y b : ℝ}
    (hm : 2 ≤ m) (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y)
    (hlog : Real.log m < b) :
    Z*ellC m Z M + M*ellB m M Y + Y*ellH m Y < b := by
  have hs : Z*(ellC m Z M:ℝ) + M*(ellB m M Y:ℝ) + Y*(ellH m Y:ℝ) =
      ∑ q ∈ m.primeFactors,
        ((if Z < Real.log q ∧ Real.log q ≤ M then Z else 0) +
         (if M < Real.log q ∧ Real.log q ≤ Y then M else 0) +
         (if Y < Real.log q then Y else 0)) := by
    unfold ellC ellB ellH bandC bandB bandH
    simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    split_ifs <;> ring
  rw [hs]
  apply lt_of_le_of_lt _ ((prime_log_sum_le hm).trans_lt hlog)
  refine sum_le_sum fun q hq => ?_
  have hq0 : 0 ≤ Real.log q := Real.log_nonneg (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)
  by_cases h1 : Real.log q ≤ Z
  · simp [not_lt.mpr h1,not_lt.mpr (h1.trans hZM),not_lt.mpr (h1.trans (hZM.trans hMY)),hq0]
  by_cases h2 : Real.log q ≤ M
  · simp [not_le.mp h1,h2,not_lt.mpr h2,not_lt.mpr (h2.trans hMY), (not_le.mp h1).le]
  by_cases h3 : Real.log q ≤ Y
  · simp [h2,not_le.mp h2,h3,not_lt.mpr h3,(not_le.mp h2).le]
  · simp [h2,h3,not_le.mp h3,(not_le.mp h3).le]

theorem dimension_bound {m d : ℕ} {Z M Y b : ℝ}
    (hm : 2 ≤ m) (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y)
    (hlog : Real.log m < b) (hsize : b ≤ (d+1)*Z) :
    ellC m Z M + ellB m M Y ≤ d := by
  have h := bounded_factor_count hm hZ hZM hMY hlog
  by_contra! hbad
  have hc : (↑(d+1) : ℝ) ≤ (ellC m Z M : ℝ)+ellB m M Y := by
    exact_mod_cast (show d+1 ≤ ellC m Z M + ellB m M Y by omega)
  have h1 := mul_le_mul_of_nonneg_left hc hZ
  have h2 := mul_le_mul_of_nonneg_right hZM (Nat.cast_nonneg (ellB m M Y))
  have h3 := mul_nonneg (hZ.trans (hZM.trans hMY)) (Nat.cast_nonneg (ellH m Y))
  push_cast at h1
  nlinarith only [h,hsize,h1,h2,h3]

theorem no_low_squarefree_card {m : ℕ} {Z M Y : ℝ} (hZM : Z ≤ M) (hMY : M ≤ Y)
    (hk : K m Z = 0) (hSF : Squarefree m) :
    m.primeFactorsList.length = ellC m Z M + ellB m M Y + ellH m Y := by
  have h := factor_partition m hZM hMY
  rw [hk, zero_add] at h
  rw [h, ← Nat.toFinset_factors, List.toFinset_card_of_nodup hSF.nodup_primeFactorsList]

end Second.Rows


