import SpectralChen.FactorCount
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Energy of the reflected pairs

The constants `c = 3/20` and `γ = 3/10` are fixed. The parameters `b` and `s`
are allowed to vary with the waves. No asymptotic estimate enters this file.
-/

noncomputable section
namespace SpectralChen

/-- The rationalized positive root of the calibration equation, including the case `r = 0`. -/
def response (s r : ℝ) : ℝ := 2 * r / (Real.sqrt (s ^ 2 + 10*r/3) + s)

theorem response_nonneg {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    0 ≤ response s r := by
  have hs' : 0 < s := by linarith
  unfold response
  positivity

theorem response_eq {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    s * response s r + response s r ^ 2 * (5/6) = r := by
  have hs' : 0 < s := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ s ^ 2 + 10*r/3 by positivity)
  have he : response s r = 2 * (3/10) * (Real.sqrt (s ^ 2 + 10*r/3) - s) := by
    unfold response
    apply (div_eq_iff (by positivity)).mpr
    linarith
  rw [he]
  linarith

theorem response_cost {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    r / s ≤ response s r + response s r ^ 2 * (5/6) ∧
    response s r + response s r ^ 2 * (5/6) ≤ r := by
  have he := response_eq hs hr
  constructor
  · apply (div_le_iff₀ (show 0 < s by linarith)).mpr
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (response s r))]
  · linarith [mul_nonneg (sub_nonneg.mpr hs) (response_nonneg hs hr)]

namespace WaveData

def F (w : WaveData) (m : ℕ) := w.A m * w.B m

/-- Division by zero in the reals returns zero. Only layers three and above
enter the cost, even when the two prime factors coincide. -/
def ratio (w : WaveData) (m : ℕ) :=
  if 3 ≤ m.primeFactorsList.length then max (w.B m / w.A m) 0 else 0

def h (w : WaveData) (m : ℕ) := response w.s (w.ratio m)
def G (w : WaveData) (m : ℕ) := w.A m ^ 2 * w.h m
def G₂ (w : WaveData) (m : ℕ) := w.A m ^ 2 * w.h m ^ 2 * (5/6)
def excess (w : WaveData) (m : ℕ) :=
  if 3 ≤ m.primeFactorsList.length then max (w.F m) 0 else 0

variable (w : WaveData) (m : ℕ)

theorem ratio_nonneg : 0 ≤ w.ratio m := by
  unfold ratio
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem scaled_ratio : w.A m ^ 2 * w.ratio m = w.excess m := by
  unfold ratio excess F
  split
  · rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
    by_cases hA : w.A m = 0
    · simp [hA]
    · congr 1
      field_simp
  · exact mul_zero _

theorem calibrated (hs : 1 ≤ w.s) : w.s * w.G m + w.G₂ m = w.excess m := by
  rw [← w.scaled_ratio m]
  unfold G G₂ h
  linarith only [congrArg (fun t => w.A m ^ 2 * t) (response_eq hs (w.ratio_nonneg m))]

theorem G_nonneg (hs : 1 ≤ w.s) : 0 ≤ w.G m :=
  mul_nonneg (sq_nonneg _) (response_nonneg hs (w.ratio_nonneg m))

theorem G₂_nonneg : 0 ≤ w.G₂ m := by
  unfold G₂
  positivity

theorem cost_le (hs : 1 ≤ w.s) : w.G m + w.G₂ m ≤ |w.F m| := by
  calc
    _ ≤ w.excess m := by
      rw [← w.calibrated m hs]
      exact add_le_add_left (le_mul_of_one_le_left (w.G_nonneg m hs) hs) _
    _ ≤ _ := by
      unfold excess
      split
      · exact max_le (le_abs_self _) (abs_nonneg _)
      · exact abs_nonneg _

end WaveData

open scoped Classical

def primeWeight (n : ℕ) : ℝ := if n.Prime then 1 else 0
def partnerWeight (n : ℕ) : ℝ := if Partner n then 1 else 0

namespace WaveData

def J (w : WaveData) (m : ℕ) :=
  if Partner m then w.b - w.F m else max (-w.F m) 0

theorem left_identity {m : ℕ} (w : WaveData) (hm : 1 < m) :
    w.b * partnerWeight m = w.F m - w.excess m + w.J m := by
  unfold excess J partnerWeight
  by_cases hp : Partner m
  · have hl : ¬3 ≤ m.primeFactorsList.length := by
      have := (partner_iff_length hm).mp hp
      omega
    rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right hl]
    ring
  · have hl : 3 ≤ m.primeFactorsList.length := by
      have := mt (partner_iff_length hm).mpr hp
      omega
    rw [ite_eq_right hp, ite_eq_right hp, ite_eq_left hl]
    rcases le_total (w.F m) 0 with hf | hf
    · rw [max_eq_right hf, max_eq_left (neg_nonneg.mpr hf)]
      ring
    · rw [max_eq_left hf, max_eq_right (neg_nonpos.mpr hf)]
      ring

def energy (w : WaveData) (m y : ℕ) :=
  w.G m * (w.U y * w.V y) + w.G₂ m * w.U y ^ 2

def defect (w : WaveData) (m y : ℕ) := w.G m * (w.U y * (w.V y - w.U y))

def highCost (w : WaveData) (m y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then w.A m ^ 2 * w.V y ^ 2 else 0

def layer (w : WaveData) (i m y : ℕ) :=
  if y.primeFactorsList.length = i then w.energy m y else 0

/-- The high projection contributes a full square after its cost is returned. -/
def highSquare (w : WaveData) (m y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then
    (w.A m * w.h m * w.U y + 2 * (3/10) * (w.A m * w.V y)) ^ 2 * (5/6)
  else 0

theorem energy_split (w : WaveData) (m y : ℕ) :
    w.energy m y = (w.G m + w.G₂ m) * w.U y ^ 2 + w.defect m y := by
  unfold energy defect
  ring

theorem high_square (w : WaveData) (m y : ℕ) :
    w.highSquare m y = (if 4 ≤ y.primeFactorsList.length then w.energy m y else 0) +
      (3/10) * w.highCost m y := by
  unfold highSquare highCost energy G G₂
  split <;> ring

theorem high_nonneg (w : WaveData) (m y : ℕ) : 0 ≤ w.highSquare m y := by
  unfold highSquare
  split
  · positivity
  · exact le_rfl

end WaveData
namespace LocalBounds

variable {N : ℕ} {w : WaveData}

theorem prime_layer (hw : LocalBounds N w) (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    w.layer 1 m y = (3/20) * w.excess m * primeWeight y := by
  unfold WaveData.layer primeWeight
  simp only [← prime_iff_length]
  split
  · next hp =>
      rw [WaveData.energy, hw.primeV y hy hp, hw.primeU y hy hp, ← w.calibrated m hw.s_ge]
      ring
  · ring

theorem small_layer_nonneg (hw : LocalBounds N w) {i : ℕ} (hi : i ≤ 3)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) : 0 ≤ w.layer i m y := by
  unfold WaveData.layer
  split
  · next he =>
      exact add_nonneg
        (mul_nonneg (w.G_nonneg m hw.s_ge) (hw.low y hy (he.le.trans hi)))
        (mul_nonneg (w.G₂_nonneg m) (sq_nonneg _))
  · exact le_rfl

theorem left_nonneg (hw : LocalBounds N w) {m : ℕ} (hm : m ∈ center N) :
    0 ≤ w.J m * primeWeight (N-m) := by
  apply mul_nonneg
  · unfold WaveData.J
    split
    · next hp => exact sub_nonneg.mpr (hw.left m hm hp)
    · exact le_max_right _ _
  · unfold primeWeight
    split <;> norm_num

theorem projection (hw : LocalBounds N w) (hN : 5 ≤ N)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    (3/20) * w.excess m * primeWeight y + w.layer 2 m y + w.layer 3 m y +
      w.highSquare m y = w.energy m y + (3/10) * w.highCost m y := by
  rw [← hw.prime_layer m hy, w.high_square]
  have hpos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil y).mpr
    (center_gt_one hN hy))
  unfold WaveData.layer
  by_cases h : 4 ≤ y.primeFactorsList.length
  · simp [h, show y.primeFactorsList.length ≠ 1 by omega,
      show y.primeFactorsList.length ≠ 2 by omega, show y.primeFactorsList.length ≠ 3 by omega]
  · have h' : y.primeFactorsList.length = 1 ∨ y.primeFactorsList.length = 2 ∨
        y.primeFactorsList.length = 3 := by omega
    rcases h' with e | e | e <;> norm_num [e]

theorem pointwise_energy (hw : LocalBounds N w) (hN : 5 ≤ N)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    (3/20) * w.excess m * primeWeight y ≤
      (w.G m + w.G₂ m) * w.U y ^ 2 + w.defect m y + (3/10) * w.highCost m y := by
  rw [← w.energy_split, ← hw.projection hN m hy]
  exact le_trans (le_trans (le_add_of_nonneg_right
    (hw.small_layer_nonneg (i := 2) (by decide) m hy))
    (le_add_of_nonneg_right (hw.small_layer_nonneg (i := 3) (by decide) m hy)))
    (le_add_of_nonneg_right (w.high_nonneg m y))

theorem pointwise_returns (hw : LocalBounds N w) (hN : 5 ≤ N) {m : ℕ}
    (hm : m ∈ center N) :
    w.b * (3/20) * (partnerWeight m * primeWeight (N-m)) =
      (3/20) * (w.F m * primeWeight (N-m)) -
      (w.G m + w.G₂ m) * w.U (N-m) ^ 2 - w.defect m (N-m) -
      (3/10) * w.highCost m (N-m) + w.layer 2 m (N-m) + w.layer 3 m (N-m) +
      w.highSquare m (N-m) + (3/20) * (w.J m * primeWeight (N-m)) := by
  have he := hw.projection hN m (reflect_center hm)
  rw [w.energy_split] at he
  have hl := congrArg (fun x => x * primeWeight (N-m))
    (w.left_identity (center_gt_one hN hm))
  linarith only [he, hl]

end LocalBounds
end SpectralChen
