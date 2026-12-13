import SpectralChen.Exhaustion
import SpectralChen.Arithmetic
import SpectralChen.SingularSeries

/-!
# Compact factor rows and crossed square norms

Each restriction here is evaluated on the same finite set of reflected
pairs as the final count. A prime square is outside all compact samples
but remains in the sums to which they converge.
-/

noncomputable section
namespace SpectralChen
open scoped Classical

def compactRow (j N m : ℕ) : Prop :=
  m.primeFactorsList.Nodup ∧ m.primeFactorsList.length ≤ j+1 ∧
  ∀ p ∈ m.primeFactorsList, 1/((j:ℝ)+2) ≤ Wave.len N p

theorem compactRow_mono {i j N m : ℕ} (h : i ≤ j) (hi : compactRow i N m) :
    compactRow j N m := by
  obtain ⟨hd,hl,hmin⟩ := hi
  refine ⟨hd, by omega, fun p hp => le_trans ?_ (hmin p hp)⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

def onRows (j N : ℕ) (f : ℕ → ℕ → ℝ) (m y : ℕ) :=
  if compactRow j N m then f m y else 0

def onCols (j N : ℕ) (f : ℕ → ℕ → ℝ) (m y : ℕ) :=
  if compactRow j N y then f m y else 0

/-- A pointwise inequality with two signs gives a normalized absolute
error, keeping both coordinates inside the same sum. -/
theorem mean_abs_le {N : ℕ} {H : ℝ} (hH : 0 < H)
    {f g : ℕ → ℕ → ℝ} (h : ∀ m y, |f m y| ≤ g m y) :
    |pairMean N H f| ≤ pairMean N H g := by
  unfold pairMean
  rw [abs_div, abs_of_pos hH]
  apply div_le_div_of_nonneg_right _ hH.le
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => h m _)

theorem mean_sub (N : ℕ) (H : ℝ) (f g : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => f m y - g m y) = pairMean N H f - pairMean N H g := by
  simp only [pairMean,Finset.sum_sub_distrib,sub_div]

theorem mean_add (N : ℕ) (H : ℝ) (f g : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => f m y + g m y) = pairMean N H f + pairMean N H g := by
  simp only [pairMean,Finset.sum_add_distrib,add_div]

theorem mean_mul (N : ℕ) (H c : ℝ) (f : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => c * f m y) = c * pairMean N H f := by
  simp only [pairMean,← Finset.mul_sum,mul_div_assoc]

namespace WaveData

variable (w : WaveData)
def BU (m y : ℕ) := w.B m ^ 2 * w.U y ^ 2
def AU (m y : ℕ) := w.A m ^ 2 * w.U y ^ 2
def AV (m y : ℕ) := w.A m ^ 2 * w.V y ^ 2
def paid (m y : ℕ) := (w.G m + w.G₂ m) * w.U y ^ 2

def controlled (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ m y, |f m y| ≤ |w.B m * w.U y| * (|w.A m| * (|w.U y| + |w.V y|))

theorem paid_controlled (hs : 1 ≤ w.s) : w.controlled w.paid := by
  intro m y
  rw [paid,abs_mul,abs_of_nonneg (add_nonneg (w.G_nonneg m hs) (w.G₂_nonneg m)),
    abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ |w.F m| * w.U y ^ 2 :=
      mul_le_mul_of_nonneg_right (w.cost_le m hs) (sq_nonneg _)
    _ = |w.B m * w.U y| * (|w.A m| * |w.U y|) := by
      rw [F,abs_mul,abs_mul,← sq_abs (w.U y)]
      ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)

theorem defect_controlled (hs : 1 ≤ w.s) : w.controlled w.defect := by
  intro m y
  rw [defect, abs_mul, abs_of_nonneg (w.G_nonneg m hs),abs_mul]
  have hG := (le_add_of_nonneg_right (w.G₂_nonneg m)).trans (w.cost_le m hs)
  have hD : |w.V y - w.U y| ≤ |w.U y| + |w.V y| := by
    rw [add_comm]
    exact abs_sub _ _
  calc
    _ ≤ |w.F m| * (|w.U y| * (|w.U y| + |w.V y|)) := by gcongr
    _ = _ := by rw [F,abs_mul,abs_mul]; ring

/-- The large square of the first wave is paired with the short square
of the second. The reverse pairing pays for the other square. -/
theorem young {f : ℕ → ℕ → ℝ} (hf : w.controlled f) {τ : ℝ} (hτ : 0 < τ) (m y : ℕ) :
    2*τ*|f m y| ≤ w.BU m y + τ^2 * (2*(w.AU m y+w.AV m y)) := by
  let p := |w.B m * w.U y|
  let q := |w.A m| * (|w.U y| + |w.V y|)
  have hp : p^2 = w.BU m y := by dsimp [p,BU]; rw [sq_abs,mul_pow]
  have hq : q^2 ≤ 2*(w.AU m y+w.AV m y) := by
    dsimp [q,AU,AV]
    rw [mul_pow,sq_abs]
    have ht := sq_nonneg (|w.U y| - |w.V y|)
    rw [sub_sq,sq_abs,sq_abs] at ht
    rw [add_sq,sq_abs,sq_abs]
    linarith only [mul_nonneg (sq_nonneg (w.A m)) ht]
  calc
    _ ≤ 2*τ*(p*q) := mul_le_mul_of_nonneg_left (hf m y) (by positivity)
    _ ≤ p^2 + τ^2*q^2 := by linarith only [sq_nonneg (p-τ*q)]
    _ ≤ _ := by rw [hp]; gcongr

theorem row_tail {f : ℕ → ℕ → ℝ} (hf : w.controlled f)
    {τ H : ℝ} (hτ : 0 < τ) (hH : 0 < H) (j N : ℕ) :
    2*τ*|pairMean N H f - pairMean N H (onRows j N f)| ≤
      (pairMean N H w.BU - pairMean N H (onRows j N w.BU)) +
        τ^2 * (2*(pairMean N H w.AU + pairMean N H w.AV)) := by
  rw [← mean_sub, ← abs_of_pos (show 0 < 2*τ by positivity), ← abs_mul,
    ← mean_mul,← mean_sub,← mean_add,← mean_mul,← mean_mul,← mean_add]
  apply mean_abs_le hH
  intro m y
  rw [abs_mul,abs_of_pos (show 0 < 2*τ by positivity)]
  by_cases h : compactRow j N m
  · simp only [onRows,ite_eq_left h,sub_self,abs_zero,mul_zero,zero_add]
    unfold AU AV
    positivity
  · simp only [onRows,ite_eq_right h,sub_zero]
    exact w.young hf hτ m y

theorem col_tail {H : ℝ} (hH : 0 < H) (j N : ℕ) :
    |w.longMoment N H - pairMean N H (onCols j N w.highCost)| ≤
      pairMean N H w.AV - pairMean N H (onCols j N w.AV) := by
  rw [longMoment,← mean_sub,← mean_sub]
  apply mean_abs_le hH
  intro m y
  unfold onCols
  by_cases h : compactRow j N y
  · simp [h]
  · simp only [ite_eq_right h,sub_zero,highCost,AV]
    split
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]; positivity

end WaveData
end SpectralChen
