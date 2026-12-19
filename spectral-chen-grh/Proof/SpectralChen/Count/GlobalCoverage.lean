import SpectralChen.Count.GlobalRows

/-!
# Local normalisation and logarithmic cutoffs

For the quadratic prime window, B is the mass N/6 of the principal
Mellin term times the product of the unit-class densities.
-/

noncomputable section
namespace SpectralChen.Intervals.Rows

open Finset
variable {N : ℕ} {w : Window} {z y : ℝ}

/-- Product of the constant-mode densities at odd primes not dividing N. -/
def V (N : ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N),
    (1 - 1 / ((p : ℝ) - 1))

theorem V_pos (N : ℕ) (z : ℝ) : 0 < V N z := by
  refine prod_pos fun p hp => ?_
  have h : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.2.1
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith))

def primeRows (N : ℕ) := (range N).filter (fun p => p.Prime ∧ p.Coprime N)

theorem primeRows_pos (hn : 4 ≤ N) : 0 < (primeRows N).card := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : N-1 ≠ 1)
  have hl := Nat.le_of_dvd (by omega : 0 < N-1) hd
  have hc : (N-1).Coprime N :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ N)).mpr (Nat.coprime_one_left _)
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hc.of_dvd_left hd⟩⟩

def B (w : Window) (N : ℕ) (z : ℝ) : ℝ :=
  match w with
  | .first | .quadratic => (N : ℝ) * V N z / 6
  | .triangular => (N : ℝ) * V N z / 2
  | .tail => (primeRows N).card * V N z

theorem B_pos (hn : 4 ≤ N) (w : Window) (z : ℝ) : 0 < B w N z := by
  have h : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp := primeRows_pos hn
  have hv := V_pos N z
  cases w <;> simp only [B] <;> positivity

theorem cutoffs_of_log {u v : ℝ} (hn : 4 ≤ N) (hu : 0 ≤ u) (hv : u ≤ v)
    (hl : Real.log N ≤ u + 3*v) :
    1 ≤ Real.exp u ∧ Real.exp u ≤ Real.exp v ∧
      (N : ℝ) ≤ Real.exp u * Real.exp v ^ 3 := by
  refine ⟨Real.one_le_exp_iff.mpr hu, Real.exp_le_exp.mpr hv, ?_⟩
  have h := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (by exact_mod_cast (show 0 < N by omega)), Real.exp_add,
    show (3:ℝ)*v = (↑(3:ℕ) : ℝ)*v by norm_num, Real.exp_nat_mul] at h
  exact h

def firstZ := Real.exp (65/16)
def firstY := Real.exp (243/16)
def tailZ (N : ℕ) := Real.exp (0.089 * Real.log N)
def tailY (N : ℕ) := Real.exp (Real.log N / 3)

theorem cut_first (hn : 4 ≤ N) (h : Real.log N ≤ 43) :
    1 ≤ firstZ ∧ firstZ ≤ firstY ∧ (N : ℝ) ≤ firstZ * firstY ^ 3 :=
  cutoffs_of_log hn (by norm_num) (by norm_num) (by linarith)

theorem cut_tail (hn : 4 ≤ N) :
    1 ≤ tailZ N ∧ tailZ N ≤ tailY N ∧ (N : ℝ) ≤ tailZ N * tailY N ^ 3 := by
  have h := Real.log_natCast_nonneg N
  exact cutoffs_of_log hn (by linarith) (by linarith) (by linarith)

end SpectralChen.Intervals.Rows
