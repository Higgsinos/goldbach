import SpectralChen.Count.GlobalTriples
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The real windows in (T1), including the fourth order logarithmic correction. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered
open Finset Real

structure Cell where
  Z : ℝ
  Y : ℝ
  b : ℝ
  h : ℝ
  hpos : 0 < h
  bmin : 25 / 12 < b
  zy : Z ≤ Y

namespace Cell
variable (c : Cell)

def z := exp c.Z
def y := exp c.Y
def U := c.b - c.Z - c.Y
def Q := ⌊exp (c.b - 2*c.Y)⌋₊

def G (v : ℝ) : ℝ :=
  max 0 (min 1 (min ((v-c.Y+c.h)/c.h) ((c.U-v+c.h)/c.h)))

theorem G_bounds (v : ℝ) : 0 ≤ c.G v ∧ c.G v ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem plateau {v : ℝ} (hv : c.Y ≤ v) (hu : v ≤ c.U) : c.G v = 1 := by
  refine le_antisymm (c.G_bounds _).2 (le_max_of_le_right (le_min le_rfl (le_min ?_ ?_)))
  all_goals exact (le_div_iff₀ c.hpos).mpr (by linarith)

theorem bpos : 0 < c.b := by linarith [c.bmin]

def correction (x : ℝ) := x + x^2/2 + x^3/3 + x^4/4

def w (x : ℝ) := if 0 ≤ x ∧ x ≤ 1 then x*(1-x) else 0

def W (x : ℝ) := w x * (1 - correction x / c.b)

theorem W_bounds (x : ℝ) : 0 ≤ c.W x ∧ c.W x ≤ w x := by
  unfold W w
  split
  · rename_i hx
    obtain ⟨h0,h1⟩ := hx
    have hb : correction x ≤ c.b := by
      unfold correction
      linarith [pow_le_one₀ h0 h1 (n := 2), pow_le_one₀ h0 h1 (n := 3),
        pow_le_one₀ h0 h1 (n := 4), c.bmin]
    have hp : 0 ≤ x * (1-x) := mul_nonneg h0 (sub_nonneg.mpr h1)
    have hn : 0 ≤ correction x := by unfold correction; positivity
    exact ⟨mul_nonneg hp (sub_nonneg.mpr ((div_le_one c.bpos).mpr hb)),
      mul_le_of_le_one_right hp (sub_le_self _ (div_nonneg hn c.bpos.le))⟩
  simp

theorem log_four {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    correction x ≤ -log (1-x) := by
  have ht := hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg h0).trans_lt h1)
  rw [← ht.tsum_eq]
  apply le_trans _ (Summable.sum_le_tsum (range 4) (fun n _ => by positivity) ht.summable)
  norm_num [sum_range_succ,correction]

theorem weight_le {N t : ℕ} (hl : log N ≤ c.b) (ht : t < N) (hp : t.Prime) :
    weight .first N t ≤ c.b * c.W ((↑(N-t : ℕ) : ℝ) / N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have htp : 0 < (t:ℝ) := by exact_mod_cast hp.pos
  let x : ℝ := (↑(N-t : ℕ) : ℝ) / N
  have h0 : 0 ≤ x := by unfold x; positivity
  have h1 : x < 1 := (div_lt_one hn).mpr (by
    exact_mod_cast (show N-t < N by have := hp.pos; omega))
  have he : 1-x = (t:ℝ)/N := by
    unfold x
    rw [Nat.cast_sub ht.le]
    field_simp
    ring
  have hlog := log_four h0 h1
  rw [he, log_div htp.ne' hn.ne'] at hlog
  have hx : 0 ≤ x*(1-x) := mul_nonneg h0 (sub_nonneg.mpr h1.le)
  have hh := mul_le_mul_of_nonneg_right
    (show log t ≤ c.b - correction x by linarith) hx
  change log t * ((t:ℝ)/N) * (1 - (t:ℝ)/N) ≤ c.b * c.W x
  rw [← he, W, w, ite_eq_left ⟨h0,h1.le⟩]
  convert hh using 1
  · ring
  · have := c.bpos
    field_simp

theorem weight_small {N t : ℕ} (hl : log N ≤ c.b) (ht : t < N) (hp : t.Prime) :
    weight .first N t ≤ c.b := by
  refine (c.weight_le hl ht hp).trans (mul_le_of_le_one_right c.bpos.le
    ((c.W_bounds _).2.trans ?_))
  unfold w
  split
  · rename_i h
    nlinarith [sq_nonneg ((↑(N-t : ℕ) : ℝ) / N)]
  exact zero_le_one

def short (N : ℕ) := (range (c.Q+1)).filter fun q : ℕ =>
  q.Prime ∧ c.z < q ∧ ¬ q ∣ N

def long := (range (⌊exp (c.U+c.h)⌋₊+1)).filter fun r : ℕ =>
  r.Prime ∧ c.Y-c.h < log r ∧ log r < c.U+c.h

abbrev Triple := ℕ × ℕ × ℕ
def sample (N : ℕ) := c.short N ×ˢ (c.long ×ˢ c.long)
def prod (i : Triple) := i.1 * i.2.1 * i.2.2

theorem long_plateau {r : ℕ} (hp : r.Prime) (hl : c.Y ≤ log r) (hu : log r ≤ c.U) :
    r ∈ c.long ∧ c.G (log r) = 1 := by
  have hr : log r < c.U+c.h := by linarith [c.hpos]
  have hv : (r:ℝ) < exp (c.U+c.h) := (log_lt_iff_lt_exp
    (by exact_mod_cast hp.pos : 0 < (r:ℝ))).mp hr
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv.le)),
    hp, by linarith [c.hpos], hr⟩,c.plateau hl hu⟩

end Cell
end SpectralChen.Intervals.Rows.Ordered
