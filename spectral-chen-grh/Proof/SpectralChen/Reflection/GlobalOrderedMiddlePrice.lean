import SpectralChen.Reflection.GlobalOrderedMiddle

/-! Closed numerical budgets for the original S06, S07 and S08 tables. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered
open Real SignedReflection.Targets

namespace Middle
variable {u v : ℝ}

theorem ratio_le {a M : ℝ} (hu : 0 < u) (hv₀ : 0 < v) (hv : v ≤ a*u)
    (h : a^3/4 - 1 + 2*0.693147181 ≤ 3*M) : log (v/u) ≤ M := by
  have hv' := (div_le_iff₀ hu).mpr hv
  have ha : 0 < a := (div_pos hv₀ hu).trans_le hv'
  refine (log_le_log (by positivity) hv').trans ?_
  have h' := log_le_sub_one_of_pos (by positivity : 0 < a^3/2^2)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h'
  push_cast at h'
  linarith only [h',h,log_two_lt_d9]

theorem price08 (hu : 23.4 ≤ u) (hv₀ : 24 ≤ v) (hv : v ≤ 1.605*u) :
    Price u v 0.4734 0.726 0.166 88 := by
  have h₀ : 0 < u := by linarith
  have h : 2/u ≤ 2/23.4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
  refine ⟨ratio_le h₀ (by linarith) hv (by norm_num),by norm_num,?_,by norm_num,by norm_num,?_⟩
  · linarith only [pow_le_pow_left₀ (by positivity) h 2]
  exact Or.inr ⟨rfl,by linarith only [h],by linarith only [h]⟩

theorem price07 (hu : 21.92 ≤ u) (hv₀ : 24 ≤ v) (hv : v ≤ 1.597*u) :
    Price u v 0.4682 0.715 0.188 78 := by
  have h₀ : 0 < u := by linarith
  have h : 2/u ≤ 2/21.92 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
  refine ⟨ratio_le h₀ (by linarith) hv (by norm_num),by norm_num,?_,by norm_num,by norm_num,?_⟩
  · linarith only [pow_le_pow_left₀ (by positivity) h 2]
  exact Or.inl ⟨rfl,by linarith only [h],by linarith only [h]⟩

theorem price06 (hu : 19.79 ≤ u) (hv₀ : 24 ≤ v) (hv : v ≤ 1.599*u) :
    Price u v 0.4695 0.720 0.210 78 := by
  have h₀ : 0 < u := by linarith
  have h : 2/u ≤ 2/19.79 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
  refine ⟨ratio_le h₀ (by linarith) hv (by norm_num),by norm_num,?_,by norm_num,by norm_num,?_⟩
  · linarith only [pow_le_pow_left₀ (by positivity) h 2]
  exact Or.inl ⟨rfl,by linarith only [h],by linarith only [h]⟩

end Middle

namespace Cell
variable (c : Cell)

theorem T5_S08 (g : GRH) (hh : c.h = 1/64) (hu : 23.4 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.605*c.lo) (d : ℕ) :
    c.T5 d 0.446 0.962 :=
  c.middle_T5 g hh (by linarith) h hv₀ (by linarith)
    (Middle.price08 hu hv₀ hv) (by norm_num) le_rfl d

theorem T5_S07 (g : GRH) (hh : c.h = 1/64) (hu : 21.92 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.597*c.lo) (d : ℕ) :
    c.T5 d 0.4515 0.962 :=
  c.middle_T5 g hh (by linarith) h hv₀ (by linarith)
    (Middle.price07 hu hv₀ hv) (by norm_num) le_rfl d

theorem T5_S06 (g : GRH) (hh : c.h = 1/64) (hu : 19.79 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.599*c.lo) (d : ℕ) :
    c.T5 d 0.465 0.962 :=
  c.middle_T5 g hh (by linarith) h hv₀ (by linarith)
    (Middle.price06 hu hv₀ hv) (by norm_num) le_rfl d

end Cell
end SpectralChen.Intervals.Rows.Ordered
