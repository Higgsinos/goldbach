import Second.Rows.Geometry

/-! Classification of positive responses before the reflected prices are
introduced. Prime squares remain within the legal count. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical

namespace ModeRow
variable {m : ℕ} {θ Z M Y : ℝ} (r : ModeRow m Z M Y θ)

theorem value_low (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hZM : Z ≤ M)
    (hMY : M ≤ Y) (hdim : ellC m Z M + ellB m M Y + ellH m Y ≤ 18)
    {h : ℝ} (hh : 64 ≤ h) :
    r.value h ≤ 1 ∧ (K m Z ≠ 0 → r.value h < 0) :=
  response_bounds hh (r.total_bounds ht hu hZM hMY hdim).1
    (r.total_bounds ht hu hZM hMY hdim).2

theorem value_at_zero {h : ℝ} (hk : K m Z = 0) :
    r.value h = 1-r.total := by
  simp [value,response,hk,low_zero,total]

theorem positive_conditions (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hZM : Z ≤ M)
    (hMY : M ≤ Y) (hdim : ellC m Z M + ellB m M Y + ellH m Y ≤ 18)
    (hm : 2 ≤ m) {h : ℝ} (hh : 64 ≤ h) (hv : 0 < r.value h) :
    K m Z = 0 ∧ Squarefree m ∧ ellC m Z M ≤ 1 ∧
      (ellC m Z M = 0 ∨ ellB m M Y = 0) ∧ ellB m M Y ≤ 2 := by
  have hk : K m Z = 0 := by
    by_contra hn
    exact (r.value_low ht hu hZM hMY hdim hh).2 hn |>.not_gt hv
  rw [r.value_at_zero hk] at hv
  have hs : Squarefree m := by
    by_contra hn
    have := r.obstructionSq ht hu hZM hMY hk hm hn
    linarith
  have hc : ellC m Z M ≤ 1 := by
    by_contra! hn
    have := r.obstructionC ht hu (show 2 ≤ ellC m Z M by omega)
    linarith
  have hcb : ellC m Z M = 0 ∨ ellB m M Y = 0 := by
    by_contra! hn
    have := r.obstructionCB ht hu (show 1 ≤ ellC m Z M by omega)
      (show 1 ≤ ellB m M Y by omega)
    linarith
  have hb : ellB m M Y ≤ 2 := by
    by_contra! hn
    have := r.obstructionB ht hu (show 3 ≤ ellB m M Y by omega)
    linarith
  exact ⟨hk,hs,hc,hcb,hb⟩

theorem positive_illegal (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y)
    (hdim : ellC m Z M + ellB m M Y + ellH m Y ≤ 18)
    (hm : 2 ≤ m) {h b : ℝ} (hh : 64 ≤ h) (hlog : Real.log m < b)
    (hcut₁ : b ≤ Z+3*Y) (hcut₂ : b ≤ 2*M+2*Y)
    (hbad : 3 ≤ m.primeFactorsList.length) (hv : 0 < r.value h) :
    K m Z = 0 ∧ Squarefree m ∧
    ((ellC m Z M = 1 ∧ ellB m M Y = 0 ∧ ellH m Y = 2) ∨
      (ellC m Z M = 0 ∧ ellB m M Y = 1 ∧ ellH m Y = 2) ∨
      (ellC m Z M = 0 ∧ ellB m M Y = 0 ∧ ellH m Y = 3) ∨
      (ellC m Z M = 0 ∧ ellB m M Y = 2 ∧ ellH m Y = 1)) := by
  obtain ⟨hk,hs,hc,hcb,hb⟩ := r.positive_conditions ht hu hZM hMY hdim hm hh hv
  have h := at_most_three hm hZ hZM hMY hlog hcut₁ hcut₂ hc hcb hb
  have he := no_low_squarefree_card hZM hMY hk hs
  exact ⟨hk,hs, by omega⟩

theorem cap_CHH (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    {h : ℝ} (hk : K m Z = 0) (hC : ellC m Z M = 1) :
    r.value h ≤ cMinus θ := by
  have hc := r.EC_small ht hu (by omega)
  rw [hC,Nat.cast_one,mul_one] at hc
  have hb := r.EB_lower ht hu
  have hm := (parameter_bounds ht hu).2.1
  have hB : 0 ≤ cMinus θ*(ellB m M Y:ℝ) := by positivity
  have hs := squareTrace_nonneg (m:=m) (Z:=Z) (M:=M) (Y:=Y) ht hu
  rw [r.value_at_zero hk]
  unfold total ESq cPlus cMinus at *
  linarith only [hc,hb,hB,hs]

theorem cap_BHH (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    {h : ℝ} (hk : K m Z = 0) (hB : ellB m M Y = 1) :
    r.value h ≤ cPlus θ := by
  have hc := r.EC_nonneg ht hu
  have hb := r.EB_small (by omega : ellB m M Y ≤ 1)
  rw [hB,Nat.cast_one,mul_one] at hb
  have hs := squareTrace_nonneg (m:=m) (Z:=Z) (M:=M) (Y:=Y) ht hu
  rw [r.value_at_zero hk]
  unfold total ESq cPlus cMinus at *
  linarith only [hc,hb,hs]

theorem cap_BBH (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    {h : ℝ} (hk : K m Z = 0) (hB : ellB m M Y = 2) :
    r.value h ≤ 2*θ-θ*r.DB := by
  have hc := r.EC_nonneg ht hu
  have hb := r.EB_two ht hu hB
  have hs := squareTrace_nonneg (m:=m) (Z:=Z) (M:=M) (Y:=Y) ht hu
  rw [r.value_at_zero hk]
  unfold total ESq cMinus at *
  linarith only [hc,hb,hs]

/-- The full scalar lower bound on the same row. -/
theorem lower_value (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) {h : ℝ} (hh : 64 ≤ h) :
    lowF (h*K m Z) -
       (cPlus θ*ellC m Z M+cMinus θ*ellB m M Y+r.ESq)*lowV (h*K m Z) +
      kappa θ*r.DC*lowF (h*K m Z) -
      (503/500)*θ*r.DB*lowV (h*K m Z) -
      (503/500)*θ*r.DB*eh h ≤ r.value h := by
  have hc := traceC_correction_bounds ht hu r.mass_nonneg r.capC
  have hb := traceB_correction_bounds ht hu r.massB_nonneg r.capB
  have hk := (parameter_bounds ht hu).2.2.2.2
  have hDC : 0 ≤ r.DC := sum_nonneg r.mass_nonneg
  rw [value, r.EC_eval ht hu, r.EB_eval ht hu]
  unfold traceC traceB
  apply response_lower hh ht hk hDC r.massB_nonneg
  · dsimp [DC]; linarith only [hc.1]
  · dsimp [DC]; linarith only [hc.2.1]
  · linarith only [hb.1]
  · linarith only [hb.2]

end ModeRow

/-- The number of orders of distinct factors in the reflected qHH terms:
two orders with one medium factor, and six orders if all three factors
are high. -/
def fOrders (m : ℕ) (Z M Y : ℝ) : ℕ :=
  if Squarefree m ∧ K m Z = 0 ∧ ellC m Z M + ellB m M Y + ellH m Y = 3 then
    if ellH m Y = 3 then 6 else if ellH m Y = 2 then 2 else 0
  else 0

/-- The two orders of the two B factors at a reflected BBH term. -/
def gOrders (m : ℕ) (Z M Y : ℝ) : ℕ :=
  if Squarefree m ∧ K m Z = 0 ∧ ellC m Z M = 0 ∧
    ellB m M Y = 2 ∧ ellH m Y = 1 then 2 else 0

/-- Each charged positive illegal row is a squarefree triple in one of
the four allowed configurations. -/
theorem row_price {m : ℕ} {θ Z M Y b h ω v : ℝ} (r : ModeRow m Z M Y θ)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y)
    (hdim : ellC m Z M + ellB m M Y + ellH m Y ≤ 18)
    (hm : 2 ≤ m) (hh : 64 ≤ h) (hlog : Real.log m < b)
    (hcut₁ : b ≤ Z+3*Y) (hcut₂ : b ≤ 2*M+2*Y)
    (hw : 0 ≤ ω) (hv : ω ≤ v) (hbad : 3 ≤ m.primeFactorsList.length) :
    ω*r.value h ≤ (1+2*θ)*(v/4)*(fOrders m Z M Y) +
      6*θ*(v/6)*(gOrders m Z M Y) := by
  have hv0 := hw.trans hv
  by_cases hpos : 0 < r.value h
  · obtain ⟨hk,hs,hcases⟩ := r.positive_illegal ht hu hZ hZM hMY hdim hm hh hlog hcut₁ hcut₂ hbad hpos
    have hP : 0 ≤ cPlus θ := (parameter_bounds ht hu).1
    have hM : 0 ≤ cMinus θ := (parameter_bounds ht hu).2.1
    rcases hcases with ⟨hC,hB,hH⟩ | ⟨hC,hB,hH⟩ | ⟨hC,hB,hH⟩ | ⟨hC,hB,hH⟩
    · have hp := r.cap_CHH ht hu (h:=h) hk hC
      have h1 := mul_le_mul_of_nonneg_left hp hw
      have h2 := mul_le_mul_of_nonneg_right hv hM
      simp [fOrders,gOrders,hk,hs,hC,hB,hH]
      unfold cMinus at h1 h2
      nlinarith only [h1,h2,mul_nonneg ht hv0]
    · have hp := r.cap_BHH ht hu (h:=h) hk hB
      have h1 := mul_le_mul_of_nonneg_left hp hw
      have h2 := mul_le_mul_of_nonneg_right hv hP
      simp [fOrders,gOrders,hk,hs,hC,hB,hH]
      unfold cPlus at h1 h2
      nlinarith only [h1,h2]
    · have hp := (r.value_low ht hu hZM hMY hdim hh).1
      have h1 := mul_le_mul_of_nonneg_left hp hw
      simp [fOrders,gOrders,hk,hs,hC,hB,hH]
      nlinarith only [h1,hv,hv0,mul_nonneg ht hv0]
    · have hp := r.cap_BBH ht hu (h:=h) hk hB
      have h1 := mul_le_mul_of_nonneg_left hp hw
      have h2 := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2*θ by positivity)
      have h3 := mul_nonneg (mul_nonneg hw ht) r.massB_nonneg
      simp [fOrders,gOrders,hk,hs,hC,hB,hH]
      unfold ModeRow.DB at *
      nlinarith only [h1,h2,h3]
  · have hnon : ω*r.value h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (le_of_not_gt hpos)
    exact hnon.trans (by positivity)

end Second.Rows

