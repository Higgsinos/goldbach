import SpectralChen.Reflection.GlobalOrderedDualKernel

/-! Adaptive Poisson majorant for the finite windows below S09. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real SmoothingLimit
open Shift (K)
set_option maxHeartbeats 1500000

variable {r M A B h w L c : ℝ}

def Shape (L h c B : ℝ) : Prop :=
  (L=58.5 ∧ 6.07*h ≤ c ∧ 128.17*h ≤ c+48.39*B) ∨
  (L=61.5 ∧ 6.65*h ≤ c ∧ 128.17*h ≤ c+49.96*B) ∨
  (L=64 ∧ 7.14*h ≤ c ∧ 128.17*h ≤ c+51.2*B) ∨
  (L=67 ∧ 7.74*h ≤ c ∧ 128.17*h ≤ c+52.59*B) ∨
  (L=70 ∧ 8.37*h ≤ c ∧ 128.17*h ≤ c+53.88*B)

theorem Shape.bounds (sh : Shape L h c B) (hh : 0 ≤ h) (hb : 0 ≤ B) :
    58.5 ≤ L ∧ L ≤ 70 ∧ 6.07*h ≤ c ∧
    (128.17*h-c)*(L^2+128^2) ≤ B*L*128^2 := by
  rcases sh with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem Shape.slope (sh : Shape L h c B) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ h*r^2 + (c-128*h)*L^2*r/128^2 + c*L^2/128 := by
  rcases sh with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-12193*58.5^2/3276800))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-12135*61.5^2/3276800))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-12086*64^2/3276800))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-12026*67^2/3276800))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-11963*70^2/3276800))]

theorem Shape.middle (sh : Shape L h c B) (hh : 0 ≤ h) (hb : 0 ≤ B)
    (hr : 0 ≤ r) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 128.17*h) :
    r^2*w ≤ c + r^2 * (B*L/(L^2+r^2)) := by
  obtain ⟨hl,_,_,he⟩ := sh.bounds hh hb
  have hl₀ : 0 < L := by linarith
  rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ (by positivity)]
  rcases le_total r 128 with h|hr₁
  · have h₃ := mul_nonneg (sub_nonneg.mpr h) (sh.slope hh hr)
    have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
    have h₅ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r*(L^2+r^2) by positivity)
    linarith only [h₃,h₄,h₅,mul_nonneg hh (mul_nonneg (sq_nonneg r)
      (show 0 ≤ L^2+128^2 by positivity))]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L^2+r^2 by positivity)
  rcases le_total (128.17*h-c) 0 with ha|ha
  · linarith only [h₃,mul_nonpos_of_nonpos_of_nonneg ha (by positivity : 0 ≤ L^2+r^2),
      show 0 ≤ r^2*(B*L) by positivity]
  have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr₁ 2)
    (mul_nonneg ha (sq_nonneg L))
  linarith only [h₃,h₄,h₅]

theorem near (hr : 0 ≤ r) (hr' : r ≤ 6) (hM : 0.41 ≤ M) (hh : 0 < h)
    (hh' : h ≤ 0.132) (ha : 1.4*M+1.75*h^2 ≤ A) (hc : 6.07*h ≤ 1.327*A)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) :
    w ≤ A*1.4/(1.4^2+r^2) := by
  have hm : 0 < M := by linarith
  let t := h/M
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 0.322 := (div_le_iff₀ hm).mpr (by linarith)
  have he : t*M = h := div_mul_cancel₀ h hm.ne'
  have he' : M*(1.4^2+t^2) ≤ A*1.4 := by
    have hi := (mul_le_mul_of_nonneg_right hM (show 0 ≤ M*t^2 by positivity))
    rw [← he] at ha
    nlinarith only [ha,hi,show 0 ≤ M*t^2 by positivity]
  rw [le_div_iff₀ (by positivity)]
  rcases le_total r t with h|ht₁
  · exact (mul_le_mul h₀ (by nlinarith) (by positivity) hm.le).trans he'
  apply le_of_mul_le_mul_left _ (ht.trans_le ht₁)
  have hp : 0 ≤ A*1.4-h*(r+t) := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left (add_le_add hr' ht') hh.le,hh]
  have hq := mul_le_mul_of_nonneg_left he' ht.le
  rw [← mul_assoc,he] at hq
  linarith only [hq,mul_nonneg (sub_nonneg.mpr ht₁) hp,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1.4^2+r^2 by positivity)]

theorem domination (hr : 0 ≤ r) (hM : 0.41 ≤ M) (hh : 0 < h) (hh' : h ≤ 0.132)
    (ha : 1.4*M+1.75*h^2 ≤ A) (hb : 0 ≤ B) (sh : Shape L h (1.327*A) B)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 128.17*h) :
    w ≤ A*(1.4/(1.4^2+r^2)) + B*(L/(L^2+r^2)) := by
  obtain ⟨hl,_,hc,_⟩ := sh.bounds hh.le hb
  have he : 0 < L := by linarith
  rw [← mul_div_assoc,← mul_div_assoc B]
  rcases le_total r 6 with hr'|hr'
  · exact le_add_of_le_of_nonneg (near hr hr' hM hh hh' ha hc h₀ h₁) (by positivity)
  have hr₀ : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  refine (sh.middle hh.le hb hr h₁ h₂).trans (add_le_add_left ?_ _)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr' 2)
    (show 0 ≤ A by linarith),show 0 ≤ A by linarith]

end SpectralChen.Intervals.Rows.Ordered.Lower
