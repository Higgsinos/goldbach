import SpectralChen.Reflection.GlobalOrderedDualKernel

/-! Adaptive Poisson majorant for the finite windows below S09. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real SmoothingLimit
open Shift (K)
set_option maxHeartbeats 1500000

variable {r M A B h w L c R : ℝ}

def Shape (L R h A c B : ℝ) : Prop :=
  (L=20.7 ∧ R=2.8 ∧ c=1.08*A ∧ 2.8*h ≤ c ∧ 32.36*h ≤ c+14.59*B) ∨
  (L=23.7 ∧ R=3.5 ∧ c=1.13*A ∧ 3.5*h ≤ c ∧ 32.36*h ≤ c+15.3*B) ∨
  (L=27.5 ∧ R=4.4 ∧ c=1.16*A ∧ 4.4*h ≤ c ∧ 32.36*h ≤ c+15.81*B) ∨
  (L=29.9 ∧ R=5 ∧ c=1.18*A ∧ 5*h ≤ c ∧ 32.36*h ≤ c+15.96*B) ∨
  (L=32 ∧ R=5.5 ∧ c=1.19*A ∧ 5.5*h ≤ c ∧ 32.36*h ≤ c+16*B)

theorem Shape.bounds (sh : Shape L R h A c B) (hh : 0 ≤ h) (hb : 0 ≤ B) :
    20.7 ≤ L ∧ L ≤ 32 ∧ 2.8 ≤ R ∧
    (32.36*h-c)*(L^2+32^2) ≤ B*L*32^2 := by
  rcases sh with ⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem Shape.nearby (sh : Shape L R h A c B) (hh : 0 ≤ h) :
    (R+0.614)*h ≤ 1.33*A ∧ c ≤ 1.33*A ∧ c*(1.33^2+R^2) ≤ 1.33*A*R^2 := by
  rcases sh with ⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem Shape.slope (sh : Shape L R h A c B) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ h*r^2 + (c-32*h)*L^2*r/32^2 + c*L^2/32 := by
  rcases sh with ⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-2.8)*20.7^2/2048))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-3.5)*23.7^2/2048))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-4.4)*27.5^2/2048))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-5)*29.9^2/2048))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-5.5)*32^2/2048))]

theorem Shape.middle (sh : Shape L R h A c B) (hh : 0 ≤ h) (hb : 0 ≤ B)
    (hr : 0 ≤ r) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 32.36*h) :
    r^2*w ≤ c + r^2 * (B*L/(L^2+r^2)) := by
  obtain ⟨hl,_,_,he⟩ := sh.bounds hh hb
  have hl₀ : 0 < L := by linarith
  rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ (by positivity)]
  rcases le_total r 32 with h|hr₁
  · have h₃ := mul_nonneg (sub_nonneg.mpr h) (sh.slope hh hr)
    have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
    have h₅ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r*(L^2+r^2) by positivity)
    linarith only [h₃,h₄,h₅,mul_nonneg hh (mul_nonneg (sq_nonneg r)
      (show 0 ≤ L^2+32^2 by positivity))]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L^2+r^2 by positivity)
  rcases le_total (32.36*h-c) 0 with ha|ha
  · linarith only [h₃,mul_nonpos_of_nonpos_of_nonneg ha (by positivity : 0 ≤ L^2+r^2),
      show 0 ≤ r^2*(B*L) by positivity]
  have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr₁ 2)
    (mul_nonneg ha (sq_nonneg L))
  linarith only [h₃,h₄,h₅]

theorem near (hr : 0 ≤ r) (hr' : r ≤ R) (hM : 0.455 ≤ M) (hh : 0 < h)
    (hh' : h ≤ 0.279) (ha : 1.33*M+1.66*h^2 ≤ A) (hc : (R+0.614)*h ≤ 1.33*A)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) :
    w ≤ A*1.33/(1.33^2+r^2) := by
  have hm : 0 < M := by linarith
  let t := h/M
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 0.614 := (div_le_iff₀ hm).mpr (by linarith)
  have he : t*M = h := div_mul_cancel₀ h hm.ne'
  have he' : M*(1.33^2+t^2) ≤ A*1.33 := by
    have hi := (mul_le_mul_of_nonneg_right hM (show 0 ≤ M*t^2 by positivity))
    rw [← he] at ha
    nlinarith only [ha,hi,show 0 ≤ M*t^2 by positivity]
  rw [le_div_iff₀ (by positivity)]
  rcases le_total r t with h|ht₁
  · exact (mul_le_mul h₀ (by nlinarith) (by positivity) hm.le).trans he'
  apply le_of_mul_le_mul_left _ (ht.trans_le ht₁)
  have hp : 0 ≤ A*1.33-h*(r+t) := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left (add_le_add hr' ht') hh.le,hh]
  have hq := mul_le_mul_of_nonneg_left he' ht.le
  rw [← mul_assoc,he] at hq
  linarith only [hq,mul_nonneg (sub_nonneg.mpr ht₁) hp,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1.33^2+r^2 by positivity)]

theorem domination (hr : 0 ≤ r) (hM : 0.455 ≤ M) (hh : 0 < h) (hh' : h ≤ 0.279)
    (ha : 1.33*M+1.66*h^2 ≤ A) (hb : 0 ≤ B) (sh : Shape L R h A c B)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 32.36*h) :
    w ≤ A*(1.33/(1.33^2+r^2)) + B*(L/(L^2+r^2)) := by
  obtain ⟨hl,_,hc,_⟩ := sh.bounds hh.le hb
  have he : 0 < L := by linarith
  rw [← mul_div_assoc,← mul_div_assoc B]
  rcases le_total r R with hr'|hr'
  · exact le_add_of_le_of_nonneg (near hr hr' hM hh hh' ha (sh.nearby hh.le).1 h₀ h₁) (by positivity)
  have hr₀ : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  refine (sh.middle hh.le hb hr h₁ h₂).trans (add_le_add_left ?_ _)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he' := sh.nearby hh.le
  linarith only [he'.2.2,mul_nonneg (sub_nonneg.mpr he'.2.1)
    (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ R) hr' 2))]

end SpectralChen.Intervals.Rows.Ordered.Micro
