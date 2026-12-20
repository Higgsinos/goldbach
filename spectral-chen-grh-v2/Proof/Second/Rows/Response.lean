import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The scalar low-frequency responses and the signed resolvent correction. -/
noncomputable section
namespace Second.Rows

open Finset

def lowF (s : ℝ) : ℝ :=
  (1-s)/(1+16*s*(s-1)*(s-1/2)^2)

def lowV (s : ℝ) : ℝ :=
  (1-s^2/16)/((1+s^2)*(1+4*s^2)*(1+9*s^2))

def eh (h : ℝ) : ℝ := 1/(576*h^4)

theorem low_zero : lowF 0 = 1 ∧ lowV 0 = 1 := by
  norm_num [lowF, lowV]

theorem low_large {s : ℝ} (hs : 64 ≤ s) :
    lowF s ≤ -1/(18*s^3) ∧ -(1/(576*s^4)) ≤ lowV s ∧ lowV s < 0 := by
  let f := 1+16*s*(s-1)*(s-1/2)^2
  let v := (1+s^2)*(1+4*s^2)*(1+9*s^2)
  have h0 : 0 < s := by linarith
  have h1 : 0 < s-1 := by linarith
  have hf : 0 < f := by dsimp [f]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have h3 : 0 < 18*s^3 := by positivity
  have h4 : 0 < 576*s^4 := by positivity
  have hs2 : (s-1/2)^2 ≤ s^2 := by nlinarith
  have hfac : 16*s*(s-1)*(s-1/2)^2 ≤ 16*s*(s-1)*s^2 :=
    mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hh : 1 ≤ (2*s^3)*(s-1) := by
    have hA : 1 ≤ 2*s^3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
        (show 1 ≤ s by linarith) 3
      nlinarith
    simpa using (mul_le_mul hA (show 1 ≤ s-1 by linarith) zero_le_one (by positivity))
  have hf' : f ≤ (s-1)*(18*s^3) := by dsimp [f]; nlinarith
  have hv' : 36*s^6 ≤ v := by
    dsimp [v]
    have hm₁ : s^2*4*s^2 ≤ (1+s^2)*(1+4*s^2) := by
      nlinarith [sq_nonneg s, sq_nonneg (s^2)]
    have hm₂ := mul_le_mul hm₁ (show 9*s^2 ≤ 1+9*s^2 by linarith)
      (by positivity) (by positivity)
    nlinarith only [hm₂]
  constructor
  · change (1-s)/f ≤ -1/(18*s^3)
    apply (div_le_div_iff₀ hf h3).2
    linarith only [hf']
  constructor
  · change -(1/(576*s^4)) ≤ (1-s^2/16)/v
    rw [← neg_div]
    apply (div_le_div_iff₀ h4 hv).2
    nlinarith only [hv', show 0 ≤ 576*s^4 by positivity]
  · change (1-s^2/16)/v < 0
    apply div_neg_of_neg_of_pos _ hv
    nlinarith [sq_nonneg (s-64)]

theorem lowV_ge_neg_eh {h : ℝ} {K : ℕ} (hh : 64 ≤ h) :
    -eh h ≤ lowV (h*K) := by
  by_cases hk : K = 0
  · subst K
    rw [Nat.cast_zero, mul_zero, low_zero.2]
    have he : 0 ≤ eh h := by unfold eh; positivity
    linarith
  · have hk' : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hs : h ≤ h*K := by
      simpa using mul_le_mul_of_nonneg_left hk' (show 0 ≤ h by linarith)
    have hpow := pow_le_pow_left₀ (show 0 ≤ h by linarith) hs 4
    have hb : 1/(576*(h*K)^4) ≤ eh h := by
      unfold eh
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (neg_le_neg hb).trans (low_large (hh.trans hs)).2.1

/-- The inequality remains valid for the negative part of both responses. -/
theorem correctionC {s κ D ZC : ℝ} (hs : s = 0 ∨ 64 ≤ s)
    (hκ : 0 ≤ κ) (hD : 0 ≤ D)
    (hl : κ*D ≤ ZC) (hu : ZC ≤ (13/10)*κ*D) :
    κ*D*lowF s ≤ ZC*lowV s := by
  rcases hs with rfl | hs
  · rw [low_zero.1, low_zero.2]
    simpa using hl
  · obtain ⟨hf, hv, hvn⟩ := low_large hs
    have hs0 : 0 < s := by linarith
    have hcmp : lowF s ≤ (13/10)*lowV s := by
      have ha : (13/10)*(1/(576*s^4)) ≤ 1/(18*s^3) := by
        rw [show (13/10 : ℝ)*(1/(576*s^4)) = (13/10)/(576*s^4) by ring]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h := mul_nonneg (pow_nonneg hs0.le 3) (show 0 ≤ 576*s-(13/10)*18 by linarith)
        nlinarith only [h]
      calc
        lowF s ≤ -(1/(18*s^3)) := by simpa only [neg_div] using hf
        _ ≤ -((13/10)*(1/(576*s^4))) := neg_le_neg ha
        _ = (13/10)*(-(1/(576*s^4))) := by ring
        _ ≤ (13/10)*lowV s := mul_le_mul_of_nonneg_left hv (by norm_num)
    calc
      κ*D*lowF s ≤ (13/10*κ*D)*lowV s := by
        rw [show (13/10*κ*D)*lowV s = κ*D*((13/10)*lowV s) by ring]
        exact mul_le_mul_of_nonneg_left hcmp (mul_nonneg hκ hD)
      _ ≤ _ := mul_le_mul_of_nonpos_right hu hvn.le

theorem correctionB {h θ D ZB : ℝ} {K : ℕ} (hh : 64 ≤ h)
    (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hl : 0 ≤ ZB) (hu : ZB ≤ (503/500)*θ*D) :
    -(503/500)*θ*D*lowV (h*K) -(503/500)*θ*D*eh h ≤ -ZB*lowV (h*K) := by
  have he : 0 ≤ eh h := by unfold eh; positivity
  have hu0 : 0 ≤ (503/500 : ℝ)*θ*D := by positivity
  by_cases hk : K = 0
  · subst K
    rw [Nat.cast_zero, mul_zero, low_zero.2]
    have hm := mul_nonneg hu0 he
    nlinarith only [hu, hm]
  · have hk' : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hs : 64 ≤ h*K := hh.trans (by simpa using mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ h))
    have hv := (low_large hs).2.2
    have hm := mul_nonneg hu0 (show 0 ≤ lowV (h*K)+eh h by
      linarith [lowV_ge_neg_eh (K:=K) hh])
    have hn := mul_nonneg hl (neg_nonneg.mpr hv.le)
    nlinarith only [hm, hn]

def response (h : ℝ) (K : ℕ) (EC EB Esq : ℝ) : ℝ :=
  lowF (h*K)-lowV (h*K)*(EC+EB+Esq)

/-- All rows have response at most one; rows with at least one low prime
have strictly negative response. -/
theorem response_bounds {h EC EB Esq : ℝ} {K : ℕ}
    (hh : 64 ≤ h) (htr : 0 ≤ EC+EB+Esq) (hmax : EC+EB+Esq ≤ 40) :
    response h K EC EB Esq ≤ 1 ∧ (K ≠ 0 → response h K EC EB Esq < 0) := by
  by_cases hk : K = 0
  · simp only [hk, Nat.cast_zero, mul_zero, response, low_zero.1, low_zero.2,
      one_mul, ne_eq, not_true_eq_false, false_implies, and_true]
    linarith
  · have hk' : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hs : 64 ≤ h*K := hh.trans (by simpa using mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ h))
    have hs0 : 0 < h*K := by linarith
    obtain ⟨hf,hv,hvn⟩ := low_large hs
    have hcmp : 40*(1/(576*(h*K)^4)) < 1/(18*(h*K)^3) := by
      rw [show (40:ℝ)*(1/(576*(h*K)^4)) = 40/(576*(h*K)^4) by ring]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      have hp := mul_pos (pow_pos hs0 3) (show 0 < 576*(h*K)-40*18 by linarith)
      nlinarith only [hp]
    have hm₁ := mul_le_mul_of_nonneg_right (neg_le_neg hv) htr
    have hm₂ := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 1/(576*(h*K)^4) by positivity)
    rw [neg_neg] at hm₁
    have hsum := hm₁.trans hm₂
    have hr : response h K EC EB Esq < 0 := by
      unfold response
      calc
        _ = lowF (h*K) + (-lowV (h*K))*(EC+EB+Esq) := by ring
        _ ≤ -1/(18*(h*K)^3) + 1/(576*(h*K)^4)*40 := add_le_add hf hsum
        _ < 0 := by rw [neg_div]; linarith only [hcmp]
    exact ⟨hr.le.trans (by norm_num), fun _ => hr⟩

/-- The pointwise version of the signed spectral lower bound. -/
theorem response_lower {h θ κ cP cM DC DB EC EB Esq : ℝ} {K ℓC ℓB : ℕ}
    (hh : 64 ≤ h) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (hDC : 0 ≤ DC) (hDB : 0 ≤ DB)
    (hc₁ : κ*DC ≤ cP*ℓC-EC) (hc₂ : cP*ℓC-EC ≤ (13/10)*κ*DC)
    (hb₁ : 0 ≤ EB-cM*ℓB) (hb₂ : EB-cM*ℓB ≤ (503/500)*θ*DB) :
    lowF (h*K) - (cP*ℓC+cM*ℓB+Esq)*lowV (h*K) +
        κ*DC*lowF (h*K) - (503/500)*θ*DB*lowV (h*K) -
        (503/500)*θ*DB*eh h ≤ response h K EC EB Esq := by
  have hs : h*(K:ℝ) = 0 ∨ 64 ≤ h*K := by
    by_cases hk : K = 0
    · simp [hk]
    · right
      have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      exact hh.trans (by simpa using mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ h))
  have hc := correctionC hs hκ hDC hc₁ hc₂
  have hb := correctionB (K:=K) hh hθ hDB hb₁ hb₂
  unfold response
  linarith only [hc,hb]

end Second.Rows



