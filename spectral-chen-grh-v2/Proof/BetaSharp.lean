import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmDirichletZeroCount

noncomputable section

private def spectrum_main (d T : ℝ) : ℝ :=
  (T / Real.pi) * Real.log (d * T / (2 * Real.pi * Real.exp 1))

private theorem spectrum_main_eq {d T : ℝ} (hd : 0 < d) (hT : 0 < T) :
    spectrum_main d T = (T / Real.pi) * (Real.log (d * T / (2 * Real.pi)) - 1) := by
  unfold spectrum_main
  rw [show d * T / (2 * Real.pi * Real.exp 1) =
    (d * T / (2 * Real.pi)) / Real.exp 1 by ring,
    Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]

private theorem spectrum_main_sub_le {d a b : ℝ} (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b) :
    spectrum_main d b - spectrum_main d a ≤
      ((b - a) / Real.pi) * Real.log (d * b / (2 * Real.pi)) := by
  have hlog : Real.log (d * b / (2 * Real.pi)) =
      Real.log (d * a / (2 * Real.pi)) + Real.log (b / a) := by
    rw [← Real.log_mul (show d * a / (2 * Real.pi) ≠ 0 by positivity)
      (show b / a ≠ 0 by positivity)]
    congr 1
    field_simp [ha.ne', Real.pi_ne_zero]
  have hratio := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
  have he := mul_le_mul_of_nonneg_left hratio (show 0 ≤ a / Real.pi by positivity)
  calc
    spectrum_main d b - spectrum_main d a =
        ((b - a) / Real.pi) * Real.log (d * b / (2 * Real.pi)) +
          (a / Real.pi) * Real.log (b / a) - (b - a) / Real.pi := by
      rw [spectrum_main_eq hd hb, spectrum_main_eq hd ha, hlog]
      ring
    _ ≤ _ := by
      have ht : (a / Real.pi) * (b / a - 1) = (b - a) / Real.pi := by
        field_simp [ha.ne', Real.pi_ne_zero]
      rw [ht] at he
      linarith

private theorem spectrum_log_le {d B W : ℝ} (hd : 0 < d) (hB : 0 < B) (hBW : B ≤ W) :
    Real.log (d * B / (2 * Real.pi)) ≤ Real.log (d * W) := by
  apply Real.log_le_log (by positivity)
  calc
    d * B / (2 * Real.pi) ≤ d * B := by
      rw [div_le_iff₀ (by positivity)]
      have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (show 0 ≤ d * B by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hBW hd.le

private theorem spectrum_main_low {B L t : ℝ}
    (hBt : B ≤ 2 * t + (2 + 1 / 32)) (ht : 0 ≤ t) (hL : 0 ≤ L) :
    B / Real.pi * L + 0.35 * L + 6.5 ≤ (0.637 * t + 1) * L + 13 := by
  have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hcoef : B / Real.pi ≤ 0.637 * t + 0.65 := by
    calc
      B / Real.pi ≤ (2 * t + (2 + 1 / 32)) / Real.pi :=
        div_le_div_of_nonneg_right hBt Real.pi_pos.le
      _ = (2 / Real.pi) * t + (2 + 1 / 32) / Real.pi := by ring
      _ ≤ _ := by
        have h₁ : 2 / Real.pi ≤ (0.637 : ℝ) := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        have h₂ : (2 + 1 / 32) / Real.pi ≤ (0.65 : ℝ) := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ ht) h₂
  have he : (0.637 * t + 0.65) * L + 0.35 * L = (0.637 * t + 1) * L := by ring
  linarith only [mul_le_mul_of_nonneg_right hcoef hL, he]

private theorem spectrum_main_high {A B L t : ℝ}
    (hBA : B - A ≤ 2 * t + 1 / 32) (ht : 0 ≤ t) (hL : 0 ≤ L) :
    (B - A) / Real.pi * L + (0.35 * L + 6.5) + (0.35 * L + 6.5) ≤
      (0.637 * t + 1) * L + 13 := by
  have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hcoef : (B - A) / Real.pi ≤ 0.637 * t + 0.3 := by
    calc
      (B - A) / Real.pi ≤ (2 * t + 1 / 32) / Real.pi :=
        div_le_div_of_nonneg_right hBA Real.pi_pos.le
      _ = (2 / Real.pi) * t + (1 / 32) / Real.pi := by ring
      _ ≤ _ := by
        have h₁ : 2 / Real.pi ≤ (0.637 : ℝ) := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        have h₂ : (1 / 32) / Real.pi ≤ (0.3 : ℝ) := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ ht) h₂
  have he : (0.637 * t + 0.3) * L + 0.35 * L + 0.35 * L = (0.637 * t + 1) * L := by ring
  linarith only [mul_le_mul_of_nonneg_right hcoef hL, he]

private theorem spectrum_centered {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) ∧
      |(∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)) - spectrum_main (d : ℝ) T| ≤
        0.35 * Real.log ((d : ℝ) * T) + 6.5 := by
  simpa [spectrum_main, Nat.cast_sum] using
    Conjectures.Goldbach.GmDirichletZeroCount d χ hχ T hT

private theorem spectrum_height_bounds {γ τ t : ℝ} (h : |γ - τ| ≤ t) :
    |τ| - t ≤ |γ| ∧ |γ| ≤ |τ| + t := by
  have h₁ := abs_add_le (γ - τ) τ
  have h₂ := abs_add_le (τ - γ) γ
  rw [sub_add_cancel] at h₁ h₂
  rw [abs_sub_comm τ γ] at h₂
  constructor <;> linarith

/-- Multiplicity bound for a closed shifted window of a primitive character. -/
theorem spectrum_window_sum_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ t ∧ χ.LFunction ρ = 0) :
    (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
      (0.637 * t + 1) * (Real.log (d : ℝ) + Real.log (4 + |τ| + t)) + 13 := by
  classical
  let B := max 2 (|τ| + t)
  let W := 4 + |τ| + t
  let L := Real.log ((d : ℝ) * W)
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  have hm (ρ : ℂ) : 0 ≤ m ρ := Nat.cast_nonneg _
  have hB : 2 ≤ B := le_max_left _ _
  have hBp : 0 < B := by linarith
  have hBW : B ≤ W := by
    apply max_le <;> dsimp [W] <;> linarith [abs_nonneg τ]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hdp : 0 < (d : ℝ) := by linarith
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have hW : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg τ]
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ (d : ℝ) * W := mul_le_mul hd hW (by norm_num) hdp.le
  have hlogs : Real.log (d : ℝ) + Real.log (4 + |τ| + t) = L := by
    exact (Real.log_mul hdp.ne' (show W ≠ 0 by positivity)).symm
  rw [hlogs]
  change (∑ ρ ∈ S, m ρ) ≤ _
  obtain ⟨ZB, hZB, eB⟩ := spectrum_centered χ hχ hB
  change |(∑ ρ ∈ ZB, m ρ) - spectrum_main (d : ℝ) B| ≤
    0.35 * Real.log ((d : ℝ) * B) + 6.5 at eB
  have hSB : S ⊆ ZB := by
    intro ρ hρ
    obtain ⟨h₀, h₁, h₂, hz⟩ := hS ρ hρ
    exact (hZB ρ).mpr ⟨h₀, h₁, (spectrum_height_bounds h₂).2.trans (le_max_right _ _), hz⟩
  have hlogB : Real.log ((d : ℝ) * B) ≤ L :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hBW hdp.le)
  have hupper : (∑ ρ ∈ ZB, m ρ) ≤ spectrum_main (d : ℝ) B + (0.35 * L + 6.5) :=
    by linarith [(abs_le.mp eB).2]
  by_cases hlow : |τ| - t ≤ 2 + 1 / 32
  · have hBt : B ≤ 2 * t + (2 + 1 / 32) := by apply max_le <;> linarith
    have hmain : spectrum_main (d : ℝ) B ≤ B / Real.pi * L := by
      rw [spectrum_main_eq hdp hBp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [spectrum_log_le hdp hBp hBW]
    calc
      (∑ ρ ∈ S, m ρ) ≤ ∑ ρ ∈ ZB, m ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hSB (fun ρ _ _ => hm ρ)
      _ ≤ B / Real.pi * L + 0.35 * L + 6.5 := by linarith
      _ ≤ _ := spectrum_main_low hBt ht hL
  · let A := |τ| - t - 1 / 32
    have hA : 2 ≤ A := by dsimp [A]; linarith
    have hAp : 0 < A := by linarith
    have hBA : B = |τ| + t := by
      apply max_eq_right
      linarith
    have hAB : A ≤ B := by rw [hBA]; dsimp [A]; linarith
    obtain ⟨ZA, hZA, eA⟩ := spectrum_centered χ hχ hA
    change |(∑ ρ ∈ ZA, m ρ) - spectrum_main (d : ℝ) A| ≤
      0.35 * Real.log ((d : ℝ) * A) + 6.5 at eA
    have hsub : ZA ⊆ ZB := by
      intro ρ hρ
      obtain ⟨h₀, h₁, h₂, hz⟩ := (hZA ρ).mp hρ
      exact (hZB ρ).mpr ⟨h₀, h₁, h₂.trans hAB, hz⟩
    have hdisjoint : Disjoint S ZA := by
      apply Finset.disjoint_left.mpr
      intro ρ hρ hρA
      have h₁ := (spectrum_height_bounds (hS ρ hρ).2.2.1).1
      have h₂ := ((hZA ρ).mp hρA).2.2.1
      dsimp [A] at h₂
      linarith
    have hsum : (∑ ρ ∈ S, m ρ) + (∑ ρ ∈ ZA, m ρ) ≤ ∑ ρ ∈ ZB, m ρ := by
      rw [← Finset.sum_union hdisjoint]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSB hsub)
        (fun ρ _ _ => hm ρ)
    have hlogA : Real.log ((d : ℝ) * A) ≤ L :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (hAB.trans hBW) hdp.le)
    have hlower : spectrum_main (d : ℝ) A - (0.35 * L + 6.5) ≤ (∑ ρ ∈ ZA, m ρ) :=
      by linarith [(abs_le.mp eA).1]
    have hdiff : spectrum_main (d : ℝ) B - spectrum_main (d : ℝ) A ≤
        (B - A) / Real.pi * L :=
      (spectrum_main_sub_le hdp hAp hBp).trans
        (mul_le_mul_of_nonneg_left (spectrum_log_le hdp hBp hBW)
          (div_nonneg (sub_nonneg.mpr hAB) Real.pi_pos.le))
    have hw : B - A ≤ 2 * t + 1 / 32 := by rw [hBA]; dsimp [A]; linarith
    calc
      (∑ ρ ∈ S, m ρ) ≤ (B - A) / Real.pi * L + (0.35 * L + 6.5) + (0.35 * L + 6.5) :=
        by linarith
      _ ≤ _ := spectrum_main_high hw ht hL

/-- The exact finite set of zeros in the closed window, with its multiplicity bound. -/
theorem spectrum_window_count {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ t ∧ χ.LFunction ρ = 0) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
        (0.637 * t + 1) * (Real.log (d : ℝ) + Real.log (4 + |τ| + t)) + 13 := by
  classical
  obtain ⟨ZB, hZB, _⟩ := spectrum_centered χ hχ (le_max_left (2 : ℝ) (|τ| + t))
  let Z := ZB.filter (fun ρ => |ρ.im - τ| ≤ t)
  have hZ (ρ : ℂ) :
      ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ t ∧ χ.LFunction ρ = 0 := by
    rw [Finset.mem_filter, hZB]
    constructor
    · rintro ⟨⟨h₀, h₁, _, hz⟩, hwin⟩
      exact ⟨h₀, h₁, hwin, hz⟩
    · rintro ⟨h₀, h₁, hwin, hz⟩
      exact ⟨⟨h₀, h₁, (spectrum_height_bounds hwin).2.trans (le_max_right _ _), hz⟩, hwin⟩
  exact ⟨Z, hZ, spectrum_window_sum_le χ hχ τ ht Z (fun ρ hρ => (hZ ρ).mp hρ)⟩

open MeasureTheory Set

private theorem spectrum_segment_indicator_integral {F g : ℝ → ℝ} {a b r : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (-g t) t) :
    (∫ t in Ioc a b, (Ioi r).indicator g t) =
      if r ≤ b then F (max a r) - F b else 0 := by
  classical
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  split_ifs with hr
  · have hi : Ioi r ∩ Ioc a b = Ioc (max a r) b := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]
      tauto
    rw [hi, ← intervalIntegral.integral_of_le (max_le hab hr)]
    have hu : ∀ t ∈ uIcc (max a r) b, t ∈ Icc a b := by
      rw [uIcc_of_le (max_le hab hr)]
      exact Icc_subset_Icc (le_max_left _ _) le_rfl
    have hgi : IntervalIntegrable g volume (max a r) b :=
      (hg.mono hu).intervalIntegrable
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun t => -g t) (fun t ht => hF t (hu t ht)) hgi.neg
    rw [intervalIntegral.integral_neg] at he
    linarith
  · have hi : Ioi r ∩ Ioc a b = ∅ := by
      ext t
      constructor
      · intro ht
        exact (hr (ht.1.le.trans ht.2.2)).elim
      · simp
    rw [hi, setIntegral_empty]

private theorem spectrum_segment_sum_le {ι : Type*} (S : Finset ι) (m r : ι → ℝ)
    {D D' F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (-g t) t)
    (hD : ∀ t ∈ Icc a b, HasDerivAt D (D' t) t)
    (hg : ContinuousOn g (Icc a b)) (hD' : ContinuousOn D' (Icc a b))
    (hgne : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hcount : ∀ t ∈ Icc a b, (∑ j ∈ S, if r j < t then m j else 0) ≤ D t) :
    (∑ j ∈ S, m j * (if r j ≤ b then F (max a (r j)) - F b else 0)) ≤
      D a * F a - D b * F b + ∫ t in a..b, D' t * F t := by
  classical
  have hFc : ContinuousOn F (Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc a b) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hi (j : ι) : Integrable (fun t => (Ioi (r j)).indicator g t)
      (volume.restrict (Ioc a b)) :=
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioi
  have hsumInt (j : ι) : Integrable (fun t => m j * (Ioi (r j)).indicator g t)
      (volume.restrict (Ioc a b)) := (hi j).const_mul (m j)
  have hs :
      (∑ j ∈ S, m j * (if r j ≤ b then F (max a (r j)) - F b else 0)) =
        ∫ t in Ioc a b, ∑ j ∈ S, m j * (Ioi (r j)).indicator g t := by
    rw [integral_finsetSum _ (fun j _ => hsumInt j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, spectrum_segment_indicator_integral hab hg hF]
  have hDg : IntervalIntegrable (fun t => D t * g t) volume a b := by
    rw [← uIcc_of_le hab] at hDc hg
    exact (hDc.mul hg).intervalIntegrable
  have hDF : IntervalIntegrable (fun t => D' t * F t) volume a b := by
    rw [← uIcc_of_le hab] at hD' hFc
    exact (hD'.mul hFc).intervalIntegrable
  have hle : (∫ t in Ioc a b, ∑ j ∈ S, m j * (Ioi (r j)).indicator g t) ≤
      ∫ t in a..b, D t * g t := by
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_mono_on (integrable_finsetSum _ (fun j _ => hsumInt j))
      hDg.1 measurableSet_Ioc
    intro t ht
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    calc
      _ = (∑ j ∈ S, if r j < t then m j else 0) * g t := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : r j < t <;> simp [Set.indicator, hj]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcount t ht') (hgne t ht')
  have hp (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => D x * F x) (D' t * F t - D t * g t) t := by
    rw [uIcc_of_le hab] at ht
    convert (hD t ht).mul (hF t ht) using 1 <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hp (hDF.sub hDg)
  rw [intervalIntegral.integral_sub hDF hDg] at he
  rw [hs]
  linarith

private def spectrum_majorant (L A t : ℝ) : ℝ :=
  (0.637 * t + 1) * (L + Real.log (A + t)) + 13

private def spectrum_density (L A t : ℝ) : ℝ :=
  0.637 * (L + Real.log (A + t)) + (0.637 * t + 1) / (A + t)

private theorem spectrum_density_deriv {L A t : ℝ} (h : 0 < A + t) :
    HasDerivAt (spectrum_majorant L A) (spectrum_density L A t) t := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log (A + x)) (1 / (A + t)) t := by
    have hi : HasDerivAt (fun x : ℝ => A + x) 1 t := (hasDerivAt_id t).const_add A
    simpa only [Function.comp_def, one_div, mul_one] using
      (Real.hasDerivAt_log h.ne').comp t hi
  have hlin : HasDerivAt (fun x : ℝ => 0.637 * x + 1) 0.637 t := by
    simpa using ((hasDerivAt_id t).const_mul (0.637 : ℝ)).add_const 1
  have hp : HasDerivAt (fun x : ℝ => (0.637 * x + 1) * (L + Real.log (A + x)))
      (0.637 * (L + Real.log (A + t)) + (0.637 * t + 1) * (1 / (A + t))) t :=
    hlin.mul (hlog.const_add L)
  have he : 0.637 * (L + Real.log (A + t)) + (0.637 * t + 1) * (1 / (A + t)) =
      spectrum_density L A t := by
    simp only [spectrum_density, div_eq_mul_inv, one_mul]
  rw [he] at hp
  exact hp.add_const (13 : ℝ)

private theorem spectrum_density_cont {L A a b : ℝ} (ha : 0 < A + a) :
    ContinuousOn (spectrum_density L A) (Icc a b) := by
  unfold spectrum_density
  have hn (x : ℝ) (hx : x ∈ Icc a b) : A + x ≠ 0 := by linarith [hx.1]
  have hl : ContinuousOn (fun x : ℝ => Real.log (A + x)) (Icc a b) := by
    intro x hx
    exact ((Real.continuousAt_log (hn x hx)).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  exact (continuousOn_const.mul (continuousOn_const.add hl)).add
    (((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
      (continuousOn_const.add continuousOn_id) hn)

private theorem spectrum_density_le {L A t : ℝ} (hA : 4 ≤ A) (ht : 0 ≤ t) :
    spectrum_density L A t ≤
      0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + t / 4) := by
  have hAp : 0 < A := by linarith
  have hlim : (0.637 * t + 1) / (A + t) ≤ (0.887 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog : Real.log (A + t) ≤ Real.log A + Real.log (1 + t / 4) := by
    have he : A + t = A * (1 + t / A) := by field_simp [hAp.ne']
    rw [he, Real.log_mul hAp.ne' (by positivity)]
    apply add_le_add le_rfl
    exact Real.log_le_log (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_left ht (by norm_num) hA))
  unfold spectrum_density
  linarith

private theorem spectrum_log_inc {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    Real.log (1 + t / 4) ≤ Real.log (1 + a / 4) + Real.log (t / a) := by
  have ht : 0 < t := ha.trans_le hat
  rw [← Real.log_mul (show 1 + a / 4 ≠ 0 by positivity) (show t / a ≠ 0 by positivity)]
  apply Real.log_le_log (by positivity)
  calc
    1 + t / 4 ≤ t / a + t / 4 := by
      exact add_le_add ((one_le_div ha).mpr hat) le_rfl
    _ = (1 + a / 4) * (t / a) := by field_simp [ha.ne']

private theorem spectrum_log_ratio_deriv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => Real.log (x / a)) t⁻¹ t := by
  have hi : HasDerivAt (fun z : ℝ => z / a) (1 / a) t := (hasDerivAt_id t).div_const a
  have he : (t / a)⁻¹ * (1 / a) = t⁻¹ := by field_simp [ha.ne', ht.ne']
  simpa only [Function.comp_def, he] using
    (Real.hasDerivAt_log (div_ne_zero ht.ne' ha.ne')).comp t hi

private theorem spectrum_inv_deriv (H : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => H / x) (-(H / t ^ 2)) t := by
  have h : HasDerivAt (fun x : ℝ => H / x) ((0 * t - H * 1) / t ^ 2) t :=
    (hasDerivAt_const t H).div (hasDerivAt_id t) ht.ne'
  simpa [neg_div] using h

private theorem spectrum_inv_sq_deriv (H : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => H / x ^ 2) (-(2 * H / t ^ 3)) t := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have hj : HasDerivAt (fun x : ℝ => x * x) (1 * t + t * 1) t := hi.mul hi
    simpa [pow_two, two_mul] using hj
  have h : HasDerivAt (fun x : ℝ => H / x ^ 2) ((0 * t ^ 2 - H * (2 * t)) / (t ^ 2) ^ 2) t :=
    (hasDerivAt_const t H).div hp (pow_ne_zero 2 ht.ne')
  convert h using 1
  field_simp [ht.ne'] <;> ring

private theorem spectrum_div_pow_cont {a b H : ℝ} (n : ℕ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => H / t ^ n) (Icc a b) := by
  have hp : ContinuousOn (fun t : ℝ => t ^ n) (Icc a b) := continuousOn_id.pow n
  exact continuousOn_const.div hp (fun t ht => pow_ne_zero n (ha.trans_le ht.1).ne')

private theorem spectrum_mid_integral_le {L A x₀ x₁ H : ℝ}
    (hA : 4 ≤ A) (hx₀ : 0 < x₀) (hx : x₀ ≤ x₁) (hH : 0 ≤ H) :
    (∫ t in x₀..x₁, spectrum_density L A t * (H / t)) ≤
      (0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + x₁ / 4)) *
        (H * Real.log (x₁ / x₀)) := by
  let K := 0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + x₁ / 4)
  have hne (t : ℝ) (ht : t ∈ uIcc x₀ x₁) : 0 < t := by
    rw [uIcc_of_le hx] at ht
    exact hx₀.trans_le ht.1
  have hcont : ContinuousOn (fun t => H / t) (uIcc x₀ x₁) :=
    continuousOn_const.div continuousOn_id (fun t ht => (hne t ht).ne')
  have hd : ContinuousOn (spectrum_density L A) (uIcc x₀ x₁) := by
    rw [uIcc_of_le hx]
    exact spectrum_density_cont (by linarith)
  have hKi : IntervalIntegrable (fun t => K * (H / t)) volume x₀ x₁ :=
    (continuousOn_const.mul hcont).intervalIntegrable
  have hmon := intervalIntegral.integral_mono_on hx (hd.mul hcont).intervalIntegrable hKi
    (fun t ht => by
      have ht₀ : 0 < t := hx₀.trans_le ht.1
      have hlog := Real.log_le_log (show 0 < 1 + t / 4 by positivity)
        (show 1 + t / 4 ≤ 1 + x₁ / 4 by linarith [ht.2])
      have hb : spectrum_density L A t ≤ K := by
        dsimp only [K]
        linarith only [spectrum_density_le (L := L) hA ht₀.le, hlog]
      exact mul_le_mul_of_nonneg_right hb (div_nonneg hH ht₀.le))
  have hprim (t : ℝ) (ht : t ∈ uIcc x₀ x₁) :
      HasDerivAt (fun z => K * H * Real.log z) (K * (H / t)) t := by
    convert (Real.hasDerivAt_log (hne t ht).ne').const_mul (K * H) using 1
    simp only [div_eq_mul_inv, mul_assoc]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hKi
  rw [he] at hmon
  rw [Real.log_div (hx₀.trans_le hx).ne' hx₀.ne']
  refine hmon.trans_eq ?_
  dsimp [K]
  ring

set_option maxHeartbeats 600000 in
private theorem spectrum_tail_integral_le {L A a R H : ℝ}
    (hL : 0 ≤ L) (hA : 4 ≤ A) (ha : 0 < a) (hR : a ≤ R) (hH : 0 ≤ H) :
    (∫ t in a..R, spectrum_density L A t * (H / t ^ 2)) ≤
      (0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + a / 4) + 0.637) *
        (H / a) := by
  let K := 0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + a / 4)
  have hK : 0 ≤ K := by
    have hlogA := Real.log_nonneg (show 1 ≤ A by linarith)
    have hloga := Real.log_nonneg (show 1 ≤ 1 + a / 4 by linarith)
    dsimp [K]
    positivity
  have hne (t : ℝ) (ht : t ∈ uIcc a R) : 0 < t := by
    rw [uIcc_of_le hR] at ht
    exact ha.trans_le ht.1
  have hcont : ContinuousOn (fun t => H / t ^ 2) (uIcc a R) := by
    rw [uIcc_of_le hR]
    exact spectrum_div_pow_cont 2 ha
  have hd : ContinuousOn (spectrum_density L A) (uIcc a R) := by
    rw [uIcc_of_le hR]
    exact spectrum_density_cont (by linarith)
  have hlogc : ContinuousOn (fun t => Real.log (t / a)) (uIcc a R) :=
    fun t ht => (spectrum_log_ratio_deriv ha (hne t ht)).continuousAt.continuousWithinAt
  have hKi : IntervalIntegrable (fun t => (K + 0.637 * Real.log (t / a)) * (H / t ^ 2))
      volume a R :=
    ((continuousOn_const.add (continuousOn_const.mul hlogc)).mul hcont).intervalIntegrable
  have hmon := intervalIntegral.integral_mono_on hR (hd.mul hcont).intervalIntegrable hKi
    (fun t ht => by
      have ht₀ := ha.trans_le ht.1
      have hb : spectrum_density L A t ≤ K + 0.637 * Real.log (t / a) := by
        dsimp only [K]
        linarith only [spectrum_density_le (L := L) hA ht₀.le, spectrum_log_inc ha ht.1]
      exact mul_le_mul_of_nonneg_right hb (div_nonneg hH (sq_nonneg t)))
  let P := fun t : ℝ => -(H / t) * (K + 0.637 * (Real.log (t / a) + 1))
  have hprim (t : ℝ) (ht : t ∈ uIcc a R) :
      HasDerivAt P ((K + 0.637 * Real.log (t / a)) * (H / t ^ 2)) t := by
    have ht₀ := hne t ht
    have hl := spectrum_log_ratio_deriv ha ht₀
    have hterm : HasDerivAt (fun z => K + 0.637 * (Real.log (z / a) + 1))
        (0.637 * t⁻¹) t := by
      simpa using (((hl.add_const 1).const_mul (0.637 : ℝ)).const_add K)
    have hp : HasDerivAt P
        (-(-(H / t ^ 2)) * (K + 0.637 * (Real.log (t / a) + 1)) +
          -(H / t) * (0.637 * t⁻¹)) t := (spectrum_inv_deriv H ht₀).neg.mul hterm
    convert hp using 1
    field_simp [ht₀.ne'] <;> ring
  have hP₁ : P a = -(H / a) * (K + 0.637) := by simp [P, ha.ne']
  have hP₂ : P R ≤ 0 := by
    have hlogR := Real.log_nonneg ((one_le_div ha).mpr hR)
    have hRp := ha.trans_le hR
    change -(H / R) * (K + 0.637 * (Real.log (R / a) + 1)) ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hH hRp.le)) (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hKi, hP₁] at hmon
  change _ ≤ (K + 0.637) * (H / a)
  calc
    _ ≤ P R - (-(H / a) * (K + 0.637)) := hmon
    _ ≤ 0 - (-(H / a) * (K + 0.637)) := sub_le_sub_right hP₂ _
    _ = _ := by ring

private def spectrum_drop (F : ℝ → ℝ) (a b r : ℝ) : ℝ :=
  if r ≤ b then F (max a r) - F b else 0

private theorem spectrum_envelope_decompose {H₀ H₁ H₂ x₀ x₁ R t : ℝ} {K : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁)
    (hte : t ≤ R) (ht : 0 ≤ t) (hmatch : H₁ / x₀ = H₀)
    (hK₀ : ∀ s ≥ 0, K s ≤ H₀)
    (hK₁ : ∀ s > 0, K s ≤ H₁ / s)
    (hK₂ : ∀ s > 0, K s ≤ H₂ / s ^ 2) :
    K t ≤ H₂ / R ^ 2 + spectrum_drop (fun s => H₂ / s ^ 2) x₁ R t +
      (if t ≤ x₁ then H₁ / x₁ - H₂ / x₁ ^ 2 else 0) +
      spectrum_drop (fun s => H₁ / s) x₀ x₁ t := by
  simp only [spectrum_drop, ite_eq_left hte]
  by_cases h₁ : t ≤ x₁
  · simp only [ite_eq_left h₁, max_eq_left h₁]
    by_cases h₀ : t ≤ x₀
    · rw [max_eq_left h₀, hmatch]
      linarith only [hK₀ t ht]
    · rw [max_eq_right (le_of_not_ge h₀)]
      linarith only [hK₁ t (hx₀.trans (lt_of_not_ge h₀))]
  · simp only [ite_eq_right h₁, max_eq_right (le_of_not_ge h₁)]
    linarith only [hK₂ t ((hx₀.trans_le hx₀₁).trans (lt_of_not_ge h₁))]

/-- Integrated shifted-window charge for the three kernel envelopes. -/
def spectrum_bound (d τ H₀ H₁ H₂ : ℝ) : ℝ :=
  let x₀ := H₁ / H₀
  let x₁ := max x₀ (H₂ / H₁)
  let J := H₀ * x₀ + H₁ * Real.log (x₁ / x₀) + H₂ / x₁
  let Jlog := J * Real.log (1 + x₁ / 4) + H₂ / x₁
  (0.637 * J + H₀) * (Real.log d + Real.log (4 + |τ|)) +
    13 * H₀ + 0.887 * J + 0.637 * Jlog

/-- The charge for a primitive conductor is bounded by the charge for a larger modulus. -/
theorem spectrum_bound_mono_modulus {d q τ H₀ H₁ H₂ : ℝ}
    (hd : 0 < d) (hdq : d ≤ q) (h₀ : 0 < H₀) (h₁ : 0 < H₁) (h₂ : 0 ≤ H₂) :
    spectrum_bound d τ H₀ H₁ H₂ ≤ spectrum_bound q τ H₀ H₁ H₂ := by
  let x₀ := H₁ / H₀
  let x₁ := max x₀ (H₂ / H₁)
  let J := H₀ * x₀ + H₁ * Real.log (x₁ / x₀) + H₂ / x₁
  have hx₀ : 0 < x₀ := div_pos h₁ h₀
  have hx₀₁ : x₀ ≤ x₁ := le_max_left _ _
  have hx₁ : 0 < x₁ := hx₀.trans_le hx₀₁
  have hlog : 0 ≤ Real.log (x₁ / x₀) := Real.log_nonneg ((one_le_div hx₀).mpr hx₀₁)
  have hJ : 0 ≤ J := by
    exact add_nonneg (add_nonneg (mul_nonneg h₀.le hx₀.le) (mul_nonneg h₁.le hlog)) (div_nonneg h₂ hx₁.le)
  have hmain := mul_le_mul_of_nonneg_left
    (add_le_add (Real.log_le_log hd hdq) (le_refl (Real.log (4 + |τ|))))
    (show 0 ≤ 0.637 * J + H₀ by positivity)
  exact add_le_add (add_le_add (add_le_add hmain le_rfl) le_rfl) le_rfl

set_option maxHeartbeats 600000 in
/-- Finite shifted zero charge using the constant, reciprocal and quadratic envelopes. -/
theorem spectrum_weighted_sum_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0)
    (K : ℝ → ℝ) {H₀ H₁ H₂ : ℝ} (h₀ : 0 < H₀) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hK₀ : ∀ t ≥ 0, K t ≤ H₀)
    (hK₁ : ∀ t > 0, K t ≤ H₁ / t)
    (hK₂ : ∀ t > 0, K t ≤ H₂ / t ^ 2) :
    (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * K |ρ.im - τ|) ≤
      spectrum_bound (d : ℝ) τ H₀ H₁ H₂ := by
  classical
  let x₀ := H₁ / H₀
  let x₁ := max x₀ (H₂ / H₁)
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  let r : ℂ → ℝ := fun ρ => |ρ.im - τ|
  let L := Real.log (d : ℝ)
  let A := 4 + |τ|
  let D := spectrum_majorant L A
  let D' := spectrum_density L A
  let F₁ := fun t : ℝ => H₁ / t
  let F₂ := fun t : ℝ => H₂ / t ^ 2
  let Δ := F₁ x₁ - F₂ x₁
  let R := max x₁ (∑ ρ ∈ S, r ρ)
  have hm (ρ : ℂ) : 0 ≤ m ρ := Nat.cast_nonneg _
  have hr (ρ : ℂ) : 0 ≤ r ρ := abs_nonneg _
  have hA : 4 ≤ A := by dsimp [A]; linarith [abs_nonneg τ]
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast NeZero.pos d)
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀₁ : x₀ ≤ x₁ := le_max_left _ _
  have hx₁ : 0 < x₁ := hx₀.trans_le hx₀₁
  have hR : x₁ ≤ R := le_max_left _ _
  have hrR (ρ : ℂ) (hρ : ρ ∈ S) : r ρ ≤ R :=
    (Finset.single_le_sum (f := r) (fun j _ => hr j) hρ).trans (le_max_right _ _)
  have hmatch : F₁ x₀ = H₀ := by
    dsimp [F₁, x₀]
    field_simp [h₀.ne', h₁.ne']
  have hΔ : 0 ≤ Δ := by
    have hx : H₂ / H₁ ≤ x₁ := le_max_right _ _
    have hp := (div_le_iff₀ h₁).mp hx
    dsimp [Δ, F₁, F₂]
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < x₁ ^ 2)]
    have he : H₁ / x₁ * x₁ ^ 2 = x₁ * H₁ := by field_simp [hx₁.ne']
    rwa [he]
  have hcount (t : ℝ) (ht : 0 ≤ t) : (∑ ρ ∈ S, if r ρ ≤ t then m ρ else 0) ≤ D t := by
    rw [← Finset.sum_filter]
    apply spectrum_window_sum_le χ hχ τ ht
    intro z hz
    have hh := Finset.mem_filter.mp hz
    obtain ⟨h₃, h₄, hz₀⟩ := hS z hh.1
    exact ⟨h₃, h₄, hh.2, hz₀⟩
  have hcount_lt (t : ℝ) (ht : 0 ≤ t) : (∑ ρ ∈ S, if r ρ < t then m ρ else 0) ≤ D t := by
    apply le_trans _ (hcount t ht)
    apply Finset.sum_le_sum
    intro ρ _
    by_cases hρ : r ρ < t
    · simp [hρ, hρ.le]
    · rw [ite_eq_right hρ]
      split_ifs <;> first | exact hm ρ | exact le_rfl
  have hcount_R : (∑ ρ ∈ S, m ρ) ≤ D R := by
    calc
      _ = ∑ ρ ∈ S, if r ρ ≤ R then m ρ else 0 :=
        Finset.sum_congr rfl (fun ρ hρ => (ite_eq_left (hrR ρ hρ)).symm)
      _ ≤ _ := hcount R ((hx₁.trans_le hR).le)
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (D' t) t :=
    spectrum_density_deriv (by linarith)
  have hgD {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn D' (Icc a b) :=
    spectrum_density_cont (by linarith)
  have hdrops₁ : (∑ ρ ∈ S, m ρ * spectrum_drop F₁ x₀ x₁ (r ρ)) ≤
      D x₀ * F₁ x₀ - D x₁ * F₁ x₁ + ∫ t in x₀..x₁, D' t * F₁ t := by
    exact spectrum_segment_sum_le S m r (g := fun t => H₁ / t ^ 2) hx₀₁
      (fun t ht => spectrum_inv_deriv H₁ (hx₀.trans_le ht.1))
      (fun t ht => hD t (hx₀.le.trans ht.1)) (spectrum_div_pow_cont 2 hx₀) (hgD hx₀.le)
      (fun t _ => div_nonneg h₁.le (sq_nonneg t))
      (fun t ht => hcount_lt t (hx₀.le.trans ht.1))
  have hdrops₂ : (∑ ρ ∈ S, m ρ * spectrum_drop F₂ x₁ R (r ρ)) ≤
      D x₁ * F₂ x₁ - D R * F₂ R + ∫ t in x₁..R, D' t * F₂ t := by
    exact spectrum_segment_sum_le S m r (g := fun t => 2 * H₂ / t ^ 3) hR
      (fun t ht => spectrum_inv_sq_deriv H₂ (hx₁.trans_le ht.1))
      (fun t ht => hD t (hx₁.le.trans ht.1)) (spectrum_div_pow_cont 3 hx₁) (hgD hx₁.le)
      (fun t ht => div_nonneg (by positivity) (pow_nonneg (hx₁.le.trans ht.1) 3))
      (fun t ht => hcount_lt t (hx₁.le.trans ht.1))
  have hD₀ : D 0 = L + Real.log A + 13 := by simp [D, spectrum_majorant]
  have hbnd₀ := mul_le_mul_of_nonneg_right hcount_R (show 0 ≤ F₂ R by dsimp [F₂]; positivity)
  have hbndJ := mul_le_mul_of_nonneg_right (hcount x₁ hx₁.le) hΔ
  have henvelope (ρ : ℂ) (hρ : ρ ∈ S) :
      K (r ρ) ≤ F₂ R + spectrum_drop F₂ x₁ R (r ρ) +
        (if r ρ ≤ x₁ then Δ else 0) + spectrum_drop F₁ x₀ x₁ (r ρ) :=
    spectrum_envelope_decompose hx₀ hx₀₁ (hrR ρ hρ) (hr ρ) hmatch hK₀ hK₁ hK₂
  have hsplit :
      (∑ ρ ∈ S, m ρ * K (r ρ)) ≤
        (∑ ρ ∈ S, m ρ) * F₂ R + (∑ ρ ∈ S, m ρ * spectrum_drop F₂ x₁ R (r ρ)) +
          (∑ ρ ∈ S, if r ρ ≤ x₁ then m ρ else 0) * Δ +
          (∑ ρ ∈ S, m ρ * spectrum_drop F₁ x₀ x₁ (r ρ)) := by
    have hjump (z : ℂ) :
        m z * (if r z ≤ x₁ then Δ else 0) = (if r z ≤ x₁ then m z else 0) * Δ := by
      split_ifs <;> simp
    calc
      _ ≤ ∑ ρ ∈ S, m ρ * (F₂ R + spectrum_drop F₂ x₁ R (r ρ) +
        (if r ρ ≤ x₁ then Δ else 0) + spectrum_drop F₁ x₀ x₁ (r ρ)) :=
        Finset.sum_le_sum (fun ρ hρ => mul_le_mul_of_nonneg_left (henvelope ρ hρ) (hm ρ))
      _ = _ := by simp only [mul_add, hjump, Finset.sum_add_distrib, Finset.sum_mul]
  have hIBP :
      (∑ ρ ∈ S, m ρ * K (r ρ)) ≤
        D x₀ * H₀ + (∫ t in x₀..x₁, D' t * F₁ t) + ∫ t in x₁..R, D' t * F₂ t := by
    refine hsplit.trans ((add_le_add (add_le_add (add_le_add hbnd₀ hdrops₂) hbndJ) hdrops₁).trans_eq ?_)
    rw [hmatch]
    dsimp only [Δ]
    ring
  let C := 0.637 * (L + Real.log A) + 0.887 + 0.637 * Real.log (1 + x₁ / 4)
  have hfirst : D x₀ ≤ D 0 + C * x₀ := by
    have hc : ContinuousOn D' (uIcc 0 x₀) := by
      rw [uIcc_of_le hx₀.le]
      exact hgD le_rfl
    have hci : IntervalIntegrable (fun _ : ℝ => C) volume 0 x₀ := intervalIntegrable_const
    have hp : (∫ t in 0..x₀, D' t) = D x₀ - D 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [uIcc_of_le hx₀.le] at ht
        exact hD t ht.1) hc.intervalIntegrable
    have hbound (t : ℝ) (ht : t ∈ Icc 0 x₀) : D' t ≤ C := by
      have hl := Real.log_le_log (show 0 < 1 + t / 4 by linarith [ht.1])
        (show 1 + t / 4 ≤ 1 + x₁ / 4 by linarith [ht.2, hx₀₁])
      dsimp only [D', C]
      linarith only [spectrum_density_le (L := L) hA ht.1, hl]
    have hi := intervalIntegral.integral_mono_on hx₀.le hc.intervalIntegrable hci hbound
    rw [hp, intervalIntegral.integral_const] at hi
    simp only [smul_eq_mul, sub_zero, mul_comm x₀ C] at hi
    linarith
  have hmiddle : (∫ t in x₀..x₁, D' t * F₁ t) ≤ C * (H₁ * Real.log (x₁ / x₀)) :=
    spectrum_mid_integral_le (L := L) hA hx₀ hx₀₁ h₁.le
  have htail : (∫ t in x₁..R, D' t * F₂ t) ≤ (C + 0.637) * (H₂ / x₁) :=
    spectrum_tail_integral_le hL hA hx₁ hR h₂.le
  change (∑ ρ ∈ S, m ρ * K (r ρ)) ≤ _
  calc
    _ ≤ D x₀ * H₀ + (∫ t in x₀..x₁, D' t * F₁ t) + ∫ t in x₁..R, D' t * F₂ t := hIBP
    _ ≤ (D 0 + C * x₀) * H₀ + C * (H₁ * Real.log (x₁ / x₀)) + (C + 0.637) * (H₂ / x₁) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hfirst h₀.le) hmiddle) htail
    _ = _ := by rw [hD₀]; unfold spectrum_bound; dsimp only [C, A, L]; ring

/-- Critical-strip zeros of the primitive character, without discarding either sign. -/
def spectrum_zeros {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : Type :=
  {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0}

theorem spectrum_weighted_tsum_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) (K : ℝ → ℝ)
    {H₀ H₁ H₂ : ℝ} (h₀ : 0 < H₀) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hK : ∀ t ≥ 0, 0 ≤ K t)
    (hK₀ : ∀ t ≥ 0, K t ≤ H₀)
    (hK₁ : ∀ t > 0, K t ≤ H₁ / t)
    (hK₂ : ∀ t > 0, K t ≤ H₂ / t ^ 2) :
    let F := fun ρ : spectrum_zeros χ =>
      (analyticOrderNatAt χ.LFunction ρ.val : ℝ) * K |ρ.val.im - τ|
    Summable F ∧ (∑' ρ, F ρ) ≤ spectrum_bound (d : ℝ) τ H₀ H₁ H₂ := by
  classical
  intro F
  let e : spectrum_zeros χ ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  have hF (z : spectrum_zeros χ) : 0 ≤ F z :=
    mul_nonneg (Nat.cast_nonneg _) (hK _ (abs_nonneg _))
  have hfinite (S : Finset (spectrum_zeros χ)) :
      ∑ z ∈ S, F z ≤ spectrum_bound (d : ℝ) τ H₀ H₁ H₂ := by
    have he (z : ℂ) (hz : z ∈ S.map e) : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
      exact w.property
    have hb := spectrum_weighted_sum_le χ hχ τ (S.map e) he K h₀ h₁ h₂ hK₀ hK₁ hK₂
    rw [Finset.sum_map] at hb
    refine le_trans (le_of_eq ?_) hb
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  exact ⟨summable_of_sum_le hF hfinite, Real.tsum_le_of_sum_le hF hfinite⟩

theorem spectrum_log_window_tsum_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (τ : ℝ) (K : ℝ → ℝ) {u v l r : ℝ}
    (hu : 0 < u) (huv : u < v) (hl : 0 < l) (hr : 0 < r)
    (hK : ∀ t ≥ 0, 0 ≤ K t)
    (hK₀ : ∀ t ≥ 0, K t ≤ Real.log (v / u))
    (hK₁ : ∀ t > 0, K t ≤ (2 / u) / t)
    (hK₂ : ∀ t > 0, K t ≤ ((2 / l + 2 / r) / u + 5 / u ^ 2) / t ^ 2) :
    let F := fun ρ : spectrum_zeros χ =>
      (analyticOrderNatAt χ.LFunction ρ.val : ℝ) * K |ρ.val.im - τ|
    Summable F ∧ (∑' ρ, F ρ) ≤
      spectrum_bound (d : ℝ) τ (Real.log (v / u)) (2 / u) ((2 / l + 2 / r) / u + 5 / u ^ 2) :=
  spectrum_weighted_tsum_le χ hχ τ K (Real.log_pos ((one_lt_div hu).mpr huv))
    (by positivity) (by positivity) hK hK₀ hK₁ hK₂

end

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

namespace SmoothingLimit

def smoothlimit_laplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))

private theorem smoothlimit_compact {f : ℝ → ℂ} {a b : ℝ}
    (h : tsupport f ⊆ Icc a b) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure h

private theorem smoothlimit_weight_integrable {f : ℝ → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (z : ℂ) :
    Integrable (fun x : ℝ => f x * Complex.exp (z * (x : ℂ))) := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact hfc.mono (fun x hx => fun h => hx (by simp [h]))

private def smoothlimit_radius (a : ℝ) (n : ℕ) : ℝ :=
  (a / 2) * (1 / ((n : ℝ) + 1))

private theorem smoothlimit_radius_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    smoothlimit_radius a n ≤ a / 2 := by
  unfold smoothlimit_radius
  have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (show 0 ≤ a / 2 by positivity)

private def smoothlimit_bump (a : ℝ) (ha : 0 < a) (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := smoothlimit_radius a n / 2
  rOut := smoothlimit_radius a n
  rIn_pos := by unfold smoothlimit_radius; positivity
  rIn_lt_rOut := half_lt_self (by unfold smoothlimit_radius; positivity)

private theorem smoothlimit_radius_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => (smoothlimit_bump a ha n).rOut) atTop (𝓝 0) := by
  simpa [smoothlimit_bump, smoothlimit_radius] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a / 2)

def smoothlimit_mollify (a : ℝ) (ha : 0 < a) (n : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  ((smoothlimit_bump a ha n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

theorem smoothlimit_mollify_smooth {a : ℝ} (ha : 0 < a) (n : ℕ) {f : ℝ → ℂ}
    (hf : Continuous f) : ContDiff ℝ ∞ (smoothlimit_mollify a ha n f) := by
  let B := smoothlimit_bump a ha n
  exact B.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) B.contDiff_normed hf.locallyIntegrable

theorem smoothlimit_mollify_support {a b : ℝ} (ha : 0 < a) (n : ℕ) {f : ℝ → ℂ}
    (hf : tsupport f ⊆ Icc a b) : tsupport (smoothlimit_mollify a ha n f) ⊆ Icc (a / 2) (b + a / 2) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra h
  apply hx
  change (∫ t : ℝ, (smoothlimit_bump a ha n).normed volume t • f (x - t)) = 0
  have hzero (t : ℝ) : (smoothlimit_bump a ha n).normed volume t • f (x - t) = 0 := by
    by_cases ht : t ∈ support ((smoothlimit_bump a ha n).normed volume)
    · rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have ht' := abs_le.mp (ht.le.trans (smoothlimit_radius_le ha n))
      have hz : f (x - t) = 0 := by
        by_contra hz
        have hxt := hf (subset_closure (show x - t ∈ support f from hz))
        exact h ⟨by linarith [hxt.1, ht'.1], by linarith [hxt.2, ht'.2]⟩
      rw [hz, smul_zero]
    · have hz : (smoothlimit_bump a ha n).normed volume t = 0 := not_not.mp ht
      rw [hz, zero_smul]
  simp [hzero]

theorem smoothlimit_mollify_tendsto {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : Continuous f) (x : ℝ) :
    Tendsto (fun n => smoothlimit_mollify a ha n f x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (smoothlimit_radius_tendsto a ha) hf x

def smoothlimit_multiplier (a : ℝ) (ha : 0 < a) (n : ℕ) (z : ℂ) : ℂ :=
  smoothlimit_laplace (fun t => ((smoothlimit_bump a ha n).normed volume t : ℂ)) z

theorem smoothlimit_laplace_mollify {a b : ℝ} (ha : 0 < a) (n : ℕ)
    {f : ℝ → ℂ} (hf : Continuous f) (hs : tsupport f ⊆ Icc a b) (z : ℂ) :
    smoothlimit_laplace (smoothlimit_mollify a ha n f) z =
      smoothlimit_multiplier a ha n z * smoothlimit_laplace f z := by
  let B := smoothlimit_bump a ha n
  let k : ℝ → ℂ := fun t => (B.normed volume t : ℂ)
  have hkc : HasCompactSupport k :=
    (B.hasCompactSupport_normed (μ := volume)).mono (fun x hx => fun h => hx (by simp [k, h]))
  have hk : Continuous k := Complex.continuous_ofReal.comp B.continuous_normed
  let F : ℝ → ℂ := fun t => f t * Complex.exp (z * (t : ℂ))
  let K : ℝ → ℂ := fun t => k t * Complex.exp (z * (t : ℂ))
  calc
    _ = ∫ x : ℝ, (K ⋆[ContinuousLinearMap.mul ℝ ℂ] F) x := by
      apply integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (∫ t : ℝ, B.normed volume t • f (x - t)) * Complex.exp (z * (x : ℂ)) =
        (∫ t : ℝ, K t * F (x - t))
      rw [← integral_mul_const]
      apply integral_congr_ae (Eventually.of_forall fun t => ?_)
      have hzt : z * (x : ℂ) = z * (t : ℂ) + z * ((x - t : ℝ) : ℂ) := by push_cast; ring
      rw [hzt, Complex.exp_add, Complex.real_smul]
      change k t * f (x - t) * (Complex.exp (z * (t : ℂ)) *
        Complex.exp (z * ((x - t : ℝ) : ℂ))) = K t * F (x - t)
      dsimp only [K, F]
      ring
    _ = _ := integral_convolution (ContinuousLinearMap.mul ℝ ℂ)
      (smoothlimit_weight_integrable hk hkc z)
      (smoothlimit_weight_integrable hf (smoothlimit_compact hs) z)

theorem smoothlimit_multiplier_tendsto {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Tendsto (fun n => smoothlimit_multiplier a ha n z) atTop (𝓝 1) := by
  let f : ℝ → ℂ := fun t => Complex.exp (z * ((-t : ℝ) : ℂ))
  have h := smoothlimit_mollify_tendsto ha (f := f) (by unfold f; fun_prop) 0
  have he (n : ℕ) : smoothlimit_mollify a ha n f 0 = smoothlimit_multiplier a ha n z := by
    apply integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [f, Complex.real_smul]
  simpa only [he, f, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using h

private theorem smoothlimit_laplace_norm_le {f : ℝ → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {z : ℂ} {M : ℝ} (hM : ∀ x ∈ support f, z.re * x ≤ M) :
    ‖smoothlimit_laplace f z‖ ≤ Real.exp M * ∫ x : ℝ, ‖f x‖ := by
  calc
    _ ≤ ∫ x : ℝ, ‖f x * Complex.exp (z * (x : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, Real.exp M * ‖f x‖ := by
      apply integral_mono (smoothlimit_weight_integrable hf hfc z).norm
        ((hf.integrable_of_hasCompactSupport hfc).norm.const_mul _)
      intro x
      change ‖f x * Complex.exp (z * (x : ℂ))‖ ≤ Real.exp M * ‖f x‖
      by_cases hx : x ∈ support f
      · rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, mul_comm (Real.exp M)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM x hx)) (norm_nonneg _)
      · have hz : f x = 0 := not_not.mp hx
        simp [hz]
    _ = _ := integral_const_mul _ _

theorem smoothlimit_multiplier_norm_le {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ℂ) :
    ‖smoothlimit_multiplier a ha n z‖ ≤ Real.exp (|z.re| * (a / 2)) := by
  let B := smoothlimit_bump a ha n
  let k : ℝ → ℂ := fun t => (B.normed volume t : ℂ)
  have hkc : HasCompactSupport k :=
    (B.hasCompactSupport_normed (μ := volume)).mono (fun x hx => fun h => hx (by simp [k, h]))
  have hk : Continuous k := Complex.continuous_ofReal.comp B.continuous_normed
  have hM (t : ℝ) (ht : t ∈ support k) : z.re * t ≤ |z.re| * (a / 2) := by
    have ht' : t ∈ support (B.normed volume) := fun h => ht (by simp [k, h])
    rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at ht'
    calc
      _ ≤ |z.re * t| := le_abs_self _
      _ = |z.re| * |t| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht'.le.trans (smoothlimit_radius_le ha n)) (abs_nonneg _)
  have hi : (∫ t : ℝ, ‖k t‖) = 1 := by
    simpa only [k, Complex.norm_real, Real.norm_of_nonneg (B.nonneg_normed _)] using
      B.integral_normed (μ := volume)
  change ‖smoothlimit_laplace k z‖ ≤ _
  simpa only [hi, mul_one] using smoothlimit_laplace_norm_le hk hkc hM

def smoothlimit_primeSum (c : ℕ → ℂ) (f : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, c n * f (Real.log (n : ℝ))

private theorem smoothlimit_primeSum_finite (c : ℕ → ℂ) {f : ℝ → ℂ} {b : ℝ}
    (hs : tsupport f ⊆ Iic b) :
    smoothlimit_primeSum c f = ∑ n ∈ Finset.range (⌊Real.exp b⌋₊ + 1),
      c n * f (Real.log (n : ℝ)) := by
  apply tsum_eq_sum
  intro n hn
  have hn₀ : n ≠ 0 := by
    intro he
    subst n
    exact hn (Finset.mem_range.mpr (Nat.succ_pos _))
  have hz : f (Real.log (n : ℝ)) = 0 := by
    by_contra hz
    have hlog := hs (subset_closure (show Real.log (n : ℝ) ∈ support f from hz))
    have hn₁ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀
    have hle := (Real.log_le_iff_le_exp hn₁).1 hlog
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)))
  rw [hz, mul_zero]

private theorem smoothlimit_split {f : ℝ → ℂ} {a b : ℝ} (hs : tsupport f ⊆ Icc a b)
    {g : ℂ → ℝ} (hg : g 0 = 0) : tsupport (fun x => g (f x)) ⊆ Icc a b := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  exact hs (subset_closure (show x ∈ support f from fun he => hx (by simp [he, hg])))

private theorem smoothlimit_split_value (z : ℂ) : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
  rw [mul_comm Complex.I, Complex.re_add_im]

private theorem smoothlimit_laplace_split {f : ℝ → ℂ} (hf : Continuous f)
    {a b : ℝ} (hs : tsupport f ⊆ Icc a b) (z : ℂ) :
    smoothlimit_laplace f z = smoothlimit_laplace (fun x => ((f x).re : ℂ)) z +
      Complex.I * smoothlimit_laplace (fun x => ((f x).im : ℂ)) z := by
  let F : ℝ → ℂ := fun x => ((f x).re : ℂ)
  let G : ℝ → ℂ := fun x => ((f x).im : ℂ)
  have hFc : HasCompactSupport F :=
    (smoothlimit_compact hs).mono (fun x hx => fun he => hx (by simp [F, he]))
  have hGc : HasCompactSupport G :=
    (smoothlimit_compact hs).mono (fun x hx => fun he => hx (by simp [G, he]))
  have hF : Integrable (fun x : ℝ => F x * Complex.exp (z * (x : ℂ))) :=
    smoothlimit_weight_integrable (by unfold F; fun_prop) hFc z
  have hG : Integrable (fun x : ℝ => G x * Complex.exp (z * (x : ℂ))) :=
    smoothlimit_weight_integrable (by unfold G; fun_prop) hGc z
  unfold smoothlimit_laplace
  calc
    _ = ∫ x : ℝ, F x * Complex.exp (z * (x : ℂ)) +
        Complex.I * (G x * Complex.exp (z * (x : ℂ))) := by
      apply integral_congr_ae (Eventually.of_forall fun x => ?_)
      have he : f x = F x + Complex.I * G x := smoothlimit_split_value _
      change f x * _ = _
      calc
        _ = (F x + Complex.I * G x) * Complex.exp (z * (x : ℂ)) :=
          congrArg (fun w => w * Complex.exp (z * (x : ℂ))) he
        _ = _ := by ring
    _ = _ := by rw [integral_add hF (hG.const_mul _), integral_const_mul]

private theorem smoothlimit_primeSum_split (c : ℕ → ℂ) {f : ℝ → ℂ}
    {a b : ℝ} (hs : tsupport f ⊆ Icc a b) :
    smoothlimit_primeSum c f = smoothlimit_primeSum c (fun x => ((f x).re : ℂ)) +
      Complex.I * smoothlimit_primeSum c (fun x => ((f x).im : ℂ)) := by
  let F : ℝ → ℂ := fun x => ((f x).re : ℂ)
  let G : ℝ → ℂ := fun x => ((f x).im : ℂ)
  have hF : tsupport F ⊆ Iic b := by
    apply closure_minimal _ isClosed_Iic
    exact (fun _ hx => (hs (subset_closure (fun he => hx (by simp [F, he])))).2)
  have hG : tsupport G ⊆ Iic b := by
    apply closure_minimal _ isClosed_Iic
    exact (fun _ hx => (hs (subset_closure (fun he => hx (by simp [G, he])))).2)
  change smoothlimit_primeSum c f = smoothlimit_primeSum c F + Complex.I * smoothlimit_primeSum c G
  rw [smoothlimit_primeSum_finite c (hs.trans Icc_subset_Iic_self),
    smoothlimit_primeSum_finite c hF, smoothlimit_primeSum_finite c hG,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have he : f (Real.log (n : ℝ)) = F (Real.log (n : ℝ)) + Complex.I * G (Real.log (n : ℝ)) :=
    smoothlimit_split_value _
  rw [he]
  ring

def smoothlimit_rhs {Z : Type*} (p : ℂ) (t : ℕ → ℂ) (z m : Z → ℂ) (f : ℝ → ℂ) : ℂ :=
  p * smoothlimit_laplace f 1 - (∑' i, smoothlimit_laplace f (t i)) -
    ∑' i, m i * smoothlimit_laplace f (z i)

def smoothlimit_real_formula {Z : Type*} (c : ℕ → ℂ) (p : ℂ) (t : ℕ → ℂ) (z m : Z → ℂ) : Prop :=
  ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ {a b : ℝ}, 0 < a → tsupport f ⊆ Icc a b →
    let g : ℝ → ℂ := fun x => (f x : ℂ)
    smoothlimit_primeSum c g = smoothlimit_rhs p t z m g ∧
      Summable (fun i => smoothlimit_laplace g (t i)) ∧
      Summable (fun i => m i * smoothlimit_laplace g (z i))

private theorem smoothlimit_sum_split {Z : Type*} {u v w : Z → ℂ}
    (hu : Summable u) (hv : Summable v) (hw : ∀ i, w i = u i + Complex.I * v i) :
    (∑' i, w i) = (∑' i, u i) + Complex.I * ∑' i, v i := by
  simp_rw [hw]
  rw [hu.tsum_add (hv.mul_left _), hv.tsum_mul_left]

theorem smoothlimit_complex_formula {Z : Type*} {c : ℕ → ℂ} {p : ℂ} {t : ℕ → ℂ}
    {z m : Z → ℂ} (hreal : smoothlimit_real_formula c p t z m)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b) :
    smoothlimit_primeSum c f = smoothlimit_rhs p t z m f := by
  let r : ℝ → ℝ := fun x => (f x).re
  let i : ℝ → ℝ := fun x => (f x).im
  obtain ⟨hr, hrt, hrz⟩ := hreal r (Complex.reCLM.contDiff.comp hf) ha (smoothlimit_split hs Complex.zero_re)
  obtain ⟨hi, hit, hiz⟩ := hreal i (Complex.imCLM.contDiff.comp hf) ha (smoothlimit_split hs Complex.zero_im)
  have htr := smoothlimit_sum_split hrt hit (fun j => smoothlimit_laplace_split hf.continuous hs (t j))
  have hzr := smoothlimit_sum_split (w := fun j => m j * smoothlimit_laplace f (z j)) hrz hiz (fun j => by
    rw [smoothlimit_laplace_split hf.continuous hs (z j)]
    dsimp only [r, i]
    ring)
  rw [smoothlimit_primeSum_split c hs]
  change smoothlimit_primeSum c (fun x => (r x : ℂ)) +
    Complex.I * smoothlimit_primeSum c (fun x => (i x : ℂ)) = _
  rw [hr, hi]
  unfold smoothlimit_rhs
  rw [htr, hzr, smoothlimit_laplace_split hf.continuous hs 1]
  dsimp only [r, i]
  ring

private theorem smoothlimit_primeSum_tendsto (c : ℕ → ℂ) {f : ℝ → ℂ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b) :
    Tendsto (fun n => smoothlimit_primeSum c (smoothlimit_mollify a ha n f)) atTop
      (𝓝 (smoothlimit_primeSum c f)) := by
  have hsm (n : ℕ) : tsupport (smoothlimit_mollify a ha n f) ⊆ Iic (b + a / 2) :=
    (smoothlimit_mollify_support ha n hs).trans Icc_subset_Iic_self
  have hsf : tsupport f ⊆ Iic (b + a / 2) :=
    fun x hx => (hs hx).2.trans (by linarith)
  simp_rw [smoothlimit_primeSum_finite c (hsm _), smoothlimit_primeSum_finite c hsf]
  exact tendsto_finsetSum _ (fun j _ => (smoothlimit_mollify_tendsto ha hf (Real.log (j : ℝ))).const_mul (c j))

private theorem smoothlimit_laplace_tendsto {f : ℝ → ℂ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b) (z : ℂ) :
    Tendsto (fun n => smoothlimit_laplace (smoothlimit_mollify a ha n f) z) atTop
      (𝓝 (smoothlimit_laplace f z)) := by
  simp_rw [smoothlimit_laplace_mollify ha _ hf hs]
  simpa using (smoothlimit_multiplier_tendsto ha z).mul_const (smoothlimit_laplace f z)

private theorem smoothlimit_trivial_norm_le {f : ℝ → ℂ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b) (n j : ℕ) {z : ℂ}
    (hz : z.re ≤ -(2 * (j : ℝ))) :
    ‖smoothlimit_laplace (smoothlimit_mollify a ha n f) z‖ ≤
      (∫ x : ℝ, ‖f x‖) * (Real.exp (-a)) ^ j := by
  let J : ℝ := ∫ x : ℝ, ‖f x‖
  have hz₀ : z.re ≤ 0 := hz.trans (neg_nonpos.mpr (by positivity))
  have hm : ‖smoothlimit_multiplier a ha n z‖ ≤ Real.exp (-z.re * (a / 2)) := by
    simpa only [abs_of_nonpos hz₀] using smoothlimit_multiplier_norm_le ha n z
  have hL : ‖smoothlimit_laplace f z‖ ≤ Real.exp (z.re * a) * J :=
    smoothlimit_laplace_norm_le hf (smoothlimit_compact hs) fun x hx =>
      mul_le_mul_of_nonpos_left (hs (subset_closure hx)).1 hz₀
  rw [smoothlimit_laplace_mollify ha n hf hs, norm_mul]
  calc
    _ ≤ Real.exp (-z.re * (a / 2)) * (Real.exp (z.re * a) * J) :=
      mul_le_mul hm hL (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (z.re * (a / 2)) * J := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-a * (j : ℝ)) * J :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        calc
          z.re * (a / 2) ≤ -(2 * (j : ℝ)) * (a / 2) :=
            mul_le_mul_of_nonneg_right hz (by positivity)
          _ = _ := by ring)) (integral_nonneg fun _ => norm_nonneg _)
    _ = _ := by rw [mul_comm, mul_comm (-a), Real.exp_nat_mul]

theorem smoothlimit_formula_of_summable {Z : Type*} {c : ℕ → ℂ} {p : ℂ} {t : ℕ → ℂ}
    {z m : Z → ℂ} (hreal : smoothlimit_real_formula c p t z m)
    (ht : ∀ j, (t j).re ≤ -(2 * (j : ℝ)))
    (hz : ∀ j, m j ≠ 0 → (z j).re = 1 / 2)
    {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hs : tsupport f ⊆ Icc a b)
    (habs : Summable (fun j => ‖m j * smoothlimit_laplace f (z j)‖)) :
    smoothlimit_primeSum c f = smoothlimit_rhs p t z m f := by
  have hT : Tendsto (fun n => ∑' j, smoothlimit_laplace (smoothlimit_mollify a ha n f) (t j))
      atTop (𝓝 (∑' j, smoothlimit_laplace f (t j))) :=
    tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (Real.exp_nonneg (-a)) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))).mul_left
        (∫ x : ℝ, ‖f x‖))
      (fun j => smoothlimit_laplace_tendsto hf ha hs (t j))
      (Eventually.of_forall fun n j => smoothlimit_trivial_norm_le hf ha hs n j (ht j))
  have hZ : Tendsto (fun n => ∑' j, m j * smoothlimit_laplace (smoothlimit_mollify a ha n f) (z j))
      atTop (𝓝 (∑' j, m j * smoothlimit_laplace f (z j))) := by
    apply tendsto_tsum_of_dominated_convergence (habs.mul_left (Real.exp ((1 / 2) * (a / 2))))
    · exact fun j => (smoothlimit_laplace_tendsto hf ha hs (z j)).const_mul (m j)
    · apply Eventually.of_forall
      intro n j
      by_cases hj : m j = 0
      · simp [hj]
      · have hm := smoothlimit_multiplier_norm_le ha n (z j)
        rw [hz j hj, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
        rw [smoothlimit_laplace_mollify ha n hf hs, ← mul_left_comm, norm_mul]
        exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  have hlhs := smoothlimit_primeSum_tendsto c hf ha hs
  have hrhs : Tendsto (fun n => smoothlimit_rhs p t z m (smoothlimit_mollify a ha n f)) atTop
      (𝓝 (smoothlimit_rhs p t z m f)) :=
    (((smoothlimit_laplace_tendsto hf ha hs 1).const_mul p).sub hT).sub hZ
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n =>
    (smoothlimit_complex_formula hreal (smoothlimit_mollify_smooth ha n hf) (half_pos ha)
      (smoothlimit_mollify_support ha n hs)).symm)

def smoothlimit_ramp (u A B v x : ℝ) : ℝ :=
  max 0 (min 1 ((x - u) / (A - u))) * max 0 (min 1 ((v - x) / (v - B))) / max u x

def smoothlimit_window (u A B v τ x : ℝ) : ℂ :=
  (smoothlimit_ramp u A B v x : ℂ) *
    Complex.exp (-((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ))

private theorem smoothlimit_ramp_continuous {u : ℝ} (hu : 0 < u) (A B v : ℝ) :
    Continuous (smoothlimit_ramp u A B v) := by
  unfold smoothlimit_ramp
  exact (show Continuous (fun x => max 0 (min 1 ((x - u) / (A - u))) *
    max 0 (min 1 ((v - x) / (v - B)))) by fun_prop).div (by fun_prop)
    (fun x => ne_of_gt (hu.trans_le (le_max_left u x)))

theorem smoothlimit_window_continuous {u : ℝ} (hu : 0 < u) (A B v τ : ℝ) :
    Continuous (smoothlimit_window u A B v τ) := by
  have h := smoothlimit_ramp_continuous hu A B v
  unfold smoothlimit_window
  fun_prop

private theorem smoothlimit_ramp_zero_left {u A B v x : ℝ} (huA : u < A) (hx : x ≤ u) :
    smoothlimit_ramp u A B v x = 0 := by
  have h : (x - u) / (A - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)
  simp [smoothlimit_ramp, max_eq_left ((min_le_right _ _).trans h)]

private theorem smoothlimit_ramp_zero_right {u A B v x : ℝ} (hBv : B < v) (hx : v ≤ x) :
    smoothlimit_ramp u A B v x = 0 := by
  have h : (v - x) / (v - B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)
  simp [smoothlimit_ramp, max_eq_left ((min_le_right _ _).trans h)]

theorem smoothlimit_window_support {u A B v τ : ℝ} (huA : u < A) (hBv : B < v) :
    tsupport (smoothlimit_window u A B v τ) ⊆ Icc u v := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  refine ⟨le_of_not_gt (fun h => hx ?_), le_of_not_gt (fun h => hx ?_)⟩
  · simp [smoothlimit_window, smoothlimit_ramp_zero_left huA h.le]
  · simp [smoothlimit_window, smoothlimit_ramp_zero_right hBv h.le]

private theorem smoothlimit_ramp_left {u A B v x : ℝ} (hu : 0 < u) (huA : u < A)
    (hAB : A ≤ B) (hBv : B < v) (hx : x ∈ Icc u A) :
    smoothlimit_ramp u A B v x = (A - u)⁻¹ + (-(u / (A - u))) / x := by
  have h₁ : 0 ≤ (x - u) / (A - u) := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr huA).le
  have h₂ : (x - u) / (A - u) ≤ 1 := (div_le_one (sub_pos.mpr huA)).mpr (sub_le_sub_right hx.2 u)
  have h₃ : 1 ≤ (v - x) / (v - B) := (le_div_iff₀ (sub_pos.mpr hBv)).mpr (by linarith [hx.2])
  rw [smoothlimit_ramp, min_eq_right h₂, max_eq_right h₁, min_eq_left h₃,
    max_eq_right zero_le_one, mul_one, max_eq_right hx.1]
  field_simp [(sub_pos.mpr huA).ne', (hu.trans_le hx.1).ne']
  <;> ring

private theorem smoothlimit_ramp_middle {u A B v x : ℝ} (huA : u < A)
    (hBv : B < v) (hx : x ∈ Icc A B) :
    smoothlimit_ramp u A B v x = 0 + 1 / x := by
  have h₁ : 1 ≤ (x - u) / (A - u) := (le_div_iff₀ (sub_pos.mpr huA)).mpr (by linarith [hx.1])
  have h₂ : 1 ≤ (v - x) / (v - B) := (le_div_iff₀ (sub_pos.mpr hBv)).mpr (by linarith [hx.2])
  simp [smoothlimit_ramp, min_eq_left h₁, min_eq_left h₂, max_eq_right (huA.le.trans hx.1)]

private theorem smoothlimit_ramp_right {u A B v x : ℝ} (hu : 0 < u) (huA : u < A)
    (hAB : A ≤ B) (hBv : B < v) (hx : x ∈ Icc B v) :
    smoothlimit_ramp u A B v x = -((v - B)⁻¹) + (v / (v - B)) / x := by
  have h₁ : 1 ≤ (x - u) / (A - u) := (le_div_iff₀ (sub_pos.mpr huA)).mpr (by linarith [hx.1])
  have h₂ : 0 ≤ (v - x) / (v - B) := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hBv).le
  have h₃ : (v - x) / (v - B) ≤ 1 := (div_le_one (sub_pos.mpr hBv)).mpr (by linarith [hx.1])
  have hux : u ≤ x := huA.le.trans (hAB.trans hx.1)
  rw [smoothlimit_ramp, min_eq_left h₁, max_eq_right zero_le_one, min_eq_right h₃,
    max_eq_right h₂, one_mul, max_eq_right hux]
  field_simp [(sub_pos.mpr hBv).ne', (hu.trans_le hux).ne']
  <;> ring

private def smoothlimit_wave (ξ x : ℝ) : ℂ := Complex.exp ((ξ : ℂ) * Complex.I * (x : ℂ))

private theorem smoothlimit_wave_norm (ξ x : ℝ) : ‖smoothlimit_wave ξ x‖ = 1 := by
  rw [smoothlimit_wave, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem smoothlimit_wave_deriv (ξ x : ℝ) :
    HasDerivAt (smoothlimit_wave ξ) (((ξ : ℂ) * Complex.I) * smoothlimit_wave ξ x) x := by
  unfold smoothlimit_wave
  let k : ℂ := (ξ : ℂ) * Complex.I
  simpa only [smoothlimit_wave, k, Function.comp_apply, mul_comm (Complex.exp _)] using
    ((Complex.hasDerivAt_exp (k * (x : ℂ))).comp (x : ℂ)
      (hasDerivAt_const_mul k)).comp_ofReal

private theorem smoothlimit_interval_integrable {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable g volume a b :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

private theorem smoothlimit_wave_ibp {a b ξ : ℝ} (hab : a ≤ b) {g d : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (d x) x)
    (hc : ContinuousOn d (Icc a b)) :
    ((ξ : ℂ) * Complex.I) * (∫ x in a..b, (g x : ℂ) * smoothlimit_wave ξ x) =
      (g b : ℂ) * smoothlimit_wave ξ b - (g a : ℂ) * smoothlimit_wave ξ a -
      ∫ x in a..b, (d x : ℂ) * smoothlimit_wave ξ x := by
  let k : ℂ := (ξ : ℂ) * Complex.I
  have hw : Continuous (smoothlimit_wave ξ) := by unfold smoothlimit_wave; fun_prop
  have hgc : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hG : ContinuousOn (fun x => (g x : ℂ) * smoothlimit_wave ξ x) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hgc).mul hw.continuousOn
  have hD : ContinuousOn (fun x => (d x : ℂ) * smoothlimit_wave ξ x) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hc).mul hw.continuousOn
  have hKG : ContinuousOn (fun x => k * ((g x : ℂ) * smoothlimit_wave ξ x)) (Icc a b) :=
    continuousOn_const.mul hG
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := fun x => (g x : ℂ) * smoothlimit_wave ξ x)
    (f' := fun x => (d x : ℂ) * smoothlimit_wave ξ x + k * ((g x : ℂ) * smoothlimit_wave ξ x))
    (fun x hx => by
      rw [uIcc_of_le hab] at hx
      convert ((hg x hx).ofReal_comp.mul (smoothlimit_wave_deriv ξ x)) using 1
      dsimp only [k]
      ring)
    (smoothlimit_interval_integrable hab (hD.add hKG))
  rw [intervalIntegral.integral_add (smoothlimit_interval_integrable hab hD)
    (smoothlimit_interval_integrable hab hKG),
    intervalIntegral.integral_const_mul] at hInt
  exact eq_sub_of_add_eq (by simpa only [add_comm] using hInt)

private theorem smoothlimit_wave_integral_norm {a b ξ : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ‖∫ x in a..b, (g x : ℂ) * smoothlimit_wave ξ x‖ ≤ ∫ x in a..b, |g x| := by
  simpa only [norm_mul, smoothlimit_wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := fun x => (g x : ℂ) * smoothlimit_wave ξ x) hab

private def smoothlimit_piece (k q x : ℝ) : ℝ := k + q / x

private def smoothlimit_piece_d (q x : ℝ) : ℝ := -q / x ^ 2

private def smoothlimit_piece_dd (q x : ℝ) : ℝ := 2 * q / x ^ 3

private theorem smoothlimit_piece_deriv (k q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (smoothlimit_piece k q) (smoothlimit_piece_d q x) x := by
  convert (hasDerivAt_inv hx.ne').const_mul q |>.const_add k using 1
  · ext y
    simp [smoothlimit_piece, div_eq_mul_inv]
  · simp [smoothlimit_piece_d, div_eq_mul_inv]

private theorem smoothlimit_piece_d_deriv (q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (smoothlimit_piece_d q) (smoothlimit_piece_dd q x) x := by
  convert (hasDerivAt_const x (-q)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx.ne') using 1
  · ext y
    rfl
  · simp [smoothlimit_piece_dd]
    field_simp [hx.ne'] <;> ring

private theorem smoothlimit_integral_abs_of_sign {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (h : (∀ x ∈ Icc a b, 0 ≤ f x) ∨ (∀ x ∈ Icc a b, f x ≤ 0)) :
    (∫ x in a..b, |f x|) = |∫ x in a..b, f x| := by
  rcases h with hpos | hneg
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab hpos)]
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonneg (hpos x (uIcc_of_le hab ▸ hx)))
  · have hn : 0 ≤ ∫ x in a..b, -f x :=
      intervalIntegral.integral_nonneg hab (fun x hx => neg_nonneg.mpr (hneg x hx))
    rw [intervalIntegral.integral_neg, neg_nonneg] at hn
    rw [abs_of_nonpos hn, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonpos (hneg x (uIcc_of_le hab ▸ hx)))

private theorem smoothlimit_piece_variation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k q : ℝ) :
    (∫ x in a..b, |smoothlimit_piece_d q x|) =
      |smoothlimit_piece k q b - smoothlimit_piece k q a| := by
  have hd (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (smoothlimit_piece k q) (smoothlimit_piece_d q x) x :=
    smoothlimit_piece_deriv k q (ha.trans_le ((uIcc_of_le hab ▸ hx).1))
  have hcd : ContinuousOn (smoothlimit_piece_d q) (uIcc a b) := by
    unfold smoothlimit_piece_d
    exact continuousOn_const.div (continuous_pow 2).continuousOn
      (fun x hx => show x ^ 2 ≠ 0 from pow_ne_zero 2 (ha.trans_le ((uIcc_of_le hab ▸ hx).1)).ne')
  rw [smoothlimit_integral_abs_of_sign hab, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcd.intervalIntegrable]
  rcases le_or_gt q 0 with hq | hq
  · exact Or.inl (fun x _ => div_nonneg (neg_nonneg.mpr hq) (sq_nonneg x))
  · exact Or.inr (fun x _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (sq_nonneg x))

private theorem smoothlimit_piece_d_bound {a b ξ : ℝ} (ha : 0 < a) (hab : a ≤ b) (q : ℝ) :
    |ξ| * ‖∫ x in a..b, (smoothlimit_piece_d q x : ℂ) * smoothlimit_wave ξ x‖ ≤
      2 * (|q| / a ^ 2) := by
  let d := smoothlimit_piece_d q
  let e := smoothlimit_piece_dd q
  have hbd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt d (e x) x :=
    smoothlimit_piece_d_deriv q (ha.trans_le hx.1)
  have hce : ContinuousOn e (Icc a b) := by
    unfold e smoothlimit_piece_dd
    exact continuousOn_const.div (continuous_pow 3).continuousOn
      (fun x hx => show x ^ 3 ≠ 0 from pow_ne_zero 3 (ha.trans_le hx.1).ne')
  have hInt : (∫ x in a..b, |e x|) = |d b - d a| := by
    rw [smoothlimit_integral_abs_of_sign hab, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hbd x (uIcc_of_le hab ▸ hx)) (smoothlimit_interval_integrable hab hce)]
    rcases le_or_gt 0 q with hq | hq
    · exact Or.inl (fun x hx => div_nonneg (by positivity) (pow_nonneg (ha.le.trans hx.1) _))
    · exact Or.inr (fun x hx => div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hq.le) (pow_nonneg (ha.le.trans hx.1) _))
  have hb : 0 < b := ha.trans_le hab
  have hneg : 0 ≤ a⁻¹ ^ 2 - b⁻¹ ^ 2 := sub_nonneg.mpr
    (pow_le_pow_left₀ (inv_nonneg.mpr hb.le) (inv_anti₀ ha hab) 2)
  have he : |d b - d a| = |q| / a ^ 2 - |q| / b ^ 2 := by
    have heq : d b - d a = q * (a⁻¹ ^ 2 - b⁻¹ ^ 2) := by
      simp only [d, smoothlimit_piece_d, div_eq_mul_inv, inv_pow]
      ring
    rw [heq, abs_mul, abs_of_nonneg hneg]
    simp [div_eq_mul_inv, inv_pow, mul_sub]
  have hmul : ‖(ξ : ℂ) * Complex.I‖ = |ξ| := by simp [Real.norm_eq_abs]
  calc
    _ = ‖((ξ : ℂ) * Complex.I) * (∫ x in a..b, (d x : ℂ) * smoothlimit_wave ξ x)‖ := by rw [norm_mul, hmul]
    _ = ‖(d b : ℂ) * smoothlimit_wave ξ b - (d a : ℂ) * smoothlimit_wave ξ a -
        ∫ x in a..b, (e x : ℂ) * smoothlimit_wave ξ x‖ := by rw [smoothlimit_wave_ibp hab hbd hce]
    _ ≤ (|d b| + |d a|) + (∫ x in a..b, |e x|) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (smoothlimit_wave_integral_norm hab e))
      simpa only [norm_mul, smoothlimit_wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] using
        norm_sub_le ((d b : ℂ) * smoothlimit_wave ξ b) ((d a : ℂ) * smoothlimit_wave ξ a)
    _ = _ := by
      rw [hInt, he]
      simp only [d, smoothlimit_piece_d, abs_div, abs_neg, abs_pow, abs_of_pos ha, abs_of_pos hb]
      ring

theorem smoothlimit_window_laplace_eq {u A B v τ : ℝ} (huA : u < A) (hAB : A ≤ B)
    (hBv : B < v) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    smoothlimit_laplace (smoothlimit_window u A B v τ) ρ =
      ∫ x in u..v, (smoothlimit_ramp u A B v x : ℂ) *
        Complex.exp (((ρ.im - τ : ℝ) : ℂ) * Complex.I * (x : ℂ)) := by
  have huv : u ≤ v := huA.le.trans (hAB.trans hBv.le)
  let g : ℝ → ℂ := fun x => (smoothlimit_ramp u A B v x : ℂ) * smoothlimit_wave (ρ.im - τ) x
  change smoothlimit_laplace (smoothlimit_window u A B v τ) ρ = ∫ x in u..v, g x
  rw [smoothlimit_laplace, intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
    calc
      ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im _).symm
      _ = _ := by rw [hρ]; push_cast; norm_num
  have hexp : -((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ) + ρ * (x : ℂ) =
      ((ρ.im - τ : ℝ) : ℂ) * Complex.I * (x : ℂ) := by
    calc
      _ = -((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ) +
        ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) * (x : ℂ) := by nth_rw 1 [he]
      _ = _ := by push_cast; ring
  by_cases hx : x ∈ Icc u v
  · rw [indicator_of_mem hx]
    change smoothlimit_window u A B v τ x * Complex.exp (ρ * (x : ℂ)) = g x
    rw [smoothlimit_window, mul_assoc, ← Complex.exp_add, hexp]
    rfl
  · have hz : smoothlimit_ramp u A B v x = 0 := by
      by_cases hxu : u ≤ x
      · exact smoothlimit_ramp_zero_right hBv (le_of_lt (lt_of_not_ge fun h => hx ⟨hxu, h⟩))
      · exact smoothlimit_ramp_zero_left huA (le_of_lt (lt_of_not_ge hxu))
    rw [indicator_of_notMem hx]
    simp [smoothlimit_window, hz]

private theorem smoothlimit_ramp_integral_le {u A B v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ x in u..v, |smoothlimit_ramp u A B v x|) ≤ Real.log (v / u) := by
  rw [← integral_inv_of_pos hu (hu.trans_le huv)]
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Icc u v) :=
    continuousOn_id.inv₀ (fun x hx => (hu.trans_le hx.1).ne')
  apply intervalIntegral.integral_mono_on huv ((smoothlimit_ramp_continuous hu A B v).abs.intervalIntegrable u v)
    (smoothlimit_interval_integrable huv hi)
  intro x hx
  change |smoothlimit_ramp u A B v x| ≤ x⁻¹
  have hx₀ := hu.trans_le hx.1
  have hf : ∀ y : ℝ, 0 ≤ max 0 (min 1 y) ∧ max 0 (min 1 y) ≤ 1 :=
    fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨hl, hl₁⟩ := hf ((x - u) / (A - u))
  obtain ⟨hr, hr₁⟩ := hf ((v - x) / (v - B))
  rw [smoothlimit_ramp, max_eq_right hx.1, abs_of_nonneg (div_nonneg (mul_nonneg hl hr) hx₀.le), ← one_div]
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul hl₁ hr₁ hr zero_le_one) hx₀.le

private def smoothlimit_osc (ξ a b : ℝ) (g : ℝ → ℝ) : ℂ :=
  ∫ x in a..b, (g x : ℂ) * smoothlimit_wave ξ x

private theorem smoothlimit_abs_sub_three {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |1 / a - 0| + |1 / b - 1 / a| + |0 - 1 / b| = 2 / a := by
  have hb := ha.trans_le hab
  have h := one_div_le_one_div_of_le ha hab
  rw [sub_zero, zero_sub, abs_of_nonneg (by positivity : 0 ≤ 1 / a),
    abs_of_nonpos (sub_nonpos.mpr h), abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / b)]
  ring

private theorem smoothlimit_second_charge {u A B v : ℝ} (hu : 0 < u)
    (huA : u < A) (hAB : A ≤ B) (hBv : B < v) :
    2 * (|-(u / (A - u))| / u ^ 2) + 2 * (|(1 : ℝ)| / A ^ 2) +
      2 * (|v / (v - B)| / B ^ 2) ≤ (2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2 := by
  have hA := hu.trans huA
  have hB := hA.trans_le hAB
  have hl := sub_pos.mpr huA
  have hr := sub_pos.mpr hBv
  have hv := hB.trans hBv
  rw [abs_neg, abs_of_pos (div_pos hu hl), abs_one, abs_of_pos (div_pos hv hr)]
  have he : v / (v - B) / B ^ 2 = 1 / (v - B) / B + 1 / B ^ 2 := by
    field_simp [hr.ne', hB.ne']
    <;> ring
  have hL : u / (A - u) / u ^ 2 = 1 / (A - u) / u := by
    field_simp [hl.ne', hu.ne']
  rw [he, hL]
  have hmid : 1 / A ^ 2 ≤ 1 / u ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hu)
    (pow_le_pow_left₀ hu.le huA.le 2)
  have hright : 1 / B ^ 2 ≤ 1 / u ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hu)
    (pow_le_pow_left₀ hu.le (huA.le.trans hAB) 2)
  have hwidth : 1 / (v - B) / B ≤ 1 / (v - B) / u :=
    div_le_div_of_nonneg_left (by positivity) hu (huA.le.trans hAB)
  rw [add_div, show 2 / (A - u) = 2 * (1 / (A - u)) by ring,
    show 2 / (v - B) = 2 * (1 / (v - B)) by ring, mul_div_assoc, mul_div_assoc]
  linarith only [hmid, hright, hwidth, show 0 ≤ 1 / u ^ 2 by positivity,
    show 5 / u ^ 2 = 5 * (1 / u ^ 2) by ring]

set_option maxHeartbeats 600000 in
theorem smoothlimit_window_envelopes {u A B v τ : ℝ} (hu : 0 < u) (huA : u < A)
    (hAB : A ≤ B) (hBv : B < v) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    let W := ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖
    let r := |ρ.im - τ|
    W ≤ Real.log (v / u) ∧ r * W ≤ 2 / u ∧
      r ^ 2 * W ≤ (2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2 := by
  intro W r
  let ξ := ρ.im - τ
  let L := smoothlimit_laplace (smoothlimit_window u A B v τ) ρ
  let g := smoothlimit_ramp u A B v
  let kL := (A - u)⁻¹
  let qL := -(u / (A - u))
  let kR := -((v - B)⁻¹)
  let qR := v / (v - B)
  let gL := smoothlimit_piece kL qL
  let gM := smoothlimit_piece 0 1
  let gR := smoothlimit_piece kR qR
  let dL := smoothlimit_piece_d qL
  let dM := smoothlimit_piece_d 1
  let dR := smoothlimit_piece_d qR
  let J := smoothlimit_osc ξ u A dL + smoothlimit_osc ξ A B dM + smoothlimit_osc ξ B v dR
  let K : ℂ := (ξ : ℂ) * Complex.I
  have huv := huA.le.trans (hAB.trans hBv.le)
  have hA := hu.trans huA
  have hB := hA.trans_le hAB
  have hL : L = smoothlimit_osc ξ u v g := smoothlimit_window_laplace_eq huA hAB hBv hρ
  have hleft : EqOn g gL (Icc u A) := fun _ hx => smoothlimit_ramp_left hu huA hAB hBv hx
  have hmid : EqOn g gM (Icc A B) := fun _ hx => smoothlimit_ramp_middle huA hBv hx
  have hright : EqOn g gR (Icc B v) := fun _ hx => smoothlimit_ramp_right hu huA hAB hBv hx
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (g x : ℂ) * smoothlimit_wave ξ x) volume a b := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp (smoothlimit_ramp_continuous hu A B v)).mul
      (by unfold smoothlimit_wave; fun_prop)
  have hseg {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : EqOn g f (Icc a b)) :
      smoothlimit_osc ξ a b g = smoothlimit_osc ξ a b f := by
    apply intervalIntegral.integral_congr
    intro x hx
    change (g x : ℂ) * smoothlimit_wave ξ x = (f x : ℂ) * smoothlimit_wave ξ x
    rw [hf (uIcc_of_le hab ▸ hx)]
  have hsplit : L = smoothlimit_osc ξ u A gL + smoothlimit_osc ξ A B gM + smoothlimit_osc ξ B v gR := by
    rw [hL, ← hseg huA.le hleft, ← hseg hAB hmid, ← hseg hBv.le hright]
    unfold smoothlimit_osc
    rw [intervalIntegral.integral_add_adjacent_intervals (hi u A) (hi A B),
      intervalIntegral.integral_add_adjacent_intervals (hi u B) (hi B v)]
  have hEnd₁ : gL u = 0 := (hleft ⟨le_rfl, huA.le⟩).symm.trans (smoothlimit_ramp_zero_left huA le_rfl)
  have hEnd₂ : gL A = 1 / A := by
    calc
      _ = g A := (hleft ⟨huA.le, le_rfl⟩).symm
      _ = 1 / A := by
        simpa only [gM, smoothlimit_piece, zero_add] using hmid (show A ∈ Icc A B from ⟨le_rfl, hAB⟩)
  have hEnd₃ : gR B = 1 / B := by
    calc
      _ = g B := (hright ⟨le_rfl, hBv.le⟩).symm
      _ = 1 / B := by
        simpa only [gM, smoothlimit_piece, zero_add] using hmid (show B ∈ Icc A B from ⟨hAB, le_rfl⟩)
  have hEnd₄ : gR v = 0 := (hright ⟨hBv.le, le_rfl⟩).symm.trans (smoothlimit_ramp_zero_right hBv le_rfl)
  have hdc {a b q : ℝ} (ha : 0 < a) : ContinuousOn (smoothlimit_piece_d q) (Icc a b) := by
    unfold smoothlimit_piece_d
    exact continuousOn_const.div (continuous_pow 2).continuousOn
      (fun x hx => show x ^ 2 ≠ 0 from pow_ne_zero 2 (ha.trans_le hx.1).ne')
  have hIBP {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k q : ℝ) :
      K * smoothlimit_osc ξ a b (smoothlimit_piece k q) =
        (smoothlimit_piece k q b : ℂ) * smoothlimit_wave ξ b -
          (smoothlimit_piece k q a : ℂ) * smoothlimit_wave ξ a -
          smoothlimit_osc ξ a b (smoothlimit_piece_d q) :=
    smoothlimit_wave_ibp hab (fun x hx => smoothlimit_piece_deriv k q (ha.trans_le hx.1)) (hdc ha)
  have he : K * L = -J := by
    rw [hsplit, mul_add, mul_add]
    change K * smoothlimit_osc ξ u A (smoothlimit_piece kL qL) +
      K * smoothlimit_osc ξ A B (smoothlimit_piece 0 1) +
      K * smoothlimit_osc ξ B v (smoothlimit_piece kR qR) = -J
    rw [hIBP hu huA.le, hIBP hA hAB, hIBP hB hBv.le]
    change (↑(gL A) : ℂ) * _ - (↑(gL u) : ℂ) * _ - _ +
      ((↑(gM B) : ℂ) * _ - (↑(gM A) : ℂ) * _ - _) +
      ((↑(gR v) : ℂ) * _ - (↑(gR B) : ℂ) * _ - _) = _
    rw [hEnd₁, hEnd₂, hEnd₃, hEnd₄]
    simp only [J, gM, smoothlimit_piece, zero_add]
    push_cast
    ring
  have hnormK : ‖K‖ = r := by
    change ‖(ξ : ℂ) * Complex.I‖ = |ξ|
    simp [Real.norm_eq_abs]
  have hnorm : r * W = ‖J‖ := by
    change r * ‖L‖ = _
    rw [← hnormK, ← norm_mul, he, norm_neg]
  have htriangle : ‖J‖ ≤ ‖smoothlimit_osc ξ u A dL‖ + ‖smoothlimit_osc ξ A B dM‖ +
      ‖smoothlimit_osc ξ B v dR‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  constructor
  · change ‖L‖ ≤ _
    rw [hL]
    exact (smoothlimit_wave_integral_norm huv g).trans (smoothlimit_ramp_integral_le hu huv)
  constructor
  · rw [hnorm]
    refine htriangle.trans ((add_le_add (add_le_add (smoothlimit_wave_integral_norm huA.le dL)
      (smoothlimit_wave_integral_norm hAB dM)) (smoothlimit_wave_integral_norm hBv.le dR)).trans ?_)
    rw [smoothlimit_piece_variation hu huA.le kL qL, smoothlimit_piece_variation hA hAB 0 1,
      smoothlimit_piece_variation hB hBv.le kR qR]
    change |gL A - gL u| + |gM B - gM A| + |gR v - gR B| ≤ _
    rw [hEnd₁, hEnd₂, hEnd₃, hEnd₄]
    simp only [gM, smoothlimit_piece, zero_add]
    rw [smoothlimit_abs_sub_three hA hAB]
    exact div_le_div_of_nonneg_left (by norm_num) hu huA.le
  · calc
      _ = r * (r * W) := by ring
      _ = r * ‖J‖ := by rw [hnorm]
      _ ≤ r * (‖smoothlimit_osc ξ u A dL‖ + ‖smoothlimit_osc ξ A B dM‖ +
          ‖smoothlimit_osc ξ B v dR‖) := mul_le_mul_of_nonneg_left htriangle (abs_nonneg _)
      _ ≤ 2 * (|qL| / u ^ 2) + 2 * (|(1 : ℝ)| / A ^ 2) + 2 * (|qR| / B ^ 2) := by
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (smoothlimit_piece_d_bound hu huA.le qL)
          (smoothlimit_piece_d_bound hA hAB 1)) (smoothlimit_piece_d_bound hB hBv.le qR)
      _ ≤ _ := smoothlimit_second_charge hu huA hAB hBv

theorem smoothlimit_window_quadratic_decay {u A B v τ : ℝ} (hu : 0 < u) (huA : u < A)
    (hAB : A ≤ B) (hBv : B < v) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      (Real.log (v / u) + (2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2) /
        (1 + |ρ.im - τ| ^ 2) := by
  obtain ⟨h₀, _, h₂⟩ := smoothlimit_window_envelopes (τ := τ) hu huA hAB hBv hρ
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_add, mul_one, mul_comm ‖smoothlimit_laplace _ _‖]
  linarith only [h₀, h₂]

def smoothlimit_gm_coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

def smoothlimit_gm_multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ := by
  classical
  exact if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then (analyticOrderNatAt χ.LFunction z : ℂ) else 0

theorem smoothlimit_gm_term_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℂ → ℂ) (z : ℂ) :
    smoothlimit_gm_multiplicity χ z * W z = GoldbachR581.dirichletCriticalZeroTerm χ W z := by
  classical
  by_cases hs : z.re ∈ Ioo (0 : ℝ) 1
  · have hne : z ≠ 1 := fun e => by simpa [e] using hs.2
    have ha := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (Or.inl hne)
    have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
    have ho : analyticOrderAt χ.LFunction z ≠ ⊤ := by
      intro he
      apply hm
      rw [ha.meromorphicOrderAt_eq, he]
      rfl
    have hn : GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
      apply WithTop.coe_injective
      rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt ho]
      simp
    by_cases hz : χ.LFunction z = 0
    · rw [smoothlimit_gm_multiplicity, ite_eq_left ⟨hs.1, hs.2, hz⟩,
        GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hs, hn, Int.cast_natCast]
    · have h0 : analyticOrderAt χ.LFunction z = 0 := ha.analyticOrderAt_eq_zero.2 hz
      simp [smoothlimit_gm_multiplicity, hz, GoldbachR581.dirichletCriticalZeroTerm, hs, hn,
        analyticOrderNatAt, h0]
  · simp [smoothlimit_gm_multiplicity, GoldbachR581.dirichletCriticalZeroTerm, hs,
      show ¬ (0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) from fun h => hs ⟨h.1, h.2.1⟩]

private theorem smoothlimit_gm_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    smoothlimit_real_formula (smoothlimit_gm_coefficient χ) (if q = 1 then 1 else 0)
      (GoldbachR581.dirichletTrivialZero χ) id (smoothlimit_gm_multiplicity χ) := by
  intro f hf a b ha hs
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have ht := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero χ
    (hf.continuous.integrable_of_hasCompactSupport hc)
    (subset_closure.trans (hs.trans Icc_subset_Ici_self)) ha).of_norm
  have hz := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero χ hf hs).of_norm
  have he := GoldbachR581.mangoldtSum_eq_full_zero_sums hχ hf hs ha
  simp only [smoothlimit_rhs, id_eq]
  change GoldbachR581.mangoldtSum χ f =
      (if q = 1 then (1 : ℂ) else 0) * GoldbachR581.laplaceTransform f 1 -
        (∑' j, GoldbachR581.laplaceTransform f (GoldbachR581.dirichletTrivialZero χ j)) -
        (∑' z, smoothlimit_gm_multiplicity χ z * GoldbachR581.laplaceTransform f z) ∧ _ ∧ _
  simp_rw [smoothlimit_gm_term_eq]
  refine ⟨?_, ht, hz⟩
  by_cases hq : q = 1 <;> simpa [hq] using he

private theorem smoothlimit_gm_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) :
    (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2 * (j : ℝ)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]

def smoothlimit_grh : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

theorem smoothlimit_gm_line {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : smoothlimit_grh) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hρ : 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0) : ρ.re = 1 / 2 :=
  GoldbachR581.Triangular.re_eq_half_of_grh hgrh hχ hρ.1 hρ.2.1 hρ.2.2

private def smoothlimit_majorant (H₀ H₁ H₂ r : ℝ) : ℝ :=
  if r = 0 then H₀ else min H₀ (min (H₁ / r) (H₂ / r ^ 2))

theorem smoothlimit_gm_window_charge {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : smoothlimit_grh) (hχ : χ.IsPrimitive) {u A B v : ℝ} (hu : 0 < u)
    (huA : u < A) (hAB : A ≤ B) (hBv : B < v) (τ : ℝ) :
    let f := smoothlimit_window u A B v τ
    let F := fun ρ : ℂ => ‖GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace f) ρ‖
    Summable F ∧ (∑' ρ, F ρ) ≤ spectrum_bound (q : ℝ) τ (Real.log (v / u)) (2 / u)
      ((2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2) := by
  classical
  intro f F
  let H₀ := Real.log (v / u)
  let H₁ := 2 / u
  let H₂ := (2 / (A - u) + 2 / (v - B)) / u + 5 / u ^ 2
  let K := smoothlimit_majorant H₀ H₁ H₂
  have huv : u < v := huA.trans_le (hAB.trans hBv.le)
  have h₀ : 0 < H₀ := Real.log_pos ((one_lt_div hu).mpr huv)
  have h₁ : 0 < H₁ := by dsimp [H₁]; positivity
  have h₂ : 0 < H₂ := by
    dsimp [H₂]
    have hl := sub_pos.mpr huA
    have hr := sub_pos.mpr hBv
    positivity
  have hK (r : ℝ) (hr : 0 ≤ r) : 0 ≤ K r := by
    unfold K smoothlimit_majorant
    split_ifs
    · exact h₀.le
    · exact le_min h₀.le (le_min (div_nonneg h₁.le hr) (div_nonneg h₂.le (sq_nonneg r)))
  have hK₀ (r : ℝ) (_ : 0 ≤ r) : K r ≤ H₀ := by
    by_cases hr : r = 0
    · simp [K, smoothlimit_majorant, hr]
    · dsimp only [K, smoothlimit_majorant]
      rw [ite_eq_right hr]
      exact min_le_left _ _
  have hK₁ (r : ℝ) (hr : 0 < r) : K r ≤ H₁ / r := by
    dsimp only [K, smoothlimit_majorant]
    rw [ite_eq_right hr.ne']
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hK₂ (r : ℝ) (hr : 0 < r) : K r ≤ H₂ / r ^ 2 := by
    dsimp only [K, smoothlimit_majorant]
    rw [ite_eq_right hr.ne']
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hs, hb⟩ := spectrum_weighted_tsum_le χ hχ τ K h₀ h₁ h₂ hK hK₀ hK₁ hK₂
  let S : Set ℂ := {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0}
  let G : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ) * K |ρ.im - τ|
  have hG : Summable (S.indicator G) := (summable_subtype_iff_indicator (s := S)).mp hs
  have hle (ρ : ℂ) : F ρ ≤ S.indicator G ρ := by
    by_cases hρ : ρ ∈ S
    · have ⟨hF₀, hF₁, hF₂⟩ := smoothlimit_window_envelopes (τ := τ) hu huA hAB hBv
        (smoothlimit_gm_line hgrh hχ hρ)
      let r := |ρ.im - τ|
      have hW : ‖smoothlimit_laplace f ρ‖ ≤ K r := by
        by_cases hr : r = 0
        · simpa [K, smoothlimit_majorant, hr] using hF₀
        · have hp : 0 < r := lt_of_le_of_ne (abs_nonneg _) (fun he => hr he.symm)
          dsimp only [K, smoothlimit_majorant]
          rw [ite_eq_right hr]
          refine le_min hF₀ (le_min ?_ ?_)
          · apply (le_div_iff₀ hp).2
            simpa only [mul_comm] using hF₁
          · apply (le_div_iff₀ (sq_pos_of_pos hp)).2
            simpa only [mul_comm] using hF₂
      rw [indicator_of_mem hρ]
      dsimp only [F, G]
      have hroot : 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0 := hρ
      rw [← smoothlimit_gm_term_eq, smoothlimit_gm_multiplicity, ite_eq_left hroot, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    · rw [indicator_of_notMem hρ]
      dsimp only [F]
      have hroot : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0) := hρ
      rw [← smoothlimit_gm_term_eq, smoothlimit_gm_multiplicity, ite_eq_right hroot, zero_mul, norm_zero]
  have hsF : Summable F := hG.of_nonneg_of_le (fun ρ => norm_nonneg _) hle
  refine ⟨hsF, (hsF.tsum_le_tsum hle hG).trans ?_⟩
  rw [← tsum_subtype]
  exact hb

theorem smoothlimit_gm_continuous_formula {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : smoothlimit_grh) (hχ : χ.IsPrimitive) {w : ℝ → ℂ} (hw : Continuous w)
    {a b : ℝ} (ha : 0 < a) (hws : tsupport w ⊆ Icc a b)
    (habs : Summable (fun ρ : ℂ => ‖GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace w) ρ‖)) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) w =
      (if q = 1 then smoothlimit_laplace w 1 else 0) -
        (∑' j, smoothlimit_laplace w (GoldbachR581.dirichletTrivialZero χ j)) -
        ∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace w) ρ := by
  classical
  have hzero (ρ : ℂ) (hρ : smoothlimit_gm_multiplicity χ ρ ≠ 0) : ρ.re = 1 / 2 := by
    apply smoothlimit_gm_line hgrh hχ
    by_contra h
    exact hρ (by simp [smoothlimit_gm_multiplicity, h])
  have hs : Summable (fun ρ : ℂ => ‖smoothlimit_gm_multiplicity χ ρ * smoothlimit_laplace w (id ρ)‖) := by
    simp_rw [id_eq, smoothlimit_gm_term_eq]
    exact habs
  have he := smoothlimit_formula_of_summable (smoothlimit_gm_real hχ) (smoothlimit_gm_trivial χ)
    hzero hw ha hws hs
  unfold smoothlimit_rhs at he
  simp_rw [id_eq, smoothlimit_gm_term_eq] at he
  by_cases hq : q = 1 <;> simpa [hq] using he

theorem smoothlimit_gm_window_formula {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : smoothlimit_grh) (hχ : χ.IsPrimitive) {u A B v : ℝ} (hu : 0 < u)
    (huA : u < A) (hAB : A ≤ B) (hBv : B < v) (τ : ℝ) :
    let w := smoothlimit_window u A B v τ
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) w =
      (if q = 1 then smoothlimit_laplace w 1 else 0) -
        (∑' j, smoothlimit_laplace w (GoldbachR581.dirichletTrivialZero χ j)) -
        ∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace w) ρ :=
  smoothlimit_gm_continuous_formula hgrh hχ (smoothlimit_window_continuous hu A B v τ) hu
    (smoothlimit_window_support huA hBv) (smoothlimit_gm_window_charge hgrh hχ hu huA hAB hBv τ).1

end SmoothingLimit

end

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace DirichletPoisson

def poisson_kernel (σ R : ℝ) (z : ℂ) : ℂ :=
  ((σ : ℂ) - z)⁻¹ - ((R : ℂ) - z)⁻¹

def poisson_base (σ R d x : ℝ) : ℝ :=
  Real.exp (-σ * max 0 (x - d)) - Real.exp (-R * max 0 (x - d))

/-- The convolution of the exponentials cut off at length `T`, scaled by `R - σ`
and translated by `d`. -/
def poisson_window (σ R d T x : ℝ) : ℝ :=
  poisson_base σ R d x -
    (Real.exp (-σ * T) + Real.exp (-R * T)) * poisson_base σ R (d + T) x +
    Real.exp (-σ * T - R * T) * poisson_base σ R (d + 2 * T) x

theorem poisson_window_continuous (σ R d T : ℝ) : Continuous (poisson_window σ R d T) := by
  have hb (v : ℝ) : Continuous (poisson_base σ R v) := by
    unfold poisson_base
    fun_prop
  exact ((hb d).sub (continuous_const.mul (hb (d + T)))).add
    (continuous_const.mul (hb (d + 2 * T)))

private theorem poisson_base_eq_zero {σ R d x : ℝ} (hx : x ≤ d) : poisson_base σ R d x = 0 := by
  simp [poisson_base, max_eq_left (sub_nonpos.mpr hx)]

private theorem poisson_base_eq_exp {σ R d x : ℝ} (hx : d ≤ x) :
    poisson_base σ R d x = Real.exp (-σ * (x - d)) - Real.exp (-R * (x - d)) := by
  simp [poisson_base, max_eq_right (sub_nonneg.mpr hx)]

private theorem poisson_exp_shift (p x d T : ℝ) :
    Real.exp (-p * (x - (d + T))) = Real.exp (p * T) * Real.exp (-p * (x - d)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem poisson_exp_shift_twice (p x d T : ℝ) :
    Real.exp (-p * (x - (d + 2 * T))) = Real.exp (p * T) ^ 2 * Real.exp (-p * (x - d)) := by
  rw [show d + 2 * T = d + T + T by ring, poisson_exp_shift, poisson_exp_shift p x d T]
  ring

private theorem poisson_window_left {σ R d T x : ℝ} (hT : 0 ≤ T) (hx : x ≤ d) :
    poisson_window σ R d T x = 0 := by
  simp [poisson_window, poisson_base_eq_zero hx,
    poisson_base_eq_zero (show x ≤ d + T by linarith),
    poisson_base_eq_zero (show x ≤ d + 2 * T by linarith)]

private theorem poisson_window_right {σ R d T x : ℝ} (hT : 0 ≤ T) (hx : d + 2 * T ≤ x) :
    poisson_window σ R d T x = 0 := by
  rw [poisson_window, poisson_base_eq_exp (show d ≤ x by linarith),
    poisson_base_eq_exp (show d + T ≤ x by linarith), poisson_base_eq_exp hx]
  simp_rw [poisson_exp_shift _ x d T, poisson_exp_shift_twice, sub_eq_add_neg, Real.exp_add]
  have hexp (p : ℝ) : Real.exp (-p * T) * Real.exp (p * T) = 1 := by
    rw [← Real.exp_add, show -p * T + p * T = 0 by ring, Real.exp_zero]
  calc
    _ = (1 - Real.exp (-σ * T) * Real.exp (σ * T)) *
          (1 - Real.exp (-R * T) * Real.exp (σ * T)) * Real.exp (-σ * (x - d)) -
        (1 - Real.exp (-σ * T) * Real.exp (R * T)) *
          (1 - Real.exp (-R * T) * Real.exp (R * T)) * Real.exp (-R * (x - d)) := by ring
    _ = 0 := by rw [hexp σ, hexp R]; ring

theorem poisson_window_support {σ R d T : ℝ} (hT : 0 ≤ T) :
    tsupport (poisson_window σ R d T) ⊆ Icc d (d + 2 * T) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (poisson_window_left hT h.le)),
    le_of_not_gt (fun h => hx (poisson_window_right hT h.le))⟩

def poisson_laplace (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (w x : ℂ) * Complex.exp (z * (x : ℂ))

private theorem poisson_exp_integral {p d : ℝ} {z : ℂ} (hp : z.re < p) :
    let f := (Ioi d).indicator (fun x : ℝ =>
      Complex.exp ((p * d : ℝ) : ℂ) * Complex.exp ((z - (p : ℂ)) * (x : ℂ)))
    Integrable f ∧ (∫ x : ℝ, f x) = Complex.exp (z * (d : ℂ)) * ((p : ℂ) - z)⁻¹ := by
  dsimp only
  have hneg : (z - (p : ℂ)).re < 0 := by simpa using sub_neg.mpr hp
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_complex_Ioi hneg d).const_mul _), ?_⟩
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_complex_Ioi hneg]
  rw [show (p : ℂ) - z = -(z - (p : ℂ)) by ring, ← neg_inv]
  simp only [div_eq_mul_inv, neg_mul, mul_neg, neg_inj]
  rw [← mul_assoc, ← Complex.exp_add]
  have he : ((p * d : ℝ) : ℂ) + (z - (p : ℂ)) * (d : ℂ) = z * (d : ℂ) := by push_cast; ring
  rw [he]

private theorem poisson_base_integral {σ R d : ℝ} {z : ℂ} (hσ : z.re < σ) (hR : z.re < R) :
    Integrable (fun x : ℝ => (poisson_base σ R d x : ℂ) * Complex.exp (z * (x : ℂ))) ∧
    poisson_laplace (poisson_base σ R d) z = Complex.exp (z * (d : ℂ)) * poisson_kernel σ R z := by
  obtain ⟨hσi, hσL⟩ := poisson_exp_integral (d := d) hσ
  obtain ⟨hRi, hRL⟩ := poisson_exp_integral (d := d) hR
  have he (x : ℝ) : (poisson_base σ R d x : ℂ) * Complex.exp (z * (x : ℂ)) =
      (Ioi d).indicator (fun u : ℝ => Complex.exp ((σ * d : ℝ) : ℂ) *
        Complex.exp ((z - (σ : ℂ)) * (u : ℂ))) x -
      (Ioi d).indicator (fun u : ℝ => Complex.exp ((R * d : ℝ) : ℂ) *
        Complex.exp ((z - (R : ℂ)) * (u : ℂ))) x := by
    have hex (p : ℝ) : (Real.exp (-p * (x - d)) : ℂ) * Complex.exp (z * (x : ℂ)) =
        Complex.exp ((p * d : ℝ) : ℂ) * Complex.exp ((z - (p : ℂ)) * (x : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    by_cases hx : d < x
    · simp only [indicator_of_mem (show x ∈ Ioi d from hx), poisson_base_eq_exp hx.le,
        Complex.ofReal_sub, sub_mul, hex]
    · simp [indicator_of_notMem (show x ∉ Ioi d from hx), poisson_base_eq_zero (le_of_not_gt hx)]
  refine ⟨(hσi.sub hRi).congr (Eventually.of_forall fun x => (he x).symm), ?_⟩
  unfold poisson_laplace
  simp_rw [he]
  rw [integral_sub hσi hRi, hσL, hRL, ← mul_sub, poisson_kernel]

theorem poisson_window_laplace {σ R d T : ℝ} {z : ℂ} (hσ : z.re < σ) (hR : z.re < R) :
    poisson_laplace (poisson_window σ R d T) z =
      Complex.exp (z * (d : ℂ)) * (1 - Complex.exp ((z - (σ : ℂ)) * (T : ℂ))) *
        (1 - Complex.exp ((z - (R : ℂ)) * (T : ℂ))) * poisson_kernel σ R z := by
  obtain ⟨hi₁, hL₁⟩ := poisson_base_integral (d := d) hσ hR
  obtain ⟨hi₂, hL₂⟩ := poisson_base_integral (d := d + T) hσ hR
  obtain ⟨hi₃, hL₃⟩ := poisson_base_integral (d := d + 2 * T) hσ hR
  let A : ℂ := ((Real.exp (-σ * T) + Real.exp (-R * T) : ℝ) : ℂ)
  let B : ℂ := ((Real.exp (-σ * T - R * T) : ℝ) : ℂ)
  have he (x : ℝ) : (poisson_window σ R d T x : ℂ) * Complex.exp (z * (x : ℂ)) =
      (poisson_base σ R d x : ℂ) * Complex.exp (z * (x : ℂ)) -
        A * ((poisson_base σ R (d + T) x : ℂ) * Complex.exp (z * (x : ℂ))) +
        B * ((poisson_base σ R (d + 2 * T) x : ℂ) * Complex.exp (z * (x : ℂ))) := by
    push_cast [poisson_window, A, B]
    ring
  unfold poisson_laplace at hL₁ hL₂ hL₃ ⊢
  simp_rw [he]
  have hi₄ : Integrable (fun x : ℝ =>
      (poisson_base σ R d x : ℂ) * Complex.exp (z * (x : ℂ)) -
        A * ((poisson_base σ R (d + T) x : ℂ) * Complex.exp (z * (x : ℂ)))) := hi₁.sub (hi₂.const_mul A)
  rw [integral_add hi₄ (hi₃.const_mul B),
    integral_sub hi₁ (hi₂.const_mul A), integral_const_mul, integral_const_mul, hL₁, hL₂, hL₃]
  dsimp [A, B]
  push_cast
  simp_rw [sub_mul]
  have h₂ : z * ((d : ℂ) + T) = z * d + z * T := by ring
  have h₃ : z * ((d : ℂ) + 2 * (T : ℂ)) = z * d + (z * T + z * T) := by ring
  rw [h₂, h₃]
  simp_rw [sub_eq_add_neg, Complex.exp_add]
  ring

private def poisson_length (n : ℕ) : ℝ := (n : ℝ) + 1

private def poisson_shift (n : ℕ) : ℝ := (poisson_length n)⁻¹

private theorem poisson_length_pos (n : ℕ) : 0 < poisson_length n := by
  unfold poisson_length
  positivity

private theorem poisson_shift_pos (n : ℕ) : 0 < poisson_shift n :=
  inv_pos.mpr (poisson_length_pos n)

private theorem poisson_shift_le (n : ℕ) : poisson_shift n ≤ 1 := by
  apply inv_le_one_of_one_le₀
  unfold poisson_length
  linarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem poisson_length_tendsto : Tendsto poisson_length atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem poisson_shift_tendsto : Tendsto poisson_shift atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp poisson_length_tendsto

private def poisson_approximant (σ R : ℝ) (n : ℕ) : ℝ → ℝ :=
  poisson_window σ R (poisson_shift n) (poisson_length n)

private theorem poisson_window_tendsto (σ R x : ℝ) :
    Tendsto (fun n => poisson_approximant σ R n x) atTop (𝓝 (poisson_base σ R 0 x)) := by
  have hc : Continuous (fun d : ℝ => poisson_base σ R d x) := by
    unfold poisson_base
    fun_prop
  refine ((hc.tendsto 0).comp poisson_shift_tendsto).congr' ?_
  filter_upwards [poisson_length_tendsto.eventually (eventually_ge_atTop x)] with n hn
  have hd := (poisson_shift_pos n).le
  have hT := (poisson_length_pos n).le
  simp [poisson_approximant, poisson_window,
    poisson_base_eq_zero (show x ≤ poisson_shift n + poisson_length n by linarith),
    poisson_base_eq_zero (show x ≤ poisson_shift n + 2 * poisson_length n by linarith)]

private theorem poisson_window_laplace_tendsto {σ R : ℝ} {z : ℂ}
    (hσ : z.re < σ) (hR : z.re < R) :
    Tendsto (fun n => poisson_laplace (poisson_approximant σ R n) z) atTop (𝓝 (poisson_kernel σ R z)) := by
  have hcut {v : ℝ} (hv : z.re < v) :
      Tendsto (fun n => Complex.exp ((z - (v : ℂ)) * (poisson_length n : ℂ))) atTop (𝓝 0) := by
    apply Complex.tendsto_exp_nhds_zero_iff.mpr
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re] using tendsto_const_nhds.neg_mul_atTop (sub_neg.mpr hv) poisson_length_tendsto
  have hshift : Tendsto (fun n => Complex.exp (z * (poisson_shift n : ℂ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.mul poisson_shift_tendsto.ofReal).cexp
  have hOne : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := ((hshift.mul (hOne.sub (hcut hσ))).mul
      (hOne.sub (hcut hR))).mul_const (poisson_kernel σ R z)
  simpa [poisson_approximant, poisson_window_laplace hσ hR] using hlim

private theorem poisson_window_laplace_bound {σ R : ℝ} {z : ℂ}
    (hσ : 1 < σ) (hR : 1 < R) (hz : z.re ≤ 1) (n : ℕ) :
    ‖poisson_laplace (poisson_approximant σ R n) z‖ ≤
      (4 * Real.exp 1) * ‖poisson_kernel σ R z‖ := by
  have hcut {v : ℝ} (hv : 1 < v) :
      ‖1 - Complex.exp ((z - (v : ℂ)) * (poisson_length n : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have he : ‖Complex.exp ((z - (v : ℂ)) * (poisson_length n : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz.trans hv.le)) (poisson_length_pos n).le
    simpa only [norm_one, one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ)) he
  have hs : ‖Complex.exp (z * (poisson_shift n : ℂ))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      z.re * poisson_shift n ≤ 1 * poisson_shift n :=
        mul_le_mul_of_nonneg_right hz (poisson_shift_pos n).le
      _ ≤ 1 := by simpa using poisson_shift_le n
  rw [poisson_approximant, poisson_window_laplace (hz.trans_lt hσ) (hz.trans_lt hR)]
  simp only [norm_mul]
  calc
    _ ≤ Real.exp 1 * 2 * 2 * ‖poisson_kernel σ R z‖ := by
      have h₁ := hcut hσ
      have h₂ := hcut hR
      gcongr
    _ = _ := by ring

private theorem poisson_base_bound {σ R d x : ℝ} (hσ : 0 ≤ σ) (hσR : σ ≤ R) :
    ‖poisson_base σ R d x‖ ≤ Real.exp (-σ * (x - d)) := by
  unfold poisson_base
  have hmax : 0 ≤ max 0 (x - d) := le_max_left _ _
  have hp : Real.exp (-R * max 0 (x - d)) ≤ Real.exp (-σ * max 0 (x - d)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσR) hmax)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp)]
  exact (sub_le_self _ (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_right _ _) (neg_nonpos.mpr hσ)))

private theorem poisson_window_bound {σ R d T x : ℝ} (hσ : 0 ≤ σ) (hσR : σ ≤ R) (hT : 0 ≤ T) :
    ‖poisson_window σ R d T x‖ ≤ 4 * Real.exp (-σ * (x - d)) := by
  let A := Real.exp (-σ * T)
  let B := Real.exp (-R * T)
  let E := Real.exp (σ * T)
  let F := Real.exp (-σ * (x - d))
  have hBA : B ≤ A := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσR) hT)
  have hAE : A * E = 1 := by
    dsimp [A, E]
    rw [← Real.exp_add, show -σ * T + σ * T = 0 by ring, Real.exp_zero]
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hF : 0 ≤ F := (Real.exp_pos _).le
  unfold poisson_window
  rw [show Real.exp (-σ * T - R * T) = A * B by
    dsimp [A, B]
    simp only [sub_eq_add_neg, Real.exp_add, neg_mul]]
  calc
    _ ≤ ‖poisson_base σ R d x‖ + (A + B) * ‖poisson_base σ R (d + T) x‖ +
        A * B * ‖poisson_base σ R (d + 2 * T) x‖ := by
      refine (norm_add_le _ _).trans ?_
      have h₁ := norm_sub_le (poisson_base σ R d x) ((A + B) * poisson_base σ R (d + T) x)
      rw [norm_mul, Real.norm_eq_abs (A + B), abs_of_nonneg (by positivity)] at h₁
      rw [norm_mul, Real.norm_eq_abs (A * B), abs_of_nonneg (by positivity)]
      exact add_le_add h₁ le_rfl
    _ ≤ F + (A + A) * (E * F) + A * A * (E ^ 2 * F) := by
      have h₁ := poisson_base_bound (d := d) (x := x) hσ hσR
      have h₂ := poisson_base_bound (d := d + T) (x := x) hσ hσR
      have h₃ := poisson_base_bound (d := d + 2 * T) (x := x) hσ hσR
      rw [poisson_exp_shift σ x d T] at h₂
      rw [poisson_exp_shift_twice] at h₃
      change ‖poisson_base σ R d x‖ ≤ F at h₁
      change ‖poisson_base σ R (d + T) x‖ ≤ E * F at h₂
      change ‖poisson_base σ R (d + 2 * T) x‖ ≤ E ^ 2 * F at h₃
      gcongr
    _ = F + 2 * (A * E) * F + (A * E) ^ 2 * F := by ring
    _ = _ := by rw [hAE]; ring

private theorem poisson_approximant_bound {σ R x : ℝ} (hσ : 0 ≤ σ) (hσR : σ ≤ R) (n : ℕ) :
    ‖poisson_approximant σ R n x‖ ≤ (4 * Real.exp σ) * Real.exp (-σ * x) := by
  refine (poisson_window_bound hσ hσR (poisson_length_pos n).le).trans ?_
  rw [show -σ * (x - poisson_shift n) = σ * poisson_shift n + -σ * x by ring, Real.exp_add]
  have h : Real.exp (σ * poisson_shift n) ≤ Real.exp σ :=
    Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left (poisson_shift_le n) hσ)
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.exp_pos (-σ * x)).le)
    (show (0 : ℝ) ≤ 4 by norm_num)]

private theorem poisson_laplace_dominated {ι : Type*} {m z : ι → ℂ} {σ R : ℝ}
    (hσ : 1 < σ) (hR : 1 < R) (hz : ∀ i, m i ≠ 0 → (z i).re ≤ 1) (n : ℕ) (i : ι) :
    ‖m i * poisson_laplace (poisson_approximant σ R n) (z i)‖ ≤
      (4 * Real.exp 1) * ‖m i * poisson_kernel σ R (z i)‖ := by
  by_cases hi : m i = 0
  · simp [hi]
  · simpa only [norm_mul, mul_left_comm] using
      mul_le_mul_of_nonneg_left (poisson_window_laplace_bound hσ hR (hz i hi) n) (norm_nonneg (m i))

private theorem poisson_laplace_sum_tendsto {ι : Type*} {m z : ι → ℂ} {σ R : ℝ}
    (hσ : 1 < σ) (hR : 1 < R) (hz : ∀ i, m i ≠ 0 → (z i).re ≤ 1)
    (hs : Summable (fun i => ‖m i * poisson_kernel σ R (z i)‖)) :
    Tendsto (fun n => ∑' i, m i * poisson_laplace (poisson_approximant σ R n) (z i)) atTop
      (𝓝 (∑' i, m i * poisson_kernel σ R (z i))) := by
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left (4 * Real.exp 1))
  · intro i
    by_cases hi : m i = 0
    · simp [hi]
    · exact (poisson_window_laplace_tendsto ((hz i hi).trans_lt hσ)
        ((hz i hi).trans_lt hR)).const_mul _
  · exact Eventually.of_forall (poisson_laplace_dominated hσ hR hz)

private theorem poisson_sample_sum_tendsto {ι : Type*} {c : ι → ℂ} {x : ι → ℝ} {σ R : ℝ}
    (hσ : 0 ≤ σ) (hσR : σ ≤ R)
    (hc : Summable (fun i => ‖c i * (Real.exp (-σ * x i) : ℂ)‖)) :
    Tendsto (fun n => ∑' i, c i * (poisson_approximant σ R n (x i) : ℂ)) atTop
      (𝓝 (∑' i, c i * (poisson_base σ R 0 (x i) : ℂ))) := by
  apply tendsto_tsum_of_dominated_convergence (hc.mul_left (4 * Real.exp σ))
  · exact fun i => (poisson_window_tendsto σ R (x i)).ofReal.const_mul _
  · apply Eventually.of_forall
    intro n i
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (Real.exp _),
      abs_of_pos (Real.exp_pos _), mul_left_comm (4 * Real.exp σ)]
    exact mul_le_mul_of_nonneg_left (poisson_approximant_bound hσ hσR n) (norm_nonneg _)

/-- The cutoff limit of the compact explicit formula. The two absolute summability
hypotheses are for the limiting kernel itself. -/
theorem poisson_explicit_of_compact {ι κ : Type*} {c : ℕ → ℂ} {x : ℕ → ℝ}
    {m z : ι → ℂ} {t : κ → ℂ} {σ R : ℝ}
    (hσ : 1 < σ) (hσR : σ ≤ R)
    (hz : ∀ i, m i ≠ 0 → (z i).re ≤ 1) (ht : ∀ i, (t i).re ≤ 1)
    (hc : Summable (fun i => ‖c i * (Real.exp (-σ * x i) : ℂ)‖))
    (hsZ : Summable (fun i => ‖m i * poisson_kernel σ R (z i)‖))
    (hsT : Summable (fun i => ‖poisson_kernel σ R (t i)‖))
    (hcompact : ∀ (w : ℝ → ℝ), Continuous w → ∀ {a b : ℝ}, 0 < a → tsupport w ⊆ Icc a b →
      Summable (fun i => ‖m i * poisson_laplace w (z i)‖) →
      (∑' i, c i * (w (x i) : ℂ)) =
        -(∑' i, poisson_laplace w (t i)) - ∑' i, m i * poisson_laplace w (z i)) :
    (∑' i, c i * (poisson_base σ R 0 (x i) : ℂ)) =
      -(∑' i, poisson_kernel σ R (t i)) - ∑' i, m i * poisson_kernel σ R (z i) := by
  have hR := hσ.trans_le hσR
  have hl := poisson_sample_sum_tendsto (x := x) (by linarith : 0 ≤ σ) hσR hc
  have hZ := poisson_laplace_sum_tendsto hσ hR hz hsZ
  have hT := poisson_laplace_sum_tendsto (m := fun _ => (1 : ℂ)) hσ hR (fun i _ => ht i)
    (by simpa only [one_mul] using hsT)
  simp only [one_mul] at hT
  refine tendsto_nhds_unique hl ((hT.neg.sub hZ).congr fun n => ?_)
  have hbound := poisson_laplace_dominated hσ hR hz n
  have hsum := (hsZ.mul_left (4 * Real.exp 1)).of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  exact (hcompact _ (poisson_window_continuous _ _ _ _) (poisson_shift_pos n)
    (poisson_window_support (poisson_length_pos n).le) hsum).symm

private def poisson_digamma (x : ℝ) : ℝ := (Complex.digamma (x : ℂ)).re

private theorem poisson_log_gamma_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.log ∘ Real.Gamma) (poisson_digamma x) x := by
  have hg := (Complex.hasDerivAt_Gamma_of_re_pos (s := (x : ℂ)) (by simpa using hx))
  have hr : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := by
    rw [hg.deriv]
    simpa only [Complex.Gamma_ofReal, Complex.ofReal_re] using hg.real_of_complex
  have hG := (Real.Gamma_pos_of_pos hx).ne'
  have hh : HasDerivAt (Real.log ∘ Real.Gamma)
      ((deriv Complex.Gamma (x : ℂ)).re / Real.Gamma x) x := hr.log hG
  simpa only [poisson_digamma, Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal,
    Complex.div_ofReal_re] using hh

private theorem poisson_digamma_mono : MonotoneOn poisson_digamma (Ioi 0) := by
  have hm := Real.convexOn_log_Gamma.monotoneOn_deriv fun x hx =>
    (poisson_log_gamma_deriv (mem_Ioi.mp hx)).differentiableAt
  intro x hx y hy hxy
  simpa only [(poisson_log_gamma_deriv (mem_Ioi.mp hx)).deriv,
    (poisson_log_gamma_deriv (mem_Ioi.mp hy)).deriv] using hm hx hy hxy

private theorem poisson_digamma_step {x : ℝ} (hx : 0 < x) (n : ℕ) :
    poisson_digamma (x + n) = poisson_digamma x + ∑ k ∈ Finset.range n, (x + (k : ℝ))⁻¹ := by
  have hn (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have he := congrArg Complex.re (Complex.digamma_apply_add_nat hn n)
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_inv,
    Complex.add_re, Complex.re_sum, Complex.ofReal_re] at he
  exact he

private theorem poisson_digamma_gap_tendsto {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Tendsto (fun n : ℕ => poisson_digamma (y + n) - poisson_digamma (x + n)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (y - x)
  have hupper (n : ℕ) : poisson_digamma (y + n) - poisson_digamma (x + n) ≤ (k : ℝ) / (x + n) := by
    have hn : 0 < x + (n : ℝ) := by positivity
    have hy : 0 < y + (n : ℝ) := by linarith
    have hkn : 0 < x + (n : ℝ) + (k : ℝ) := by positivity
    have hmono := poisson_digamma_mono (mem_Ioi.mpr hy) (mem_Ioi.mpr hkn)
      (show y + (n : ℝ) ≤ x + n + k by linarith)
    rw [poisson_digamma_step hn] at hmono
    calc
      _ ≤ ∑ j ∈ Finset.range k, (x + (n : ℝ) + (j : ℝ))⁻¹ := by linarith
      _ ≤ ∑ _j ∈ Finset.range k, (x + (n : ℝ))⁻¹ := by
        exact Finset.sum_le_sum fun j _ => inv_anti₀ hn (le_add_of_nonneg_right (Nat.cast_nonneg j))
      _ = _ := by simp [div_eq_mul_inv]
  have hlow (n : ℕ) : 0 ≤ poisson_digamma (y + n) - poisson_digamma (x + n) := by
    apply sub_nonneg.mpr
    apply poisson_digamma_mono
    · exact mem_Ioi.mpr (by positivity)
    · exact mem_Ioi.mpr (by linarith : 0 < y + (n : ℝ))
    · exact add_le_add hxy le_rfl
  have ht : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul (k : ℝ))
    hlow hupper

private theorem poisson_digamma_series {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hs : Summable (fun n : ℕ => (x + (n : ℝ))⁻¹ - (y + (n : ℝ))⁻¹)) :
    (∑' n : ℕ, ((x + (n : ℝ))⁻¹ - (y + (n : ℝ))⁻¹)) = poisson_digamma y - poisson_digamma x := by
  have h := (tendsto_const_nhds (x := poisson_digamma y - poisson_digamma x)).sub
    (poisson_digamma_gap_tendsto hx hxy)
  simp only [sub_zero] at h
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  refine h.congr fun n => ?_
  rw [Finset.sum_sub_distrib, poisson_digamma_step hx, poisson_digamma_step (hx.trans_le hxy)]
  ring

private theorem poisson_kernel_div {σ R : ℝ} {z : ℂ} (hσ : z.re < σ) (hR : z.re < R) :
    poisson_kernel σ R z = ((R : ℂ) - σ) / (((σ : ℂ) - z) * ((R : ℂ) - z)) := by
  have hh {p : ℝ} (hp : z.re < p) : (p : ℂ) - z ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  unfold poisson_kernel
  field_simp [hh hσ, hh hR] <;> ring

private theorem poisson_square_norm {a p : ℝ} {z : ℂ} (ha : 0 < a) (hp : a ≤ p - z.re) :
    a ^ 2 + z.im ^ 2 ≤ ‖(p : ℂ) - z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p - z.re + a by linarith)]

private theorem poisson_kernel_norm_le {σ R a : ℝ} {z : ℂ} (ha : 0 < a)
    (hσ : a ≤ σ - z.re) (hR : a ≤ R - z.re) :
    ‖poisson_kernel σ R z‖ ≤ |R - σ| / (a ^ 2 + z.im ^ 2) := by
  rw [poisson_kernel_div (by linarith : z.re < σ) (by linarith : z.re < R), norm_div, norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg z.im)
  apply div_le_div_of_nonneg_left (abs_nonneg _) h
  rcases le_total ‖(σ : ℂ) - z‖ ‖(R : ℂ) - z‖ with hle | hle
  · exact (poisson_square_norm ha hσ).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _))
  · exact (poisson_square_norm ha hR).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

theorem poisson_zero_envelope {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    Summable (fun z : spectrum_zeros χ =>
      (analyticOrderNatAt χ.LFunction z.val : ℝ) * (C / (A ^ 2 + z.val.im ^ 2))) := by
  let K (t : ℝ) := C / (A ^ 2 + t ^ 2)
  have h₀ : 0 < C / A ^ 2 := div_pos hC (sq_pos_of_pos hA)
  have h₁ : 0 < C / A := div_pos hC hA
  have hK (t : ℝ) (_ : 0 ≤ t) : 0 ≤ K t := div_nonneg hC.le (by positivity)
  have hK₀ (t : ℝ) (_ : 0 ≤ t) : K t ≤ C / A ^ 2 :=
    div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hA) (le_add_of_nonneg_right (sq_nonneg t))
  have hK₁ (t : ℝ) (ht : 0 < t) : K t ≤ (C / A) / t := by
    rw [div_div]
    have hd : A * t ≤ A ^ 2 + t ^ 2 := by
      nlinarith only [sq_nonneg (A - t), mul_nonneg hA.le ht.le]
    exact div_le_div_of_nonneg_left hC.le (mul_pos hA ht) hd
  have hK₂ (t : ℝ) (ht : 0 < t) : K t ≤ C / t ^ 2 :=
    div_le_div_of_nonneg_left hC.le (sq_pos_of_pos ht) (le_add_of_nonneg_left (sq_nonneg A))
  have hs := (spectrum_weighted_tsum_le χ hχ 0 K h₀ h₁ hC hK hK₀ hK₁ hK₂).1
  simpa only [K, sub_zero, sq_abs] using hs

private def poisson_multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ := by
  classical
  exact if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then (analyticOrderNatAt χ.LFunction z : ℂ) else 0

private theorem poisson_multiplicity_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℂ → ℂ) (z : ℂ) :
    poisson_multiplicity χ z * W z = GoldbachR581.dirichletCriticalZeroTerm χ W z := by
  classical
  by_cases hs : z.re ∈ Ioo (0 : ℝ) 1
  · have hne : z ≠ 1 := by intro he; simpa [he] using hs.2
    have ha := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (Or.inl hne)
    by_cases hz : χ.LFunction z = 0
    · have hfinite : analyticOrderAt χ.LFunction z ≠ ⊤ := by
        intro he
        exact (GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z) (by rw [ha.meromorphicOrderAt_eq, he]; rfl)
      have hm : GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
        apply WithTop.coe_injective
        rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hfinite]
        simp
      simp [poisson_multiplicity, GoldbachR581.dirichletCriticalZeroTerm, hs, hs.1, hs.2, hz, hm]
    · have hm : GoldbachR581.dirichletOrder χ z = 0 := by
        simp [GoldbachR581.dirichletOrder, GoldbachR581.order_eq_zero_of_analytic_nonzero ha hz]
      simp [poisson_multiplicity, GoldbachR581.dirichletCriticalZeroTerm, hs, hz, hm]
  · simp [poisson_multiplicity, GoldbachR581.dirichletCriticalZeroTerm, hs,
      show ¬ (0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) from fun h => hs ⟨h.1, h.2.1⟩]

private theorem poisson_kernel_sum_norm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    Summable (fun z : ℂ => ‖poisson_multiplicity χ z * poisson_kernel σ R z‖) := by
  classical
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℝ) *
    ((|R - σ| + 1) / ((σ - 1) ^ 2 + z.im ^ 2))
  have hS : Summable (S.indicator G) := (summable_subtype_iff_indicator (s := S)).mp
    (poisson_zero_envelope hχ (A := σ - 1) (C := |R - σ| + 1) (by linarith) (by positivity))
  refine hS.of_nonneg_of_le (fun z => norm_nonneg _) fun z => ?_
  by_cases hz : z ∈ S
  · have hz' : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := hz
    rw [poisson_multiplicity, ite_eq_left hz', norm_mul, Complex.norm_natCast, indicator_of_mem hz]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (poisson_kernel_norm_le (a := σ - 1) (by linarith) (by linarith [hz'.2.1])
      (by linarith [hz'.2.1])).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have hn : ¬ (0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) := hz
    simp [poisson_multiplicity, hn, indicator_of_notMem hz]

private def poisson_parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ := by
  classical
  exact if χ.Even then 0 else 1

private theorem poisson_parity_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) : 0 ≤ poisson_parity χ := by
  classical
  unfold poisson_parity
  split_ifs <;> norm_num

private theorem poisson_trivial_zero {q : ℕ} (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    GoldbachR581.dirichletTrivialZero χ n = -((poisson_parity χ + 2 * (n : ℝ) : ℝ) : ℂ) := by
  classical
  by_cases he : χ.Even <;> simp [GoldbachR581.dirichletTrivialZero, poisson_parity, hq, he, add_comm]

private theorem poisson_trivial_sum_norm {q : ℕ} (hq : q ≠ 1) (χ : DirichletCharacter ℂ q)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    Summable (fun n : ℕ => ‖poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)‖) := by
  have hs : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  refine (hs.mul_left |R - σ|).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rw [poisson_trivial_zero hq]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hχ := poisson_parity_nonneg χ
  have hB : 0 < (n : ℝ) + 1 := by positivity
  have h := poisson_kernel_norm_le (σ := σ) (R := R)
    (z := -((poisson_parity χ + 2 * (n : ℝ) : ℝ) : ℂ)) hB
    (by simp only [Complex.neg_re, Complex.ofReal_re]; linarith)
    (by simp only [Complex.neg_re, Complex.ofReal_re]; linarith)
  simpa only [Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), div_eq_mul_inv] using h

private theorem poisson_euler_term {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℝ) (n : ℕ) :
    LSeries.term (SmoothingLimit.smoothlimit_gm_coefficient χ) (p : ℂ) n =
      SmoothingLimit.smoothlimit_gm_coefficient χ n * (Real.exp (-p * Real.log (n : ℝ)) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [SmoothingLimit.smoothlimit_gm_coefficient]
  · have hf : SmoothingLimit.smoothlimit_gm_coefficient χ 0 = 0 := by
      simp [SmoothingLimit.smoothlimit_gm_coefficient]
    have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    rw [LSeries.term_def₀ hf, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), hlog,
      Complex.ofReal_exp]
    push_cast
    ring_nf

private theorem poisson_euler_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => LSeries.term (SmoothingLimit.smoothlimit_gm_coefficient χ) (p : ℂ) n) :=
  χ.LSeriesSummable_twist_vonMangoldt (s := (p : ℂ)) (by simpa using hp)

private theorem poisson_euler_logderiv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℝ} (hp : 1 < p) :
    LSeries (SmoothingLimit.smoothlimit_gm_coefficient χ) (p : ℂ) = -logDeriv χ.LFunction (p : ℂ) := by
  have ht : 1 < (p : ℂ).re := by simpa using hp
  rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries ht, χ.LFunction_eq_LSeries ht, ← neg_div]
  exact χ.LSeries_twist_vonMangoldt_eq ht

private theorem poisson_euler_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ R : ℝ} (hσ : 1 < σ) (hR : 1 < R) :
    (∑' n : ℕ, SmoothingLimit.smoothlimit_gm_coefficient χ n *
      (poisson_base σ R 0 (Real.log (n : ℝ)) : ℂ)) =
      -logDeriv χ.LFunction (σ : ℂ) + logDeriv χ.LFunction (R : ℂ) := by
  have h (n : ℕ) : SmoothingLimit.smoothlimit_gm_coefficient χ n *
      (poisson_base σ R 0 (Real.log (n : ℝ)) : ℂ) =
     LSeries.term (SmoothingLimit.smoothlimit_gm_coefficient χ) (σ : ℂ) n -
      LSeries.term (SmoothingLimit.smoothlimit_gm_coefficient χ) (R : ℂ) n := by
    rw [poisson_base_eq_exp (Real.log_natCast_nonneg n), sub_zero, Complex.ofReal_sub, mul_sub,
      poisson_euler_term χ σ n, poisson_euler_term χ R n]
  simp_rw [h]
  rw [(poisson_euler_summable χ hσ).tsum_sub (poisson_euler_summable χ hR)]
  change LSeries _ (σ : ℂ) - LSeries _ (R : ℂ) = _
  rw [poisson_euler_logderiv χ hσ, poisson_euler_logderiv χ hR, sub_neg_eq_add]

private theorem poisson_explicit_actual {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hχ : χ.IsPrimitive) (hgrh : SmoothingLimit.smoothlimit_grh)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    (∑' z : ℂ, poisson_multiplicity χ z * poisson_kernel σ R z) =
      logDeriv χ.LFunction (σ : ℂ) - logDeriv χ.LFunction (R : ℂ) -
        ∑' n : ℕ, poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n) := by
  have hc := (poisson_euler_summable χ hσ).norm
  simp_rw [poisson_euler_term] at hc
  have hz (z : ℂ) (h : poisson_multiplicity χ z ≠ 0) : z.re ≤ 1 := by
    classical
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact hz.2.1.le
    · exact (h (by simp [poisson_multiplicity, hz])).elim
  have ht (n : ℕ) : (GoldbachR581.dirichletTrivialZero χ n).re ≤ 1 :=
    (GoldbachR581.dirichletTrivialZero_re_nonpos χ n).trans (by norm_num)
  have hf := poisson_explicit_of_compact hσ hσR hz ht hc (poisson_kernel_sum_norm hχ hσ hσR)
    (poisson_trivial_sum_norm hq χ hσ hσR)
  have he := hf (by
    intro w hw a b ha hs hsum
    let v : ℝ → ℂ := fun x => (w x : ℂ)
    have hv : Continuous v := Complex.continuous_ofReal.comp hw
    have hsv : tsupport v ⊆ Icc a b := by
      refine (closure_mono ?_).trans hs
      intro x hx hwx
      exact hx (by simp [v, hwx])
    have hW : SmoothingLimit.smoothlimit_laplace v = poisson_laplace w := rfl
    have hsum' : Summable (fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ
        (SmoothingLimit.smoothlimit_laplace v) z‖) := by
      simpa only [hW, ← poisson_multiplicity_term] using hsum
    have he := SmoothingLimit.smoothlimit_gm_continuous_formula hgrh hχ hv ha hsv hsum'
    simpa only [SmoothingLimit.smoothlimit_primeSum, v, hq, ite_false, hW, zero_sub,
      ← poisson_multiplicity_term] using he)
  rw [poisson_euler_sum χ hσ (hσ.trans_le hσR)] at he
  linear_combination he

private theorem poisson_trivial_real_term {q : ℕ} (hq : q ≠ 1) (χ : DirichletCharacter ℂ q)
    (σ R : ℝ) (n : ℕ) :
    (poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)).re =
      (1 / 2) * ((((σ + poisson_parity χ) / 2) + (n : ℝ))⁻¹ -
        (((R + poisson_parity χ) / 2) + (n : ℝ))⁻¹) := by
  simp only [poisson_kernel, poisson_trivial_zero hq, sub_neg_eq_add, ← Complex.ofReal_add,
    ← Complex.ofReal_inv, Complex.sub_re, Complex.ofReal_re]
  have he (p : ℝ) : p + (poisson_parity χ + 2 * (n : ℝ)) =
      2 * ((p + poisson_parity χ) / 2 + (n : ℝ)) := by ring
  rw [he σ, he R, mul_inv_rev, mul_inv_rev]
  ring

private theorem poisson_trivial_real_tsum {q : ℕ} (hq : q ≠ 1) (χ : DirichletCharacter ℂ q)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    (∑' n : ℕ, poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)).re =
      (logDeriv χ.gammaFactor (R : ℂ)).re - (logDeriv χ.gammaFactor (σ : ℂ)).re := by
  classical
  let u := (σ + poisson_parity χ) / 2
  let v := (R + poisson_parity χ) / 2
  let f (n : ℕ) := (u + (n : ℝ))⁻¹ - (v + (n : ℝ))⁻¹
  have hu : 0 < u := by dsimp [u]; linarith [poisson_parity_nonneg χ]
  have huv : u ≤ v := by dsimp [u, v]; linarith
  have ht := (poisson_trivial_sum_norm hq χ hσ hσR).of_norm
  have ht' : Summable (fun n : ℕ => (poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)).re) :=
    Complex.reCLM.summable ht
  have hterm (n : ℕ) : (poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)).re = (1 / 2) * f n :=
    poisson_trivial_real_term hq χ σ R n
  have hf : Summable f := ((ht'.congr hterm).mul_left (2 : ℝ)).congr (fun n => by ring)
  have hΓ {p : ℝ} (hp : 0 < p) : (logDeriv χ.gammaFactor (p : ℂ)).re =
      (-(Complex.log (Real.pi : ℂ)).re + poisson_digamma ((p + poisson_parity χ) / 2)) / 2 := by
    rw [GoldbachR581.logDeriv_gammaFactor_eq_digamma
      (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (z := (p : ℂ)) (by simpa using hp))]
    have he : ((p : ℂ) + (if χ.Even then (0 : ℂ) else 1)) / 2 =
        (((p + poisson_parity χ) / 2 : ℝ) : ℂ) := by
      by_cases hp : χ.Even <;> simp [poisson_parity, hp]
    rw [he, Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, poisson_digamma]
  rw [Complex.re_tsum ht, tsum_congr hterm, hf.tsum_mul_left, poisson_digamma_series hu huv hf,
    hΓ (by linarith : 0 < σ), hΓ (by linarith : 0 < R)]
  dsimp [u, v]
  ring

theorem poisson_completed_logderiv {q : ℕ} [NeZero q] (hq : q ≠ 1)
    (χ : DirichletCharacter ℂ q) {p : ℝ} (hp : 1 < p) :
    logDeriv (DirichletCharacter.completedLFunction χ) (p : ℂ) =
      logDeriv χ.LFunction (p : ℂ) + logDeriv χ.gammaFactor (p : ℂ) := by
  have hp' : 1 < (p : ℂ).re := by simpa using hp
  have hne : (p : ℂ) ≠ 1 := fun h => by simp [h] at hp'
  have hG := GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (zero_lt_one.trans hp')
  have hD : Differentiable ℂ (fun z => (χ.gammaFactor z)⁻¹) := by
    rcases χ.even_or_odd with he | ho
    · simp_rw [he.gammaFactor_def]
      exact Complex.differentiable_Gammaℝ_inv
    · simp_rw [ho.gammaFactor_def]
      exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have hΓd : DifferentiableAt ℂ χ.gammaFactor (p : ℂ) := by
    have h := (hD (p : ℂ)).inv (inv_ne_zero hG)
    change DifferentiableAt ℂ (fun z => ((χ.gammaFactor z)⁻¹)⁻¹) (p : ℂ) at h
    simpa only [inv_inv] using h
  have hl : χ.LFunction = (fun z => DirichletCharacter.completedLFunction χ z / χ.gammaFactor z) :=
    funext (fun z => χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hq))
  have he : logDeriv χ.LFunction (p : ℂ) =
      logDeriv (DirichletCharacter.completedLFunction χ) (p : ℂ) - logDeriv χ.gammaFactor (p : ℂ) := by
    rw [hl, logDeriv_fun_div (p : ℂ) (χ.completedLFunction_ne_zero_of_one_le_re (Or.inr hne) hp'.le)
      hG (χ.differentiableAt_completedLFunction _ (Or.inr hq) (Or.inl hne)) hΓd]
  linear_combination -he

/-- The full Poisson sum of a single primitive character. The height parameter `A`
is measured from the critical line. -/
def poisson_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (A : ℝ) : ℝ :=
  ∑' z : spectrum_zeros χ,
    (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2))

private theorem poisson_critical_transfer {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    let k := fun z : spectrum_zeros χ =>
      (analyticOrderNatAt χ.LFunction z.val : ℂ) * poisson_kernel σ R z.val
    Summable k ∧ (∑' z : ℂ, poisson_multiplicity χ z * poisson_kernel σ R z) = ∑' z, k z := by
  classical
  dsimp only
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let F (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℂ) * poisson_kernel σ R z
  have hterm (z : ℂ) : poisson_multiplicity χ z * poisson_kernel σ R z = S.indicator F z := by
    by_cases hz : z ∈ S
    · have hr : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := hz
      simp [F, poisson_multiplicity, hr, indicator_of_mem hz]
    · have hr : ¬ (0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) := hz
      simp [poisson_multiplicity, hr, indicator_of_notMem hz]
  have hs := (poisson_kernel_sum_norm hχ hσ hσR).of_norm.congr hterm
  simp_rw [hterm]
  refine ⟨(summable_subtype_iff_indicator (s := S)).2 hs, ?_⟩
  rw [← tsum_subtype]
  rfl

private theorem poisson_inverse_re {z : ℂ} (hz : z.re = 1 / 2) (p : ℝ) :
    (((p : ℂ) - z)⁻¹).re = (p - 1 / 2) / ((p - 1 / 2) ^ 2 + z.im ^ 2) := by
  simp [Complex.inv_re, Complex.normSq_apply, hz, pow_two]

private theorem poisson_critical_real_tsum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hgrh : SmoothingLimit.smoothlimit_grh)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    (∑' z : ℂ, poisson_multiplicity χ z * poisson_kernel σ R z).re =
      poisson_mass χ (σ - 1 / 2) - poisson_mass χ (R - 1 / 2) := by
  obtain ⟨hs, ht⟩ := poisson_critical_transfer hχ hσ hσR
  rw [ht, Complex.re_tsum hs]
  have he (z : spectrum_zeros χ) :
      ((analyticOrderNatAt χ.LFunction z.val : ℂ) * poisson_kernel σ R z.val).re =
        (analyticOrderNatAt χ.LFunction z.val : ℝ) *
          ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + z.val.im ^ 2)) -
        (analyticOrderNatAt χ.LFunction z.val : ℝ) *
          ((R - 1 / 2) / ((R - 1 / 2) ^ 2 + z.val.im ^ 2)) := by
    have hz : z.val.re = 1 / 2 := GoldbachR581.Triangular.re_eq_half_of_grh hgrh hχ
      z.property.1 z.property.2.1 z.property.2.2
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      poisson_kernel, Complex.sub_re, poisson_inverse_re hz, mul_sub]
  simp_rw [he]
  exact (poisson_zero_envelope hχ (A := σ - 1 / 2) (C := σ - 1 / 2) (by linarith) (by linarith)).tsum_sub
    (poisson_zero_envelope hχ (A := R - 1 / 2) (C := R - 1 / 2) (by linarith) (by linarith))

private theorem poisson_difference_ordered {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hχ : χ.IsPrimitive) (hgrh : SmoothingLimit.smoothlimit_grh)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    poisson_mass χ (σ - 1 / 2) - poisson_mass χ (R - 1 / 2) =
      (logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ)).re -
        (logDeriv (DirichletCharacter.completedLFunction χ) (R : ℂ)).re := by
  have h := congrArg Complex.re (poisson_explicit_actual hq hχ hgrh hσ hσR)
  simp only [Complex.sub_re] at h
  rw [poisson_critical_real_tsum hχ hgrh hσ hσR, poisson_trivial_real_tsum hq χ hσ hσR] at h
  rw [poisson_completed_logderiv hq χ hσ, poisson_completed_logderiv hq χ (hσ.trans_le hσR),
    Complex.add_re, Complex.add_re]
  linarith only [h]

/-- The finite difference of the two full Poisson sums equals the difference of
the real logarithmic derivatives of the completed Dirichlet L-function. -/
theorem poisson_difference {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hχ : χ.IsPrimitive) (hgrh : SmoothingLimit.smoothlimit_grh)
    {σ R : ℝ} (hσ : 1 < σ) (hR : 1 < R) :
    poisson_mass χ (σ - 1 / 2) - poisson_mass χ (R - 1 / 2) =
      (logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ)).re -
        (logDeriv (DirichletCharacter.completedLFunction χ) (R : ℂ)).re := by
  rcases le_total σ R with h | h
  · exact poisson_difference_ordered hq hχ hgrh hσ h
  · linarith only [poisson_difference_ordered hq hχ hgrh hR h]

end DirichletPoisson

end


namespace PrimitiveQuadratic

open MeasureTheory
open scoped BigOperators

/-- Mellin multiplier of the ordinary quadratic weight. -/
noncomputable def primitive_beta (z : ℂ) : ℂ :=
  ((z + 1) * (z + 2))⁻¹

private theorem primitive_beta_polynomial (t : ℝ) :
    ((193 / 100 : ℝ) ^ 2 + t ^ 2) ^ 2 ≤
      ((3 / 2 : ℝ) ^ 2 + t ^ 2) * ((5 / 2 : ℝ) ^ 2 + t ^ 2) := by
  nlinarith only [sq_nonneg t]

/-- The quadratic multiplier is dominated by a Poisson kernel at real offset `193/100`. -/
theorem primitive_beta_norm_le (z : ℂ) (hz : z.re = 1 / 2) :
    ‖primitive_beta z‖ ≤ 1 / ((193 / 100 : ℝ) ^ 2 + z.im ^ 2) := by
  have hnorm : (193 / 100 : ℝ) ^ 2 + z.im ^ 2 ≤ ‖(z + 1) * (z + 2)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
    simpa only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, show (2 : ℂ).re = (2 : ℝ) by norm_num,
      show (2 : ℂ).im = 0 by norm_num, add_zero, hz, pow_two,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num] using primitive_beta_polynomial z.im
  rw [primitive_beta, norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hnorm

end PrimitiveQuadratic


noncomputable section

open Filter Function MeasureTheory Set

namespace BetaKernel

def base (X u : ℝ) : ℝ :=
  max 0 ((Real.exp u / X) * (1 - Real.exp u / X))

def auxA (X : ℝ) : ℝ := (8 / 3) * (2 - X) / X ^ 2

def auxB (X : ℝ) : ℝ := 6 * (X - 4 / 3) / X ^ 2

def window (X u : ℝ) : ℝ :=
  base X u - auxA X * base (4 / 3) u - auxB X * base 2 u

theorem betalap_base_eq_poly {X u : ℝ} (hX : 0 < X) (hu : u ≤ Real.log X) :
    base X u = (Real.exp u / X) * (1 - Real.exp u / X) := by
  have he : Real.exp u ≤ X := by
    simpa [Real.exp_log hX] using Real.exp_le_exp.mpr hu
  have hq : Real.exp u / X ≤ 1 := (div_le_iff₀ hX).2 (by simpa using he)
  exact max_eq_right (mul_nonneg (div_nonneg (Real.exp_pos _).le hX.le) (sub_nonneg.mpr hq))

theorem betalap_base_eq_zero {X u : ℝ} (hX : 0 < X) (hu : Real.log X ≤ u) :
    base X u = 0 := by
  have he : X ≤ Real.exp u := by
    simpa [Real.exp_log hX] using Real.exp_le_exp.mpr hu
  have hq : 1 ≤ Real.exp u / X := (le_div_iff₀ hX).2 (by simpa using he)
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (Real.exp_pos _).le hX.le) (sub_nonpos.mpr hq))

private theorem betalap_cut_exp (a c : ℂ) (t : ℝ) (ha : 0 < a.re) :
    Integrable ((Iic t).indicator (fun u : ℝ => c * Complex.exp (a * (u : ℂ)))) ∧
    (∫ u : ℝ, (Iic t).indicator (fun v : ℝ => c * Complex.exp (a * (v : ℂ))) u) =
      c * (Complex.exp (a * (t : ℂ)) / a) := by
  refine ⟨(integrable_indicator_iff measurableSet_Iic).2
    ((integrableOn_exp_mul_complex_Iic ha t).const_mul c), ?_⟩
  rw [integral_indicator measurableSet_Iic, integral_const_mul, integral_exp_mul_complex_Iic ha]

theorem betalap_base_transform (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    Integrable (fun u : ℝ => (base X u : ℂ) * Complex.exp (s * (u : ℂ))) ∧
    (∫ u : ℝ, (base X u : ℂ) * Complex.exp (s * (u : ℂ))) =
      (X : ℂ) ^ s / ((s + 1) * (s + 2)) := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h1 : 0 < (s + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have h2 : 0 < (s + 2).re := by norm_num [Complex.add_re]; linarith
  obtain ⟨hi1, hL1⟩ := betalap_cut_exp (s + 1) ((X : ℂ)⁻¹) (Real.log X) h1
  obtain ⟨hi2, hL2⟩ := betalap_cut_exp (s + 2) (((X : ℂ) ^ 2)⁻¹) (Real.log X) h2
  have he (u : ℝ) : (base X u : ℂ) * Complex.exp (s * (u : ℂ)) =
      (Iic (Real.log X)).indicator
        (fun v : ℝ => (X : ℂ)⁻¹ * Complex.exp ((s + 1) * (v : ℂ))) u -
      (Iic (Real.log X)).indicator
        (fun v : ℝ => ((X : ℂ) ^ 2)⁻¹ * Complex.exp ((s + 2) * (v : ℂ))) u := by
    by_cases hu : u ≤ Real.log X
    · simp only [indicator_of_mem (show u ∈ Iic (Real.log X) from hu)]
      rw [betalap_base_eq_poly hX hu]
      push_cast
      simp only [add_mul, one_mul, two_mul, Complex.exp_add, div_eq_mul_inv, inv_pow]
      ring
    · simp [indicator_of_notMem (show u ∉ Iic (Real.log X) from hu),
        betalap_base_eq_zero hX (le_of_not_ge hu)]
  refine ⟨(hi1.sub hi2).congr (Eventually.of_forall fun u => (he u).symm), ?_⟩
  simp_rw [he]
  rw [integral_sub hi1 hi2, hL1, hL2]
  have hlog : Complex.exp (Real.log X : ℂ) = (X : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hX]
  have hn1 : s + 1 ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h1
    exact (lt_irrefl 0) h1
  have hn2 : s + 2 ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h2
    exact (lt_irrefl 0) h2
  rw [Complex.cpow_def_of_ne_zero hXc, ← Complex.ofReal_log hX.le,
    mul_comm (Real.log X : ℂ) s]
  simp only [add_mul, one_mul, two_mul, Complex.exp_add, hlog]
  field_simp [hXc, hn1, hn2] <;> ring

theorem betalap_base_integrable (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    Integrable (fun u : ℝ => (base X u : ℂ) * Complex.exp (s * (u : ℂ))) :=
  (betalap_base_transform X s hX hs).1

theorem betalap_base_laplace (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    (∫ u : ℝ, (base X u : ℂ) * Complex.exp (s * (u : ℂ))) =
      (X : ℂ) ^ s / ((s + 1) * (s + 2)) :=
  (betalap_base_transform X s hX hs).2

theorem betalap_window_transform (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    Integrable (fun u : ℝ => (window X u : ℂ) * Complex.exp (s * (u : ℂ))) ∧
    (∫ u : ℝ, (window X u : ℂ) * Complex.exp (s * (u : ℂ))) =
      ((X : ℂ) ^ s - (auxA X : ℂ) * ((4 : ℂ) / 3) ^ s -
        (auxB X : ℂ) * (2 : ℂ) ^ s) / ((s + 1) * (s + 2)) := by
  obtain ⟨hi1, hL1⟩ := betalap_base_transform X s hX hs
  obtain ⟨hi2, hL2⟩ := betalap_base_transform (4 / 3) s (by norm_num) hs
  obtain ⟨hi3, hL3⟩ := betalap_base_transform 2 s (by norm_num) hs
  have he (u : ℝ) : (window X u : ℂ) * Complex.exp (s * (u : ℂ)) =
      (base X u : ℂ) * Complex.exp (s * (u : ℂ)) -
        (auxA X : ℂ) * ((base (4 / 3) u : ℂ) * Complex.exp (s * (u : ℂ))) -
        (auxB X : ℂ) * ((base 2 u : ℂ) * Complex.exp (s * (u : ℂ))) := by
    unfold window
    push_cast
    ring
  have hiA := hi2.const_mul (auxA X : ℂ)
  have hiB := hi3.const_mul (auxB X : ℂ)
  refine ⟨((hi1.sub hiA).sub hiB).congr
    (Eventually.of_forall fun u => (he u).symm), ?_⟩
  simp_rw [he]
  have hsub := integral_sub (hi1.sub hiA) hiB
  simp only [Pi.sub_apply] at hsub
  rw [hsub, integral_sub hi1 hiA, integral_const_mul, integral_const_mul, hL1, hL2, hL3]
  push_cast
  ring

theorem betalap_window_laplace (X : ℝ) (s : ℂ) (hX : 0 < X) (hs : -1 < s.re) :
    (∫ u : ℝ, (window X u : ℂ) * Complex.exp (s * (u : ℂ))) =
      ((X : ℂ) ^ s - (auxA X : ℂ) * ((4 : ℂ) / 3) ^ s -
        (auxB X : ℂ) * (2 : ℂ) ^ s) / ((s + 1) * (s + 2)) :=
  (betalap_window_transform X s hX hs).2

theorem betalap_window_continuous (X : ℝ) : Continuous (window X) := by
  unfold window base
  fun_prop

theorem betalap_window_zero_left {X u : ℝ} (hX : 2 ≤ X)
    (hu : u ≤ Real.log (4 / 3)) : window X u = 0 := by
  have hXp : 0 < X := by linarith
  have h4 : (0 : ℝ) < 4 / 3 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hu2 : u ≤ Real.log 2 := hu.trans (Real.log_le_log h4 (by norm_num))
  have huX : u ≤ Real.log X := hu2.trans (Real.log_le_log h2 hX)
  rw [window, betalap_base_eq_poly hXp huX, betalap_base_eq_poly h4 hu,
    betalap_base_eq_poly h2 hu2, auxA, auxB]
  field_simp [hXp.ne'] <;> ring

theorem betalap_window_zero_right {X u : ℝ} (hX : 2 ≤ X)
    (hu : Real.log X ≤ u) : window X u = 0 := by
  have hXp : 0 < X := by linarith
  have h4 : (0 : ℝ) < 4 / 3 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hu2 : Real.log 2 ≤ u := (Real.log_le_log h2 hX).trans hu
  have hu4 : Real.log (4 / 3) ≤ u := (Real.log_le_log h4 (by norm_num)).trans hu2
  rw [window, betalap_base_eq_zero hXp hu, betalap_base_eq_zero h4 hu4,
    betalap_base_eq_zero h2 hu2]
  ring

theorem betalap_window_support {X : ℝ} (hX : 2 ≤ X) :
    tsupport (window X) ⊆ Icc (Real.log (4 / 3)) (Real.log X) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  exact ⟨le_of_not_gt (fun h => hu (betalap_window_zero_left hX h.le)),
    le_of_not_gt (fun h => hu (betalap_window_zero_right hX h.le))⟩

theorem betalap_window_log_eq_base (X n : ℝ) (hn : 2 ≤ n) :
    window X (Real.log n) = base X (Real.log n) := by
  have h4 : (0 : ℝ) < 4 / 3 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hl := Real.log_le_log h2 hn
  have hl4 : Real.log (4 / 3) ≤ Real.log n := (Real.log_le_log h4 (by norm_num)).trans hl
  rw [window, betalap_base_eq_zero h4 hl4, betalap_base_eq_zero h2 hl]
  ring

theorem betalap_window_compactSupport {X : ℝ} (hX : 2 ≤ X) :
    HasCompactSupport (window X) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (betalap_window_support hX)

theorem betalap_window_integrable (X : ℝ) (s : ℂ) (hX : 2 ≤ X) :
    Integrable (fun u : ℝ => (window X u : ℂ) * Complex.exp (s * (u : ℂ))) := by
  apply Continuous.integrable_of_hasCompactSupport
    ((Complex.continuous_ofReal.comp (betalap_window_continuous X)).mul (by fun_prop))
  exact (betalap_window_compactSupport hX).mono (fun u hu h => hu (by simp [h]))

theorem betalap_aux_bound {X : ℝ} (hX : 2 ≤ X) :
    Real.sqrt (4 / 3) * |auxA X| + Real.sqrt 2 * |auxB X| < 12 / X := by
  have hXp : 0 < X := by linarith
  have hA : |auxA X| ≤ (8 / 3) / X := by
    unfold auxA
    rw [abs_div, abs_of_nonneg (sq_nonneg X), abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 8 / 3 by norm_num), abs_of_nonpos (sub_nonpos.mpr hX)]
    calc
      _ ≤ (8 / 3) * X / X ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg X)
      _ = _ := by field_simp [hXp.ne']
  have hB : |auxB X| ≤ 6 / X := by
    unfold auxB
    rw [abs_div, abs_of_nonneg (sq_nonneg X), abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num),
      abs_of_nonneg (show 0 ≤ X - 4 / 3 by linarith)]
    calc
      _ ≤ 6 * X / X ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg X)
      _ = _ := by field_simp [hXp.ne']
  have hs4 : Real.sqrt (4 / 3) ≤ 6 / 5 := Real.sqrt_le_iff.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 10 / 7 := Real.sqrt_le_iff.mpr (by norm_num)
  calc
    _ ≤ (6 / 5) * ((8 / 3) / X) + (10 / 7) * (6 / X) := by
      exact add_le_add
        (mul_le_mul hs4 hA (abs_nonneg _) (by norm_num))
        (mul_le_mul hs2 hB (abs_nonneg _) (by norm_num))
    _ = ((6 / 5) * (8 / 3) + (10 / 7) * 6) / X := by ring
    _ < _ := (div_lt_div_iff_of_pos_right hXp).2 (by norm_num)

end BetaKernel






namespace BetaWindow

open Real Set

noncomputable def base (X u : ℝ) : ℝ :=
  max 0 (Real.exp u / X * (1 - Real.exp u / X))

noncomputable def coefA (X : ℝ) : ℝ := (8/3)*(2-X)/X^2
noncomputable def coefB (X : ℝ) : ℝ := 6*(X-4/3)/X^2
noncomputable def win (X u : ℝ) : ℝ := base X u - coefA X*base (4/3) u - coefB X*base 2 u

theorem base_full {X u : ℝ} (hX : 0 < X) (hx : exp u ≤ X) :
    base X u = exp u/X*(1-exp u/X) := by
  unfold base
  rw [max_eq_right]
  exact mul_nonneg (div_nonneg (exp_pos _).le hX.le) (sub_nonneg.mpr ((div_le_one hX).mpr hx))

theorem base_empty {X u : ℝ} (hX : 0 < X) (hx : X ≤ exp u) : base X u = 0 := by
  unfold base
  rw [max_eq_left]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (exp_pos _).le hX.le)
    (sub_nonpos.mpr ((one_le_div hX).mpr hx))

theorem window_low {X u : ℝ} (hX : 2 ≤ X) (ht : exp u ≤ 4/3) : win X u = 0 := by
  have hx : 0 < X := by linarith
  unfold win
  rw [base_full hx (by linarith), base_full (by norm_num : 0 < (4/3:ℝ)) ht,
    base_full (by norm_num : 0 < (2:ℝ)) (by linarith)]
  unfold coefA coefB
  field_simp [hx.ne']
  ring

theorem window_middle {X u : ℝ} (hX : 2 ≤ X) (hl : 4/3 ≤ exp u) (hu : exp u ≤ 2) :
    win X u = (X-2)*(exp u)*(3*(exp u)-4)/(2*X^2) := by
  have hx : 0 < X := by linarith
  unfold win
  rw [base_full hx (hu.trans hX), base_empty (by norm_num : 0 < (4/3:ℝ)) hl,
    base_full (by norm_num : 0 < (2:ℝ)) hu]
  unfold coefB
  field_simp [hx.ne'] <;> ring

theorem window_high {X u : ℝ} (ht : 2 ≤ exp u) : win X u = base X u := by
  unfold win
  rw [base_empty (by norm_num : 0 < (4/3:ℝ)) (by linarith),
      base_empty (by norm_num : 0 < (2:ℝ)) ht]
  ring

theorem bounds {X : ℝ} (hX : 2 ≤ X) (u : ℝ) : 0 ≤ win X u ∧ win X u ≤ base X u := by
  have hpos : 0 ≤ base X u := le_max_left _ _
  by_cases hl : exp u ≤ 4/3
  · rw [window_low hX hl]
    exact ⟨le_rfl,hpos⟩
  by_cases hu : exp u ≤ 2
  · constructor
    · rw [window_middle hX (le_of_not_ge hl) hu]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) (by linarith)) (by positivity)
    · unfold win
      rw [base_empty (by norm_num : 0 < (4/3:ℝ)) (le_of_not_ge hl),mul_zero,sub_zero]
      have hb : 0 ≤ coefB X := div_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
      exact sub_le_self _ (mul_nonneg hb (le_max_left _ _))
  · rw [window_high (le_of_not_ge hu)]
    exact ⟨hpos,le_rfl⟩

theorem quarter (X u : ℝ) : base X u ≤ 1/4 := by
  unfold base
  apply max_le (by norm_num)
  nlinarith only [sq_nonneg (exp u/X-1/2)]

theorem continuous (X : ℝ) : Continuous (win X) := by
  unfold win base
  fun_prop

theorem support {X : ℝ} (hx : 2 ≤ X) :
    tsupport (fun u => (win X u : ℂ)) ⊆ Icc (log (4/3 : ℝ)) (log X) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hmem : (win X u : ℂ) ≠ 0 := hu
  constructor
  · by_contra! h
    have ht : exp u ≤ 4/3 := (lt_of_lt_of_eq (exp_lt_exp.mpr h) (exp_log (by norm_num))).le
    exact hmem (by rw [window_low hx ht]; norm_num)
  · by_contra! h
    have hp : 0 < X := by linarith
    have ht : X ≤ exp u := by simpa [exp_log hp] using (exp_le_exp.mpr h.le)
    exact hmem (by rw [window_high (hx.trans ht),base_empty hp ht]; norm_num)

theorem integer_weight {X : ℝ} {n : ℕ} (hX : 0 < X) (hn : 2 ≤ n) :
    win X (log (n:ℝ)) = if (n:ℝ) ≤ X then ((n:ℝ)/X)*(1-(n:ℝ)/X) else 0 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [window_high (by rw [exp_log hn0]; exact_mod_cast hn)]
  split_ifs with h
  · rw [base_full hX (by simpa [exp_log hn0] using h),exp_log hn0]
  · exact base_empty hX (by rw [exp_log hn0]; exact le_of_not_ge h)

theorem correction {X : ℝ} (hX : 2 ≤ X) :
    |coefA X| * sqrt (4/3:ℝ) + |coefB X| * sqrt 2 ≤ 12/X := by
  have hx : 0 < X := by linarith
  have hA : coefA X ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num) (by linarith)) (sq_nonneg X)
  have hB : 0 ≤ coefB X := div_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have hs1 : sqrt (4/3:ℝ) ≤ 7/6 := by nlinarith [sq_sqrt (by norm_num : 0 ≤ (4/3:ℝ))]
  have hs2 : sqrt 2 ≤ 10/7 := by nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ |coefA X| * (7/6) + |coefB X| * (10/7) := add_le_add
      (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hs2 (abs_nonneg _))
    _ ≤ _ := by
      rw [abs_of_nonpos hA,abs_of_nonneg hB]
      unfold coefA coefB
      field_simp [hx.ne']
      nlinarith only [hX, sq_nonneg X, mul_nonneg (show 0 ≤ X by linarith) (show 0 ≤ X-2 by linarith)]

end BetaWindow


namespace PrimitiveQuadraticBound

open Real Set MeasureTheory BetaKernel SmoothingLimit DirichletPoisson PrimitiveQuadratic
open scoped BigOperators

noncomputable def W (X : ℝ) (u : ℝ) : ℂ := (window X u : ℂ)

private theorem window_transform {X : ℝ} (hx : 2 ≤ X) {s : ℂ} (hs : s.re = 1/2) :
    ‖smoothlimit_laplace (W X) s‖ ≤ (sqrt X + 12/X)/((193/100 : ℝ)^2+s.im^2) := by
  have hX : 0 < X := by linarith
  have heq := betalap_window_laplace X s hX (by linarith)
  change ‖(∫ u : ℝ, (window X u : ℂ)*Complex.exp (s*(u:ℂ)))‖ ≤ _
  rw [heq,div_eq_mul_inv,norm_mul]
  let U : ℂ := (X : ℂ)^s
  let V : ℂ := (auxA X : ℂ)*((4:ℂ)/3)^s
  let T : ℂ := (auxB X : ℂ)*(2:ℂ)^s
  have hpos (v : ℝ) (hv : 0 < v) : ‖(v:ℂ)^s‖ = Real.sqrt v := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv, hs, ← Real.sqrt_eq_rpow]
  have hu : ‖U‖ = sqrt X := hpos X hX
  have hv : ‖V‖ = |auxA X| * sqrt (4/3:ℝ) := by
    dsimp [V]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    simpa using hpos (4/3) (by norm_num)
  have ht : ‖T‖ = |auxB X| * sqrt 2 := by
    dsimp [T]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    congr 1
    simpa using hpos 2 (by norm_num)
  have hn : ‖U - V - T‖ ≤ sqrt X+12/X := by
    have h₁ := norm_sub_le (U-V) T
    have h₂ := norm_sub_le U V
    rw [ht] at h₁
    rw [hu,hv] at h₂
    have hc := betalap_aux_bound hx
    linarith only [h₁,h₂,hc]
  change ‖U-V-T‖*‖primitive_beta s‖ ≤ _
  have hb := mul_le_mul hn (primitive_beta_norm_le s hs) (norm_nonneg _) (by positivity)
  convert hb using 1 <;> ring

theorem critical_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) {X : ℝ} (hx : 2 ≤ X) :
    let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W X))
    Summable (fun z : ℂ => ‖F z‖) ∧
      (∑' z : ℂ, ‖F z‖) ≤ (sqrt X+12/X)*(100/193)*poisson_mass χ (193/100) := by
  classical
  let B := sqrt X+12/X
  let a : ℝ := 193/100
  have ha : 0<a := by norm_num [a]
  have hpX : 0<X := by linarith
  have hB : 0<B := by unfold B; positivity
  let S := {s : ℂ | 0<s.re ∧ s.re<1 ∧ χ.LFunction s = 0}
  let G := fun z : ℂ => (analyticOrderNatAt χ.LFunction z : ℝ)*(B/(a^2+z.im^2))
  let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W X))
  have hg : Summable (S.indicator G) :=
    (summable_subtype_iff_indicator (s := S)).mp (poisson_zero_envelope hp ha hB)
  have hle (z : ℂ) : ‖F z‖ ≤ S.indicator G z := by
    change ‖GoldbachR581.dirichletCriticalZeroTerm χ _ z‖ ≤ _
    rw [←smoothlimit_gm_term_eq]
    by_cases h : z ∈ S
    · have hz : 0<z.re ∧ z.re<1 ∧ χ.LFunction z=0 := h
      rw [indicator_of_mem h, smoothlimit_gm_multiplicity, ite_eq_left hz, norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (window_transform hx (smoothlimit_gm_line grh hp hz))
        (Nat.cast_nonneg _)
    · have hz : ¬(0<z.re ∧ z.re<1 ∧ χ.LFunction z=0) := h
      simp [indicator_of_notMem h,smoothlimit_gm_multiplicity,hz]
  have hf : Summable (fun z : ℂ => ‖F z‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  refine ⟨hf, (hf.tsum_le_tsum hle hg).trans_eq ?_⟩
  rw [←tsum_subtype S G]
  unfold poisson_mass
  rw [←tsum_mul_left]
  congr 1
  funext z
  dsimp only [G,B,a]
  ring

noncomputable def psi (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
    ((((n : ℝ)/(X:ℝ)) * (1-(n:ℝ)/X) : ℝ) : ℂ)

theorem integer_sum (χ : DirichletCharacter ℂ q) {X : ℕ} (hx : 2 ≤ X) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W X) = psi χ X := by
  classical
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  unfold smoothlimit_primeSum psi
  rw [tsum_eq_sum (s := Finset.Icc 1 X)]
  · apply Finset.sum_congr rfl
    intro n hn
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).1 with h | h
    · subst n
      simp [smoothlimit_gm_coefficient]
    · have hw := BetaWindow.integer_weight (X := (X:ℝ)) hX (show 2 ≤ n by omega)
      have hnx : (n:ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      rw [ite_eq_left hnx] at hw
      change smoothlimit_gm_coefficient χ n * (BetaWindow.win X (log (n:ℝ)) : ℂ) = _
      rw [hw]
      rfl
  · intro n hn
    by_cases h : n = 0
    · subst n
      simp [smoothlimit_gm_coefficient]
    · have hbig : X < n := by simp only [Finset.mem_Icc,not_and] at hn; exact lt_of_not_ge (hn (by omega))
      have hw := BetaWindow.integer_weight (X := (X:ℝ)) hX (show 2 ≤ n by omega)
      have hl : ¬(n:ℝ) ≤ X := not_le.mpr (by exact_mod_cast hbig)
      rw [ite_eq_right hl] at hw
      change _ * (BetaWindow.win X (log (n:ℝ)) : ℂ) = 0
      rw [hw,Complex.ofReal_zero,mul_zero]

theorem beta_explicit {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) {X : ℕ} (hx : 2 ≤ X) :
    psi χ X = (if q=1 then smoothlimit_laplace (W X) 1 else 0) -
      (∑' j, smoothlimit_laplace (W X) (GoldbachR581.dirichletTrivialZero χ j)) -
      ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W X)) z := by
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  rw [←integer_sum χ hx]
  exact smoothlimit_gm_continuous_formula grh hp (Complex.continuous_ofReal.comp (betalap_window_continuous X))
    (Real.log_pos (by norm_num : (1:ℝ)<4/3)) (BetaWindow.support hx') (critical_bound grh hp hx').1

end PrimitiveQuadraticBound


open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private def poissonlimit_k (u : ℝ) : ℝ := (1 + u ^ 2)⁻¹

private def poissonlimit_w (u : ℝ) : ℝ := 2 * u / (1 + u ^ 2) ^ 2

private theorem poissonlimit_k_pos (u : ℝ) : 0 < poissonlimit_k u := by
  unfold poissonlimit_k
  positivity

private theorem poissonlimit_w_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ poissonlimit_w u := by
  unfold poissonlimit_w
  positivity

private theorem poissonlimit_k_deriv (u : ℝ) :
    HasDerivAt poissonlimit_k (-poissonlimit_w u) u := by
  have hd := (((hasDerivAt_id u).pow 2).const_add 1).inv
    (show (1 : ℝ) + u ^ 2 ≠ 0 by positivity)
  convert hd using 1
  · rfl
  · simp [poissonlimit_w, neg_div]

private theorem poissonlimit_k_cont : Continuous poissonlimit_k :=
  continuous_iff_continuousAt.mpr (fun u => (poissonlimit_k_deriv u).continuousAt)

private theorem poissonlimit_k_tendsto : Tendsto poissonlimit_k atTop (𝓝 0) := by
  have hh : Tendsto (fun u : ℝ => 1 + u ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun u => (show u ≤ 1 + u ^ 2 by nlinarith [sq_nonneg (u - 1)])) tendsto_id
  exact tendsto_inv_atTop_zero.comp hh

private theorem poissonlimit_w_tail {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn poissonlimit_w (Ioi a) ∧
      (∫ u in Ioi a, poissonlimit_w u) = poissonlimit_k a := by
  have hd (u : ℝ) (_hu : u ∈ Ici a) : HasDerivAt (-poissonlimit_k) (poissonlimit_w u) u := by
    simpa only [neg_neg] using (poissonlimit_k_deriv u).neg
  have hp (u : ℝ) (hu : u ∈ Ioi a) : 0 ≤ poissonlimit_w u :=
    poissonlimit_w_nonneg (ha.trans (mem_Ioi.mp hu).le)
  have ht : Tendsto (fun u => -poissonlimit_k u) atTop (𝓝 0) := by
    simpa using poissonlimit_k_tendsto.neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht⟩

private theorem poissonlimit_uw_bound (u : ℝ) :
    u * poissonlimit_w u ≤ 2 * poissonlimit_k u := by
  unfold poissonlimit_w poissonlimit_k
  have h : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  rw [← sub_nonneg]
  calc
    2 * (1 + u ^ 2)⁻¹ - u * (2 * u / (1 + u ^ 2) ^ 2) =
        2 / (1 + u ^ 2) ^ 2 := by field_simp [h] <;> ring
    _ ≥ 0 := by positivity

private def poissonlimit_logK (u : ℝ) : ℝ := Real.log u * poissonlimit_k u

private theorem poissonlimit_logK_inv {u : ℝ} (hu : 0 < u) :
    |-(u ^ 2)⁻¹| • poissonlimit_logK u⁻¹ = -poissonlimit_logK u := by
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u)), smul_eq_mul,
    poissonlimit_logK, Real.log_inv, poissonlimit_k]
  have h : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hi : (1 : ℝ) + (u⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', h, hi] <;> ring

private theorem poissonlimit_logK_integrable : IntegrableOn poissonlimit_logK (Ioi (0 : ℝ)) := by
  have hsmall : IntegrableOn poissonlimit_logK (Ioc (0 : ℝ) 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    exact intervalIntegral.intervalIntegrable_log'.mul_continuousOn poissonlimit_k_cont.continuousOn
  have himage : (fun x : ℝ => x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans (mem_Ioi.mp hy)), inv_lt_one_of_one_lt₀ hy⟩
    · intro hx
      exact ⟨x⁻¹, (one_lt_inv₀ hx.1).mpr hx.2, inv_inv x⟩
  have hd (x : ℝ) (hx : x ∈ Ioi 1) :
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (Ioi 1) x :=
    (hasDerivAt_inv (zero_lt_one.trans (mem_Ioi.mp hx)).ne').hasDerivWithinAt
  have himg : IntegrableOn poissonlimit_logK ((fun x : ℝ => x⁻¹) '' Ioi 1) := by
    rw [himage]
    exact hsmall.mono_set (fun _ h => ⟨h.1, h.2.le⟩)
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn poissonlimit_logK).mp himg
  have hlarge : IntegrableOn poissonlimit_logK (Ioi (1 : ℝ)) := by
    apply (hi.congr_fun (fun x hx => poissonlimit_logK_inv (zero_lt_one.trans (mem_Ioi.mp hx)))
      measurableSet_Ioi).neg.congr_fun _ measurableSet_Ioi
    intro x _
    simp
  have hcover : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro hx
      rcases le_or_gt x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
  rw [← hcover, integrableOn_union]
  exact ⟨hsmall, hlarge⟩

private theorem poissonlimit_logK_integral : (∫ u in Ioi (0 : ℝ), poissonlimit_logK u) = 0 := by
  have himage : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hy))
    · intro hx
      exact ⟨x⁻¹, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hx)), inv_inv x⟩
  have hd (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (Ioi 0) x :=
    (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    inv_injective.injOn poissonlimit_logK
  rw [himage, setIntegral_congr_fun measurableSet_Ioi
    (fun u hu => poissonlimit_logK_inv hu), integral_neg] at h
  linarith

private def poissonlimit_model (c u : ℝ) : ℝ := (c - 1) * u + u * Real.log u

private theorem poissonlimit_model_cont (c : ℝ) : Continuous (poissonlimit_model c) :=
  (continuous_const.mul continuous_id).add Real.continuous_mul_log

private theorem poissonlimit_model_mul_k_tendsto (c : ℝ) :
    Tendsto (fun u => poissonlimit_model c u * poissonlimit_k u) atTop (𝓝 0) := by
  have hl : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hi : Tendsto (fun u : ℝ => (c - 1) * u⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (c - 1)
  have h : Tendsto (fun u => ((c - 1) * u⁻¹ + Real.log u / u) * (1 - poissonlimit_k u))
      atTop (𝓝 0) := by
    simpa using (hi.add hl).mul (poissonlimit_k_tendsto.const_sub 1)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  unfold poissonlimit_model poissonlimit_k
  field_simp [hu.ne', show (1 : ℝ) + u ^ 2 ≠ 0 by positivity] <;> ring

private theorem poissonlimit_model_moment (c : ℝ) :
    IntegrableOn (fun u => poissonlimit_w u * poissonlimit_model c u) (Ioi 0) ∧
    (∫ u in Ioi 0, poissonlimit_w u * poissonlimit_model c u) = c * (Real.pi / 2) := by
  have hk : IntegrableOn poissonlimit_k (Ioi (0 : ℝ)) := integrable_inv_one_add_sq.integrableOn
  have hklog : IntegrableOn (fun u => c * poissonlimit_k u + poissonlimit_logK u) (Ioi 0) :=
    (hk.const_mul c).add poissonlimit_logK_integrable
  have hmajor : IntegrableOn (fun u => 2 * ((|c - 1| * poissonlimit_k u) + |poissonlimit_logK u|))
      (Ioi 0) := ((hk.const_mul |c - 1|).add poissonlimit_logK_integrable.abs).const_mul 2
  have hwmodel : IntegrableOn (fun u => poissonlimit_w u * poissonlimit_model c u) (Ioi 0) := by
    refine hmajor.mono' ?_ ?_
    · exact ((show Continuous poissonlimit_w from
          (continuous_const.mul continuous_id).div₀ ((continuous_const.add (continuous_id.pow 2)).pow 2)
            (fun u : ℝ => by positivity)).mul
        (poissonlimit_model_cont c)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
      have hw : 0 ≤ poissonlimit_w u := poissonlimit_w_nonneg hu0
      have h := poissonlimit_uw_bound u
      calc
        ‖poissonlimit_w u * poissonlimit_model c u‖ ≤
            (u * poissonlimit_w u) * (|c - 1| + |Real.log u|) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
          have he : poissonlimit_model c u = u * ((c - 1) + Real.log u) := by
            unfold poissonlimit_model
            ring
          rw [he, abs_mul, abs_of_nonneg hu0, ← mul_assoc, mul_comm (poissonlimit_w u) u]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hu0 hw)
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
          simp only [poissonlimit_logK, abs_mul, abs_of_pos (poissonlimit_k_pos u)]
          ring
  refine ⟨hwmodel, ?_⟩
  have hd (u : ℝ) (hu : u ∈ Ioi 0) :
      HasDerivAt (fun x => poissonlimit_model c x * poissonlimit_k x)
        (c * poissonlimit_k u + poissonlimit_logK u - poissonlimit_w u * poissonlimit_model c u) u := by
    have hg : HasDerivAt (poissonlimit_model c) ((c - 1) * 1 + (Real.log u + 1)) u :=
      ((hasDerivAt_id u).const_mul (c - 1)).add
        (Real.hasDerivAt_mul_log (mem_Ioi.mp hu).ne')
    convert hg.mul (poissonlimit_k_deriv u) using 1
    unfold poissonlimit_logK
    ring
  have hcont := (poissonlimit_model_cont c).mul poissonlimit_k_cont
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousAt.continuousWithinAt hd
    (hklog.sub hwmodel) (poissonlimit_model_mul_k_tendsto c)
  rw [integral_sub hklog hwmodel, integral_add (hk.const_mul c) poissonlimit_logK_integrable,
    integral_const_mul, poissonlimit_logK_integral] at h
  have hk_eval : (∫ u in Ioi (0 : ℝ), poissonlimit_k u) = Real.pi / 2 := by
    simpa [poissonlimit_k] using integral_Ioi_inv_one_add_sq (i := 0)
  rw [hk_eval] at h
  exact (sub_eq_zero.mp (by simpa [poissonlimit_model] using h)).symm

end

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- Critical-strip zeros of a single character, including both signs and height zero. -/
abbrev poissonlimit_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  {z : ℂ // 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}

private def poissonlimit_m {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (z : poissonlimit_zeros χ) : ℝ := (analyticOrderNatAt χ.LFunction z.val : ℝ)

private theorem poissonlimit_m_nonneg {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (z : poissonlimit_zeros χ) : 0 ≤ poissonlimit_m z := Nat.cast_nonneg _

private def poissonlimit_window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) : Finset (poissonlimit_zeros χ) := by
  classical
  let Z := (Conjectures.Goldbach.GmDirichletZeroCount q χ hχ (max 2 t) (le_max_left _ _)).choose
  exact (Z.filter (fun z => |z.im| ≤ t)).subtype _

private theorem poissonlimit_mem_window {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) (z : poissonlimit_zeros χ) :
    z ∈ poissonlimit_window χ hχ t ↔ |z.val.im| ≤ t := by
  classical
  unfold poissonlimit_window
  simp only [Finset.mem_subtype, Finset.mem_filter]
  have hZ := (Conjectures.Goldbach.GmDirichletZeroCount q χ hχ (max 2 t) (le_max_left _ _)).choose_spec.1
  rw [hZ]
  exact ⟨And.right, fun hz => ⟨⟨z.property.1, z.property.2.1,
    hz.trans (le_max_right _ _), z.property.2.2⟩, hz⟩⟩

private theorem poissonlimit_countable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : Countable (poissonlimit_zeros χ) := by
  apply Set.countable_univ_iff.mp
  have hcover : (⋃ n : ℕ, (poissonlimit_window χ hχ (n : ℝ) : Set (poissonlimit_zeros χ))) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_ge |z.val.im|
    exact Set.mem_iUnion.mpr ⟨n, (poissonlimit_mem_window hχ n z).mpr hn⟩
  rw [← hcover]
  exact Set.countable_iUnion (fun n => (poissonlimit_window χ hχ (n : ℝ)).finite_toSet.countable)

private def poissonlimit_count {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) : ℝ :=
  ∑ z ∈ poissonlimit_window χ hχ t, poissonlimit_m z

private theorem poissonlimit_count_nonneg {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) : 0 ≤ poissonlimit_count hχ t :=
  Finset.sum_nonneg (fun z _ => poissonlimit_m_nonneg z)

private theorem poissonlimit_count_mono {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : Monotone (poissonlimit_count hχ) := by
  intro s t hst
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (poissonlimit_mem_window hχ t z).mpr
    (((poissonlimit_mem_window hχ s z).mp hz).trans hst)) (fun z _ _ => poissonlimit_m_nonneg z)

private def poissonlimit_main (d t : ℝ) : ℝ :=
  (t / Real.pi) * Real.log (d * t / (2 * Real.pi * Real.exp 1))

private theorem poissonlimit_main_scaled {d A u : ℝ} (hd : 0 < d) (hA : 0 < A) (hu : 0 < u) :
    poissonlimit_main d (A * u) = A / Real.pi *
      poissonlimit_model (Real.log (d * A / (2 * Real.pi))) u := by
  unfold poissonlimit_main poissonlimit_model
  rw [show d * (A * u) / (2 * Real.pi * Real.exp 1) =
      (d * A / (2 * Real.pi)) * u / Real.exp 1 by ring,
    Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul (by positivity) hu.ne']
  ring

private theorem poissonlimit_count_error_large {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {t : ℝ} (ht : 2 ≤ t) :
    |poissonlimit_count hχ t - poissonlimit_main q t| ≤ 0.35 * Real.log ((q : ℝ) * t) + 6.5 := by
  classical
  obtain ⟨Z, hZ, h⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ t ht
  let e : poissonlimit_zeros χ ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (poissonlimit_window χ hχ t).map e = Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      exact (hZ w.val).mpr ⟨w.property.1, w.property.2.1,
        (poissonlimit_mem_window hχ t w).mp hw, w.property.2.2⟩
    · intro hz
      obtain ⟨h₀, h₁, h₂, h₃⟩ := (hZ z).mp hz
      exact Finset.mem_map.mpr ⟨⟨z, h₀, h₁, h₃⟩, (poissonlimit_mem_window hχ t _).mpr h₂, rfl⟩
  rw [← he, Nat.cast_sum, Finset.sum_map] at h
  exact h

private theorem poissonlimit_count_error {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t > 0, |poissonlimit_count hχ t - poissonlimit_main q t| ≤ C * (1 + Real.sqrt t) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hc := ((poissonlimit_model_cont (Real.log ((q : ℝ) / (2 * Real.pi)))).const_mul (1 / Real.pi)).abs
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 2).Nonempty from ⟨0, le_rfl, by norm_num⟩) hc.continuousOn
  let B := |1 / Real.pi * poissonlimit_model (Real.log ((q : ℝ) / (2 * Real.pi))) b|
  let D := |Real.log (q : ℝ)| + 8
  let C := poissonlimit_count hχ 2 + B + D
  have hB : 0 ≤ B := abs_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; linarith [poissonlimit_count_nonneg hχ 2]
  refine ⟨C, hC, fun t ht => ?_⟩
  by_cases hlarge : 2 ≤ t
  · have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
    rw [Real.log_sqrt ht.le] at hl
    have hlarge' := poissonlimit_count_error_large hχ hlarge
    rw [Real.log_mul hq.ne' ht.ne'] at hlarge'
    have hC' : D ≤ C := by dsimp [C]; linarith [poissonlimit_count_nonneg hχ 2]
    calc
      _ ≤ D * (1 + Real.sqrt t) := by
        dsimp [D]
        have ha := le_abs_self (Real.log (q : ℝ))
        have hb := mul_nonneg (abs_nonneg (Real.log (q : ℝ))) (Real.sqrt_nonneg t)
        nlinarith only [hlarge', hl, ha, hb, abs_nonneg (Real.log (q : ℝ)), Real.sqrt_nonneg t]
      _ ≤ C * (1 + Real.sqrt t) := mul_le_mul_of_nonneg_right hC' (by positivity)
  · have ht2 : t ≤ 2 := le_of_not_ge hlarge
    have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨ht.le, ht2⟩
    have hmodel := hmax ht'
    have hM := poissonlimit_main_scaled hq (A := 1) one_pos ht
    simp only [one_mul, mul_one] at hM
    have hcount := poissonlimit_count_mono hχ ht2
    calc
      _ ≤ |poissonlimit_count hχ t| + |poissonlimit_main q t| := abs_sub _ _
      _ ≤ C := by
        rw [hM, abs_of_nonneg (poissonlimit_count_nonneg hχ t)]
        change |1 / Real.pi * poissonlimit_model (Real.log ((q : ℝ) / (2 * Real.pi))) t| ≤ B at hmodel
        dsimp [C]
        linarith
      _ ≤ _ := by
        have hh := mul_nonneg hC (Real.sqrt_nonneg t)
        nlinarith only [hh]

end

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private theorem poissonlimit_w_bound {u : ℝ} (hu : 0 ≤ u) :
    poissonlimit_w u * (1 + u) ≤ 4 * poissonlimit_k u := by
  unfold poissonlimit_w poissonlimit_k
  have hp : 0 < (1 : ℝ) + u ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hp)]
  have he : 4 * (1 + u ^ 2)⁻¹ * (1 + u ^ 2) ^ 2 = 4 * (1 + u ^ 2) := by
    field_simp [hp.ne'] <;> ring
  rw [he]
  nlinarith only [sq_nonneg (u - 1)]

private theorem poissonlimit_sqrt_bound {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) :
    1 + Real.sqrt (A * u) ≤ (1 + Real.sqrt A) * (1 + u) := by
  have hs : Real.sqrt u ≤ 1 + u := by
    nlinarith only [sq_nonneg (Real.sqrt u - 1), Real.sq_sqrt hu, hu]
  rw [Real.sqrt_mul hA]
  calc
    _ ≤ 1 + Real.sqrt A * (1 + u) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg A))
    _ ≤ _ := by nlinarith only [hu]

private theorem poissonlimit_w_cont : Continuous poissonlimit_w :=
  (continuous_const.mul continuous_id).div₀ ((continuous_const.add (continuous_id.pow 2)).pow 2)
    (fun u : ℝ => by positivity)

private theorem poissonlimit_average_error {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {C : ℝ} (hC : 0 ≤ C)
    (hcount : ∀ t > 0, |poissonlimit_count hχ t - poissonlimit_main q t| ≤ C * (1 + Real.sqrt t))
    {A : ℝ} (hA : 0 < A) :
    let F := fun u => poissonlimit_w u * poissonlimit_count hχ (A * u)
    IntegrableOn F (Ioi 0) ∧
      |A⁻¹ * (∫ u in Ioi 0, F u) - (1 / 2) * Real.log ((q : ℝ) * A / (2 * Real.pi))| ≤
        C * (2 * Real.pi) * (A⁻¹ + (Real.sqrt A)⁻¹) := by
  intro F
  let c := Real.log ((q : ℝ) * A / (2 * Real.pi))
  let G := fun u => A / Real.pi * (poissonlimit_w u * poissonlimit_model c u)
  let E := fun u => F u - G u
  let D := C * (1 + Real.sqrt A)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE (u : ℝ) (hu : 0 < u) : E u =
      poissonlimit_w u * (poissonlimit_count hχ (A * u) - poissonlimit_main q (A * u)) := by
    dsimp [E, F, G, c]
    rw [poissonlimit_main_scaled hq hA hu]
    ring
  have hbound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖E u‖ ≤ D * (4 * poissonlimit_k u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := mem_Ioi.mp hu
    have hw := poissonlimit_w_nonneg hu'.le
    rw [hE u hu', Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ poissonlimit_w u * (C * (1 + Real.sqrt (A * u))) :=
        mul_le_mul_of_nonneg_left (hcount _ (mul_pos hA hu')) hw
      _ ≤ poissonlimit_w u * (C * ((1 + Real.sqrt A) * (1 + u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (poissonlimit_sqrt_bound hA.le hu'.le) hC) hw
      _ = D * (poissonlimit_w u * (1 + u)) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (poissonlimit_w_bound hu'.le) hD
  have hkint : IntegrableOn poissonlimit_k (Ioi (0 : ℝ)) := integrable_inv_one_add_sq.integrableOn
  have hmajor : IntegrableOn (fun u => D * (4 * poissonlimit_k u)) (Ioi 0) :=
    (hkint.const_mul 4).const_mul D
  have hG : IntegrableOn G (Ioi 0) := (poissonlimit_model_moment c).1.const_mul _
  have hEm : AEStronglyMeasurable E (volume.restrict (Ioi 0)) := by
    have hmeas : Measurable (fun u : ℝ => poissonlimit_count hχ (A * u)) :=
      (poissonlimit_count_mono hχ).measurable.comp (continuous_const.mul continuous_id).measurable
    exact (poissonlimit_w_cont.measurable.mul hmeas).aestronglyMeasurable.sub hG.aestronglyMeasurable
  have hiE := hmajor.mono' hEm hbound
  have hiEG : IntegrableOn (fun u => E u + G u) (Ioi 0) := hiE.add hG
  have hF : IntegrableOn F (Ioi 0) := by
    apply hiEG.congr_fun _ measurableSet_Ioi
    intro u _
    exact sub_add_cancel (F u) (G u)
  refine ⟨hF, ?_⟩
  have hGint : (∫ u in Ioi 0, G u) = A * (c / 2) := by
    dsimp only [G]
    rw [integral_const_mul, (poissonlimit_model_moment c).2]
    field_simp [Real.pi_ne_zero]
  have hEint : (∫ u in Ioi 0, E u) = (∫ u in Ioi 0, F u) - A * (c / 2) := by
    rw [show E = fun u => F u - G u from rfl, integral_sub hF hG, hGint]
  have hnorm := norm_integral_le_of_norm_le hmajor hbound
  have hk : (∫ u in Ioi (0 : ℝ), poissonlimit_k u) = Real.pi / 2 := by
    simp [poissonlimit_k]
  rw [Real.norm_eq_abs, integral_const_mul, integral_const_mul, hk] at hnorm
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsAsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  change |A⁻¹ * (∫ u in Ioi 0, F u) - (1 / 2) * c| ≤ _
  calc
    _ = A⁻¹ * |∫ u in Ioi 0, E u| := by
      have he : A⁻¹ * (∫ u in Ioi 0, F u) - (1 / 2) * c = A⁻¹ * (∫ u in Ioi 0, E u) := by
        rw [hEint]
        field_simp [hA.ne'] <;> ring
      rw [he, abs_mul, abs_of_pos (inv_pos.mpr hA)]
    _ ≤ A⁻¹ * (D * (4 * (Real.pi / 2))) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hA.le)
    _ = _ := by
      have hs : A⁻¹ * Real.sqrt A = (Real.sqrt A)⁻¹ := by
        field_simp [hA.ne', hsA.ne']
        nlinarith only [hsAsq]
      dsimp only [D]
      rw [show A⁻¹ * (C * (1 + Real.sqrt A) * (4 * (Real.pi / 2))) =
          C * (2 * Real.pi) * (A⁻¹ + A⁻¹ * Real.sqrt A) by ring, hs]

/-- The weighted zero sum for a single character and a positive real parameter. -/
def poissonlimit_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (A : ℝ) : ℝ :=
  ∑' z : poissonlimit_zeros χ,
    (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2))

private theorem poissonlimit_layer {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {A : ℝ} (hA : 0 < A)
    (hF : IntegrableOn (fun u => poissonlimit_w u * poissonlimit_count hχ (A * u)) (Ioi 0)) :
    (Summable fun z : poissonlimit_zeros χ =>
      (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2))) ∧
    poissonlimit_sum χ A = A⁻¹ * ∫ u in Ioi 0, poissonlimit_w u * poissonlimit_count hχ (A * u) := by
  classical
  letI : Countable (poissonlimit_zeros χ) := poissonlimit_countable hχ
  let r : poissonlimit_zeros χ → ℝ := fun z => |z.val.im| / A
  let f : poissonlimit_zeros χ → ℝ → ℝ := fun z =>
    (Ici (r z)).indicator (fun u => poissonlimit_m z * poissonlimit_w u)
  let F : ℝ → ℝ := fun u => poissonlimit_w u * poissonlimit_count hχ (A * u)
  have hr (z : poissonlimit_zeros χ) : 0 ≤ r z := by dsimp [r]; positivity
  have hfi (z : poissonlimit_zeros χ) : IntegrableOn (f z) (Ioi 0) :=
    ((poissonlimit_w_tail (a := 0) le_rfl).1.const_mul _).indicator measurableSet_Ici
  have hf_nonneg (z : poissonlimit_zeros χ) (u : ℝ) (_hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ f z u := by
    apply indicator_nonneg
    intro y hy
    exact mul_nonneg (poissonlimit_m_nonneg z)
      (poissonlimit_w_nonneg ((hr z).trans (mem_Ici.mp hy)))
  have hnorm (z : poissonlimit_zeros χ) : (∫ u in Ioi 0, ‖f z u‖) = ∫ u in Ioi 0, f z u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact Real.norm_of_nonneg (hf_nonneg z u hu)
  have h_at (z : poissonlimit_zeros χ) (u : ℝ) :
      r z ≤ u ↔ z ∈ poissonlimit_window χ hχ (A * u) := by
    rw [poissonlimit_mem_window, show r z = |z.val.im| / A from rfl,
      div_le_iff₀ hA, mul_comm u A]
  have hzero (u : ℝ) (z : poissonlimit_zeros χ)
      (hz : z ∉ poissonlimit_window χ hχ (A * u)) : f z u = 0 :=
    indicator_of_notMem (fun h => hz ((h_at z u).mp h)) _
  have hpoint (u : ℝ) : ∑' z, f z u = F u := by
    rw [tsum_eq_sum (hzero u)]
    dsimp only [F, poissonlimit_count]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [show f z u = poissonlimit_m z * poissonlimit_w u from
      indicator_of_mem ((h_at z u).mpr hz) _, mul_comm]
  have hsum : Summable (fun z => ∫ u in Ioi 0, ‖f z u‖) := by
    refine summable_of_sum_le (fun z => integral_nonneg (fun _ => norm_nonneg _))
      (c := ∫ u in Ioi 0, F u) (fun S => ?_)
    simp_rw [hnorm]
    rw [← integral_finsetSum S (fun z _ => hfi z)]
    refine integral_mono_ae (integrable_finsetSum S (fun z _ => hfi z)) hF ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [← hpoint]
    exact (summable_of_ne_finset_zero (hzero u)).sum_le_tsum S (fun z _ => hf_nonneg z u hu)
  have hfint (z : poissonlimit_zeros χ) :
      (∫ u in Ioi 0, f z u) = poissonlimit_m z * poissonlimit_k (r z) := by
    have hi : Ici (0 : ℝ) ∩ Ici (r z) = Ici (r z) := inter_eq_right.mpr
      (fun _ hu => (hr z).trans (mem_Ici.mp hu))
    dsimp only [f]
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ici, hi,
      integral_Ici_eq_integral_Ioi, integral_const_mul, (poissonlimit_w_tail (hr z)).2]
  have hker (z : poissonlimit_zeros χ) : A⁻¹ * (∫ u in Ioi 0, f z u) =
      (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2)) := by
    rw [hfint]
    dsimp only [poissonlimit_m, poissonlimit_k, r]
    rw [div_pow, sq_abs]
    field_simp [hA.ne', show A ^ 2 + z.val.im ^ 2 ≠ 0 by positivity,
      show 1 + z.val.im ^ 2 / A ^ 2 ≠ 0 by positivity] <;> ring
  refine ⟨((hsum.congr hnorm).mul_left A⁻¹).congr hker, ?_⟩
  unfold poissonlimit_sum
  simp_rw [← hker]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hfi hsum]
  exact congrArg (A⁻¹ * ·) (setIntegral_congr_fun measurableSet_Ioi (fun u _ => hpoint u))

theorem poissonlimit_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {A : ℝ} (hA : 0 < A) :
    Summable fun z : poissonlimit_zeros χ =>
      (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2)) := by
  obtain ⟨C, hC, hcount⟩ := poissonlimit_count_error hχ
  exact (poissonlimit_layer hχ hA (poissonlimit_average_error hχ hC hcount hA).1).1

theorem poissonlimit_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    Tendsto (fun A : ℝ => poissonlimit_sum χ A - (1 / 2) * Real.log ((q : ℝ) * A / (2 * Real.pi)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hcount⟩ := poissonlimit_count_error hχ
  have hb : Tendsto (fun A : ℝ => C * (2 * Real.pi) * (A⁻¹ + (Real.sqrt A)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.add
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)).const_mul (C * (2 * Real.pi))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  have h := poissonlimit_average_error hχ hC hcount hA
  rw [Real.norm_eq_abs, (poissonlimit_layer hχ hA h.1).2]
  exact h.2

theorem poissonlimit_at_R {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    Tendsto (fun R : ℝ => poissonlimit_sum χ (R - 1 / 2) -
      (1 / 2) * Real.log ((q : ℝ) * (R - 1 / 2) / (2 * Real.pi))) atTop (𝓝 0) := by
  exact (poissonlimit_tendsto χ hχ).comp
    (tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_id)

/-- Averaging two full spectra, for a character and its conjugate, preserves the main term. -/
theorem poissonlimit_conj_average_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    Tendsto (fun A : ℝ => (poissonlimit_sum χ A + poissonlimit_sum χ⁻¹ A) / 2 -
      (1 / 2) * Real.log ((q : ℝ) * A / (2 * Real.pi))) atTop (𝓝 0) := by
  have h := ((poissonlimit_tendsto χ hχ).add (poissonlimit_tendsto χ⁻¹ hχ.inv)).div_const 2
  simp only [zero_add, zero_div] at h
  apply h.congr
  intro A
  ring

end


open Filter
open scoped BigOperators Topology Classical

namespace DigammaBounds

private theorem digamma_step_lower {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (by positivity : 0 < x + 1))
  rw [Real.log_div hx.ne' (by positivity : 0 < x + 1).ne'] at h
  have he : x / (x + 1) - 1 = -(x + 1)⁻¹ := by
    field_simp
    <;> ring
  rw [he] at h
  linarith

private theorem digamma_step_upper {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ (x⁻¹ + (x + 1)⁻¹) / 2 := by
  let u : ℝ := 1 / (2 * x + 1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u < 1 := by
    dsimp [u]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hr : (1 + u) / (1 - u) = (x + 1) / x := by
    dsimp [u]
    field_simp [hx.ne', (show 2 * x + 1 ≠ 0 by positivity)]
    <;> ring
  have h := Real.log_div_le_sum_range_add hu hu' 0
  rw [hr, Real.log_div (by positivity : 0 < x + 1).ne' hx.ne'] at h
  norm_num at h
  have he : u / (1 - u ^ 2) = (x⁻¹ + (x + 1)⁻¹) / 4 := by
    have hd : 0 < 1 - u ^ 2 := by
      have hmul := mul_nonneg hu (sub_nonneg.mpr hu'.le)
      nlinarith
    apply (div_eq_iff hd.ne').2
    dsimp [u]
    field_simp [hx.ne', (show x + 1 ≠ 0 by positivity),
      (show 2 * x + 1 ≠ 0 by positivity)]
    <;> ring
  rw [he] at h
  linarith

private theorem digamma_sum_bounds {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.log (t + n) - Real.log t + (t⁻¹ + (t + n)⁻¹) / 2 ≤
      ∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹ ∧
    (∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹) ≤
      Real.log (t + n) - Real.log t + t⁻¹ := by
  induction n with
  | zero =>
    simp
    <;> linarith
  | succ n ih =>
    have hx : 0 < t + (n : ℝ) := by positivity
    have hl := digamma_step_lower hx
    have hu := digamma_step_upper hx
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_succ, ← add_assoc]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

private theorem digamma_euler_cast (t : ℝ) (n : ℕ) :
    ((Real.log (n : ℝ) - ∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹ : ℝ) : ℂ) =
      Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), ((t : ℂ) + (j : ℂ))⁻¹ := by
  simp only [Complex.ofReal_sub, Complex.natCast_log, Complex.ofReal_sum,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast]

private theorem digamma_euler_real {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) -
      ∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹)
      atTop (𝓝 (Complex.digamma (t : ℂ)).re) := by
  have h := GoldbachR581.tendsto_euler_digamma (z := (t : ℂ)) (by simpa using ht)
  have hc : Tendsto (fun n : ℕ =>
      ((Real.log (n : ℝ) - ∑ j ∈ Finset.range (n + 1), (t + (j : ℝ))⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (Complex.digamma (t : ℂ))) :=
    h.congr (fun n => (digamma_euler_cast t n).symm)
  have hr := (Complex.continuous_re.continuousAt (x := Complex.digamma (t : ℂ))).tendsto.comp hc
  simpa only [Function.comp_def, Complex.ofReal_re] using hr

theorem digamma_ofReal_eq {t : ℝ} (ht : 0 < t) :
    Complex.digamma (t : ℂ) = ((Complex.digamma (t : ℂ)).re : ℂ) := by
  have h := GoldbachR581.tendsto_euler_digamma (z := (t : ℂ)) (by simpa using ht)
  exact tendsto_nhds_unique h
    ((digamma_euler_real ht).ofReal.congr (digamma_euler_cast t))

theorem digamma_bounds {t : ℝ} (ht : 0 < t) :
    Real.log t - 1 / t ≤ (Complex.digamma (t : ℂ)).re ∧
    (Complex.digamma (t : ℂ)).re ≤ Real.log t - 1 / (2 * t) := by
  have he := digamma_euler_real ht
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => Real.log (n : ℝ) - Real.log (t + n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_comm, neg_sub, neg_zero] using
      ((Real.tendsto_log_comp_add_sub_log t).comp hn).neg
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) - Real.log (t + n) +
      (Real.log t - 1 / t)) atTop (𝓝 (Real.log t - 1 / t)) := by
    simpa only [zero_add] using hd.add (tendsto_const_nhds (x := Real.log t - 1 / t))
  have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) - Real.log (t + n) +
      (Real.log t - 1 / (2 * t))) atTop (𝓝 (Real.log t - 1 / (2 * t))) := by
    simpa only [zero_add] using hd.add (tendsto_const_nhds (x := Real.log t - 1 / (2 * t)))
  constructor
  · apply le_of_tendsto_of_tendsto' h1 he
    intro n
    have h := (digamma_sum_bounds ht n).2
    simp only [one_div] at *
    linarith
  · apply le_of_tendsto_of_tendsto' he h2
    intro n
    have h := (digamma_sum_bounds ht n).1
    have hp : 0 ≤ (t + (n : ℝ))⁻¹ := by positivity
    have hhalf : 1 / (2 * t) = t⁻¹ / 2 := by
      field_simp
      <;> ring
    rw [hhalf]
    linarith

theorem digamma_tendsto_re_sub_log :
    Tendsto (fun t : ℝ => (Complex.digamma (t : ℂ)).re - Real.log t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t : ℝ => -t⁻¹) (h := fun _ : ℝ => 0)
    (by simpa only [neg_zero] using h.neg) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hl := (digamma_bounds ht).1
    rw [one_div] at hl
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hu := (digamma_bounds ht).2
    have hp : 0 ≤ 1 / (2 * t) := by positivity
    linarith

theorem digamma_tendsto_sub_log :
    Tendsto (fun t : ℝ => Complex.digamma (t : ℂ) - (Real.log t : ℂ))
      atTop (𝓝 0) := by
  have h := digamma_tendsto_re_sub_log.ofReal
  simp only [Complex.ofReal_zero, Complex.ofReal_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← digamma_ofReal_eq ht]

theorem digamma_tendsto_shifted_re_sub_log (k : ℝ) :
    Tendsto (fun R : ℝ => (Complex.digamma (((R + k) / 2 : ℝ) : ℂ)).re -
      Real.log (R / 2)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun R : ℝ => (R + k) / 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun b => ⟨2 * b - k, fun a ha => ?_⟩)
    linarith
  have h₂ : Tendsto (fun R : ℝ => R / 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun b => ⟨2 * b, fun a ha => ?_⟩)
    linarith
  have h₃ := digamma_tendsto_re_sub_log.comp h₁
  have h₄ := (Real.tendsto_log_comp_add_sub_log (k / 2)).comp h₂
  have h₅ := h₃.add h₄
  simp only [zero_add, Function.comp_def] at h₅
  apply h₅.congr
  intro R
  rw [show R / 2 + k / 2 = (R + k) / 2 by ring]
  ring

theorem digamma_gammaFee_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 343 / 200) :
    ((Complex.digamma (t : ℂ)).re - Real.log Real.pi) / 2 ≤ -(448 : ℝ) / 1000 := by
  have h := (digamma_bounds ht).2
  have hlogt := Real.log_le_log ht ht'
  have hlogπ : Real.log (314 / 100) ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d2])
  have hinv : 1 / (2 * (343 / 200 : ℝ)) ≤ 1 / (2 * t) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hr := Real.sum_range_le_log_div (x := (285 : ℝ) / 971) (by norm_num) (by norm_num) 3
  have hratio : (1 + (285 : ℝ) / 971) / (1 - (285 : ℝ) / 971) =
      (314 / 100 : ℝ) / (343 / 200 : ℝ) := by norm_num
  rw [hratio, Real.log_div (by norm_num) (by norm_num)] at hr
  norm_num [Finset.sum_range_succ] at hr
  norm_num at h hlogt hlogπ hinv ⊢
  linarith

theorem digamma_gammaFee_even :
    ((Complex.digamma ((243 : ℂ) / 200)).re - Real.log Real.pi) / 2 ≤ -(448 : ℝ) / 1000 := by
  have h := digamma_gammaFee_bound (t := 243 / 200) (by norm_num) (by norm_num)
  push_cast at h
  exact h

theorem digamma_gammaFee_odd :
    ((Complex.digamma ((343 : ℂ) / 200)).re - Real.log Real.pi) / 2 ≤ -(448 : ℝ) / 1000 := by
  have h := digamma_gammaFee_bound (t := 343 / 200) (by norm_num) (by norm_num)
  push_cast at h
  exact h

theorem digamma_gammaFee_character {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ((Complex.digamma (((243 : ℂ) / 100 + (if χ.Even then (0 : ℂ) else 1)) / 2)).re -
      Real.log Real.pi) / 2 ≤ -(448 : ℝ) / 1000 := by
  classical
  by_cases h : χ.Even
  · simpa [h, show ((243 : ℂ) / 100) / 2 = 243 / 200 by norm_num] using digamma_gammaFee_even
  · simpa [h, show ((243 : ℂ) / 100 + 1) / 2 = 343 / 200 by norm_num] using digamma_gammaFee_odd

end DigammaBounds



open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace EulerFactorBounds

private noncomputable def eulerprice_f (x : ℝ) : ℝ :=
  Real.log x * x ^ (-(243 / 100) : ℝ)

private noncomputable def eulerprice_F (x : ℝ) : ℝ :=
  x ^ (-(143 / 100) : ℝ) * (Real.log x / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2)

private theorem eulerprice_f_eq_div {x : ℝ} (hx : 0 ≤ x) :
    eulerprice_f x = Real.log x / x ^ (243 / 100 : ℝ) := by
  rw [eulerprice_f, Real.rpow_neg hx]
  exact (div_eq_mul_inv _ _).symm

private theorem eulerprice_f_nonneg {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ eulerprice_f x :=
  mul_nonneg (Real.log_nonneg hx) (Real.rpow_nonneg (by linarith) _)

private theorem eulerprice_pow_mul_self {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ a * x = x ^ (a + 1) := by
  calc
    x ^ a * x = x ^ a * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (a + 1) := (Real.rpow_add hx _ _).symm

private theorem eulerprice_f_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt eulerprice_f
      (x ^ (-(343 / 100) : ℝ) * (1 - (243 / 100) * Real.log x)) x := by
  have he : x ^ (-(243 / 100) : ℝ) = x ^ (-(343 / 100) : ℝ) * x := by
    rw [eulerprice_pow_mul_self hx]
    norm_num
  have h := (Real.hasDerivAt_log hx.ne').mul
    (Real.hasDerivAt_rpow_const (p := -(243 / 100 : ℝ)) (Or.inl hx.ne'))
  convert h using 1 <;> try rfl
  rw [show -(243 / 100 : ℝ) - 1 = -(343 / 100) by norm_num, he]
  field_simp [hx.ne'] <;> ring

private theorem eulerprice_F_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => -eulerprice_F x) (eulerprice_f x) x := by
  have he : x ^ (-(143 / 100) : ℝ) = x ^ (-(243 / 100) : ℝ) * x := by
    rw [eulerprice_pow_mul_self hx]
    norm_num
  have h := (Real.hasDerivAt_rpow_const (p := -(143 / 100 : ℝ)) (Or.inl hx.ne')).mul
    (((Real.hasDerivAt_log hx.ne').div_const (143 / 100 : ℝ)).add_const
      (1 / (143 / 100 : ℝ) ^ 2))
  convert h.neg using 1 <;> try rfl
  rw [eulerprice_f, show -(143 / 100 : ℝ) - 1 = -(243 / 100) by norm_num, he]
  field_simp [hx.ne'] <;> ring

private theorem eulerprice_antitone : AntitoneOn eulerprice_f (Ici (16 : ℝ)) := by
  have hd (x : ℝ) (hx : x ∈ Ici (16 : ℝ)) :
      HasDerivAt eulerprice_f
        (x ^ (-(343 / 100) : ℝ) * (1 - (243 / 100) * Real.log x)) x :=
    eulerprice_f_deriv (lt_of_lt_of_le (by norm_num) hx)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' := mem_Ici.mp (interior_subset hx)
  have hlog : (1 / 2 : ℝ) ≤ Real.log x := by
    have h := (Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num))
    have h' := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ x by linarith)
    linarith
  rw [(hd x (interior_subset hx)).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _) (by linarith)

private theorem eulerprice_F_limit :
    Tendsto (fun x => -eulerprice_F x) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ (-(143 / 100) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hl : Tendsto (fun x : ℝ => Real.log x * x ^ (-(143 / 100) : ℝ)) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop (r := 143 / 100) (by norm_num)).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change Real.log x / x ^ (143 / 100 : ℝ) = Real.log x * x ^ (-(143 / 100) : ℝ)
    rw [Real.rpow_neg hx, div_eq_mul_inv]
  have ht := (((hl.div_const (143 / 100 : ℝ)).add
    (hp.div_const ((143 / 100 : ℝ) ^ 2))).neg)
  simp only [zero_div, zero_add, neg_zero] at ht
  refine ht.congr' (Eventually.of_forall fun x => ?_)
  change -(Real.log x * x ^ (-(143 / 100) : ℝ) / (143 / 100) +
    x ^ (-(143 / 100) : ℝ) / (143 / 100 : ℝ) ^ 2) = -eulerprice_F x
  unfold eulerprice_F
  ring

private theorem eulerprice_tail_nonneg (x : ℝ) (hx : x ∈ Ioi (16 : ℝ)) :
    0 ≤ eulerprice_f x :=
  eulerprice_f_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 16) (mem_Ioi.mp hx).le)

private theorem eulerprice_tail_deriv (x : ℝ) (hx : x ∈ Ici (16 : ℝ)) :
    HasDerivAt (fun x => -eulerprice_F x) (eulerprice_f x) x :=
  eulerprice_F_deriv (lt_of_lt_of_le (by norm_num) hx)

private theorem eulerprice_integrable :
    IntegrableOn eulerprice_f (Ioi (16 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' eulerprice_tail_deriv eulerprice_tail_nonneg eulerprice_F_limit

private theorem eulerprice_tail :
    ∑' n : ℕ, eulerprice_f ((n + 17 : ℕ) : ℝ) ≤ eulerprice_F 16 := by
  have hi : ∫ x in Ioi (16 : ℝ), eulerprice_f x = eulerprice_F 16 := by
    simpa only [sub_neg_eq_add, zero_add] using
      integral_Ioi_of_hasDerivAt_of_nonneg' eulerprice_tail_deriv eulerprice_tail_nonneg eulerprice_F_limit
  rw [← hi]
  simpa only [Nat.add_assoc, Nat.cast_ofNat] using
    eulerprice_antitone.tsum_comp_add_le_integral 16 eulerprice_integrable eulerprice_tail_nonneg

private theorem eulerprice_summable : Summable (fun n : ℕ => eulerprice_f (n : ℝ)) :=
  eulerprice_antitone.summable_of_integrableOn_Ioi (N := 16)
    eulerprice_integrable eulerprice_tail_nonneg

private theorem eulerprice_log_rat {x l : ℝ} (hx : 0 < x) (hl : 0 ≤ l)
    (h : x ≤ ∑ i ∈ Finset.range 22, l ^ i / (i.factorial : ℝ)) : Real.log x ≤ l :=
  (Real.log_le_iff_le_exp hx).2 (h.trans (Real.sum_le_exp_of_nonneg hl 22))

private theorem eulerprice_rpow_rat {x p : ℝ} {m : ℕ} (hx : 0 ≤ x)
    (h : p ^ (100 : ℕ) ≤ x ^ m) : p ≤ x ^ ((m : ℝ) / 100) := by
  refine le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (Real.rpow_nonneg hx _) ?_
  have he : (x ^ ((m : ℝ) / 100)) ^ (100 : ℕ) = x ^ m := by
    rw [← Real.rpow_natCast (x ^ ((m : ℝ) / 100)) 100, ← Real.rpow_mul hx,
      show (m : ℝ) / 100 * ((100 : ℕ) : ℝ) = (m : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rwa [he]

private theorem eulerprice_term_rat (x l p b : ℝ) (hx : 0 < x) (hl : 0 ≤ l) (hp : 0 < p)
    (hlog : x ≤ ∑ i ∈ Finset.range 22, l ^ i / (i.factorial : ℝ))
    (hpow : p ^ (100 : ℕ) ≤ x ^ (243 : ℕ)) (hquot : l / p ≤ b) :
    eulerprice_f x ≤ b := by
  rw [eulerprice_f_eq_div hx.le]
  exact ((div_le_div_of_nonneg_right (eulerprice_log_rat hx hl hlog)
    (Real.rpow_nonneg hx.le _)).trans
    (div_le_div_of_nonneg_left hl hp (eulerprice_rpow_rat hx.le hpow))).trans hquot

private noncomputable def eulerprice_rat : ℕ → ℝ
  | 2 => 12862428 / 100000000
  | 3 => 7610970 / 100000000
  | 4 => 4773641 / 100000000
  | 5 => 3222384 / 100000000
  | 6 => 2303416 / 100000000
  | 7 => 1720025 / 100000000
  | 8 => 1328735 / 100000000
  | 9 => 1054546 / 100000000
  | 10 => 855492 / 100000000
  | 11 => 706718 / 100000000
  | 12 => 592789 / 100000000
  | 13 => 503729 / 100000000
  | 14 => 432871 / 100000000
  | 15 => 375626 / 100000000
  | 16 => 328757 / 100000000
  | _ => 0

set_option maxHeartbeats 2000000 in
private theorem eulerprice_prefix_term (n : ℕ) (hn : n < 17) :
    eulerprice_f (n : ℝ) ≤ eulerprice_rat n := by
  interval_cases n
  · simp [eulerprice_f, eulerprice_rat]
  · simp [eulerprice_f, eulerprice_rat]
  · exact eulerprice_term_rat 2 (6931472 / 10000000) (538893 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 3 (10986123 / 10000000) (1443459 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 4 (13862944 / 10000000) (2904061 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 5 (16094380 / 10000000) (4994558 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 6 (17917595 / 10000000) (7778709 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 7 (19459102 / 10000000) (11313272 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 8 (20794416 / 10000000) (15649795 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 9 (21972246 / 10000000) (20835757 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 10 (23025851 / 10000000) (26915348 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 11 (23978953 / 10000000) (33930028 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 12 (24849067 / 10000000) (41918953 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 13 (25649494 / 10000000) (50919290 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 14 (26390574 / 10000000) (60966480 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 15 (27080503 / 10000000) (72094437 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])
  · exact eulerprice_term_rat 16 (27725888 / 10000000) (84335720 / 100000) _
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num [eulerprice_rat])

private theorem eulerprice_prefix_bound :
    ∑ n ∈ Finset.range 17, eulerprice_f (n : ℝ) ≤ (38672127 / 100000000 : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Finset.range 17, eulerprice_rat n :=
      Finset.sum_le_sum fun n hn => eulerprice_prefix_term n (Finset.mem_range.mp hn)
    _ = _ := by norm_num [Finset.sum_range_succ, eulerprice_rat]

private theorem eulerprice_tail_bound : eulerprice_F 16 ≤ (4606153 / 100000000 : ℝ) := by
  have hl : Real.log 16 ≤ (27725888 / 10000000 : ℝ) :=
    eulerprice_log_rat (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hp : (5270982 / 100000 : ℝ) ≤ (16 : ℝ) ^ (143 / 100 : ℝ) :=
    eulerprice_rpow_rat (m := 143) (by norm_num) (by norm_num)
  rw [eulerprice_F, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), ← div_eq_inv_mul]
  calc
    _ ≤ ((27725888 / 10000000 : ℝ) / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2) /
        (5270982 / 100000) := by
      have hd := div_le_div_of_nonneg_right hl (by norm_num : (0 : ℝ) ≤ 143 / 100)
      have hnum : Real.log 16 / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2 ≤
          (27725888 / 10000000 : ℝ) / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2 := by
        linarith only [hd]
      exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by norm_num) _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp)
    _ ≤ _ := by norm_num

private theorem eulerprice_majorant :
    ∑' n : ℕ, eulerprice_f (n : ℝ) ≤ (43279 / 100000 : ℝ) := by
  rw [← eulerprice_summable.sum_add_tsum_nat_add 17]
  linarith only [eulerprice_prefix_bound, eulerprice_tail, eulerprice_tail_bound]

private noncomputable def eulerprice_coeff {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  χ (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ)

private theorem eulerprice_series {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 1 < z.re) :
    LSeries (eulerprice_coeff χ) z = -logDeriv χ.LFunction z := by
  rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hz, χ.LFunction_eq_LSeries hz, ← neg_div]
  exact χ.LSeries_twist_vonMangoldt_eq hz

private theorem eulerprice_term_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖LSeries.term (eulerprice_coeff χ) ((243 / 100 : ℝ) : ℂ) n‖ ≤
      eulerprice_f (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [eulerprice_f]
  rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re, eulerprice_f_eq_div (Nat.cast_nonneg n)]
  have hm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  rw [eulerprice_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hm (χ.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Uniform Euler bound on the closed half-plane beginning at the Poisson point. -/
theorem eulerprice_norm_logDeriv_le_of_re_ge {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : (243 / 100 : ℝ) ≤ z.re) :
    ‖logDeriv χ.LFunction z‖ ≤ (43279 / 100000 : ℝ) := by
  have hz1 : 1 < z.re := lt_of_lt_of_le (by norm_num) hz
  have hs : LSeriesSummable (eulerprice_coeff χ) z := χ.LSeriesSummable_twist_vonMangoldt hz1
  rw [← norm_neg (logDeriv χ.LFunction z), ← eulerprice_series χ hz1, LSeries]
  refine ((norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun n => ?_) eulerprice_summable)).trans eulerprice_majorant
  exact (LSeries.norm_term_le_of_re_le_re _ (by simpa using hz) n).trans
    (eulerprice_term_le χ n)

theorem eulerprice_norm_logDeriv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖logDeriv χ.LFunction (243 / 100 : ℂ)‖ ≤ (43279 / 100000 : ℝ) :=
  eulerprice_norm_logDeriv_le_of_re_ge χ (by norm_num [Complex.div_re])

theorem eulerprice_re_logDeriv_add_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : ℝ) :
    c + (logDeriv χ.LFunction (243 / 100 : ℂ)).re ≤ c + 43279 / 100000 := by
  have h := (Complex.re_le_norm _).trans (eulerprice_norm_logDeriv_le χ)
  linarith only [h]

private theorem eulerprice_term_limit {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    Tendsto (fun R : ℝ => LSeries.term (eulerprice_coeff χ) (R : ℂ) n) atTop (𝓝 0) := by
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp [eulerprice_coeff]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbase : 1 < ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 + 1 by omega)
  have h := (tendsto_rpow_atTop_of_base_gt_one _ hbase).inv_tendsto_atTop
  simpa only [LSeries.norm_term_eq, Nat.succ_ne_zero, ite_false, Complex.ofReal_re, Pi.inv_apply,
    div_eq_mul_inv, mul_zero] using h.const_mul ‖eulerprice_coeff χ (n + 1 + 1)‖

theorem eulerprice_tendsto_logDeriv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Tendsto (fun R : ℝ => logDeriv χ.LFunction (R : ℂ)) atTop (𝓝 0) := by
  have hseries : Tendsto (fun R : ℝ => LSeries (eulerprice_coeff χ) (R : ℂ)) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun R : ℝ => LSeries.term (eulerprice_coeff χ) (R : ℂ))
      (g := fun _ : ℕ => (0 : ℂ)) eulerprice_summable (eulerprice_term_limit χ) ?_
    · simpa only [tsum_zero, LSeries] using h
    · filter_upwards [eventually_ge_atTop (243 / 100 : ℝ)] with R hR n
      exact (LSeries.norm_term_le_of_re_le_re _ (by simpa using hR) n).trans
        (eulerprice_term_le χ n)
  refine (show Tendsto (fun R : ℝ => -LSeries (eulerprice_coeff χ) (R : ℂ)) atTop (𝓝 0) by
    simpa only [neg_zero] using hseries.neg).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  rw [eulerprice_series χ (by simpa using hR), neg_neg]

theorem eulerprice_logDeriv_completed {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    logDeriv χ.completedLFunction z = logDeriv χ.LFunction z + logDeriv χ.gammaFactor z := by
  have hg {w : ℂ} (hw : 0 < w.re) : χ.gammaFactor w ≠ 0 := by
    classical
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos hw
    · apply Complex.Gammaℝ_ne_zero_of_re_pos
      simp only [Complex.add_re, Complex.one_re]
      linarith
  have hGamma {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Complex.Gammaℝ w := by
    have hi := (Complex.differentiable_Gammaℝ_inv w).inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hw))
    change DifferentiableAt ℂ (fun v : ℂ => ((Complex.Gammaℝ v)⁻¹)⁻¹) w at hi
    simpa only [inv_inv] using hi
  have hgd : DifferentiableAt ℂ χ.gammaFactor z := by
    classical
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact hGamma (by linarith)
    · have hp : 0 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
      exact (hGamma hp).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)
  have he : χ.completedLFunction =ᶠ[𝓝 z] fun w => χ.LFunction w * χ.gammaFactor w := by
    have hmem : {w : ℂ | (1 : ℝ) < w.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {w : ℂ | 1 < w.re} from hz)
    filter_upwards [hmem] with w hw
    change 1 < w.re at hw
    have hw0 : w ≠ 0 := by intro h; norm_num [h] at hw
    rw [χ.LFunction_eq_completed_div_gammaFactor w (Or.inl hw0), div_mul_cancel₀ _ (hg (by linarith))]
  have hz1 : z ≠ 1 := by intro h; simp [h] at hz
  rw [(logDeriv_congr_nhds he).eq_of_nhds]
  exact logDeriv_fun_mul z (χ.LFunction_ne_zero_of_one_le_re (Or.inr hz1) hz.le)
    (hg (by linarith)) (χ.differentiableAt_LFunction z (Or.inl hz1)) hgd

/-- Real-part estimate with the platform completion and the conductor contribution. -/
theorem eulerprice_re_completed_add_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    Real.log (N : ℝ) / 2 + (logDeriv χ.completedLFunction (243 / 100 : ℂ)).re ≤
      Real.log (N : ℝ) / 2 + (logDeriv χ.gammaFactor (243 / 100 : ℂ)).re + 43279 / 100000 := by
  rw [eulerprice_logDeriv_completed χ (z := (243 / 100 : ℂ)) (by norm_num [Complex.div_re]),
    Complex.add_re]
  linarith only [eulerprice_re_logDeriv_add_le χ 0]

end EulerFactorBounds


namespace PoissonMassBound

open Real Filter DirichletCharacter DirichletPoisson DigammaBounds EulerFactorBounds SmoothingLimit
open scoped Topology

private noncomputable def parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ := by
  classical
  exact if χ.Even then 0 else 1

private theorem gamma_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℝ} (hr : 1 < r) :
    (logDeriv χ.gammaFactor (r : ℂ)).re =
      ((Complex.digamma (((r + parity χ)/2 : ℝ) : ℂ)).re - log π)/2 := by
  classical
  have h := GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ := χ) (z := (r:ℂ))
    (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (by simpa using zero_lt_one.trans hr))
  rw [h]
  have he : (((r + parity χ)/2 : ℝ) : ℂ) = ((r:ℂ)+(if χ.Even then (0:ℂ) else 1))/2 := by
    by_cases ho : χ.Even <;> simp [parity,ho]
  rw [he]
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,Complex.log_re,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  ring

private theorem completed_at {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℝ} (hr : 1 < r) :
    (logDeriv χ.completedLFunction (r : ℂ)).re =
      (logDeriv χ.LFunction (r : ℂ)).re + ((Complex.digamma (((r + parity χ)/2 : ℝ) : ℂ)).re - log π)/2 := by
  rw [eulerprice_logDeriv_completed χ (by simpa only [Complex.ofReal_re] using hr), Complex.add_re, gamma_re χ hr]

theorem poisson_identity {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) {σ : ℝ} (hσ : 1 < σ) :
    poisson_mass χ (σ-1/2) = log (q:ℝ)/2 + (logDeriv χ.completedLFunction (σ:ℂ)).re := by
  classical
  let B : ℝ → ℝ := fun A => poisson_mass χ A - (1/2)*log ((q:ℝ)*A/(2*π))
  let E : ℝ → ℝ := fun A => (logDeriv χ.LFunction ((A + 1/2 : ℝ):ℂ)).re
  let G : ℝ → ℝ := fun A =>
    (Complex.digamma (((A+(1/2 + parity χ))/2:ℝ):ℂ)).re - log (A/2)
  have hB : Tendsto B atTop (𝓝 0) := poissonlimit_tendsto χ hp
  have hE : Tendsto E atTop (𝓝 0) := by
    have hL := (Complex.continuous_re.tendsto (0:ℂ)).comp (eulerprice_tendsto_logDeriv χ)
    have hA : Tendsto (fun A : ℝ => A + 1/2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1/2:ℝ) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    exact hL.comp hA
  have hG : Tendsto G atTop (𝓝 0) := digamma_tendsto_shifted_re_sub_log (1/2 + parity χ)
  let K := poisson_mass χ (σ-1/2) - (logDeriv χ.completedLFunction (σ:ℂ)).re
  have lim : Tendsto (fun A : ℝ => B A - E A - G A/2 + log (q:ℝ)/2) atTop (𝓝 (log (q:ℝ)/2)) := by
    simpa using (((hB.sub hE).sub (hG.div_const 2)).add_const (log (q:ℝ)/2))
  have agree : (fun A : ℝ => B A - E A - G A/2 + log (q:ℝ)/2) =ᶠ[atTop] fun _ => K := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with A hA
    have hr : 1 < A+1/2 := by linarith
    have d := poisson_difference hq hp grh hσ hr
    rw [show A+1/2-1/2 = A by ring, completed_at χ hr] at d
    let x := (logDeriv χ.completedLFunction (σ:ℂ)).re
    have hq' : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    have hA' : 0 < A := by linarith
    have hlog : log ((q:ℝ)*A/(2*π)) = log (q:ℝ) + log (A/2) - log π := by
      rw [log_div (mul_pos hq' hA').ne' (mul_pos (by norm_num) pi_pos).ne', log_mul hq'.ne' hA'.ne',
        log_mul (by norm_num) pi_pos.ne', log_div hA'.ne' (by norm_num)]
      ring
    dsimp only [B,E,G,K]
    rw [hlog, show A+(1/2 + parity χ) = A+1/2+parity χ by ring]
    linarith only [d]
  have hK : K = log (q:ℝ)/2 := tendsto_nhds_unique
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => K) atTop (𝓝 K)) (lim.congr' agree)
  dsimp [K] at hK
  linarith only [hK]

theorem primitive_mass_price {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) :
    poisson_mass χ (193/100) ≤ log (q:ℝ)/2 := by
  classical
  have ident := poisson_identity hq hp grh (σ := 243/100) (by norm_num)
  rw [show (243/100:ℝ)-1/2 = 193/100 by norm_num] at ident
  have hc := eulerprice_re_completed_add_le χ
  have hg := digamma_gammaFee_character χ
  have hge := gamma_re χ (r := 243/100) (by norm_num)
  have hcast : ((((243/100:ℝ) + parity χ)/2 : ℝ):ℂ) =
      ((243:ℂ)/100+(if χ.Even then (0:ℂ) else 1))/2 := by
    by_cases h : χ.Even <;> simp [parity,h]
  rw [hcast] at hge
  push_cast at ident hge
  linarith only [ident,hc,hg,hge]

end PoissonMassBound


noncomputable section

open MeasureTheory

namespace BetaKernel

private theorem betatrivial_base_mass {X : ℝ} (hX : 2 ≤ X) :
    Integrable (base X) ∧ (∫ u : ℝ, base X u) = 1 / 2 := by
  have hXpos : 0 < X := by linarith only [hX]
  have hRe : -1 < (0 : ℂ).re := by norm_num
  have hi := (betalap_base_integrable X 0 hXpos hRe).norm
  have hb (u : ℝ) : 0 ≤ base X u := le_max_left _ _
  have hm : (∫ u : ℝ, (base X u : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    simpa using betalap_base_laplace X 0 hXpos hRe
  have hc : (∫ u : ℝ, (base X u : ℂ)) = Complex.ofReal (∫ u : ℝ, base X u) :=
    integral_complex_ofReal
  exact ⟨by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, hb] using hi,
    by simpa only [Complex.ofReal_re] using congrArg Complex.re (hc.symm.trans hm)⟩

private theorem betatrivial_zero_re {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) :
    (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2 * (j : ℝ)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]

private theorem betatrivial_exp_bound {s : ℂ} {j : ℕ} {u : ℝ}
    (hs : s.re ≤ -(2 * (j : ℝ))) (hu : Real.log (4 / 3) ≤ u) :
    ‖Complex.exp (s * (u : ℂ))‖ ≤ (9 / 16 : ℝ) ^ j := by
  have hlog : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
  have hj : -(2 * (j : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hr : Real.exp (-(Real.log (4 / 3) + Real.log (4 / 3))) = (9 / 16 : ℝ) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
    norm_num
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (-(2 * (j : ℝ)) * Real.log (4 / 3)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hs (hlog.trans hu)).trans
        (mul_le_mul_of_nonpos_left hu hj))
    _ = _ := by
      rw [show -(2 * (j : ℝ)) * Real.log (4 / 3) =
        (j : ℝ) * (-(Real.log (4 / 3) + Real.log (4 / 3))) by ring, Real.exp_nat_mul, hr]

theorem betatrivial_term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ}
    (hX : 2 ≤ X) (j : ℕ) :
    ‖∫ u : ℝ, (window X u : ℂ) * Complex.exp (GoldbachR581.dirichletTrivialZero χ j * (u : ℂ))‖ ≤
      (9 / 16 : ℝ) ^ j / 2 := by
  let s := GoldbachR581.dirichletTrivialZero χ j
  let r : ℝ := (9 / 16) ^ j
  change ‖∫ u : ℝ, (window X u : ℂ) * Complex.exp (s * (u : ℂ))‖ ≤ r / 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨hb, hm⟩ := betatrivial_base_mass hX
  calc
    _ ≤ ∫ u : ℝ, ‖(window X u : ℂ) * Complex.exp (s * (u : ℂ))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, r * base X u := by
      apply integral_mono (betalap_window_integrable X s hX).norm (hb.const_mul r)
      intro u
      change ‖(window X u : ℂ) * Complex.exp (s * (u : ℂ))‖ ≤ r * base X u
      have hbounds : 0 ≤ window X u ∧ window X u ≤ base X u := BetaWindow.bounds hX u
      by_cases hu : u ≤ Real.log (4 / 3)
      · rw [betalap_window_zero_left hX hu, Complex.ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg hr (le_max_left _ _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbounds.1]
        calc
          _ ≤ window X u * r :=
            mul_le_mul_of_nonneg_left
              (betatrivial_exp_bound (betatrivial_zero_re χ j) (le_of_not_ge hu)) hbounds.1
          _ ≤ r * base X u := by
            rw [mul_comm (window X u)]
            exact mul_le_mul_of_nonneg_left hbounds.2 hr
    _ = _ := by simp only [integral_const_mul, hm, div_eq_mul_inv, one_mul]

theorem betatrivial {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 2 ≤ X) :
    let F := fun j : ℕ =>
      ∫ u : ℝ, (window X u : ℂ) * Complex.exp (GoldbachR581.dirichletTrivialZero χ j * (u : ℂ))
    Summable (fun j => ‖F j‖) ∧ (∑' j, ‖F j‖) ≤ 8 / 7 ∧ ‖∑' j, F j‖ ≤ 8 / 7 := by
  intro F
  let r : ℝ := 9 / 16
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hg := summable_geometric_of_lt_one hr₀ hr₁
  have hg' : Summable (fun j : ℕ => (1 / 2 : ℝ) * r ^ j) := hg.mul_left _
  have hle (j : ℕ) : ‖F j‖ ≤ (1 / 2 : ℝ) * r ^ j := by
    calc
      ‖F j‖ ≤ (9 / 16 : ℝ) ^ j / 2 := betatrivial_term_norm_le χ hX j
      _ = (1 / 2 : ℝ) * r ^ j := by dsimp [r]; ring
  have hs : Summable (fun j => ‖F j‖) := hg'.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have ht : (∑' j, ‖F j‖) ≤ 8 / 7 := by
    calc
      _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) * r ^ j := hs.tsum_le_tsum hle hg'
      _ = _ := by rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]; norm_num [r]
  exact ⟨hs, ht, (norm_tsum_le_tsum_norm hs).trans ht⟩

end BetaKernel


namespace PrimitiveQuadraticBound

open Real SmoothingLimit BetaKernel DirichletPoisson PoissonMassBound

theorem primitive_quadratic {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) {X : ℕ} (hx : 2 ≤ X) :
    ‖psi χ X‖ ≤ (50/193 : ℝ)*log (q:ℝ)*(sqrt (X:ℝ)+12/(X:ℝ)) + 8/7 := by
  let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W X))
  let T := fun j => smoothlimit_laplace (W X) (GoldbachR581.dirichletTrivialZero χ j)
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have h := critical_bound grh hp hx'
  have hs := (norm_tsum_le_tsum_norm h.1).trans h.2
  change ‖∑' z, F z‖ ≤ (sqrt (X:ℝ)+12/(X:ℝ))*(100/193)*poisson_mass χ (193/100) at hs
  have hnum := mul_le_mul_of_nonneg_left (primitive_mass_price hq hp grh)
    (show 0 ≤ (sqrt (X:ℝ)+12/(X:ℝ))*(100/193) by positivity)
  have ht : ‖∑' j, T j‖ ≤ 8/7 := (betatrivial χ hx').2.2
  have hpsi := beta_explicit grh hp hx
  rw [ite_eq_right hq, zero_sub] at hpsi
  change psi χ X = -(∑' j, T j) - ∑' z, F z at hpsi
  have hsum := norm_sub_le (-(∑' j, T j)) (∑' z, F z)
  rw [norm_neg] at hsum
  rw [hpsi]
  linarith only [hs,hnum,ht,hsum]

theorem primitive_quadratic_budget {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) {X : ℕ}
    (hx : 2 ≤ X) (hqX : q ≤ X) :
    ‖psi χ X‖ ≤ ((50/193 : ℝ)*log (q:ℝ))*sqrt (X:ℝ) + 3*(log (X:ℝ))^2+30*log (X:ℝ)+50 := by
  have h := primitive_quadratic grh hq hp hx
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have hlq : 0 ≤ log (q:ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hl : log (q:ℝ) ≤ log (X:ℝ) := log_le_log (by exact_mod_cast NeZero.pos q) (by exact_mod_cast hqX)
  have hr : 12/(X:ℝ) ≤ 6 := (div_le_iff₀ hx0).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left hr (show 0 ≤ (50/193:ℝ)*log (q:ℝ) by positivity)
  nlinarith only [h,he,hl,hlq,sq_nonneg (log (X:ℝ))]

end PrimitiveQuadraticBound


open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace EulerFactorBounds

private noncomputable def eulersharp_term (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (243 / 100 : ℝ)

private theorem eulersharp_nonneg (n : ℕ) : 0 ≤ eulersharp_term n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem eulersharp_term_le_log (n : ℕ) : eulersharp_term n ≤ eulerprice_f (n : ℝ) := by
  rw [eulersharp_term, eulerprice_f_eq_div (Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem eulersharp_summable : Summable eulersharp_term :=
  .of_nonneg_of_le eulersharp_nonneg eulersharp_term_le_log eulerprice_summable

private theorem eulersharp_log_rat {x l : ℝ} (hx : 0 < x) (hl : 0 ≤ l)
    (h : x ≤ ∑ i ∈ Finset.range 28, l ^ i / (i.factorial : ℝ)) : Real.log x ≤ l :=
  (Real.log_le_iff_le_exp hx).2 (h.trans (Real.sum_le_exp_of_nonneg hl 28))

private noncomputable def eulersharp_rat : ℕ → ℝ
  | 2 => 1286241661 / 10000000000
  | 3 => 761096639 / 10000000000
  | 4 => 238682008 / 10000000000
  | 5 => 322238270 / 10000000000
  | 7 => 172002416 / 10000000000
  | 8 => 44291134 / 10000000000
  | 9 => 52727255 / 10000000000
  | 11 => 70671773 / 10000000000
  | 13 => 50372842 / 10000000000
  | 16 => 8218904 / 10000000000
  | 17 => 28992683 / 10000000000
  | 19 => 22994889 / 10000000000
  | 23 => 15392437 / 10000000000
  | 25 => 6451787 / 10000000000
  | 27 => 3652839 / 10000000000
  | 29 => 9411398 / 10000000000
  | 31 => 8161872 / 10000000000
  | 32 => 1525145 / 10000000000
  | 37 => 5583255 / 10000000000
  | 41 => 4474321 / 10000000000
  | 43 => 4036437 / 10000000000
  | 47 => 3328738 / 10000000000
  | _ => 0

private theorem eulersharp_term_zero_le (n : ℕ) (hn : ¬ IsPrimePow n)
    (hb : 0 ≤ eulersharp_rat n) : eulersharp_term n ≤ eulersharp_rat n := by
  simpa only [eulersharp_term, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, zero_div]
    using hb

private theorem eulersharp_term_two_factors (n p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n)
    (hb : 0 ≤ eulersharp_rat n) : eulersharp_term n ≤ eulersharp_rat n := by
  apply eulersharp_term_zero_le n ?_ hb
  intro hn
  obtain ⟨r, _, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp hn
  exact hpq ((hu p ⟨hp, hpn⟩).trans (hu q ⟨hq, hqn⟩).symm)

private theorem eulersharp_term_rat (n p k : ℕ) (l d : ℝ)
    (hp : p.Prime) (hk : k ≠ 0) (hn : p ^ k = n) (hl : 0 ≤ l) (hd : 0 < d)
    (hlog : (p : ℝ) ≤ ∑ i ∈ Finset.range 28, l ^ i / (i.factorial : ℝ))
    (hpow : d ^ (100 : ℕ) ≤ (n : ℝ) ^ (243 : ℕ))
    (hq : l / d ≤ eulersharp_rat n) : eulersharp_term n ≤ eulersharp_rat n := by
  have hm : ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
    rw [← hn, ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [eulersharp_term, hm]
  exact ((div_le_div_of_nonneg_right (eulersharp_log_rat hp' hl hlog)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    (div_le_div_of_nonneg_left hl hd (eulerprice_rpow_rat (Nat.cast_nonneg _) hpow))).trans hq

set_option maxHeartbeats 4000000 in
private theorem eulersharp_prefix_term (n : ℕ) (hn : n < 49) :
    eulersharp_term n ≤ eulersharp_rat n := by
  interval_cases n
  · exact eulersharp_term_zero_le 0 not_isPrimePow_zero (by norm_num [eulersharp_rat])
  · exact eulersharp_term_zero_le 1 not_isPrimePow_one (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 2 2 1 (693147181 / 1000000000) (5388934307 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 3 3 1 (1098612289 / 1000000000) (14434596523 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 4 2 2 (693147181 / 1000000000) (29040612970 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 5 5 1 (1609437913 / 1000000000) (49945585719 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 6 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 7 7 1 (1945910150 / 1000000000) (113132722196 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 8 2 3 (693147181 / 1000000000) (156497955544 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 9 3 2 (1098612289 / 1000000000) (208357576797 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 10 2 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 11 11 1 (2397895273 / 1000000000) (339300285388 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 12 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 13 13 1 (2564949358 / 1000000000) (509192907885 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 14 2 7 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 15 3 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 16 2 4 (693147181 / 1000000000) (843357201681 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 17 17 1 (2833213345 / 1000000000) (977216697239 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 18 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 19 19 1 (2944438980 / 1000000000) (1280475432223 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 20 2 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 21 3 7 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 22 2 11 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 23 23 1 (3135494216 / 1000000000) (2037035705828 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 24 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 25 5 2 (1609437913 / 1000000000) (2494561532911 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 26 2 13 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 27 3 3 (1098612289 / 1000000000) (3007557553699 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 28 2 7 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 29 29 1 (3367295830 / 1000000000) (3577891240465 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 30 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 31 31 1 (3433987205 / 1000000000) (4207352659438 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 32 2 5 (693147181 / 1000000000) (4544796557589 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 33 3 11 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 34 2 17 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 35 5 7 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 36 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 37 37 1 (3610917913 / 1000000000) (6467406957049 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 38 2 19 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 39 3 13 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 40 2 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 41 41 1 (3713572067 / 1000000000) (8299745428850 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 42 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 43 43 1 (3761200116 / 1000000000) (9318121030038 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 44 2 11 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 45 3 5 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 46 2 23 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])
  · exact eulersharp_term_rat 47 47 1 (3850147602 / 1000000000) (11566389010877 / 1000000000)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      (by norm_num [eulersharp_rat])
  · exact eulersharp_term_two_factors 48 2 3 (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num [eulersharp_rat])

private theorem eulersharp_prefix_bound :
    ∑ n ∈ Finset.range 49, eulersharp_term n ≤ (3120548703 / 10000000000 : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Finset.range 49, eulersharp_rat n :=
      Finset.sum_le_sum fun n hn => eulersharp_prefix_term n (Finset.mem_range.mp hn)
    _ = _ := by norm_num [Finset.sum_range_succ, eulersharp_rat]

private theorem eulersharp_tail_integral :
    ∑' n : ℕ, eulerprice_f ((n + 49 : ℕ) : ℝ) ≤ eulerprice_F 48 := by
  have hd (x : ℝ) (hx : x ∈ Ici (48 : ℝ)) :
      HasDerivAt (fun y => -eulerprice_F y) (eulerprice_f x) x :=
    eulerprice_F_deriv (lt_of_lt_of_le (by norm_num) (mem_Ici.mp hx))
  have hn (x : ℝ) (hx : x ∈ Ioi (48 : ℝ)) : 0 ≤ eulerprice_f x :=
    eulerprice_f_nonneg (le_trans (by norm_num) (mem_Ioi.mp hx).le)
  have hi : ∫ x in Ioi (48 : ℝ), eulerprice_f x = eulerprice_F 48 := by
    simpa only [sub_neg_eq_add, zero_add] using
      integral_Ioi_of_hasDerivAt_of_nonneg' hd hn eulerprice_F_limit
  have ha : AntitoneOn eulerprice_f (Ici (48 : ℝ)) :=
    eulerprice_antitone.mono (Ici_subset_Ici.mpr (by norm_num))
  rw [← hi]
  simpa only [Nat.add_assoc, Nat.cast_ofNat] using ha.tsum_comp_add_le_integral 48
    (integrableOn_Ioi_deriv_of_nonneg' hd hn eulerprice_F_limit) hn

private theorem eulersharp_tail_bound :
    ∑' n : ℕ, eulersharp_term (n + 49) ≤ (126023887 / 10000000000 : ℝ) := by
  have htail : eulerprice_F 48 ≤ (126023887 / 10000000000 : ℝ) := by
    have hl : Real.log 48 ≤ (3871201011 / 1000000000 : ℝ) :=
      eulersharp_log_rat (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hp : (253615019406 / 1000000000 : ℝ) ≤ (48 : ℝ) ^ (143 / 100 : ℝ) :=
      eulerprice_rpow_rat (m := 143) (by norm_num) (by norm_num)
    rw [eulerprice_F, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 48), ← div_eq_inv_mul]
    calc
      _ ≤ ((3871201011 / 1000000000 : ℝ) / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2) /
          (253615019406 / 1000000000) := by
        have hnum : Real.log 48 / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2 ≤
            (3871201011 / 1000000000 : ℝ) / (143 / 100) + 1 / (143 / 100 : ℝ) ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right hl (by norm_num : (0 : ℝ) ≤ 143 / 100)
          linarith only [hdiv]
        exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by norm_num) _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp)
      _ ≤ _ := by norm_num
  have hshift : Function.Injective (fun n : ℕ => n + 49) := by
    intro a b h
    exact Nat.add_right_cancel h
  exact ((eulersharp_summable.comp_injective hshift).tsum_le_tsum
    (fun n => eulersharp_term_le_log (n + 49))
    (eulerprice_summable.comp_injective hshift)).trans (eulersharp_tail_integral.trans htail)

theorem eulersharp_vonMangoldt_tsum_le :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (243 / 100 : ℝ)) ≤
      (3246573 / 10000000 : ℝ) := by
  change ∑' n : ℕ, eulersharp_term n ≤ _
  rw [← eulersharp_summable.sum_add_tsum_nat_add 49]
  linarith only [eulersharp_prefix_bound, eulersharp_tail_bound]

private theorem eulersharp_norm_term_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖LSeries.term (eulerprice_coeff χ) ((243 / 100 : ℝ) : ℂ) n‖ ≤ eulersharp_term n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using eulersharp_nonneg 0
  rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re, eulersharp_term]
  have hm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  rw [eulerprice_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hm (χ.norm_le_one _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem eulersharp_norm_logDeriv_le_of_re_ge {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : (243 / 100 : ℝ) ≤ z.re) :
    ‖logDeriv χ.LFunction z‖ ≤ (3246573 / 10000000 : ℝ) := by
  have hz1 : 1 < z.re := lt_of_lt_of_le (by norm_num) hz
  have hs : LSeriesSummable (eulerprice_coeff χ) z := χ.LSeriesSummable_twist_vonMangoldt hz1
  rw [← norm_neg (logDeriv χ.LFunction z), ← eulerprice_series χ hz1, LSeries]
  refine ((norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun n => ?_) eulersharp_summable)).trans eulersharp_vonMangoldt_tsum_le
  exact (LSeries.norm_term_le_of_re_le_re _ (by simpa using hz) n).trans
    (eulersharp_norm_term_le χ n)

theorem eulersharp_norm_logDeriv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖logDeriv χ.LFunction (243 / 100 : ℂ)‖ ≤ (3246573 / 10000000 : ℝ) :=
  eulersharp_norm_logDeriv_le_of_re_ge χ (by norm_num [Complex.div_re])

theorem eulersharp_re_completed_add_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Real.log (N : ℝ) / 2 + (logDeriv χ.completedLFunction (243 / 100 : ℂ)).re ≤
      Real.log (N : ℝ) / 2 + (logDeriv χ.gammaFactor (243 / 100 : ℂ)).re + 3246573 / 10000000 := by
  rw [eulerprice_logDeriv_completed χ (z := (243 / 100 : ℂ)) (by norm_num [Complex.div_re]),
    Complex.add_re]
  have h := (Complex.re_le_norm _).trans (eulersharp_norm_logDeriv_le χ)
  linarith only [h]

end EulerFactorBounds

noncomputable section

open MeasureTheory Set

namespace BetaKernel

private theorem trivsharp_window_le_exp {X : ℝ} (hX : 2 ≤ X) (u : ℝ) :
    window X u ≤ Real.exp u / X := by
  have hb : 0 ≤ Real.exp u / X := div_nonneg (Real.exp_pos u).le (by linarith)
  exact (BetaWindow.bounds hX u).2.trans
    (max_le hb (mul_le_of_le_one_right hb (sub_le_self 1 hb)))

private theorem trivsharp_integrand_norm {X : ℝ} (hX : 2 ≤ X) (u : ℝ) (z : ℂ) :
    ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ =
      window X u * Real.exp (z.re * u) := by
  have hw : 0 ≤ window X u := (BetaWindow.bounds hX u).1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem trivsharp_first {X : ℝ} (hX : 2 ≤ X) {z : ℂ} (hz : z.re ≤ 0) :
    ‖∫ u : ℝ, (window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤ 1 / 2 := by
  have hXpos : 0 < X := by linarith only [hX]
  have hRe : -1 < (0 : ℂ).re := by norm_num
  have hb (u : ℝ) : 0 ≤ base X u := le_max_left _ _
  have hib : Integrable (base X) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, hb] using
      (betalap_base_integrable X 0 hXpos hRe).norm
  have hcast : (∫ u : ℝ, (base X u : ℂ)) = Complex.ofReal (∫ u : ℝ, base X u) :=
    integral_complex_ofReal
  have hmass : (∫ u : ℝ, base X u) = 1 / 2 := by
    have hm : (∫ u : ℝ, (base X u : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      simpa using betalap_base_laplace X 0 hXpos hRe
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hcast.symm.trans hm)
  calc
    _ ≤ ∫ u : ℝ, ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, base X u := by
      apply integral_mono (betalap_window_integrable X z hX).norm hib
      intro u
      change ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤ base X u
      by_cases hu : u ≤ Real.log (4 / 3)
      · rw [betalap_window_zero_left hX hu, Complex.ofReal_zero, zero_mul, norm_zero]
        exact hb u
      · have hu₀ : 0 ≤ u :=
          (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)).trans (le_of_not_ge hu)
        have he : Real.exp (z.re * u) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hz hu₀)
        rw [trivsharp_integrand_norm hX]
        exact (mul_le_of_le_one_right (BetaWindow.bounds hX u).1 he).trans
          (BetaWindow.bounds hX u).2
    _ = 1 / 2 := hmass

private theorem trivsharp_tail_term {X : ℝ} (hX : 2 ≤ X) (j : ℕ) {z : ℂ}
    (hz : z.re ≤ -(2 * ((j : ℝ) + 1))) :
    ‖∫ u : ℝ, (window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
      ((3 / 4 : ℝ) / X) * (9 / 16 : ℝ) ^ j := by
  let a : ℝ := Real.log (4 / 3)
  let c : ℝ := (9 / 16 : ℝ) ^ j / X
  let g : ℝ → ℝ := (Ioi a).indicator (fun u : ℝ => Real.exp (-u))
  have hXpos : 0 < X := by linarith only [hX]
  have ha : 0 ≤ a := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi a)
  have haexp : Real.exp (-a) = 3 / 4 := by
    rw [show a = Real.log (4 / 3) from rfl, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hgeom : Real.exp (-(a + a)) = 9 / 16 := by
    rw [neg_add, Real.exp_add, haexp]
    norm_num
  calc
    _ ≤ ∫ u : ℝ, ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, c * g u := by
      apply integral_mono (betalap_window_integrable X z hX).norm (hg.const_mul c)
      intro u
      change ‖(window X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤ c * g u
      by_cases hu : a < u
      · have harg : (z.re + 1) * u ≤ -u + (j : ℝ) * (-(a + a)) := by
          have hj : -(2 * (j : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
          calc
            _ ≤ (-(2 * ((j : ℝ) + 1)) + 1) * u :=
              mul_le_mul_of_nonneg_right (add_le_add_left hz 1) (ha.trans hu.le)
            _ = -u + (-(2 * (j : ℝ))) * u := by ring
            _ ≤ -u + (-(2 * (j : ℝ))) * a := by
              exact add_le_add_right (mul_le_mul_of_nonpos_left hu.le hj) _
            _ = _ := by ring
        rw [trivsharp_integrand_norm hX]
        calc
          _ ≤ (Real.exp u / X) * Real.exp (z.re * u) :=
            mul_le_mul_of_nonneg_right (trivsharp_window_le_exp hX u) (Real.exp_pos _).le
          _ = Real.exp ((z.re + 1) * u) / X := by
            rw [add_mul, one_mul, Real.exp_add]
            ring
          _ ≤ Real.exp (-u + (j : ℝ) * (-(a + a))) / X :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) hXpos.le
          _ = c * g u := by
            rw [Real.exp_add, Real.exp_nat_mul, hgeom]
            simp only [g, indicator_of_mem (show u ∈ Ioi a from hu)]
            dsimp [c]
            ring
      · rw [betalap_window_zero_left hX (le_of_not_gt hu), Complex.ofReal_zero, zero_mul,
          norm_zero]
        simp only [g, indicator_of_notMem (show u ∉ Ioi a from hu), mul_zero]
        exact le_rfl
    _ = _ := by
      rw [integral_const_mul]
      change c * (∫ u : ℝ, (Ioi a).indicator (fun v : ℝ => Real.exp (-v)) u) = _
      rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi, haexp]
      dsimp [c]
      ring

theorem trivsharp_of_re_le (z : ℕ → ℂ) (hz : ∀ j, (z j).re ≤ -(2 * (j : ℝ)))
    {X : ℝ} (hX : 2 ≤ X) :
    let F := fun j : ℕ => ∫ u : ℝ, (window X u : ℂ) * Complex.exp (z j * (u : ℂ))
    Summable (fun j => ‖F j‖) ∧ (∑' j, ‖F j‖) ≤ 1 / 2 + 12 / (7 * X) ∧
      ‖∑' j, F j‖ ≤ 1 / 2 + 12 / (7 * X) := by
  intro F
  let r : ℝ := 9 / 16
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hXpos : 0 < X := by linarith only [hX]
  have hg := summable_geometric_of_lt_one hr₀ hr₁
  have hcomp : Summable (fun j : ℕ => ((3 / 4 : ℝ) / X) * r ^ j) :=
    hg.mul_left _
  have hle (j : ℕ) : ‖F (j + 1)‖ ≤ ((3 / 4 : ℝ) / X) * r ^ j :=
    trivsharp_tail_term hX j (by simpa only [Nat.cast_add, Nat.cast_one] using hz (j + 1))
  have htail : Summable (fun j : ℕ => ‖F (j + 1)‖) :=
    hcomp.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hs : Summable (fun j => ‖F j‖) := (summable_nat_add_iff 1).mp htail
  have hzero : ‖F 0‖ ≤ 1 / 2 :=
    trivsharp_first hX (by simpa using hz 0)
  have hcap : (∑' j, ‖F (j + 1)‖) ≤ 12 / (7 * X) := by
    calc
      _ ≤ ∑' j : ℕ, ((3 / 4 : ℝ) / X) * r ^ j := htail.tsum_le_tsum hle hcomp
      _ = _ := by
        rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
        dsimp [r]
        field_simp [hXpos.ne']
        ring
  have ht : (∑' j, ‖F j‖) ≤ 1 / 2 + 12 / (7 * X) := by
    calc
      _ = ‖F 0‖ + (∑' j, ‖F (j + 1)‖) := by
        simpa only [Finset.sum_range_one] using (hs.sum_add_tsum_nat_add 1).symm
      _ ≤ _ := add_le_add hzero hcap
  exact ⟨hs, ht, (norm_tsum_le_tsum_norm hs).trans ht⟩

end BetaKernel

noncomputable section

open MeasureTheory

namespace BetaKernel

theorem trivsharp {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 2 ≤ X) :
    let F := fun j : ℕ =>
      ∫ u : ℝ, (window X u : ℂ) * Complex.exp (GoldbachR581.dirichletTrivialZero χ j * (u : ℂ))
    Summable (fun j => ‖F j‖) ∧ (∑' j, ‖F j‖) ≤ 1 / 2 + 12 / (7 * X) ∧
      ‖∑' j, F j‖ ≤ 1 / 2 + 12 / (7 * X) := by
  refine trivsharp_of_re_le (GoldbachR581.dirichletTrivialZero χ) (fun j => ?_) hX
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]

end BetaKernel

namespace PrimitiveQuadraticBound

open Real Finset SmoothingLimit DirichletPoisson BetaKernel EulerFactorBounds DigammaBounds PoissonMassBound

theorem mass_sharp {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) :
    poisson_mass χ (193/100) ≤ log (q:ℝ)/2 - (193/100)/16 := by
  classical
  have ident := poisson_identity hq hp grh (σ := 243/100) (by norm_num)
  rw [show (243/100:ℝ)-1/2 = 193/100 by norm_num] at ident
  have he := eulersharp_re_completed_add_le χ
  have hg := digamma_gammaFee_character χ
  have hf := GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ := χ) (z := (243/100:ℂ))
    (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (by norm_num [Complex.div_re]))
  have hf' := congrArg Complex.re hf
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,Complex.log_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hf'
  push_cast at ident
  linarith only [ident,he,hg,hf']

noncomputable def psiReal (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
    ((((n:ℝ)/x)*(1-(n:ℝ)/x):ℝ):ℂ)

theorem real_sum (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 2 ≤ x) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W x) = psiReal χ x := by
  classical
  have hx0 : 0<x := by linarith
  unfold smoothlimit_primeSum psiReal
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).1 with h | h
    · subst n; simp [smoothlimit_gm_coefficient]
    · have hw := BetaWindow.integer_weight hx0 (show 2≤n by omega)
      rw [ite_eq_left ((Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hn).2)] at hw
      change smoothlimit_gm_coefficient χ n * (BetaWindow.win x (log (n:ℝ)) : ℂ) = _
      rw [hw]
      rfl
  · intro n hn
    by_cases hz : n=0
    · subst n; simp [smoothlimit_gm_coefficient]
    · have hf : ⌊x⌋₊<n := by
        simp only [Finset.mem_Icc,not_and] at hn
        exact lt_of_not_ge (hn (by omega))
      have h₂ : 2≤⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx : ((2:ℕ):ℝ)≤x)
      have hw := BetaWindow.integer_weight hx0 (show 2 ≤ n by omega)
      rw [ite_eq_right (not_le.mpr ((Nat.floor_lt hx0.le).mp hf))] at hw
      change _ * (BetaWindow.win x (log (n:ℝ)) : ℂ) = 0
      rw [hw,Complex.ofReal_zero,mul_zero]

theorem cubic_correction {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q≠1) (hp : χ.IsPrimitive) {x : ℝ} (hx : 2≤x) :
    ‖psiReal χ x‖ ≤ ((50/193:ℝ)*log (q:ℝ)-1/16)*(sqrt x+12/x)+1/2+12/(7*x) := by
  let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W x))
  let T := fun j => smoothlimit_laplace (W x) (GoldbachR581.dirichletTrivialZero χ j)
  have hh := critical_bound grh hp hx
  have hn := (norm_tsum_le_tsum_norm hh.1).trans hh.2
  change ‖∑' z, F z‖ ≤ _ at hn
  have hx0 : 0<x := by linarith
  have hc := mul_le_mul_of_nonneg_left (mass_sharp grh hq hp)
    (show 0 ≤ (sqrt x+12/x)*(100/193) by positivity)
  have ht : ‖∑' j, T j‖ ≤ 1/2+12/(7*x) := (trivsharp χ hx).2.2
  have hpsi := smoothlimit_gm_continuous_formula grh hp (Complex.continuous_ofReal.comp (betalap_window_continuous x))
    (Real.log_pos (by norm_num : (1:ℝ)<4/3)) (BetaWindow.support hx) hh.1
  change smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W x) = _ at hpsi
  rw [real_sum χ hx, ite_eq_right hq,zero_sub] at hpsi
  change psiReal χ x = -(∑' j,T j) - (∑' z,F z) at hpsi
  have hsum := norm_sub_le (-(∑' j,T j)) (∑' z,F z)
  rw [norm_neg] at hsum
  rw [hpsi]
  linarith only [hn,hc,ht,hsum]

private theorem small_quad {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0<x) (hsmall : x≤16) : ‖psiReal χ x‖ ≤ 16 := by
  have hlog16 : log (16:ℝ) ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hbound : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ‖χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)*
        ((((n:ℝ)/x)*(1-(n:ℝ)/x):ℝ):ℂ)‖ ≤ 1 := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    have hnx := (Nat.le_floor_iff hx.le).mp h₂
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hl := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have h4 := (log_le_log hn0 (hnx.trans hsmall)).trans hlog16
    have hq : 0≤(n:ℝ)/x*(1-(n:ℝ)/x) := mul_nonneg (div_nonneg hn0.le hx.le)
      (sub_nonneg.mpr ((div_le_one hx).mpr hnx))
    have hw : (n:ℝ)/x*(1-(n:ℝ)/x) ≤ 1/4 := by nlinarith only [sq_nonneg ((n:ℝ)/x-1/2)]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hq, abs_of_nonneg hΛ]
    have hc := mul_le_of_le_one_left hΛ (χ.norm_le_one (n:ZMod q))
    have h5 := mul_le_mul hc hw hq hΛ
    linarith only [h5,hl,h4]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hbound).trans
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,Nat.card_Icc]
  have hfloor := Nat.floor_le hx.le
  norm_num
  exact_mod_cast (show ⌊x⌋₊ ≤ 16 by exact_mod_cast hfloor.trans hsmall)

theorem primitive_quad_all_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) {x : ℝ} (hx : 0 < x) :
    ‖psiReal χ x‖ ≤ ((50/193:ℝ)*log (q:ℝ)-1/16)*sqrt x +
      1/2 + (log (q:ℝ)+70)*x^(-(1/4 : ℝ)) := by
  have hq₂ : (2:ℝ) ≤ q := by exact_mod_cast (show 2≤q by have := NeZero.pos q; omega)
  have hlog := (log_le_log (by norm_num : (0:ℝ)<2) hq₂)
  have hlq : 0≤ log (q:ℝ) := by linarith only [hlog,log_two_gt_d9]
  have hc : 0 ≤ (50/193:ℝ)*log (q:ℝ)-1/16 := by linarith only [hlog,log_two_gt_d9]
  have hpow : (16:ℝ)^(1/4:ℝ) = 2 := by
    rw [show (16:ℝ)=2^(4:ℕ) by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  by_cases hlarge : 16 ≤ x
  · have h := cubic_correction grh hq hp (show 2≤x by linarith)
    have h4 : (4:ℝ) ≤ x^(3/4:ℝ) := by
      calc
        _ ≤ (16:ℝ)^(3/4:ℝ) := by
          rw [show (3/4:ℝ) = (1/4:ℝ)*(3:ℕ) by norm_num,rpow_mul (by norm_num : (0:ℝ)≤16),hpow]
          norm_num
        _ ≤ _ := rpow_le_rpow (by norm_num) hlarge (by norm_num)
    have h4x : 4/x ≤ x^(-(1/4:ℝ)) := by
      apply (div_le_iff₀ hx).mpr
      calc
        4 ≤ x^(3/4:ℝ) := h4
        _ = x^(-(1/4:ℝ) + 1) := by norm_num
        _ = x^(-(1/4:ℝ))*x := by rw [rpow_add hx, rpow_one]
    have hT : 12/(7*x) ≤ 70*(4/x) := by
      rw [show 12/(7*x)=(12/7)/x by ring,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hx.le
    have hm : ((50/193:ℝ)*log (q:ℝ)-1/16)*(12/x) ≤ log (q:ℝ)*(4/x) := by
      rw [←mul_div_assoc,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hlq]) hx.le
    have hm' := mul_le_mul_of_nonneg_left h4x (show 0≤log (q:ℝ)+70 by linarith)
    linarith only [h,hT,hm,hm']
  · have hs := small_quad χ hx (le_of_not_ge hlarge)
    have hr := rpow_le_rpow_of_nonpos hx (le_of_not_ge hlarge) (by norm_num : -(1/4:ℝ)≤0)
    rw [rpow_neg (by norm_num : (0:ℝ)≤16),hpow] at hr
    have hM := mul_le_mul_of_nonneg_left hr (show 0≤log (q:ℝ)+70 by linarith)
    linarith only [hs,hM,mul_nonneg hc (sqrt_nonneg x),hlq]

end PrimitiveQuadraticBound
