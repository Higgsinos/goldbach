import Chen.Estimates.Common.ReciprocalSections

/-! The two long sums over actual primes, including all truncation errors. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets MeasureTheory SpectralChen.Intervals.Rows.Ordered Finset
set_option maxHeartbeats 1200000
variable (d : Cell) {a b X t A : ℝ}

def pair (X : ℝ) := ∑ r ∈ d.long, ∑ s ∈ d.long,
  d.G (log r) * d.G (log s) * d.W (((r:ℝ)*s)/X)

def main (A X : ℝ) :=
  ∫ t in Set.Ioc (exp A) (X/exp A), U d (exp A) (X/exp A) X t / log t

def allowance (A X : ℝ) :=
  loss A * ((2 + rel A)*log (log (X/exp A)/A) + 2*rel A/A)

def cutoff (A X : ℝ) := d.long.filter fun r : ℕ => (r:ℝ) ≤ X / exp A

lemma pair_cut (hA : A = d.Y-d.h) (hX : 0 < X) :
    pair d X = ∑ r ∈ cutoff d A X, ∑ s ∈ d.long,
      d.G (log r) * d.G (log s) * d.W (((r:ℝ)*s)/X) := by
  unfold pair
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr he
  have hh := (greater d hA hr).2
  have hp := (exp_pos _).trans hh
  have hk : X < (r:ℝ)*exp A := (div_lt_iff₀ (exp_pos _)).mp
    (lt_of_not_ge fun hl => he (mem_filter.mpr ⟨hr,hl⟩))
  apply sum_eq_zero
  intro s hs
  rw [W_large d ((one_lt_div hX).mpr
    (hk.trans (mul_lt_mul_of_pos_left (greater d hA hs).2 hp))),mul_zero]

lemma pair_empty (hA : A = d.Y-d.h) (hx : 0 < X) (hX : X ≤ exp A * exp A) :
    pair d X = 0 := by
  rw [pair_cut d hA hx]
  apply sum_eq_zero
  intro r hr
  obtain ⟨h,hr'⟩ := mem_filter.mp hr
  exact ((greater d hA h).2.not_ge (hr'.trans ((div_le_iff₀ (exp_pos A)).mpr hX))).elim

lemma U_sum (ha : 1 < a) (b X : ℝ) (s : Finset ℕ) :
    (∑ r ∈ s, d.G (log r) * U d a b X r) =
      ∫ t in Set.Ioc a b, (∑ r ∈ s, d.G (log r) * d.W (r/(X/t)))/log t := by
  have hi : ∀ r ∈ s, IntegrableOn (fun t => d.G (log r) * d.W (r/(X/t))/log t) (Set.Ioc a b) := by
    intro r _
    have h := (W_integrable d ha (X/r) b).const_mul (d.G (log r))
    apply h.congr
    exact Filter.Eventually.of_forall fun t => by simp [div_div_eq_mul_div,mul_div_assoc,mul_comm]
  simp_rw [sum_div]
  rw [integral_finsetSum s hi]
  apply sum_congr rfl
  intro r hr
  unfold U
  rw [←integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by
    rw [←mul_div_assoc,div_div_eq_mul_div,div_div_eq_mul_div,mul_comm t]

lemma U_price (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hX : 0 < X) (hx : exp A ≤ X / exp A)
    (s : Finset ℕ) (hs : s ⊆ d.long) :
    (∑ r ∈ s, d.G (log r) * U d (exp A) (X/exp A) X r) ≤
      main d A X + (X*loss A)*log (log (X/exp A)/A) := by
  have ha := one_lt_exp_iff.mpr (by linarith : 0 < A)
  have hi : IntegrableOn (fun t => (∑ r ∈ s, d.G (log r) * d.W (r/(X/t)))/log t)
      (Set.Ioc (exp A) (X/exp A)) := by
    simp_rw [sum_div]
    apply integrable_finsetSum
    intro r hr
    have h := (W_integrable d ha (X/r) (X/exp A)).const_mul (d.G (log r))
    apply h.congr
    exact Filter.Eventually.of_forall fun t => by simp [div_div_eq_mul_div,mul_div_assoc,mul_comm]
  rw [U_sum d ha]
  have h := setIntegral_mono_on hi ((U_integrable d ha (X/exp A) X).add
    (error_int ha (X/exp A) (X*loss A))) measurableSet_Ioc
  have hpt : ∀ t ∈ Set.Ioc (exp A) (X/exp A),
      (∑ r ∈ s, d.G (log r) * d.W (r/(X/t)))/log t ≤
        U d (exp A) (X/exp A) X t / log t + (X*loss A)/t/log t := by
    intro t ht
    rw [←add_div, mul_div_right_comm]
    exact div_le_div_of_nonneg_right
      (t3_section d g hh hA hl hb hX (Set.Ioc_subset_Icc_self ht) s hs) (log_pos (ha.trans ht.1)).le
  specialize h hpt
  simp only [Pi.add_apply] at h
  rw [integral_add (U_integrable d ha (X/exp A) X) (error_int ha (X/exp A) (X*loss A)),
    error_eval ha hx,log_exp] at h
  exact h

theorem pair_bound (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hx : exp A * exp A ≤ X) :
    pair d X ≤ main d A X + X * allowance A X := by
  have ha := exp_pos A
  have hX := (mul_pos ha ha).trans_le hx
  have hB := (le_div_iff₀ ha).mpr hx
  have hlo := loss_nonneg (by linarith : 0 < A)
  let s := cutoff d A X
  have hs : s ⊆ d.long := filter_subset _ _
  have hpos : 0 < X/exp A := by positivity
  have hv := (le_log_iff_exp_le hpos).mpr hB
  have h₁ := z3 g (by linarith : 15 ≤ A) hv s (by
    intro p hp
    obtain ⟨hp',h⟩ := mem_filter.mp hp
    obtain ⟨hpp,h₀⟩ := greater d hA hp'
    exact ⟨hpp,h₀.le,by rw [exp_log hpos]; exact h⟩)
  have h₂ := U_price d g hh hA hl hb hX hB s hs
  rw [pair_cut d hA hX]
  calc
    _ ≤ ∑ r ∈ s, (d.G (log r)*U d (exp A) (X/exp A) X r + (X*loss A)*(1/(r:ℝ))) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr',hr₀⟩ := mem_filter.mp hr
      have h₀ := (greater d hA hr').2
      have h := t3_section d g hh hA hl hb hX ⟨h₀.le,hr₀⟩ d.long (Finset.Subset.refl _)
      have hg := d.G_bounds (log r)
      simp_rw [mul_assoc,←mul_sum]
      rw [show X*(loss A*(1/(r:ℝ))) = X/r*loss A by ring]
      have he := mul_le_mul_of_nonneg_left h hg.1
      rw [mul_add] at he
      apply le_trans _ (he.trans (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hg.2)))
      apply le_of_eq
      simp only [div_div_eq_mul_div,mul_comm (r:ℝ)]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum]
      unfold allowance
      linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hX.le hlo)]

end SignedReflection.Reciprocal.Window
