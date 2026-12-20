import Chen.Estimates.Common.ReciprocalGrid

/-! Cumulative mass control implies a weighted bound with a continuous main term. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Finset MeasureTheory
set_option maxHeartbeats 1500000
variable {s : Finset ℕ} {Z w ε a b : ℝ} {F : ℝ → ℝ}

lemma int_div (ha : 0 < a) (hf : Continuous F) :
    IntegrableOn (fun t => F t/t) (Set.Ioc a b) := by
  have h : ContinuousOn (fun t => F t/t) (Set.Icc a b) :=
    hf.continuousOn.div (continuousOn_id' _) (fun _ ht => (ha.trans_le ht.1).ne')
  exact h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma int_const_div (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    (∫ t in Set.Ioc a b, c/t) = c*log (b/a) := by
  rw [show (fun t => c/t) = (fun t => c * (1/t)) by ext; ring,integral_const_mul,
    ←intervalIntegral.integral_of_le hab,integral_one_div_of_pos ha (ha.trans_le hab)]

lemma int_split (hf : Continuous F) (hZ : 0 < Z) (ha : Z ≤ a) (hab : a ≤ b) :
    (∫ t in Set.Ioc Z b, F t/t) =
      (∫ t in Set.Ioc Z a, F t/t) + ∫ t in Set.Ioc a b, F t/t := by
  rw [←intervalIntegral.integral_of_le (ha.trans hab),←intervalIntegral.integral_of_le ha,
    ←intervalIntegral.integral_of_le hab]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (int_div hZ hf))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (int_div (hZ.trans_le ha) hf))).symm

def Covered (Z ε : ℝ) (F : ℝ → ℝ) (r : Finset ℕ) (a : ℝ) : Prop :=
  (∑ q ∈ r, F (log q)/q) + (log (a/Z)+ε-mass r)*F a ≤
    ε*F Z + ∫ t in Set.Ioc Z a, F t/t

lemma covered_later (hc : Cumulative s Z w ε) (hf : Continuous F)
    (hm : AntitoneOn F (Set.Icc Z w)) {r : Finset ℕ}
    (ha : Z ≤ a) (hab : a ≤ b) (hb : b ≤ w)
    (hr : r ⊆ upto s a) (h : Covered Z ε F r a) : Covered Z ε F r b := by
  have hZ := hc.pos
  have hp := hZ.trans_le ha
  have hp' := hp.trans_le hab
  have h₁ : mass r ≤ log (a/Z)+ε :=
    le_trans (sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => by positivity))
      (hc.bound a ⟨ha,hab.trans hb⟩)
  have h₂ := hm ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab
  have hi : (∫ t in Set.Ioc a b, F b/t) ≤ ∫ t in Set.Ioc a b, F t/t := by
    apply setIntegral_mono_on (int_div hp continuous_const) (int_div hp hf) measurableSet_Ioc
    intro t ht
    exact div_le_div_of_nonneg_right (hm ⟨ha.trans ht.1.le,ht.2.trans hb⟩
      ⟨ha.trans hab,hb⟩ ht.2) (hp.trans ht.1).le
  rw [int_const_div hp hab,log_div hp'.ne' hp.ne'] at hi
  unfold Covered at h ⊢
  rw [int_split hf hZ ha hab,log_div hp'.ne' hZ.ne']
  have hx := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  rw [log_div hp.ne' hZ.ne'] at hx h
  linarith only [hx,h,hi]

lemma covered_subset (hc : Cumulative s Z w ε) (hf : Continuous F)
    (hm : AntitoneOn F (Set.Icc Z w)) (r : Finset ℕ) :
    ∀ b ∈ Set.Icc Z w, r ⊆ upto s b → Covered Z ε F r b := by
  induction r using Finset.strongInductionOn with
  | _ r ih =>
    intro b hb hr
    by_cases h : r.Nonempty
    · obtain ⟨q,hq,hmax⟩ := exists_max_image r (fun q : ℕ => log q) h
      obtain ⟨hs,hb'⟩ := mem_filter.mp (hr hq)
      have ha := (hc.lower q hs).le
      have hsub : r ⊆ upto s (log q) := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp (hr hp)).1,hmax p hp⟩
      apply covered_later hc hf hm ha hb' hb.2 hsub
      have h₀ := ih (r.erase q) (erase_ssubset hq) (log q) ⟨ha,hb'.trans hb.2⟩
        ((erase_subset q r).trans hsub)
      unfold Covered mass at h₀ ⊢
      have he := sum_erase_add _ (fun n : ℕ => F (log n)/n) hq
      have he' := sum_erase_add _ (fun n : ℕ => 1/(n:ℝ)) hq
      rw [←he,←he']
      simp only [div_eq_mul_inv]
      simp only [div_eq_mul_inv] at h₀
      linarith only [h₀]
    · rw [not_nonempty_iff_eq_empty.mp h]
      apply covered_later hc hf hm le_rfl hb.1 hb.2 (empty_subset _)
      simp [Covered,mass,div_self hc.pos.ne']

theorem transfer (hc : Cumulative s Z w ε) (hz : Z ≤ w) (hf : Continuous F)
    (hm : AntitoneOn F (Set.Icc Z w)) (hp : 0 ≤ F w) :
    (∑ q ∈ s, F (log q)/q) ≤ ε*F Z + ∫ t in Set.Ioc Z w, F t/t := by
  have h := covered_subset hc hf hm s w ⟨hz,le_rfl⟩
    (fun q hq => mem_filter.mpr ⟨hq,hc.upper q hq⟩)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hc.total hz)) hp)) h

end SignedReflection.Reciprocal.Window
