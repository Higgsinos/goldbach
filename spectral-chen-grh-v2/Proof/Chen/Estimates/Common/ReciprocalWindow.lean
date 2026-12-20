import Chen.Estimates.Common.ReciprocalEdge

/-! Finite-window prime estimate (T3), with an explicit smaller error. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Targets Real SpectralChen.Intervals.Rows.Ordered MeasureTheory Finset
open scoped ArithmeticFunction
set_option maxHeartbeats 1000000

variable (d : Cell) {m X A t : ℝ}

lemma greater {n : ℕ} (hA : A = d.Y-d.h) (hn : n ∈ d.long) :
    n.Prime ∧ exp A < (n:ℝ) := by
  obtain ⟨hp,hl,_⟩ := (mem_filter.mp hn).2
  exact ⟨hp,(lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0 < (n:ℝ))).mp (hA.trans_lt hl)⟩

lemma G_ramp (hh : d.h = 1/64) (hA : A = d.Y-d.h) (ht : exp A < t) :
    d.G (log t) ≤ ramp (exp A) t := by
  have h := exp_pos A
  have hp := h.trans ht
  have h₁ := log_le_sub_one_of_pos (div_pos hp h)
  rw [log_div hp.ne' h.ne', log_exp] at h₁
  apply max_le (mul_nonneg (by positivity : 0 ≤ 64/exp A) (sub_nonneg.mpr ht.le))
  apply (min_le_of_right_le (min_le_of_left_le ?_))
  rw [hh]
  rw [hh] at hA
  rw [le_sub_iff_add_le,le_div_iff₀ h] at h₁
  field_simp
  linarith only [h₁,congrArg (fun x => x * exp A) hA]

lemma W_large (hx : 1 < t) : d.W t = 0 := by
  simp [Cell.W,Cell.w,not_le.mpr hx]

lemma upper_sum (s : Finset ℕ)
    (hX : 0 < X) :
    (∑ n ∈ s, d.G (log n) * d.W (n/X)) =
    ∑ n ∈ s.filter (fun n : ℕ => (n:ℝ) ≤ X), d.G (log n) * d.W (n/X) := by
  symm
  exact sum_subset (filter_subset _ _) fun n hn he => by
    have hn' : X < (n:ℝ) := lt_of_not_ge fun hn' => he (mem_filter.mpr ⟨hn,hn'⟩)
    rw [W_large d ((one_lt_div hX).mpr hn'), mul_zero]

lemma prime_eq {n : ℕ} (hn : n.Prime) (ht : Good d A X n) :
    d.W (n/X) = F d X n * Λ n := by
  rw [F,poly_eq d ht.unit.1 ht.unit.2, ArithmeticFunction.vonMangoldt_apply_prime hn,
    div_mul_cancel₀ _ (log_pos ht.gt).ne']

def loss (A : ℝ) := 1.32 / (A * √(exp A))

lemma loss_nonneg (hA : 0 < A) : 0 ≤ loss A := by unfold loss; positivity

theorem t3 (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hx : exp A ≤ X)
    (s : Finset ℕ) (hs : s ⊆ d.long) :
    (∑ n ∈ s, d.G (log n) * d.W (n/X)) ≤
    (∫ t in Set.Ioc (exp A) X, d.W (t/X)/log t) + X * loss A := by
  let m := knee A X
  have ha := exp_pos A
  have hX := ha.trans_le hx
  obtain ⟨ham,hmX,hm'⟩ := knee_spec hx
  have hm : 0 < m := ha.trans_le ham
  have hv : Good d A X X := ⟨hl,hb,hx,le_rfl⟩
  have he : (∫ t in Set.Ioc (exp A) X, d.W (t/X)/log t) =
      (∫ t in Set.Ioc (exp A) X, F d X t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht' : Good d A X t := ⟨hl,hb,ht.1.le,ht.2⟩
    rw [F, poly_eq _ ht'.unit.1 ht'.unit.2]
  rw [he,loss,←mul_div_assoc,mul_comm X (1.32:ℝ),upper_sum d s hX]
  apply le_trans _ (weighted_bound d g hv (show m = knee A X from rfl))
  let S := s.filter (fun n : ℕ => (n:ℝ) ≤ X)
  have hpr : ∀ n ∈ S, n.Prime ∧ exp A < (n:ℝ) ∧ (n:ℝ) ≤ X := by
    intro n hn
    obtain ⟨hns,hn'⟩ := mem_filter.mp hn
    obtain ⟨hp,ht⟩ := greater d hA (hs hns)
    exact ⟨hp,ht,hn'⟩
  rw [←sum_filter_add_sum_filter_not S (fun n : ℕ => (n:ℝ) ≤ m)]
  apply add_le_add
  · have hsub : S.filter (fun n : ℕ => (n:ℝ) ≤ m) ⊆ Ioc ⌊exp A⌋₊ ⌊m⌋₊ := by
      intro n hn
      obtain ⟨hs',hn'⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨(Nat.floor_lt ha.le).mpr (hpr n hs').2.1,Nat.le_floor hn'⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · apply sum_le_sum
      intro n hn
      obtain ⟨hp,ht,ht'⟩ := hpr n (mem_filter.mp hn).1
      rw [T,mul_assoc,←prime_eq d hp (show Good d A X n from ⟨hl,hb,ht.le,ht'⟩)]
      exact mul_le_mul_of_nonneg_right (G_ramp d hh hA ht) (d.W_bounds _).1
    · intro n hn _
      obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
      have ht := ((Nat.floor_lt ha.le).mp hi).le
      have ht' : (n:ℝ) ≤ m := (Nat.le_floor_iff hm.le).mp hj
      have hv' : Good d A X n := ⟨hl,hb,ht,ht'.trans hmX⟩
      exact mul_nonneg (mul_nonneg (ramp_range ha ht (ht'.trans hm')).1 (F_cap d hv').1)
        ArithmeticFunction.vonMangoldt_nonneg
  · have hsub : S.filter (fun n : ℕ => ¬ (n:ℝ) ≤ m) ⊆ Ioc ⌊m⌋₊ ⌊X⌋₊ := by
      intro n hn
      obtain ⟨hs',hn'⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨(Nat.floor_lt hm.le).mpr (lt_of_not_ge hn'),Nat.le_floor (hpr n hs').2.2⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · apply sum_le_sum
      intro n hn
      obtain ⟨hp,ht,ht'⟩ := hpr n (mem_filter.mp hn).1
      rw [←prime_eq d hp (show Good d A X n from ⟨hl,hb,ht.le,ht'⟩)]
      exact mul_le_of_le_one_left (d.W_bounds _).1 (d.G_bounds _).2
    · intro n hn _
      obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
      have ht := ((Nat.floor_lt hm.le).mp hi).le
      have ht' := (Nat.le_floor_iff hX.le).mp hj
      have hv' : Good d A X n := ⟨hl,hb,ham.trans ht,ht'⟩
      exact mul_nonneg (F_cap d hv').1 ArithmeticFunction.vonMangoldt_nonneg

end SignedReflection.Reciprocal.Window
