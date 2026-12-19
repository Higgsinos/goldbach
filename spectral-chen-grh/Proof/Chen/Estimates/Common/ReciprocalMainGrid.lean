import Chen.Estimates.Common.ReciprocalMainPrice

noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset
set_option maxHeartbeats 600000

variable {i z : ℕ} {L : ℝ}

def A (L : ℝ) := L/3 - 1
def B (L : ℝ) (q : ℕ) := L - log q
def unit (L : ℝ) (q : ℕ) :=
  (log ((B L q - A L)/A L) + 1/1000000000) * L / B L q / q

lemma main_box (hL : 4600 ≤ L) (hi : i < 14000) (hz : valid i z) (q : ℕ)
    (hlo : L*x i ≤ log q) (hhi : log q ≤ L*x (i+1)) :
    unit L q ≤ coef i z / q := by
  have h₀ : 0 < L := by linarith
  have ha : 0 < A L := by unfold A; linarith
  have hc : c*L ≤ A L := by unfold c A; linarith
  have hc' : 0 < c := by unfold c; norm_num
  have hei : (i:ℝ) < 14000 := by exact_mod_cast hi
  have hx : x (i+1) ≤ 1/3 := by
    have h : (i:ℝ)+1 ≤ 14000 := by exact_mod_cast hi
    unfold x
    push_cast
    linarith
  have hq : log q ≤ L/3 := by linarith only [hhi,mul_le_mul_of_nonneg_left hx h₀.le]
  have hb : 0 < B L q := by unfold B; linarith
  have ht : (B L q - A L)/A L ≤ top i := by
    unfold top
    rw [sub_div,div_self ha.ne',sub_le_sub_iff_right,div_le_div_iff₀ ha hc']
    have h₁ : 0 ≤ 1-x i := by unfold x; linarith
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hlo hc'.le,
      mul_le_mul_of_nonneg_left hc h₁]
  have hp : 0 < (B L q - A L)/A L := div_pos (by unfold B A; linarith) ha
  have hl := (log_le_log hp ht).trans (log_bound hi hz)
  unfold unit coef
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ hb (by linarith)]
  have h₁ : L*(1-x (i+1)) ≤ B L q := by unfold B; linarith
  have h₂ : 0 ≤ ell z+1/1000000000 := by unfold ell; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ h₂,mul_le_mul_of_nonneg_right hl
    (mul_nonneg h₀.le (by linarith : 0 ≤ 1-x (i+1)))]

lemma grid_sound (g : GRH) (hL : 4600 ≤ L) (ds : List ℕ) {b : ℕ} (hi₀ : 3738 ≤ i)
    (hr : run i b ds = true) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ L*x i < log p ∧ log p ≤ L/3) :
    (b:ℝ)/1000000000000 + (∑ q ∈ s, unit L q) ≤ 0.56247 := by
  induction ds generalizing i b s with
  | nil =>
    simp only [run,decide_eq_true_eq] at hr
    obtain ⟨rfl,h⟩ := hr
    have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := hs p hp
      norm_num [x] at this
      linarith only [this.2.1,this.2.2]
    rw [he,sum_empty]
    have : (b:ℝ) ≤ 562470000000 := by exact_mod_cast h
    linarith
  | cons z ds ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨hi,hz⟩,hr⟩ := hr
    let a := s.filter fun p : ℕ => log p ≤ L*x (i+1)
    let d := s.filter fun p : ℕ => ¬ log p ≤ L*x (i+1)
    have ha : ∀ p ∈ a, Nat.Prime p ∧ L*x i ≤ log p ∧ log p ≤ L*x (i+1) := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hs p h).2.1.le,h'⟩
    have h₁ : (∑ p ∈ a, unit L p) ≤ (price i z:ℝ)/1000000000000 :=
      (sum_le_sum (fun p hp => main_box hL hi hz p (ha p hp).2.1 (ha p hp).2.2)).trans
        (short_charge g hL hi₀ hi z a ha)
    have h₂ := ih (by omega) hr d (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,lt_of_not_ge h',(hs p h).2.2⟩)
    have he : (∑ p ∈ a, unit L p) + (∑ p ∈ d, unit L p) = ∑ p ∈ s, unit L p :=
      sum_filter_add_sum_filter_not _ _ _
    rw [Nat.cast_add] at h₂
    linarith only [he,h₁,h₂]

theorem grid (g : GRH) (hL : 4600 ≤ L) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 0.089*L < log p ∧ log p ≤ L/3) :
    (∑ q ∈ s, unit L q) ≤ 0.56247 := by
  obtain ⟨ds,hds⟩ := certificate
  have h := grid_sound g hL ds le_rfl hds s (fun p hp =>
    ⟨(hs p hp).1,by norm_num [x]; linarith only [(hs p hp).2.1],(hs p hp).2.2⟩)
  simpa using h

#print axioms grid
end SignedReflection.Reciprocal.Main
