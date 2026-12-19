import Chen.Estimates.Middle.ReciprocalTinyBinData
import Chen.Estimates.Upper.ReciprocalFastBranch
noncomputable section
namespace SignedReflection.Reciprocal.Small
open Window.Fast Real Finset
set_option maxHeartbeats 1500000

lemma Bands.le {i : ℕ} {bs : List ℕ} (h : Bands i bs) : i ≤ 316 := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => omega

def bill (z : ℕ) (f : ℕ → ℕ) (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::bs => (if z ≤ 4*i then up (f i*b) 10000000000 else 0) + bill z f (i+1) bs

lemma Bands.bound {i z : ℕ} {bs : List ℕ} (h : Bands i bs)
    (f : ℕ → ℕ) (F : ℝ → ℝ) (hz : 4 ∣ z)
    (hf : ∀ j : ℕ, z ≤ 4*j → j < 316 → ∀ x : ℝ, (j:ℝ)/32 ≤ x → x ≤ 9.875 → F x ≤ (f j:ℝ)/Window.Fast.D)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp ((z:ℝ)/128) < (p:ℝ) ∧
      exp ((i:ℝ)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp 9.875) :
    (∑ p ∈ s, F (log p)/p) ≤ (bill z f i bs:ℝ)/Window.Fast.D := by
  induction h generalizing s with
  | nil =>
    have he : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have ht := (hs p hp).2.2
      rw [show (↑(316:ℕ):ℝ)/32=9.875 by norm_num] at ht
      exact ht.1.not_ge ht.2
    simp [he,bill]
  | @cons i b bs hb ht ih =>
    let a := fun p : ℕ => (p:ℝ) ≤ exp (((i:ℝ)+1)/32)
    have hu := ih (s.filter fun p => ¬a p) (by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂,_,h₃⟩ := hs p hp
      rw [Nat.cast_add,Nat.cast_one]
      exact ⟨h₁,h₂,not_le.mp h,h₃⟩)
    rw [bill,Nat.cast_add,add_div,←sum_filter_add_sum_filter_not s a]
    apply add_le_add _ hu
    split
    · rename_i hzi
      have he := hb (s.filter a) (by
        intro p hp
        obtain ⟨hp,h⟩ := mem_filter.mp hp
        exact ⟨(hs p hp).1,(hs p hp).2.2.1,h⟩)
      calc
        _ ≤ ∑ p ∈ s.filter a, (f i:ℝ)/Window.Fast.D*(1/(p:ℝ)) := by
          refine sum_le_sum (fun p hp => ?_)
          obtain ⟨hp,_⟩ := mem_filter.mp hp
          obtain ⟨h₁,_,h₂,h₃⟩ := hs p hp
          have hp' : 0 < (p:ℝ) := by exact_mod_cast h₁.pos
          rw [←div_eq_mul_one_div]
          exact div_le_div_of_nonneg_right (hf i hzi ht.le _
            ((lt_log_iff_exp_lt hp').mpr h₂).le ((log_le_iff_le_exp hp').mpr h₃)) hp'.le
        _ ≤ _ := by
          rw [←mul_sum]
          apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (f i:ℝ)/Window.Fast.D))
          apply le_trans _ (up_scale (by norm_num : 0 < (↑(10000000000:ℕ):ℝ)))
          push_cast
          exact le_of_eq (by ring)
    · rename_i hz'
      have hh : (↑i+1:ℝ)/32 ≤ (z:ℝ)/128 := by
        have h' : 4*((i:ℝ)+1) ≤ z := by exact_mod_cast (show 4*(i+1) ≤ z by omega)
        linarith
      have he : s.filter a = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p h
        obtain ⟨hp,h⟩ := mem_filter.mp h
        exact (hs p hp).2.1.not_ge (le_trans h (exp_le_exp.mpr hh))
      simp [he]
end SignedReflection.Reciprocal.Small
