import Chen.Estimates.Common.ReciprocalT16

/-! Partial summation on an arbitrary finite mesh. Only the cumulative
prime mass carries the endpoint debit. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Finset
set_option maxHeartbeats 1200000

variable {Z w ε : ℝ} {s : Finset ℕ} {m : ℕ} {x : ℕ → ℝ} {F : ℝ → ℝ}

def upto (s : Finset ℕ) (t : ℝ) := s.filter fun q : ℕ => log q ≤ t

def mass (s : Finset ℕ) := ∑ q ∈ s, 1/(q:ℝ)
def debit (s : Finset ℕ) (F : ℝ → ℝ) (t : ℝ) :=
  ∑ q ∈ upto s t, (F (log q) - F t)/q

def cost (ε : ℝ) (x : ℕ → ℝ) (m : ℕ) (F : ℝ → ℝ) :=
  ε*F (x 0) + ∑ i ∈ range m, F (x i)*(x (i+1)-x i)/(x i)

structure Mesh (x : ℕ → ℝ) (m : ℕ) (Z w : ℝ) : Prop where
  start : x 0 = Z
  stop : x m = w
  mono : Monotone x

structure Cumulative (s : Finset ℕ) (Z w ε : ℝ) : Prop where
  pos : 0 < Z
  lower : ∀ q ∈ s, Z < log q
  upper : ∀ q ∈ s, log q ≤ w
  bound : ∀ t ∈ Set.Icc Z w, mass (upto s t) ≤ log (t/Z) + ε

lemma Mesh.mem (hx : Mesh x m Z w) (i : ℕ) (hi : i ≤ m) : x i ∈ Set.Icc Z w :=
  ⟨hx.start.symm.trans_le (hx.mono (Nat.zero_le _)),(hx.mono hi).trans_eq hx.stop⟩

lemma Cumulative.total (hc : Cumulative s Z w ε) (h : Z ≤ w) : mass s ≤ log (w/Z) + ε := by
  have he : upto s w = s := filter_true_of_mem hc.upper
  simpa only [he] using hc.bound w ⟨h,le_rfl⟩

lemma debit_step (hc : Cumulative s Z w ε) (hf : AntitoneOn F (Set.Icc Z w))
    {a b : ℝ} (ha : a ∈ Set.Icc Z w) (hb : b ∈ Set.Icc Z w) (h : a ≤ b) :
    debit s F b ≤ debit s F a + (F a-F b)*(log (b/Z)+ε) := by
  have hd := sub_nonneg.mpr (hf ha hb h)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc.bound b hb) hd))
  have he : debit s F a = ∑ q ∈ upto s b,
      if log q ≤ a then (F (log q)-F a)/q else 0 := by
    rw [←sum_filter]
    have hsub : (upto s b).filter (fun q : ℕ => log q ≤ a) = upto s a := by
      ext q
      simp only [upto,mem_filter]
      exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,u.2.trans h⟩,u.2⟩⟩
    rw [hsub]
    rfl
  rw [he,mass,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  split
  · exact le_of_eq (by ring)
  · rename_i hqa
    obtain ⟨hqs,hqb⟩ := mem_filter.mp hq
    rw [zero_add,mul_one_div]
    exact div_le_div_of_nonneg_right (sub_le_sub
      (hf ha ⟨(hc.lower q hqs).le,hqb.trans hb.2⟩ (not_le.mp hqa).le) le_rfl) (Nat.cast_nonneg _)

lemma grid_price (hc : Cumulative s Z w ε) (hx : Mesh x m Z w)
    (hf : AntitoneOn F (Set.Icc Z w)) (hp : ∀ t ∈ Set.Icc Z w, 0 ≤ F t) :
    (∑ q ∈ s, F (log q)/q) ≤ cost ε x m F := by
  have h : ∀ i ≤ m, debit s F (x i) + (log (x i/Z)+ε)*F (x i) ≤ cost ε x i F := by
    intro i
    induction i with
    | zero =>
      intro _
      have he : upto s Z = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨hs,h₀⟩ := mem_filter.mp hq
        exact (hc.lower q hs).not_ge h₀
      simp [debit,cost,hx.start,he,div_self hc.pos.ne']
    | succ i ih =>
      intro hi
      have hi' := Nat.le_of_succ_le hi
      have h₁ := hx.mem i hi'
      have h₂ := hx.mem (i+1) hi
      have ha := hc.pos.trans_le h₁.1
      have hb := hc.pos.trans_le h₂.1
      have h₃ := debit_step hc hf h₁ h₂ (hx.mono (Nat.le_succ _))
      have h₄ : log (x (i+1)/Z)-log (x i/Z) ≤ (x (i+1)-x i)/x i := by
        rw [log_div hb.ne' hc.pos.ne', log_div ha.ne' hc.pos.ne',sub_sub_sub_cancel_right,
          ←log_div hb.ne' ha.ne',sub_div,div_self ha.ne']
        exact log_le_sub_one_of_pos (div_pos hb ha)
      have h₅ := mul_le_mul_of_nonneg_left h₄ (hp _ h₁)
      rw [←mul_div_assoc] at h₅
      specialize ih hi'
      unfold cost at ih ⊢
      rw [sum_range_succ]
      linarith only [ih,h₃,h₅]
  specialize h m le_rfl
  rw [hx.stop,debit,show upto s w = s from filter_true_of_mem hc.upper] at h
  simp only [sub_div,sum_sub_distrib] at h
  have he := mul_le_mul_of_nonneg_right (hc.total (hx.start.symm.trans_le (hx.mem 0 (Nat.zero_le m)).2))
    (hp w ⟨hx.start.symm.trans_le (hx.mem 0 (Nat.zero_le m)).2,le_rfl⟩)
  rw [mass,sum_mul] at he
  simp only [one_div,inv_mul_eq_div] at he
  linarith only [h,he]

end SignedReflection.Reciprocal.Window
