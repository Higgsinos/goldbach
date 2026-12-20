import SpectralChen.Reflection.GlobalOrderedBinCost

/-! Merge the absolute table by adjacent intervals, retaining the left cutoff. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset

def Charge (a b u : ℝ) : Prop := ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ exp (153/32) < (p:ℝ) ∧ exp a < (p:ℝ) ∧ (p:ℝ) ≤ exp b) →
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ u

variable {a b c u v : ℝ} {i j K : ℕ}

theorem Charge.add (h : Charge a b u) (h' : Charge b c v) : Charge a c (u+v) := by
  intro s hs
  let A := s.filter (fun p : ℕ => (p:ℝ) ≤ exp b)
  let B := s.filter (fun p : ℕ => ¬(p:ℝ) ≤ exp b)
  have h₀ : (∑ p ∈ A, 1/((p:ℝ)-2)) + (∑ p ∈ B, 1/((p:ℝ)-2)) =
      ∑ p ∈ s, 1/((p:ℝ)-2) := sum_filter_add_sum_filter_not _ _ _
  rw [← h₀]
  refine add_le_add (h _ ?_) (h' _ ?_)
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃,-⟩ := hs p hp
    exact ⟨h₁,h₂,h₃,hp'⟩
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,-,h₄⟩ := hs p hp
  exact ⟨h₁,h₂,not_le.mp hp',h₄⟩

theorem merge (f : ℕ → ℕ) (R : ℝ) (hij : i ≤ j)
    (h : ∀ k ∈ Ioc i j, Charge ((k-1:ℕ)/ (K:ℝ)) ((k:ℝ)/K) ((f k:ℝ)/R)) :
    Charge ((i:ℝ)/K) ((j:ℝ)/K) ((↑(∑ k ∈ Ioc i j, f k):ℝ)/R) := by
  induction j,hij using Nat.le_induction with
  | base =>
    intro s hs
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hs p hp).2.2.1.not_ge (hs p hp).2.2.2
    simp [h]
  | succ j hj ih =>
    have h₁ := ih (fun k hk => h k (mem_Ioc.mpr
      ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans (Nat.le_succ _)⟩))
    have h₂ := h (j+1) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)
    rw [Nat.add_sub_cancel] at h₂
    rw [sum_Ioc_succ_top hj,Nat.cast_add (∑ k ∈ Ioc i j, f k),add_div]
    exact h₁.add h₂

theorem fine_interval (hj : j ≤ 416) :
    Charge ((i:ℝ)/32) ((j:ℝ)/32)
      ((↑(∑ k ∈ Ioc (max 153 i) j, Ticks.table k):ℝ)/10^14) := by
  by_cases he : max 153 i ≤ j
  · have ht : Charge ((↑(max 153 i:ℕ):ℝ)/32) ((j:ℝ)/32)
        ((↑(∑ k ∈ Ioc (max 153 i) j, Ticks.table k):ℝ)/10^14) := by
      have hh := merge (K:=32) Ticks.table (10^14) he
      rw [show (↑(32:ℕ):ℝ)=32 by norm_num] at hh
      refine hh ?_
      intro k hk s hs
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hk
      refine Ticks.bound k (by omega) (by omega) s fun p hp => ?_
      obtain ⟨hp,-,hl',hr'⟩ := hs p hp
      rw [Nat.cast_sub (by omega),Nat.cast_one] at hl'
      exact ⟨hp,hl',hr'⟩
    intro s hs
    apply ht s
    intro p hp
    obtain ⟨hp,h₁,h₂,h₃⟩ := hs p hp
    refine ⟨hp,h₁,?_,h₃⟩
    rcases le_total 153 i with h|h
    · rw [max_eq_right h]; exact h₂
    rw [max_eq_left h]
    norm_num at h₁ ⊢
    exact h₁
  intro s hs
  have h : s = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨-,h₁,h₂,h₃⟩ := hs p hp
    have hi := exp_lt_exp.mp (h₂.trans_le h₃)
    have hj' := exp_lt_exp.mp (h₁.trans_le h₃)
    apply he
    exact max_le (by exact_mod_cast (by linarith : (153:ℝ) ≤ j))
      (by exact_mod_cast (by linarith : (i:ℝ) ≤ j))
  rw [h,sum_empty]
  positivity

theorem fine_bin (hK : K ∣ 32) (hK0 : 0 < K) (hj : j ≤ 13*K) :
    Charge (↑(j-1:ℕ)/(K:ℝ)) ((j:ℝ)/K) ((tick K j:ℝ)/2^52) := by
  have he : K*(32/K) = 32 := Nat.mul_div_cancel' hK
  have h₀ : (K:ℝ)*(↑(32/K:ℕ):ℝ) = 32 := by exact_mod_cast he
  have he' (n : ℕ) : (↑(n*(32/K):ℕ):ℝ)/32 = (n:ℝ)/K := by
    rw [Nat.cast_mul,div_eq_div_iff (by norm_num) (by positivity)]
    linear_combination (n:ℝ) * h₀
  have hb : j*(32/K) ≤ 416 :=
    (Nat.mul_le_mul_right _ hj).trans (by rw [Nat.mul_assoc,he])
  have h := fine_interval (i:=(j-1)*(32/K)) hb
  rw [he',he'] at h
  intro s hs
  refine (h s hs).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [tick,ite_eq_left hj]
  refine le_trans ?_ (up_le _ _ (by decide : 0 < 10^14))
  unfold finer
  push_cast
  exact le_of_eq (by ring)

theorem fine (hK : K ∣ 32) (hK0 : 0 < K) (hij : i ≤ j) (hj : j ≤ 13*K) :
    Charge ((i:ℝ)/K) ((j:ℝ)/K) ((↑(∑ k ∈ Ioc i j, tick K k):ℝ)/2^52) :=
  merge _ _ hij (fun _ hk => fine_bin hK hK0 ((mem_Ioc.mp hk).2.trans hj))

end SpectralChen.Intervals.Rows.Ordered.Grid
