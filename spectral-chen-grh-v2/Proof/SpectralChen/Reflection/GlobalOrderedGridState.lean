import SpectralChen.Reflection.GlobalOrderedGridStep

/-! The running discrepancy bounds every subinterval, including partial steps. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset

def base := log 18999

def Cap (u v e : ℝ) := ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) →
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log v - log u + e

def Prefix (n b : ℕ) := ∀ u : ℝ, base ≤ u → u ≤ log n →
  Cap u (log n) ((b:ℝ)/scale+0.00006)

structure State (n l b : ℕ) : Prop where
  large : 18999 ≤ n
  odd : Odd n
  approx : log n ≤ (l:ℝ)/scale
  peak : Prefix n b
  uniform : ∀ u v : ℝ, base ≤ u → u ≤ v → v ≤ log n → Cap u v 0.00106

variable {m a c n l b d : ℕ}

theorem base_pos : 0 < base := log_pos (by norm_num)

lemma prev (hn : 18999 ≤ n) (ho : Odd n) {p : ℕ} (hp : p.Prime)
    (hl : p < n+2) : p ≤ n := by
  by_cases h : p = 2
  · omega
  have := Nat.odd_iff.mp ho
  have := Nat.odd_iff.mp (hp.odd_of_ne_two h)
  omega

lemma State.next_prefix (h : State n l b) (hd : d = 0 ∨ 1 < d ∧ d < n+2 ∧ (n+2)%d = 0) :
    Prefix (n+2) (b+charge (n+2) d-debit (n+2) (update n l)) := by
  intro u hu hv s hs
  have hn := h.large
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hm : (0:ℝ) < (↑(n+2:ℕ):ℝ) := by positivity
  have hu₀ := base_pos.trans_le hu
  have hprev (p : ℕ) (hp : p ∈ s.erase (n+2)) :
      p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp (log n) := by
    obtain ⟨he,hp⟩ := mem_erase.mp hp
    obtain ⟨hp,hp₁,hp₂⟩ := hs p hp
    rw [exp_log hm] at hp₂
    rw [exp_log hn₀]
    exact ⟨hp,hp₁,Nat.cast_le.mpr (prev hn h.odd hp
      (lt_of_le_of_ne (Nat.cast_le.mp hp₂) he))⟩
  let e := ((b+charge (n+2) d-debit (n+2) (update n l):ℕ):ℝ)/scale
  have he : 0 ≤ e := by unfold e; positivity
  by_cases ht : u ≤ log n
  · have hp := h.peak u hu ht _ hprev
    have hd' := debit_le hn (log_update hn h.approx)
    have hr := residual (n+2) (update n l) b d
    by_cases hj : n+2 ∈ s
    · have hc := charge_le (by omega : 0 < n+2) (hs _ hj).1 hd
      rw [← sum_erase_add _ _ hj]
      linarith only [hp,hd',hr,hc]
    rw [erase_eq_of_notMem hj] at hp
    linarith only [hp,hd',hr,show 0 ≤ (charge (n+2) d:ℝ)/scale by positivity]
  have hs₀ : s.erase (n+2) = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
    ht (exp_le_exp.mp ((hprev p hp).2.1.le.trans (hprev p hp).2.2)))
  have hs' : (∑ p ∈ s, 1/(p:ℝ)) ≤ 0.00006 := by
    by_cases hj : n+2 ∈ s
    · rw [← sum_erase_add _ _ hj,hs₀,sum_empty,zero_add,div_le_iff₀ hm]
      have : (18999:ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      linarith
    rw [erase_eq_of_notMem hj] at hs₀
    rw [hs₀,sum_empty]
    norm_num
  unfold e at he
  linarith only [he,hs',log_le_log hu₀ hv]

theorem State.next (h : State n l b) (hd : d = 0 ∨ 1 < d ∧ d < n+2 ∧ (n+2)%d = 0)
    (hz : b+charge (n+2) d-debit (n+2) (update n l) ≤ 10000000) :
    State (n+2) (update n l) (b+charge (n+2) d-debit (n+2) (update n l)) := by
  have hn := h.large
  refine ⟨by omega,h.odd.add_even (by decide),log_update hn h.approx,h.next_prefix hd,?_⟩
  intro u v hu huv hv s hs
  rcases lt_or_eq_of_le hv with hv|rfl
  · by_cases he : v ≤ log n
    · exact h.uniform u v hu huv he s hs
    have hprev (p : ℕ) (hp : p ∈ s) : p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp (log n) := by
      obtain ⟨hp,h₁,h₂⟩ := hs p hp
      have he' := h₂.trans_lt (exp_lt_exp.mpr hv)
      rw [exp_log (by positivity)] at he'
      rw [exp_log (by exact_mod_cast (by omega : 0<n) : 0 < (n:ℝ))]
      exact ⟨hp,h₁,Nat.cast_le.mpr (prev hn h.odd hp (Nat.cast_lt.mp he'))⟩
    by_cases ht : u ≤ log n
    · exact (h.uniform u (log n) hu ht le_rfl s hprev).trans
        (by linarith only [log_le_log ((base_pos.trans_le hu).trans_le ht) (not_le.mp he).le])
    have hs₀ : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
      ht (exp_le_exp.mp ((hprev p hp).2.1.le.trans (hprev p hp).2.2)))
    rw [hs₀,sum_empty]
    linarith only [log_le_log (base_pos.trans_le hu) huv]
  have hj := h.next_prefix hd u hu huv s hs
  have hz' := (Nat.cast_le (α:=ℝ)).mpr hz
  unfold scale at hj
  push_cast at hz' hj ⊢
  linarith only [hj,hz']

theorem run_sound {k w : ℕ} (hr : run m a c n l b w k = true) (hs : State n l b) :
    State m a c := by
  induction k generalizing n l b w with
  | zero =>
    simp only [run,decide_eq_true_eq] at hr
    obtain ⟨rfl,rfl,rfl⟩ := hr
    exact hs
  | succ k ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at hr
    exact ih hr.2 (hs.next hr.1.1 hr.1.2)

theorem Cert.sound (hc : Cert n l b m a c) (hs : State n l b) : State m a c := by
  induction hc with
  | part _ _ h => exact run_sound h hs
  | join _ _ h₁ h₂ => exact h₂ (h₁ hs)

end SpectralChen.Intervals.Rows.Ordered.Grid
