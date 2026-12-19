import SpectralChen.Clocks.GlobalLanePlan
import SpectralChen.Reflection.GlobalOrderedBins
import SpectralChen.Reflection.GlobalOrderedGridClock
import SpectralChen.Transfer.GlobalResolventOpeningCheck

/-! The prefix and the remaining true prime coordinates, in descending
order. The initial prefix ends at the fixed logarithm 153/32. -/
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Clock
open Real Finset
variable {p q i K j r : ℕ} {Z : ℝ}

theorem log_open : (113:ℝ) ≤ exp (153/32) ∧ exp (153/32) < 127 := by
  have hlo := log_bound (show 0 < (113:ℕ) by decide) (a:=153) (b:=32)
    (by decide) (by decide +kernel)
  constructor
  · norm_num at hlo
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 113)).mp hlo
  have hu : exp (153/32/256) ≤ 8192/8039 := by
    have h := add_one_le_exp (-(153/32/256:ℝ))
    rw [exp_neg] at h
    have h' := exp_pos (153/32/256)
    rw [le_inv_comm₀ (by norm_num) h'] at h
    linarith
  have h := pow_le_pow_left₀ (exp_pos _).le hu 256
  rw [← exp_nat_mul,show (↑(256:ℕ):ℝ)*(153/32/256) = 153/32 by norm_num] at h
  exact h.trans_lt (by norm_num)

set_option maxRecDepth 16384 in
theorem opening_iff : p ∈ opening ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (153/32) := by
  have he : ∀ a ∈ opening, Nat.Prime a ∧ 3 ≤ a ∧ a ≤ 113 := by decide +kernel
  constructor
  · intro h
    have hp := he p h
    exact ⟨hp.1,hp.2.1,(Nat.cast_le.mpr hp.2.2).trans (by push_cast; exact log_open.1)⟩
  · rintro ⟨hp,h₁,h₂⟩
    have h : p < 127 := by exact_mod_cast (h₂.trans_lt log_open.2)
    have ht : ∀ a : Fin 127, Nat.Prime a.val → 3 ≤ a.val → a.val ∈ opening := by decide +kernel
    exact ht ⟨p,h⟩ hp h₁

def outerList (Z : ℝ) : List ℕ :=
  (P Z ++ seven).filter (fun p => decide (exp (153/32) < (p:ℝ)))

theorem mem_outer_base (hz : 4.875 ≤ Z) :
    p ∈ outerList Z ↔ Nat.Prime p ∧ exp (153/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp Z := by
  rw [outerList,List.mem_filter,decide_eq_true_eq,Grid.mem_P_base hz]
  constructor
  · exact fun h => ⟨h.1.1,h.2,h.1.2.2⟩
  · rintro ⟨hp,hl,hu⟩
    have h : (3:ℝ) ≤ p := by linarith only [hl,log_open.1]
    exact ⟨⟨hp,by exact_mod_cast h,hu⟩,hl⟩

theorem outer_sorted (Z : ℝ) : (outerList Z).Pairwise (· > ·) :=
  (P_seven_sorted Z).filter _

theorem outer_nodup (Z : ℝ) : (outerList Z).Nodup :=
  (P_seven_nodup Z).filter _

theorem split_base (hz : 4.875 ≤ Z) : P Z ++ seven = outerList Z ++ opening := by
  have hu : exp (153/32) ≤ exp Z := exp_le_exp.mpr (by linarith)
  have hd : (outerList Z ++ opening).Pairwise (· > ·) := by
    apply List.pairwise_append.mpr
    refine ⟨outer_sorted _,by decide,?_⟩
    intro a ha b hb
    exact Nat.cast_lt.mp ((opening_iff.mp hb).2.2.trans_lt ((mem_outer_base hz).mp ha).2.1)
  apply List.Perm.eq_of_pairwise' (P_seven_sorted Z) hd
  apply (List.perm_ext_iff_of_nodup (P_seven_nodup _) (hd.imp (by
    intro a b h; exact ne_of_gt h))).mpr
  intro p
  rw [Grid.mem_P_base hz,List.mem_append,opening_iff,mem_outer_base hz]
  by_cases hp : (p:ℝ) ≤ exp (153/32)
  · simp [hp,not_lt.mpr hp,hp.trans hu]
  have hh : (3:ℝ) ≤ p := by linarith only [hp,log_open.1]
  have h₁ : 3 ≤ p := by exact_mod_cast hh
  simp [h₁,hp,lt_of_not_ge hp]

def shift (K p : ℕ) := ⌈log p * K⌉₊

theorem shift_le (hK : 0 < K) (hp : 0 < p) :
    shift K p ≤ r ↔ (p:ℝ) ≤ exp (r/K) := by
  rw [shift,Nat.ceil_le,← log_le_iff_le_exp (by positivity : (0:ℝ) < p),le_div_iff₀ (by positivity)]

theorem shift_time (hK : 0 < K) (p : ℕ) : log p ≤ shift K p * (1/(K:ℝ)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem shift_sorted_base (hz : 4.875 ≤ Z) (K : ℕ) :
    (outerList Z).Pairwise (fun a b => shift K b ≤ shift K a) := by
  apply (outer_sorted Z).imp_of_mem
  intro a b _ hb h
  have hp := ((mem_outer_base hz).mp hb).1.pos
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (log_le_log (by positivity) (Nat.cast_le.mpr (le_of_lt h))) (Nat.cast_nonneg _))

theorem first_lt (hK : 0 < K) (hp : Nat.Prime p) (hl : exp (153/32) < (p:ℝ)) :
    firstBin K < shift K p := by
  rw [←not_le,shift_le hK hp.pos,not_le]
  apply lt_of_le_of_lt _ hl
  apply exp_le_exp.mpr
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show firstBin K * 32 ≤ 153*K by
    rw [Nat.mul_comm 153]; exact Nat.div_mul_le_self _ _)

theorem mem_outer (hz : 9.875 ≤ Z) :
    p ∈ outerList Z ↔ Nat.Prime p ∧ exp (153/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp Z :=
  mem_outer_base (by linarith)

theorem split (hz : 9.875 ≤ Z) : P Z ++ seven = outerList Z ++ opening :=
  split_base (by linarith)

theorem shift_sorted (hz : 9.875 ≤ Z) (K : ℕ) :
    (outerList Z).Pairwise (fun a b => shift K b ≤ shift K a) :=
  shift_sorted_base (by linarith) _

#print axioms split_base
#print axioms split
end SpectralChen.Lanes
