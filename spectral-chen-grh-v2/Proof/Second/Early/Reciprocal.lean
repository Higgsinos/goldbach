import Second.Early.Data03
import Second.Early.Data45
import SpectralChen.Samples.GlobalFineCache

/-! Independent reciprocal-bin charges used by the early marked
progressions. These are bounds on actual prime sums. -/
noncomputable section
namespace Second.Early
open Finset Real
open SignedReflection.Targets
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered
open scoped Classical

def checkCore03 (j : ℕ) : Bool := decide
  (Fine.quickPr (j-1) ≤ (bins03[j]?.getD (0,0)).1 ∧
    Fine.quickSq (j-1) ≤ (bins03[j]?.getD (0,0)).2)

def checkTail03 (j : ℕ) : Bool := decide
  (SpectralChen.Intervals.Rows.Ordered.Grid.tick 64 j ≤ (bins03[j]?.getD (0,0)).1 ∧
    SpectralChen.Intervals.Rows.Ordered.Grid.extra 64 j ≤ 2*err03 j)

def checkMass45 (j : ℕ) : Bool := decide
  (SpectralChen.Intervals.Rows.Ordered.Grid.tick 32 j ≤ masses45[j]?.getD 0 ∧ SpectralChen.Intervals.Rows.Ordered.Grid.extra 32 j ≤ extra45[j]?.getD 0)

theorem core03_amount {j : ℕ} (hlo : 161 ≤ j) (hhi : j ≤ 832)
    (h : checkCore03 j=true) :
    Fine.prime (j-1) ≤ (bins03[j]?.getD (0,0)).1 ∧
      Fine.square (j-1) ≤ (bins03[j]?.getD (0,0)).2 := by
  unfold checkCore03 at h
  have h' := of_decide_eq_true h
  rw [(Fine.prices_at (i:=j-1) (by omega) (by omega)).1,
    (Fine.prices_at (i:=j-1) (by omega) (by omega)).2] at h'
  exact h'

theorem actual_core03 {j : ℕ} (hlo : 161 ≤ j) (hhi : j ≤ 832)
    (h : checkCore03 j=true) (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime ∧ shift 64 p=j) :
    (∑ p ∈ s,1/((p:ℝ)-1)) ≤ ((bins03[j]?.getD (0,0)).1:ℝ)/S ∧
      (∑ p ∈ s,1/((p:ℝ)*((p:ℝ)-1))) ≤ ((bins03[j]?.getD (0,0)).2:ℝ)/S := by
  have hbox := Fine.box (i:=j-1) (by omega) (by omega) s
    (by rw [Nat.sub_add_cancel (by omega)]; exact hs)
  have hb := core03_amount hlo hhi h
  exact ⟨hbox.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb.1) (by positivity)),
    hbox.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb.2) (by positivity))⟩

theorem actual_tail03 (G : GRH) {j : ℕ} (hj : 832 < j) (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime ∧ exp (832/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/64))
    (W : ℕ → ℝ) (hW : ∀ l,0 ≤ W l) (hm : Monotone W)
    (hdata : ∀ l ∈ Ioc 832 j,checkTail03 l=true) :
    (∑ p ∈ s,W (shift 64 p)/((p:ℝ)-1)) ≤ (∑ l ∈ Ioc 832 j,(((bins03[l]?.getD (0,0)).1:ℝ)/S)*W l) +
      ((2*err03 j:ℕ):ℝ)/S*W j := by
  have hp := marked_far G (K:=64) (i:=832) (j:=j) (by decide) (by decide) (by norm_num) hj s hs W hW hm
  apply hp.trans
  apply add_le_add
  · apply sum_le_sum
    intro l hl
    have hh := (of_decide_eq_true (hdata l hl)).1
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)) (hW l)
  · have hh := (of_decide_eq_true (hdata j (mem_Ioc.mpr ⟨hj,le_rfl⟩))).2
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)) (hW j)

theorem actual_mass45_far (G : GRH) {i j : ℕ} (hi : 416 ≤ i) (hij : i < j)
    (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime ∧ exp ((i:ℝ)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/32))
    (W : ℕ → ℝ) (hW : ∀ l,0 ≤ W l) (hm : Monotone W)
    (hdata : ∀ l ∈ Ioc i j,checkMass45 l=true) :
    (∑ p ∈ s,W (shift 32 p)/((p:ℝ)-1)) ≤ (∑ l ∈ Ioc i j,((masses45[l]?.getD 0:ℝ)/S)*W l) +
      (extra45[j]?.getD 0:ℝ)/S*W j := by
  have hi' : (416:ℝ) ≤ i := by exact_mod_cast hi
  have hp := marked_far G (K:=32) hi (by decide : 0 < 32) (by linarith : (4.875:ℝ) ≤ (i:ℝ)/32) hij s hs W hW hm
  apply hp.trans
  apply add_le_add
  · apply sum_le_sum
    intro l hl
    have hh := (of_decide_eq_true (hdata l hl)).1
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)) (hW l)
  · have hh := (of_decide_eq_true (hdata j (mem_Ioc.mpr ⟨hij,le_rfl⟩))).2
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)) (hW j)

end Second.Early

