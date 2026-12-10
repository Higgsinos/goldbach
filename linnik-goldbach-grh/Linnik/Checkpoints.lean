import Std

/-!
# Numerical checkpoints

These are the outward-rounded slab budgets printed by `verify_linnik.py`
(K = 18 and K = 17) and `verify_linnik12.py` (K = 12). A finite row
records the largest reported budget across that slab's cells. The tail row
records the separately reported uniform bound. This file checks the recorded
numbers and the slab cover; the analytic justification of each bound and the
interval calculations producing it are external to this certificate.
-/

namespace Linnik.Checkpoints

inductive Family where
  | secondMoment18
  | direct17
  | direct12
  deriving DecidableEq

structure Row where
  slab : Nat
  budgetMillionths : Nat
  deriving DecidableEq

def budgetDenominator : Nat := 1_000_000

/-- Exact interpretation of a printed six-place decimal. -/
def Row.budget (row : Row) : Rat :=
  (row.budgetMillionths : Rat) / (budgetDenominator : Rat)

def firstSlab : Family → Nat
  | .secondMoment18 => 76
  | .direct17 => 75
  | .direct12 => 71

def tailStart : Nat := 120

def finiteRows : Family → List Row
  | .secondMoment18 => [
      ⟨76, 912918⟩, ⟨77, 893669⟩, ⟨78, 875189⟩, ⟨79, 857424⟩,
      ⟨80, 840382⟩, ⟨81, 824048⟩, ⟨82, 808321⟩, ⟨83, 793261⟩,
      ⟨84, 778808⟩, ⟨85, 764947⟩, ⟨86, 751639⟩, ⟨87, 738850⟩,
      ⟨88, 726569⟩, ⟨89, 714760⟩, ⟨90, 703403⟩, ⟨91, 692483⟩,
      ⟨92, 681965⟩, ⟨93, 671850⟩, ⟨94, 662078⟩, ⟨95, 652666⟩,
      ⟨96, 643573⟩, ⟨97, 634763⟩, ⟨98, 626236⟩, ⟨99, 617955⟩,
      ⟨100, 609909⟩, ⟨101, 602161⟩, ⟨102, 594593⟩, ⟨103, 587286⟩,
      ⟨104, 580192⟩, ⟨105, 573322⟩, ⟨106, 566640⟩, ⟨107, 560174⟩,
      ⟨108, 553890⟩, ⟨109, 547799⟩, ⟨110, 541880⟩, ⟨111, 536138⟩,
      ⟨112, 530562⟩, ⟨113, 525140⟩, ⟨114, 519880⟩, ⟨115, 514764⟩,
      ⟨116, 509791⟩, ⟨117, 504952⟩, ⟨118, 500256⟩, ⟨119, 495677⟩]
  | .direct17 => [
      ⟨75, 959102⟩, ⟨76, 951415⟩, ⟨77, 931748⟩, ⟨78, 912845⟩,
      ⟨79, 894655⟩, ⟨80, 877190⟩, ⟨81, 883346⟩, ⟨82, 866818⟩,
      ⟨83, 850977⟩, ⟨84, 835760⟩, ⟨85, 821153⟩, ⟨86, 807117⟩,
      ⟨87, 793616⟩, ⟨88, 780643⟩, ⟨89, 768159⟩, ⟨90, 756142⟩,
      ⟨91, 744581⟩, ⟨92, 733437⟩, ⟨93, 722713⟩, ⟨94, 712345⟩,
      ⟨95, 702353⟩, ⟨96, 692693⟩, ⟨97, 683326⟩, ⟨98, 674253⟩,
      ⟨99, 665435⟩, ⟨100, 656860⟩, ⟨101, 648599⟩, ⟨102, 640522⟩,
      ⟨103, 632720⟩, ⟨104, 625141⟩, ⟨105, 617797⟩, ⟨106, 610650⟩,
      ⟨107, 603731⟩, ⟨108, 597002⟩, ⟨109, 590478⟩, ⟨110, 584134⟩,
      ⟨111, 577978⟩, ⟨112, 571997⟩, ⟨113, 566180⟩, ⟨114, 560533⟩,
      ⟨115, 555039⟩, ⟨116, 549697⟩, ⟨117, 544497⟩, ⟨118, 539449⟩,
      ⟨119, 534526⟩]
  | .direct12 => [
      ⟨71, 919163⟩, ⟨72, 910059⟩, ⟨73, 903738⟩, ⟨74, 899264⟩,
      ⟨75, 879639⟩, ⟨76, 869852⟩, ⟨77, 862941⟩, ⟨78, 861481⟩,
      ⟨79, 857546⟩, ⟨80, 838773⟩, ⟨81, 833616⟩, ⟨82, 829625⟩,
      ⟨83, 826493⟩, ⟨84, 823902⟩, ⟨85, 821752⟩, ⟨86, 819825⟩,
      ⟨87, 817953⟩, ⟨88, 816080⟩, ⟨89, 814120⟩, ⟨90, 971755⟩,
      ⟨91, 965568⟩, ⟨92, 959326⟩, ⟨93, 953348⟩, ⟨94, 947590⟩,
      ⟨95, 942074⟩, ⟨96, 936763⟩, ⟨97, 931684⟩, ⟨98, 926765⟩,
      ⟨99, 922070⟩, ⟨100, 917430⟩, ⟨101, 912986⟩, ⟨102, 908594⟩,
      ⟨103, 904367⟩, ⟨104, 900188⟩, ⟨105, 896169⟩, ⟨106, 892241⟩,
      ⟨107, 888434⟩, ⟨108, 884647⟩, ⟨109, 880856⟩, ⟨110, 877206⟩,
      ⟨111, 873702⟩, ⟨112, 870332⟩, ⟨113, 867030⟩, ⟨114, 863818⟩,
      ⟨115, 860511⟩, ⟨116, 857307⟩, ⟨117, 854050⟩, ⟨118, 850892⟩,
      ⟨119, 847733⟩]

def tailRow : Family → Row
  | .secondMoment18 => ⟨120, 491251⟩
  | .direct17 => ⟨120, 529766⟩
  | .direct12 => ⟨120, 812380⟩

/-- The peak row reported in each verifier's summary. -/
def peakRow : Family → Row
  | .secondMoment18 => ⟨76, 912918⟩
  | .direct17 => ⟨75, 959102⟩
  | .direct12 => ⟨90, 971755⟩

/-- Every expected finite index occurs once, in order. -/
theorem finite_indices (family : Family) :
    (finiteRows family).map Row.slab =
      List.range' (firstSlab family) (tailStart - firstSlab family) := by
  cases family <;> decide

theorem tail_anchor (family : Family) : (tailRow family).slab = tailStart := by
  cases family <;> rfl

theorem peak_present (family : Family) : peakRow family ∈ finiteRows family := by
  cases family <;> decide

theorem finite_row_le_peak (family : Family) (row : Row) (h : row ∈ finiteRows family) :
    row.budgetMillionths ≤ (peakRow family).budgetMillionths := by
  have checked : (finiteRows family).all
      (fun row => decide (row.budgetMillionths ≤ (peakRow family).budgetMillionths)) = true := by
    cases family <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp checked row h)

theorem tail_row_le_peak (family : Family) :
    (tailRow family).budgetMillionths ≤ (peakRow family).budgetMillionths := by
  cases family <;> decide

theorem peak_lt_one (family : Family) :
    (peakRow family).budgetMillionths < budgetDenominator := by
  cases family <;> decide

theorem budget_lt_one_iff (row : Row) :
    row.budget < 1 ↔ row.budgetMillionths < budgetDenominator := by
  have hDen : 0 < (budgetDenominator : Rat) := by decide
  rw [Row.budget, Rat.div_lt_iff hDen, Rat.one_mul, Rat.natCast_lt_natCast]

theorem finite_budget_lt_one (family : Family) (row : Row) (h : row ∈ finiteRows family) :
    row.budget < 1 :=
  (budget_lt_one_iff row).mpr (Nat.lt_of_le_of_lt (finite_row_le_peak family row h)
    (peak_lt_one family))

theorem tail_budget_lt_one (family : Family) : (tailRow family).budget < 1 :=
  (budget_lt_one_iff _).mpr (Nat.lt_of_le_of_lt (tail_row_le_peak family) (peak_lt_one family))

theorem finite_slab_present (family : Family) {slab : Nat}
    (hFirst : firstSlab family ≤ slab) (hTail : slab < tailStart) :
    ∃ row ∈ finiteRows family, row.slab = slab := by
  apply List.mem_map.mp
  rw [finite_indices, List.mem_range'_1]
  exact ⟨hFirst, by omega⟩

/-- Each index from the first slab onward has a recorded budget below one. -/
theorem slab_cover (family : Family) {slab : Nat} (hFirst : firstSlab family ≤ slab) :
    (∃ row ∈ finiteRows family, row.slab = slab ∧ row.budget < 1) ∨
      ((tailRow family).slab ≤ slab ∧ (tailRow family).budget < 1) := by
  by_cases h : slab < tailStart
  · obtain ⟨row, hRow, hSlab⟩ := finite_slab_present family hFirst h
    exact Or.inl ⟨row, hRow, hSlab, finite_budget_lt_one family row hRow⟩
  · rw [tail_anchor]
    exact Or.inr ⟨Nat.le_of_not_gt h, tail_budget_lt_one family⟩

/-- Multiplier on `N` when clearing the denominator of `N/8` or `101*N/800`. -/
def scaleNumerator : Family → Nat
  | .direct12 => 101
  | _ => 1

/-- Multiplier on the dyadic endpoints when clearing that denominator. -/
def scaleDenominator : Family → Nat
  | .direct12 => 800
  | _ => 8

def boundary (family : Family) (slab : Nat) : Nat :=
  2 ^ slab * scaleDenominator family

/--
The half-open dyadic slabs and the uniform tail cover the whole range
from the first slab onward. Any initial high-range restriction on `N`
can be imposed separately.
-/
theorem interval_cover (family : Family) (N : Nat)
    (hFirst : boundary family (firstSlab family) ≤ scaleNumerator family * N) :
    (∃ row ∈ finiteRows family, boundary family row.slab ≤ scaleNumerator family * N ∧
      scaleNumerator family * N < boundary family (row.slab + 1) ∧ row.budget < 1) ∨
    (boundary family (tailRow family).slab ≤ scaleNumerator family * N ∧
      (tailRow family).budget < 1) := by
  have hDen : 0 < scaleDenominator family := by cases family <;> decide
  let scaled := (scaleNumerator family * N) / scaleDenominator family
  have hPow : 2 ^ firstSlab family ≤ scaled := (Nat.le_div_iff_mul_le hDen).mpr hFirst
  have hNonzero : scaled ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hPow)
  have hIndex : firstSlab family ≤ scaled.log2 := (Nat.le_log2 hNonzero).mpr hPow
  have hLower : boundary family scaled.log2 ≤ scaleNumerator family * N :=
    (Nat.le_div_iff_mul_le hDen).mp (Nat.log2_self_le hNonzero)
  have hUpper : scaleNumerator family * N < boundary family (scaled.log2 + 1) :=
    (Nat.div_lt_iff_lt_mul hDen).mp Nat.lt_log2_self
  rcases slab_cover family hIndex with ⟨row, hRow, hSlab, hBudget⟩ | ⟨hSlab, hBudget⟩
  · exact Or.inl ⟨row, hRow, hSlab.symm ▸ hLower, hSlab.symm ▸ hUpper, hBudget⟩
  · have hBoundary : boundary family (tailRow family).slab ≤ boundary family scaled.log2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSlab)
    exact Or.inr ⟨Nat.le_trans hBoundary hLower, hBudget⟩

end Linnik.Checkpoints
