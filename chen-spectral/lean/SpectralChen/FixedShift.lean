import SpectralChen.FixedMesh

/-!
# The cost of moving the endpoints

All cells are moved at once. Their combined error is supported near
the two endpoints and contains at most one term per divisor of a row.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real
open scoped Classical
variable {N K : ℕ}

def rows (N : ℕ) := (Ico 1 N).filter fun x => x.Coprime N
def refPoint (S : Finset ℕ) (K d : ℕ) := anchor S K (cellKey K d)
def movedRow (N K : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) :=
  ∑ d ∈ S, if d ∣ x ∧ inMiddle N (refPoint S K d * (x/d)) then a d else 0
def originalRow (N : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) :=
  ∑ d ∈ S, if d ∣ x ∧ inMiddle N x then a d else 0

theorem row_expand [NeZero N] (b : Band) (χ : DirichletCharacter ℂ N) :
    unitTransform (center N) (b.weight N) χ =
    unitTransform (rows N) (originalRow N (b.mods N) (b.cf N)) χ := by
  have he : center N = (rows N).filter (inMiddle N) := by
    ext x
    simp only [rows, inMiddle, mem_filter, mem_center, mem_Ico]
    omega
  unfold unitTransform
  rw [he, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  by_cases hu : inMiddle N x
  · have hm : x ∈ center N := he.symm ▸ (mem_filter.mpr ⟨hx,hu⟩ :
      x ∈ (rows N).filter (inMiddle N))
    simp only [ite_eq_left hu, b.expand hm, originalRow, and_iff_left hu]
  · simp [originalRow, hu]

theorem moved_eq {S : Finset ℕ} (hs : S ⊆ Icc 1 N) (a : ℕ → ℝ) (hK : 4 ≤ K)
    {x : ℕ} (hx : x ∉ edges N K) : originalRow N S a x = movedRow N K S a x := by
  refine sum_congr rfl fun d hd => ?_
  by_cases hv : d ∣ x
  · have hi := mem_image_of_mem (cellKey K) hd
    have ha := mem_filter.mp (anchor_mem (show cellKey K d ∈ cells S K from hi))
    have hp : 0 < refPoint S K d := (mem_Icc.mp (hs ha.1)).1
    have hc := cell_close hp (K:=K) (d:=d) ha.2.symm
    have hl : refPoint S K d ≤ d := anchor_le (mem_filter.mpr ⟨hd,rfl⟩)
    have he : refPoint S K d * (x/d) ≤ x :=
      (Nat.mul_le_mul_right _ hl).trans_eq (Nat.mul_div_cancel' hv)
    have hh : x*K ≤ refPoint S K d*(x/d)*(K+1) := by
      simpa only [mul_right_comm d K, Nat.mul_div_cancel' hv,
        mul_right_comm (refPoint S K d) (K+1)] using Nat.mul_le_mul_right (x/d) hc
    simp only [away_edges hK he hh hx]
  · simp [hv]

theorem move_pointwise {S : Finset ℕ} {a : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ d ∈ S, |a d| ≤ A) {x : ℕ} (hx : 0 < x) :
    |originalRow N S a x - movedRow N K S a x| ≤ tau x * A := by
  rw [originalRow, movedRow, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ S, if d ∣ x then A else 0 := by
      refine sum_le_sum fun d hd => ?_
      have hb := ha d hd
      by_cases hv : d ∣ x
      · simp only [hv, true_and, ↓reduceIte]
        split_ifs <;> simp [hA, hb]
      · simp [hv]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hx.ne'⟩))) hA

theorem moved_error [NeZero N] (b : Band) {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ d ∈ b.mods N, |b.cf N d| ≤ A) (ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ B)
    (hK : 4 ≤ K) (δ : ℝ) :
    (∑ χ ∈ middleChars N δ, ‖unitTransform (center N) (b.weight N) χ -
        unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ‖^2) ≤
    (N:ℝ) * ((edges N K).card * (B*A)^2) := by
  let f (x : ℕ) := originalRow N (b.mods N) (b.cf N) x -
    movedRow N K (b.mods N) (b.cf N) x
  have he (χ : DirichletCharacter ℂ N) :
      unitTransform (center N) (b.weight N) χ -
        unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ =
      unitTransform (rows N) f χ := by
    rw [row_expand]
    simp only [unitTransform, f, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  simp_rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [unit_parseval (rows N) (fun x hx => mem_range.mpr (mem_Ico.mp (mem_filter.mp hx).1).2)]
  apply mul_le_mul (by exact_mod_cast Nat.totient_le N) _ (by positivity) (by positivity)
  calc
    _ ≤ ∑ x ∈ rows N with x.Coprime N, if x ∈ edges N K then (B*A)^2 else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1
      by_cases hv : x ∈ edges N K
      · rw [ite_eq_left hv, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((move_pointwise hA ha h₁).trans
          (mul_le_mul_of_nonneg_right (ht x h₁ h₂.le) hA)) _
      · simp [f, moved_eq (S:=b.mods N) (filter_subset _ _) (b.cf N) hK hv, hv]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun _ h => (mem_filter.mp h).2))) (sq_nonneg _)

end SpectralChen.LargeSieve