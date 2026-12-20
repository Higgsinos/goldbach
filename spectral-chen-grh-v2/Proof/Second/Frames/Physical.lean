import Second.Frames.Columns
import Second.Frames.HilbertSchmidt

/-! The physical row signal and its actual column omissions. -/

open scoped BigOperators
open Finset

namespace Second.Frames
noncomputable section

def lost (d : Finset ℕ) (n : ℕ) : Prop := ∃ p ∈ d, p ∣ n

instance (d : Finset ℕ) (n : ℕ) : Decidable (lost d n) := by
  unfold lost
  infer_instance

theorem loss_triple (K N U a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hza : 3 ≤ a) (hzb : 3 ≤ b) (hzc : 3 ≤ c) :
    (∑ d ∈ (labels K N U).filter (fun d => lost d (a*b*c)), (colH d)^2) ≤
      columnMass (labels K N U) colH *
      (1/((a:ℝ)-1)+1/((b:ℝ)-1)+1/((c:ℝ)-1)) := by
  classical
  let J := labels K N U
  have hentry (d : Finset ℕ) (hd : d ∈ J) :
      (if lost d (a*b*c) then (colH d)^2 else 0) ≤
        (if a ∈ d then (colH d)^2 else 0) +
        (if b ∈ d then (colH d)^2 else 0) +
        (if c ∈ d then (colH d)^2 else 0) := by
    have hn : 0 ≤ (colH d)^2 := sq_nonneg _
    by_cases hh : lost d (a*b*c)
    · obtain ⟨p, hp, hdiv⟩ := hh
      have hpr := (prime_mem_label hd hp).1
      have hdiv' : p ∣ a ∨ p ∣ b ∨ p ∣ c := by
        simpa only [hpr.dvd_mul, or_assoc] using hdiv
      rcases hdiv' with h | h | h
      · have he := (Nat.dvd_prime ha).mp h
        have he' := he.resolve_left hpr.ne_one
        subst p
        split_ifs <;> simp_all <;> linarith
      · have he := (Nat.dvd_prime hb).mp h
        have he' := he.resolve_left hpr.ne_one
        subst p
        split_ifs <;> simp_all <;> linarith
      · have he := (Nat.dvd_prime hc).mp h
        have he' := he.resolve_left hpr.ne_one
        subst p
        split_ifs <;> simp_all <;> linarith
    · rw [ite_eq_right hh]
      split_ifs <;> linarith
  rw [sum_filter]
  refine (sum_le_sum hentry).trans ?_
  simp only [sum_add_distrib, ← sum_filter]
  calc
    _ ≤ columnMass J colH / ((a:ℝ)-1) +
        columnMass J colH / ((b:ℝ)-1) +
        columnMass J colH / ((c:ℝ)-1) :=
      add_le_add (add_le_add (column_loss_one K N U a hza)
        (column_loss_one K N U b hzb)) (column_loss_one K N U c hzc)
    _ = _ := by ring

section Actual
variable {ι : Type*} [DecidableEq ι] (rows sel : Finset ι)
    (w : ι → ℝ) (n : ι → ℕ) (N K U : ℕ)

def actualSignal (sel : Finset ι) (x : ι) : ℝ := if x ∈ sel then 1 else 0

def trueMass : ℝ := ∑ x ∈ sel, w x

def badMass (d : Finset ℕ) : ℝ :=
    ∑ x ∈ sel, if lost d (n x) then w x else 0

def omittedFraction (d : Finset ℕ) : ℝ :=
    badMass sel w n d / trueMass sel w

theorem energy_signal (hsel : sel ⊆ rows) :
    energy rows w (actualSignal sel) = trueMass sel w := by
  classical
  unfold energy actualSignal trueMass
  have hf : rows.filter (fun x => x ∈ sel) = sel := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right, fun hx => ⟨hsel hx,hx⟩⟩
  conv_rhs => rw [← hf, sum_filter]
  apply sum_congr rfl
  intro x hx
  split_ifs <;> ring

theorem moment_signal (hsel : sel ⊆ rows)
    (htrue : ∀ x ∈ sel, (N-n x).Prime ∧ U < N-n x)
    {d : Finset ℕ} (hd : d ∈ labels K N U) :
    moment rows w (fun d x => column N d (n x)) (actualSignal sel) d =
      colH d * (trueMass sel w - badMass sel w n d) := by
  classical
  unfold moment actualSignal trueMass badMass
  have hsum : (∑ x ∈ rows, w x * (if x ∈ sel then 1 else 0) * column N d (n x)) =
      ∑ x ∈ sel, w x * column N d (n x) := by
    have hf : rows.filter (fun x => x ∈ sel) = sel := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right, fun hx => ⟨hsel hx,hx⟩⟩
    conv_rhs => rw [← hf, sum_filter]
    apply sum_congr rfl
    intro x hx
    split_ifs <;> ring
  rw [hsum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [column_on_true_reflection hd (htrue x hx).1 (htrue x hx).2]
  by_cases hh : lost d (n x)
  · have hh' : ¬ ∀ p ∈ d, ¬ p ∣ n x := by
      obtain ⟨p,hp,hpn⟩ := hh
      exact fun h => h p hp hpn
    rw [ite_eq_right hh', ite_eq_left hh]
    ring
  · have hh' : ∀ p ∈ d, ¬ p ∣ n x := fun p hp hpn => hh ⟨p,hp,hpn⟩
    rw [ite_eq_left hh', ite_eq_right hh]
    ring

theorem omitted_nonneg (hw : ∀ x ∈ sel, 0 ≤ w x)
    (hy : 0 ≤ trueMass sel w) (d : Finset ℕ) :
    0 ≤ omittedFraction sel w n d := by
  apply div_nonneg _ hy
  apply sum_nonneg
  intro x hx
  split_ifs
  · exact hw x hx
  · rfl

theorem sum_badMass (hw : ∀ x ∈ sel, 0 ≤ w x) (ε : ℝ)
    (hrow : ∀ x ∈ sel, (∑ d ∈ (labels K N U).filter
        (fun d => lost d (n x)), (colH d)^2) ≤ columnMass (labels K N U) colH * ε) :
    (∑ d ∈ labels K N U, (colH d)^2 * badMass sel w n d) ≤
      trueMass sel w * columnMass (labels K N U) colH * ε := by
  classical
  unfold badMass trueMass
  simp only [mul_sum]
  rw [sum_comm]
  have he (x : ι) :
      (∑ d ∈ labels K N U, (colH d)^2 * (if lost d (n x) then w x else 0)) =
      w x * (∑ d ∈ (labels K N U).filter (fun d => lost d (n x)), (colH d)^2) := by
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro d hd
    split_ifs <;> ring
  rw [sum_congr rfl (fun x _ => he x)]
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hrow x hx) (hw x hx)).trans_eq ?_
  rw [← sum_mul]
  ring

theorem physical_diagonal_bound (hsel : sel ⊆ rows) (hw : ∀ x ∈ rows, 0 ≤ w x)
    (htrue : ∀ x ∈ sel, (N-n x).Prime ∧ U < N-n x)
    (B : Finset ℕ → ℝ) (M ε : ℝ) (hM : 0 < M)
    (hB : ∀ d ∈ labels K N U, 0 ≤ B d) (hU : 1 ≤ U)
    (hrow : ∀ x ∈ sel, (∑ d ∈ (labels K N U).filter
        (fun d => lost d (n x)), (colH d)^2) ≤ columnMass (labels K N U) colH * ε)
    (hden : 0 < 1-2*ε*(1+meanPrice (labels K N U) colH B/M))
    (hgram : ∀ v : Finset ℕ → ℝ,
      energy rows w (synth (labels K N U) (fun d x => column N d (n x)) v) ≤
        ∑ d ∈ labels K N U, (M+B d)*(v d)^2) :
    trueMass sel w ≤ (M+meanPrice (labels K N U) colH B)/
      (columnMass (labels K N U) colH *
        (1-2*ε*(1+meanPrice (labels K N U) colH B/M))) := by
  classical
  let J := labels K N U
  let Y := trueMass sel w
  have hY : 0 ≤ Y := sum_nonneg fun x hx => hw x (hsel hx)
  have hG := columnMass_pos K N hU
  have hb := meanPrice_nonneg J colH B hB
  rcases eq_or_lt_of_le hY with hzero | hy
  · change Y ≤ _
    rw [← hzero]
    positivity
  let θ := omittedFraction sel w n
  have hθ : ∀ d ∈ J, 0 ≤ θ d :=
    fun d _ => omitted_nonneg sel w n (fun x hx => hw x (hsel hx)) hY d
  have hloss : (∑ d ∈ J, (colH d)^2 * θ d) ≤ columnMass J colH * ε := by
    have hh := sum_badMass sel w n N K U (fun x hx => hw x (hsel hx)) ε hrow
    change (∑ d ∈ J, (colH d)^2 * (badMass sel w n d / Y)) ≤ _
    simp_rw [← mul_div_assoc]
    rw [← sum_div, div_le_iff₀ hy]
    exact hh.trans_eq (by ring)
  have hD (d : Finset ℕ) (hd : d ∈ J) : 0 < M+B d := by linarith [hB d hd]
  have hbb := bessel_diagonal rows J w (fun d x => column N d (n x))
    (fun d => M+B d) hw hD hgram (actualSignal sel)
  rw [energy_signal rows sel w hsel] at hbb
  have he (d : Finset ℕ) (hd : d ∈ J) :
      moment rows w (fun d x => column N d (n x)) (actualSignal sel) d =
        Y*colH d*(1-θ d) := by
    rw [moment_signal rows sel w n N K U hsel htrue hd]
    change colH d*(Y-badMass sel w n d) =
      Y*colH d*(1-badMass sel w n d/Y)
    field_simp [hy.ne']
  have hh : (∑ d ∈ J, (Y*colH d*(1-θ d))^2/(M+B d)) ≤ Y :=
    (le_of_eq (sum_congr rfl (fun d hd => by rw [he d hd]))).trans hbb
  exact indicator_bound J colH B θ M Y ε hM hB hG hY hθ hloss hden hh

end Actual
end
end Second.Frames


