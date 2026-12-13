import SpectralChen.Waves
import SpectralChen.FactorCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Positivity

/-!
# From integer factorisation to the four actual waves

The arithmetic column uses the distinct factors. The low projections and the
counting problem use multiplicity throughout. The total-length argument only
needs the exact product formula when all three prime factors are distinct.
-/

noncomputable section
namespace SpectralChen
namespace Wave

def len (N p : ℕ) : ℝ := Real.log p / Real.log N

def lengths (N m : ℕ) : List ℝ := m.primeFactorsList.dedup.map (len N)

lemma len_nonneg (N p : ℕ) : 0 ≤ len N p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma lengths_nonneg {N m : ℕ} : ∀ x ∈ lengths N m, 0 ≤ x := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact len_nonneg N p

lemma lengths_prime {N m : ℕ} (hp : m.Prime) : lengths N m = [len N m] := by
  simp [lengths, Nat.primeFactorsList_prime hp]

lemma lengths_size (N m : ℕ) :
    (lengths N m).length ≤ m.primeFactorsList.length := by
  rw [lengths, List.length_map]
  exact (List.dedup_sublist _).length_le

lemma lengths_ne_nil {N m : ℕ} (hm : 1 < m) : lengths N m ≠ [] := by
  simpa [lengths, List.dedup_eq_nil] using (Nat.primeFactorsList_ne_nil m).mpr hm

/-- A point of the central interval has total log length at least 4/5. -/
theorem center_log {N m : ℕ} (hN : 1024 ≤ N) (hm : m ∈ center N) : 4/5 ≤ len N m := by
  have hx : (4:ℝ)^5 ≤ (N:ℝ) := by norm_num; exact_mod_cast hN
  have hp : 1 < (N:ℝ) := by linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by
      have := center_gt_one (by omega) hm
      omega)
  have hs : (N:ℝ) ≤ 4 * (m:ℝ) := by exact_mod_cast (mem_center.mp hm).2.1
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ) < 4^5) hx
  rw [Real.log_pow] at h₁
  norm_num at h₁
  have h₂ := Real.log_le_log (by linarith : 0 < (N:ℝ)) hs
  rw [Real.log_mul (by norm_num) hm'.ne'] at h₂
  exact (le_div_iff₀ (Real.log_pos hp)).mpr (by linarith)

/-- Additivity is proved for an actual list of prime factors, before deduplication. -/
theorem sum_len_prod (N : ℕ) (l : List ℕ) (h : ∀ u ∈ l, 0 < u) :
    (l.map (len N)).sum = len N l.prod := by
  induction l with
  | nil => simp [len]
  | cons x l ih =>
    have hx : 0 < x := h x List.mem_cons_self
    have hl : ∀ u ∈ l, 0 < u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hp : 0 < l.prod := List.prod_pos hl
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ih hl, len, Nat.cast_mul,
       Real.log_mul (by exact_mod_cast hx.ne' : (x:ℝ) ≠ 0)
         (by exact_mod_cast hp.ne' : (l.prod:ℝ) ≠ 0), add_div]

lemma length_full {N m : ℕ} (hm : 1 < m)
    (h : m.primeFactorsList.length ≤ (lengths N m).length) :
    (lengths N m).sum = len N m := by
  unfold lengths at h ⊢
  rw [List.length_map] at h
  have hn := List.nodup_iff_le_length_dedup.mpr h
  rw [List.dedup_eq_self.mpr hn, sum_len_prod N m.primeFactorsList
    (fun _ hu => Nat.pos_of_mem_primeFactorsList hu),
    Nat.prod_primeFactorsList (Nat.ne_of_gt (by omega))]

lemma legal_values {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u)
    (hn : l ≠ []) (h : l.length ≤ 2) : 0 ≤ A l * B l ∧ A l * B l ≤ b := by
  match l with
  | [] => contradiction
  | [x] => exact legal_one (hl x (by simp))
  | [x,y] => exact legal_two (hl x (by simp)) (hl y (by simp))
  | _::_::_::_ => simp at h

lemma low_values {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u)
    (hn : l ≠ []) (h : l.length ≤ 3) (hs : l.length = 3 → 4/5 ≤ l.sum) :
    Low l c e := by
  match l with
  | [] => contradiction
  | [x] => exact low_one (hl x (by simp)) c_pos.le c_le_e
  | [x,y] => exact low_two (hl x (by simp)) (hl y (by simp)) c_pos.le c_le_e
  | [x,y,z] =>
    have hl' := hs rfl
    simp only [List.sum_cons, List.sum_nil, add_zero] at hl'
    apply low_three (hl x (by simp)) (hl y (by simp)) (hl z (by simp)) c_pos.le c_le_e
    linarith [show 2*e ≤ 4/5 by norm_num [e,gap]]
  | _::_::_::_::_ => simp only [List.length_cons] at h; omega

theorem low_actual {N m : ℕ} (hN : 1024 ≤ N) (hm : m ∈ center N)
    (hk : m.primeFactorsList.length ≤ 3) : 0 ≤ U (lengths N m) * V (lengths N m) := by
  have hm' := center_gt_one (by omega) hm
  apply low_nonneg
  apply low_values lengths_nonneg (lengths_ne_nil hm') ((lengths_size N m).trans hk)
  intro h
  rw [length_full hm' (by omega)]
  exact center_log hN hm

end Wave

/-- The concrete arithmetic data at the strict half-level parameters. -/
def reflectedWaves (N : ℕ) : WaveData where
  b := Wave.b
  s := Wave.ratio
  A m := Wave.A (Wave.lengths N m)
  B m := Wave.B (Wave.lengths N m)
  U m := Wave.U (Wave.lengths N m)
  V m := Wave.V (Wave.lengths N m)

open Wave in
theorem reflected_bounds {N : ℕ} (hN : 1024 ≤ N) : LocalBounds N (reflectedWaves N) := by
  refine ⟨b_pos,b_le,ratio_ge,?_,?_,?_,?_⟩
  · intro m hm hp
    have hm' := center_gt_one (by omega) hm
    exact (legal_values lengths_nonneg (lengths_ne_nil hm')
       ((lengths_size N m).trans ((partner_iff_length hm').mp hp))).2
  · intro y hy hp
    change U (lengths N y) ^ 2 = c
    rw [lengths_prime hp]
    exact (prime_values (center_log hN hy)).1
  · intro y hy hp
    change U (lengths N y) * V (lengths N y) = c * ratio
    rw [lengths_prime hp]
    exact (prime_values (center_log hN hy)).2.1
  · intro y hy hk
    exact low_actual hN hy hk

end SpectralChen
