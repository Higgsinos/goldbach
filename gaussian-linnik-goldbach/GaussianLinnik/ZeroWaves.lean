import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite zero-wave estimates

The finite Hilbert-space estimates for the square mean of the far zero terms
in `paper/dirichlet.tex`. The radial kernel and height-window bounds are inputs.
Angular orthogonality is expressed on the full space, before any restriction
to a major-arc disk.
-/

open scoped BigOperators InnerProductSpace

namespace GaussianLinnik

variable {ι κ : Type*} {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A symmetric envelope for the absolute Gram matrix gives a bound using only its row sums. -/
theorem norm_sq_smul_sum_le_of_gram_envelope
    (s : Finset ι) (wave : ι → H) (c : ι → ℂ) (g : ι → ι → ℝ) (B : ℝ)
    (hgram : ∀ i ∈ s, ∀ j ∈ s, ‖⟪wave i, wave j⟫_ℂ‖ ≤ g i j)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, g i j = g j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, g i j ≤ B) :
    ‖∑ i ∈ s, c i • wave i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have hterm (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      ‖⟪c i • wave i, c j • wave j⟫_ℂ‖ ≤
        (‖c i‖ ^ 2 * g i j + ‖c j‖ ^ 2 * g j i) / 2 := by
    have hg := (norm_nonneg _).trans (hgram i hi j hj)
    simp only [inner_smul_left, inner_smul_right, norm_mul, RCLike.norm_conj]
    calc
      _ = (‖c i‖ * ‖c j‖) * ‖⟪wave i, wave j⟫_ℂ‖ := by ring
      _ ≤ (‖c i‖ * ‖c j‖) * g i j :=
        mul_le_mul_of_nonneg_left (hgram i hi j hj) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) * g i j :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]) hg
      _ = _ := by rw [hsymm j hj i hi]; ring
  calc
    _ = ‖⟪∑ i ∈ s, c i • wave i, ∑ j ∈ s, c j • wave j⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ = ‖∑ i ∈ s, ∑ j ∈ s, ⟪c i • wave i, c j • wave j⟫_ℂ‖ := by
      rw [sum_inner]
      simp only [inner_sum]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖⟪c i • wave i, c j • wave j⟫_ℂ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (‖c i‖ ^ 2 * g i j + ‖c j‖ ^ 2 * g j i) / 2 :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = ∑ i ∈ s, ‖c i‖ ^ 2 * ∑ j ∈ s, g i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ ‖c j‖ ^ 2 * g j i)]
      simp only [← Finset.mul_sum]
      ring
    _ ≤ ∑ i ∈ s, ‖c i‖ ^ 2 * B :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- The absolute Gram matrix itself is a symmetric envelope. -/
theorem norm_sq_smul_sum_le_of_gram_rows
    (s : Finset ι) (wave : ι → H) (c : ι → ℂ) (B : ℝ)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, ‖⟪wave i, wave j⟫_ℂ‖ ≤ B) :
    ‖∑ i ∈ s, c i • wave i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2 :=
  norm_sq_smul_sum_le_of_gram_envelope s wave c _ B
    (fun _ _ _ _ ↦ le_rfl) (fun i _ j _ ↦ norm_inner_symm (𝕜 := ℂ) (wave i) (wave j)) hrow

/-- Rotation eigenvectors are orthogonal when a rotation separates their eigenvalues. -/
theorem inner_eq_zero_of_rotation
    (R : H →ₗᵢ[ℂ] H) (x y : H) (a b : ℂ)
    (hx : R x = a • x) (hy : R y = b • y)
    (hphase : starRingEnd ℂ a * b ≠ 1) :
    ⟪x, y⟫_ℂ = 0 := by
  have h := R.inner_map_map x y
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at h
  have hz : (starRingEnd ℂ a * b - 1) * ⟪x, y⟫_ℂ = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hphase)

/-- Plancherel transports the orthogonality of distinct angular modes to transformed waves.
The rotations may be chosen separately for each pair of angular modes. -/
theorem inner_transform_eq_zero_of_angular_mode_ne
    (T : H →ₗᵢ[ℂ] K) (wave : ι → H) (mode : ι → κ)
    {ιR : Type*} (R : ιR → H →ₗᵢ[ℂ] H) (phase : ιR → κ → ℂ)
    (heigen : ∀ r i, R r (wave i) = phase r (mode i) • wave i)
    (hsep : ∀ a b, a ≠ b → ∃ r, starRingEnd ℂ (phase r a) * phase r b ≠ 1)
    {i j : ι} (hne : mode i ≠ mode j) :
    ⟪T (wave i), T (wave j)⟫_ℂ = 0 := by
  obtain ⟨r, hr⟩ := hsep _ _ hne
  rw [T.inner_map_map]
  exact inner_eq_zero_of_rotation (R r) _ _ _ _ (heigen r i) (heigen r j) hr

/-- The full-space squared norm splits exactly into the squared norms of angular blocks. -/
theorem norm_sq_smul_sum_eq_sum_angular_blocks [DecidableEq κ]
    (s : Finset ι) (wave : ι → H) (c : ι → ℂ) (mode : ι → κ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, mode i ≠ mode j → ⟪wave i, wave j⟫_ℂ = 0) :
    ‖∑ i ∈ s, c i • wave i‖ ^ 2 =
      ∑ a ∈ s.image mode, ‖∑ i ∈ s.filter (fun i ↦ mode i = a), c i • wave i‖ ^ 2 := by
  classical
  let block (a : κ) := ∑ i ∈ s.filter (fun i ↦ mode i = a), c i • wave i
  change _ = ∑ a ∈ s.image mode, ‖block a‖ ^ 2
  have hblock (a b : κ) (hne : a ≠ b) : ⟪block a, block b⟫_ℂ = 0 := by
    simp only [block]
    rw [sum_inner]
    simp only [inner_sum]
    simp only [inner_smul_left, inner_smul_right]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hb⟩ := Finset.mem_filter.mp hj
    rw [horth i hi j hj (by rwa [ha, hb]), mul_zero, mul_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem mode hi)
    (fun i ↦ c i • wave i)]
  change ‖∑ a ∈ s.image mode, block a‖ ^ 2 = _
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  exact Finset.sum_eq_single_of_mem a ha fun b _ hba ↦ by rw [hblock b a hba, map_zero]

private theorem sum_inv_sq_height_windows_le (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2) ≤ 2 := by
  have htelescope (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have hpos' : 0 < (n : ℝ) + 1 + 1 := by positivity
      have hstep : 1 / ((n : ℝ) + 1 + 1) ^ 2 ≤
          1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) := by
        field_simp
        nlinarith
      linarith
  cases N with
  | zero => simp
  | succ N =>
    exact (htelescope N).trans (sub_le_self _ (by positivity))

/-- Inverse-square radial decay and a uniform count in each absolute-height shell
give a Gram row bound `2 * A * C`. A shell collects zeros of the same angular mode
whose absolute height difference lies in `[n, n + 1)`, including multiplicities.
Only the lower endpoint of the shell is needed in the decay estimate. -/
theorem norm_sq_smul_sum_le_of_height_windows [DecidableEq κ]
    (s : Finset ι) (wave : ι → H) (c : ι → ℂ)
    (mode : ι → κ) (height : ι → ℝ) (shell : ι → ι → ℕ)
    (N : ℕ) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (horth : ∀ i ∈ s, ∀ j ∈ s, mode i ≠ mode j → ⟪wave i, wave j⟫_ℂ = 0)
    (hdecay : ∀ i ∈ s, ∀ j ∈ s, mode i = mode j →
      ‖⟪wave i, wave j⟫_ℂ‖ ≤ A / (1 + |height i - height j|) ^ 2)
    (hshell : ∀ i ∈ s, ∀ j ∈ s, mode i = mode j →
      shell i j < N ∧ (shell i j : ℝ) ≤ |height i - height j|)
    (hcount : ∀ i ∈ s, ∀ n ∈ Finset.range N,
      ((s.filter (fun j ↦ mode i = mode j ∧ shell i j = n)).card : ℝ) ≤ C) :
    ‖∑ i ∈ s, c i • wave i‖ ^ 2 ≤ (2 * A * C) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  apply norm_sq_smul_sum_le_of_gram_rows
  intro i hi
  let same := s.filter (fun j ↦ mode i = mode j)
  have hmaps : ∀ j ∈ same, shell i j ∈ Finset.range N := by
    intro j hj
    obtain ⟨hj, hm⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_range.mpr (hshell i hi j hj hm).1
  calc
    _ = ∑ j ∈ same, ‖⟪wave i, wave j⟫_ℂ‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hm : mode i = mode j
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm, horth i hi j hj hm, norm_zero]
    _ = ∑ n ∈ Finset.range N, ∑ j ∈ same.filter (fun j ↦ shell i j = n),
        ‖⟪wave i, wave j⟫_ℂ‖ := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ n ∈ Finset.range N, A * C * (1 / ((n : ℝ) + 1) ^ 2) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      calc
        _ ≤ ∑ _j ∈ same.filter (fun j ↦ shell i j = n), A * (1 / ((n : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj, hbin⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj, hm⟩ := Finset.mem_filter.mp hj
          have hlow := (hshell i hi j hj hm).2
          rw [hbin] at hlow
          have hden : ((n : ℝ) + 1) ^ 2 ≤ (1 + |height i - height j|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          rw [← mul_div_assoc, mul_one]
          exact (hdecay i hi j hj hm).trans
            (div_le_div_of_nonneg_left hA (by positivity) hden)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((same.filter (fun j ↦ shell i j = n)).card : ℝ) ≤ C := by
            simpa only [same, Finset.filter_filter] using hcount i hi n hn
          calc
            _ ≤ C * (A * (1 / ((n : ℝ) + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by ring
    _ = A * C * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left (sum_inv_sq_height_windows_le N) (mul_nonneg hA hC)

/-- A standard signed unit-window count implies the zero-wave energy bound. Each
absolute-height shell lies in two signed unit windows, accounting for the factor four. -/
theorem norm_sq_smul_sum_le_of_unit_height_count [DecidableEq κ]
    (s : Finset ι) (wave : ι → H) (c : ι → ℂ) (mode : ι → κ) (height : ι → ℝ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (horth : ∀ i ∈ s, ∀ j ∈ s, mode i ≠ mode j → ⟪wave i, wave j⟫_ℂ = 0)
    (hdecay : ∀ i ∈ s, ∀ j ∈ s, mode i = mode j →
      ‖⟪wave i, wave j⟫_ℂ‖ ≤ A / (1 + |height i - height j|) ^ 2)
    (hcount : ∀ a u, ((s.filter (fun j ↦ a = mode j ∧
      u ≤ height j ∧ height j ≤ u + 1)).card : ℝ) ≤ C) :
    ‖∑ i ∈ s, c i • wave i‖ ^ 2 ≤ (4 * A * C) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  let shell (i j : ι) := Nat.floor (|height i - height j|)
  let largest := s.sup (fun i ↦ s.sup (shell i))
  have hshell (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      shell i j < largest + 1 ∧ (shell i j : ℝ) ≤ |height i - height j| := by
    have hle : shell i j ≤ largest :=
      (Finset.le_sup (f := shell i) hj).trans (Finset.le_sup (f := fun i ↦ s.sup (shell i)) hi)
    exact ⟨Nat.lt_succ_of_le hle, Nat.floor_le (abs_nonneg _)⟩
  let window (a : κ) (u : ℝ) :=
    s.filter (fun j ↦ a = mode j ∧ u ≤ height j ∧ height j ≤ u + 1)
  have hcount' (i : ι) (n : ℕ) :
      ((s.filter (fun j ↦ mode i = mode j ∧ shell i j = n)).card : ℝ) ≤ 2 * C := by
    let left := window (mode i) (height i - n - 1)
    let right := window (mode i) (height i + n)
    have hsubset :
        s.filter (fun j ↦ mode i = mode j ∧ shell i j = n) ⊆ left ∪ right := by
      intro j hj
      obtain ⟨hj, hm, hn⟩ := Finset.mem_filter.mp hj
      have hlo := Nat.floor_le (abs_nonneg (height i - height j))
      have hhi := Nat.lt_floor_add_one (|height i - height j|)
      change (shell i j : ℝ) ≤ _ at hlo
      change _ < (shell i j : ℝ) + 1 at hhi
      rw [hn] at hlo hhi
      rcases le_total (height i) (height j) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hlo hhi
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj, hm, by linarith, by linarith⟩))
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj, hm, by linarith, by linarith⟩))
    have hcard := (Finset.card_le_card hsubset).trans (Finset.card_union_le left right)
    have hcard' : ((s.filter (fun j ↦ mode i = mode j ∧ shell i j = n)).card : ℝ) ≤
        (left.card : ℝ) + right.card := by exact_mod_cast hcard
    have hl : (left.card : ℝ) ≤ C := hcount _ _
    have hr : (right.card : ℝ) ≤ C := hcount _ _
    linarith
  have h := norm_sq_smul_sum_le_of_height_windows s wave c mode height shell (largest + 1)
    A (2 * C) hA (by positivity) horth hdecay (fun i hi j hj _ ↦ hshell i hi j hj)
    (fun i _ n _ ↦ hcount' i n)
  simpa only [show 2 * A * (2 * C) = 4 * A * C by ring] using h

/-- Parseval for a finite Fourier matrix with orthonormal columns and Hilbert-valued inputs. -/
theorem finite_fourier_parseval [DecidableEq ι]
    (s : Finset ι) (t : Finset κ) (M : κ → ι → ℂ) (v : ι → H)
    (hM : ∀ i ∈ s, ∀ j ∈ s, ∑ a ∈ t, starRingEnd ℂ (M a i) * M a j =
      if i = j then 1 else 0) :
    ∑ a ∈ t, ‖∑ i ∈ s, M a i • v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  suffices h : (∑ a ∈ t, ⟪∑ i ∈ s, M a i • v i, ∑ j ∈ s, M a j • v j⟫_ℂ) =
      ∑ i ∈ s, ⟪v i, v i⟫_ℂ by
    simpa only [map_sum, norm_sq_eq_re_inner (𝕜 := ℂ)] using congrArg (RCLike.re (K := ℂ)) h
  calc
    _ = ∑ a ∈ t, ∑ i ∈ s, ∑ j ∈ s,
        (starRingEnd ℂ (M a i) * M a j) * ⟪v i, v j⟫_ℂ := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_inner]
      simp only [inner_sum]
      simp only [inner_smul_left, inner_smul_right]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
      have hoff (j) (hj : j ∈ s) (hji : j ≠ i) :
          (∑ a ∈ t, starRingEnd ℂ (M a i) * M a j) * ⟪v i, v j⟫_ℂ = 0 := by
        rw [hM i hi j hj, ite_eq_right hji.symm, zero_mul]
      rw [Finset.sum_eq_single_of_mem i hi hoff]
      rw [hM i hi i hi, ite_eq_left rfl, one_mul]

omit [InnerProductSpace ℂ H] in
/-- Pulling back by the primitive-character map costs at most the maximum total fiber weight. -/
theorem sum_weighted_sq_norm_le_of_fiber_bound [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (inducedFrom : ι → κ)
    (w : ι → ℝ) (v : κ → H) (B : ℝ)
    (hmaps : ∀ i ∈ s, inducedFrom i ∈ t)
    (hfiber : ∀ a ∈ t, ∑ i ∈ s.filter (fun i ↦ inducedFrom i = a), w i ≤ B) :
    ∑ i ∈ s, w i * ‖v (inducedFrom i)‖ ^ 2 ≤ B * ∑ a ∈ t, ‖v a‖ ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i ↦ w i * ‖v (inducedFrom i)‖ ^ 2)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  calc
    _ = (∑ i ∈ s.filter (fun i ↦ inducedFrom i = a), w i) * ‖v a‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfiber a ha) (sq_nonneg _)

/-- Multiplicative Parseval followed by weighted induction to primitive characters.
The index `i` is a modulus and a character (or just a character for a single modulus).
For a family of moduli the orthonormal Fourier matrix is block diagonal. -/
theorem finite_fourier_induced_bound {ρ : Type*} [DecidableEq ι] [DecidableEq ρ]
    (s : Finset ι) (t : Finset κ) (p : Finset ρ)
    (M : κ → ι → ℂ) (tau : ι → ℂ) (inducedFrom : ι → ρ) (v : ρ → H) (B : ℝ)
    (hM : ∀ i ∈ s, ∀ j ∈ s, ∑ a ∈ t, starRingEnd ℂ (M a i) * M a j =
      if i = j then 1 else 0)
    (hmaps : ∀ i ∈ s, inducedFrom i ∈ p)
    (hfiber : ∀ r ∈ p, ∑ i ∈ s.filter (fun i ↦ inducedFrom i = r), ‖tau i‖ ^ 2 ≤ B) :
    ∑ a ∈ t, ‖∑ i ∈ s, M a i • (tau i • v (inducedFrom i))‖ ^ 2 ≤
      B * ∑ r ∈ p, ‖v r‖ ^ 2 := by
  rw [finite_fourier_parseval s t M _ hM]
  simpa only [norm_smul, mul_pow] using
    sum_weighted_sq_norm_le_of_fiber_bound s p inducedFrom (fun i ↦ ‖tau i‖ ^ 2) v B hmaps hfiber

open MeasureTheory

omit [InnerProductSpace ℂ H] in
private theorem integral_norm_mul_le_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have htwo : ENNReal.ofReal 2 = 2 := by simp
  have hholder : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq hholder (htwo.symm ▸ hf) (htwo.symm ▸ hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

omit [InnerProductSpace ℂ H] in
/-- An `L²` replacement controls the `L¹` error in the squared norms, including
the cross terms. Taking `μ` to be the restricted measure gives the major-arc bound. -/
theorem integral_abs_sq_norm_sub_le_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |‖f x‖ ^ 2 - ‖g x‖ ^ 2| ∂μ) ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) *
        (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
  have hd := hf.sub hg
  have hdf : Integrable (fun x ↦ ‖f x - g x‖ * ‖f x‖) μ := hd.norm.integrable_mul hf.norm
  have hdg : Integrable (fun x ↦ ‖f x - g x‖ * ‖g x‖) μ := hd.norm.integrable_mul hg.norm
  calc
    _ ≤ ∫ x, ‖f x - g x‖ * ‖f x‖ + ‖f x - g x‖ * ‖g x‖ ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ abs_nonneg _)
        (hdf.add hdg)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← mul_add, show ‖f x‖ ^ 2 - ‖g x‖ ^ 2 =
        (‖f x‖ - ‖g x‖) * (‖f x‖ + ‖g x‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
    _ ≤ _ := by
      rw [integral_add hdf hdg, mul_add]
      exact add_le_add (integral_norm_mul_le_l2 hd hf) (integral_norm_mul_le_l2 hd hg)

end GaussianLinnik
