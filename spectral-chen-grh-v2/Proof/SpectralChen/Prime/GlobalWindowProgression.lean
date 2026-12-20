import SpectralChen.Prime.GlobalWindow
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Orthogonality at a fixed modulus and comparison of the primitive and
induced sums on finite weighted samples. -/

noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic

open Finset DirichletCharacter
open scoped Classical

variable {N d n : ℕ}

def transform (N : ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ d) :=
  ∑ n ∈ range N, (w n : ℂ) * χ n

def ap (N d : ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ range N, if d ∣ N-n then w n else 0

def primeSample (N n : ℕ) : ℝ :=
  if n ∈ selected N ∅ then weight .quadratic N n else 0

theorem ap_prime (N d : ℕ) : ap N d (primeSample N) = progression N ∅ d := by
  have hsub : selected N ∅ ⊆ range N :=
    fun _ ht => mem_range.mpr (mem_rows.mp (mem_filter.mp ht).1).1
  unfold ap
  rw [← sum_subset hsub (fun n _ h => by simp [primeSample,h])]
  exact sum_congr rfl fun n hn => by simp [primeSample,hn]

def changeCost (N d : ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ range N, (|w n - vonWeight N n| + if n.Coprime d then 0 else |w n|)


theorem complex_roots (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m where
  prim := ⟨_,Complex.isPrimitiveRoot_exp m NeZero.out⟩
  cyc := rootsOfUnity.isCyclic ℂ m

attribute [local instance] complex_roots

variable [NeZero d]

theorem sum_orthogonal (hc : N.Coprime d) (w : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * transform N w χ) =
      (d.totient : ℂ) * ap N d w := by
  have hu := (ZMod.isUnit_iff_coprime N d).mpr hc
  unfold transform ap
  simp only [mul_sum, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  simp_rw [mul_left_comm _ (w n : ℂ)]
  rw [← mul_sum, sum_char_inv_mul_char_eq ℂ hu]
  have hz : (N : ZMod d) = n ↔ d ∣ N-n := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (mem_range.mp hn).le]
  by_cases hd : d ∣ N-n <;> simp [hz,hd,mul_comm]

theorem sum_center (hc : N.Coprime d) :
    (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * centerTerm N χ.conductor) =
      (main N ∅ : ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime N d).mpr hc
  have hi : IsUnit (N : ZMod d)⁻¹ := by
    have h : IsUnit ((N:ℤ) : ZMod d) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [MulChar.one_apply hi]
    simp [centerTerm,delta,main,conductor_one]
  · intro χ _ hn
    have hne := mt eq_one_iff_conductor_eq_one.mpr hn
    simp [centerTerm,delta,hne]

omit [NeZero d] in
theorem correction_le (N : ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ d) :
    ‖transform N w χ - Q N χ.primitiveCharacter‖ ≤ changeCost N d w := by
  unfold transform Q changeCost
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  by_cases h : n.Coprime d
  · have hh : χ.primitiveCharacter n = χ n := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    rw [hh,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ite_eq_left h,add_zero]
    exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
  · have h' : ¬ IsUnit (n : ZMod d) := mt (ZMod.isUnit_iff_coprime n d).mp h
    rw [χ.map_nonunit h', mul_zero,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ite_eq_right h]
    refine (mul_le_of_le_one_right (abs_nonneg _) (χ.primitiveCharacter.norm_le_one _)).trans ?_
    have he := abs_sub_abs_le_abs_sub (vonWeight N n) (w n)
    rw [abs_sub_comm (vonWeight N n)] at he
    linarith

theorem char_card (d : ℕ) [NeZero d] :
    Fintype.card (DirichletCharacter ℂ d) = d.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ d

theorem ap_error (hc : N.Coprime d) (w : ℕ → ℝ) :
    |ap N d w - main N ∅ / d.totient| ≤
      (∑ χ : DirichletCharacter ℂ d, ‖transform N w χ - centerTerm N χ.conductor‖) /
        (d.totient : ℝ) := by
  have ht : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have he : (((d.totient:ℝ)*ap N d w - main N ∅ : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ *
        (transform N w χ - centerTerm N χ.conductor) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_sub,sum_sub_distrib,sum_orthogonal hc,sum_center hc]
  apply (le_div_iff₀ ht).mpr
  conv_lhs => rhs; rw [← abs_of_pos ht]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ ht.ne',
    mul_comm _ (d.totient : ℝ), ← Real.norm_eq_abs, ← Complex.norm_real, he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun χ _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))

/-- One instance of the explicit formula and (C) for each primitive
representative. No progression bound is part of this input. -/
abbrev Family (N d : ℕ) :=
  ∀ χ : DirichletCharacter ℂ d, Spectrum N χ.conductor χ.primitiveCharacter

def individual (N f : ℕ) := Real.sqrt N * C f + residual N f

def budget (N d : ℕ) (w : ℕ → ℝ) :=
  changeCost N d w + (∑ χ : DirichletCharacter ℂ d, individual N χ.conductor) /
    (d.totient : ℝ)

theorem ap_individual (hc : N.Coprime d) (w : ℕ → ℝ) (s : Family N d)
    (hs : ∀ χ, (s χ).Euler) :
    |ap N d w - main N ∅ / d.totient| ≤ budget N d w := by
  have hp : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  apply (ap_error hc w).trans
  rw [div_le_iff₀ hp,budget,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm (changeCost _ _ _)]
  have h0 : (d.totient : ℝ) * changeCost N d w =
      ∑ _χ : DirichletCharacter ℂ d, changeCost N d w := by
    rw [sum_const,card_univ,char_card,nsmul_eq_mul]
  rw [h0,← sum_add_distrib]
  refine sum_le_sum fun χ _ => ?_
  have ht := dist_triangle (transform N w χ) (Q N χ.primitiveCharacter) (centerTerm N χ.conductor)
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add (correction_le N w χ) ((s χ).bound_A (hs χ)))

theorem progression_individual (hc : N.Coprime d) (s : Family N d)
    (hs : ∀ χ, (s χ).Euler) :
    |progression N ∅ d - main N ∅ / d.totient| ≤ budget N d (primeSample N) := by
  rw [← ap_prime]
  exact ap_individual hc _ s hs

/-- The arithmetic premise of Plan.start follows from the single-character
data. The two remaining inequalities compare explicit numerical budgets. -/
theorem plan_start {h c : ℝ} (hn : 0 < N) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (v : Bounds)
    (source : ∀ d : ℕ, 0 < d → d.Coprime N → d^2 < N →
      ∃ s : Family N d, ∀ χ, (s χ).Euler)
    (prices : ∀ d k : ℕ, 0 < d → d.Coprime N → d^2 < N → Fits N d k h c →
      (d.totient : ℝ) * budget N d (primeSample N) ≤ v.upper k * main N ∅ ∧
      (d.totient : ℝ) * budget N d (primeSample N) ≤ v.lower k * main N ∅) :
    Plan N h ∅ c v := by
  apply Plan.start _ _ hn hh hc
  intro d k hd hdn hs hf
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨s,he⟩ := source d hd hdn hs
  exact ⟨_,progression_individual hdn.symm s he,prices d k hd hdn hs hf⟩

end SpectralChen.Intervals.Rows.Quadratic
