import Second.Frames.AsymMatrixAll
import Second.Frames.AsymPhysical
import Second.Frames.WidePrime
import Second.Frames.InducedLoss
import Chen.Estimates.Common.ReciprocalMain
import SpectralChen.Reflection.GlobalOrderedGRH

/-! The two genuine ordered rectangular measures on the half-line.
Every long window is treated by the translated explicit formula. For
the medium window induced characters are evaluated at the original modulus. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier

def halfBase : Finset ℕ := {3,5}

def halfU (L : ℝ) : ℕ := ⌊exp (0.2425*L)⌋₊

def middleCell (L : ℝ) (hL : 4600 ≤ L) : Cell :=
  ⟨L/6, L/6, 2*L/3,1,by norm_num,by linarith,le_rfl⟩

def highCell (L : ℝ) (hL : 4600 ≤ L) : Cell :=
  ⟨L/3,L/3,4*L/3,1,by norm_num,by linarith,le_rfl⟩

def halfF (N : ℕ) (hL : 4600 ≤ log N) : AsymFrame :=
  AsymFrame.shortLong (infinite (log N) hL) N

def halfG (N : ℕ) (hL : 4600 ≤ log N) : AsymFrame :=
  ⟨infinite (log N) hL,
    ((range (⌊exp (log N/3)⌋₊+1)).filter fun p =>
      Nat.Prime p ∧ exp (log N/6) < (p:ℝ) ∧ ¬ p ∣ N),
    (middleCell (log N) hL).long,
    (highCell (log N) hL).long,
    (fun p => (middleCell (log N) hL).G (log p)),
    (fun p => (highCell (log N) hL).G (log p)),1/6⟩

theorem halfBase_primes : ∀ p ∈ halfBase, p.Prime := by
  intro p hp
  have hh : p=3 ∨ p=5 := by simpa [halfBase] using hp
  rcases hh with rfl | rfl <;> decide

theorem halfBase_level : level halfBase = 15 := by norm_num [halfBase, level]

theorem halfBase_card : halfBase.card = 2 := by decide

theorem halfAlpha_pos (N : ℕ) : 0 < baseAlpha halfBase N := by
  unfold baseAlpha
  apply prod_pos
  intro p hp
  have hh : (3:ℝ) ≤ p := by
    have h : p=3 ∨ p=5 := by simpa [halfBase] using hp
    exact_mod_cast (show 3 ≤ p by omega)
  unfold maskAlpha
  split_ifs
  · apply sub_pos.2
    exact (div_lt_one (by linarith)).mpr (by linarith)
  · norm_num

theorem halfU_le_exp (L : ℝ) : (halfU L:ℝ) ≤ exp (0.2425*L) :=
  Nat.floor_le (exp_pos _).le

theorem halfU_ge (L : ℝ) (hL : 4600 ≤ L) : 15 ≤ halfU L := by
  apply Nat.le_floor
  have he := Real.add_one_le_exp (0.2425*L)
  linarith

theorem half_modulus_bound (L : ℝ) (hL : 4600 ≤ L) :
    15*(halfU L:ℝ)^2 < (exp (L/6-1))^3 := by
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (halfU L)) (halfU_le_exp L) 2
  rw [← exp_nat_mul] at hh
  rw [← exp_nat_mul]
  have hm : 15 < exp (0.015*L-3) := by linarith [Real.add_one_le_exp (0.015*L-3)]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤15)).trans_lt ?_
  norm_num
  rw [show (2:ℝ)*(97/400*L) = 0.485*L by ring]
  calc
    15*exp (0.485*L) < exp (0.015*L-3)*exp (0.485*L) :=
      mul_lt_mul_of_pos_right hm (exp_pos _)
    _ = _ := by rw [← exp_add]; congr 1 <;> ring

theorem halfF_nonnegative (N : ℕ) (hL : 4600 ≤ log N) :
    (halfF N hL).nonnegative :=
  ⟨by norm_num [halfF,AsymFrame.shortLong],fun r _ => ((infinite (log N) hL).G_bounds _).1,
    fun r _ => ((infinite (log N) hL).G_bounds _).1⟩

theorem halfG_nonnegative (N : ℕ) (hL : 4600 ≤ log N) :
    (halfG N hL).nonnegative :=
  ⟨by norm_num [halfG],fun r _ => ((middleCell (log N) hL).G_bounds _).1,
    fun r _ => ((highCell (log N) hL).G_bounds _).1⟩

theorem halfF_primes (N : ℕ) (hL : 4600 ≤ log N) :
    (halfF N hL).primes :=
  ⟨fun q hq => (mem_filter.mp hq).2.1,fun r hr => (mem_filter.mp hr).2.1,
    fun r hr => (mem_filter.mp hr).2.1⟩

theorem halfG_primes (N : ℕ) (hL : 4600 ≤ log N) :
    (halfG N hL).primes :=
  ⟨fun q hq => (mem_filter.mp hq).2.1,fun r hr => (mem_filter.mp hr).2.1,
    fun r hr => (mem_filter.mp hr).2.1⟩

theorem middle_T5 (g : SmoothingLimit.smoothlimit_grh) (L : ℝ) (hL : 4600 ≤ L) (d : ℕ) :
    (middleCell L hL).T5 d 1 32 := by
  apply tail_T5_wide _ g rfl
  · unfold lo middleCell
    linarith
  · unfold U middleCell
    linarith
  · unfold hi lo U middleCell
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · unfold hi lo U middleCell
    apply (div_le_iff₀ (by linarith)).mpr
    linarith

theorem high_T5 (g : SmoothingLimit.smoothlimit_grh) (L : ℝ) (hL : 4600 ≤ L) (d : ℕ) :
    (highCell L hL).T5 d 1 32 := by
  apply tail_T5_wide _ g rfl
  · unfold lo highCell
    linarith
  · unfold U highCell
    linarith
  · unfold hi lo U highCell
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · unfold hi lo U highCell
    apply (div_le_iff₀ (by linarith)).mpr
    linarith

theorem cell_T5all {c : Cell} {d : ℕ} [NeZero d] {R : ℝ}
    (hR : 4 ≤ R) (hcap : (d:ℝ)<R^3) (hs : ∀ p ∈ c.long, R ≤ p)
    (ht : c.T5 d 1 32) (τ : ℝ) (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ‖twist c.long (c.smooth τ) χ‖ ≤ log ((d:ℝ)*(4+|τ|))+33 := by
  have hp (p : ℕ) (hp : p ∈ c.long) : p.Prime ∧ R ≤ (p:ℝ) :=
    ⟨(mem_filter.mp hp).2.1,hs p hp⟩
  have hw (p : ℕ) (hp : p ∈ c.long) : ‖c.smooth τ p‖ ≤ 1/√R := by
    rw [smooth,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c.G_bounds _).1,
      SpectralChen.Intervals.Fourier.mellin_norm]
    refine (mul_le_of_le_one_left (by positivity) (c.G_bounds _).2).trans ?_
    exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (hs p hp))
  have hprim (r : ℕ) (hr : r ∈ d.divisors.erase 1) (χ₀ : DirichletCharacter ℂ r)
      (hχ₀ : χ₀ ∈ primitives r) :
      ‖twist c.long (c.smooth τ) χ₀‖ ≤ log ((d:ℝ)*(4+|τ|))+32 := by
    refine (ht τ r hr χ₀ hχ₀).trans ?_
    have hr' := Nat.dvd_of_mem_divisors (mem_erase.mp hr).2
    have hle : (r:ℝ)≤d := by exact_mod_cast (Nat.le_of_dvd (NeZero.pos d) hr')
    have hp : (0:ℝ)<r := by exact_mod_cast Nat.pos_of_mem_divisors (mem_erase.mp hr).2
    have hlog := log_le_log (mul_pos hp (by positivity))
      (mul_le_mul_of_nonneg_right hle (by positivity : (0:ℝ)≤4+|τ|))
    linarith
  exact (induced_twist_bound χ hχ hR hp hcap hw hprim).trans_eq (by ring)

theorem halfG_T5all (g : SmoothingLimit.smoothlimit_grh) (N : ℕ) (hL : 4600 ≤ log N)
    (d : ℕ) [NeZero d] (hcap : (d:ℝ) ≤ 15*(halfU (log N):ℝ)^2) :
    (halfG N hL).T5all d 1 33 := by
  let L := log N
  let R := exp (L/6-1)
  have hcap' : (d:ℝ)<R^3 := hcap.trans_lt (half_modulus_bound L hL)
  have hR : 4 ≤ R := by dsimp [R,L]; linarith [add_one_le_exp (log N/6-1)]
  intro τ χ hχ
  change ‖twist (middleCell L hL).long ((middleCell L hL).smooth τ) χ‖ ≤ _ ∧
    ‖twist (highCell L hL).long ((highCell L hL).smooth τ) χ‖ ≤ _
  have hm (p : ℕ) (hp : p ∈ (middleCell L hL).long) : R ≤ p :=
    ((middleCell L hL).long_gt hp).le
  have hh (p : ℕ) (hp : p ∈ (highCell L hL).long) : R ≤ p :=
    (exp_le_exp.mpr (by linarith : L/6-1 ≤ L/3-1)).trans
      ((highCell L hL).long_gt hp).le
  exact ⟨by simpa using cell_T5all hR hcap' hm (middle_T5 g L hL d) τ χ hχ,
    by simpa using cell_T5all hR hcap' hh (high_T5 g L hL d) τ χ hχ⟩

theorem halfF_T5all (g : SmoothingLimit.smoothlimit_grh) (N : ℕ) (hL : 4600 ≤ log N)
    (d : ℕ) [NeZero d] (hcap : (d:ℝ) ≤ 15*(halfU (log N):ℝ)^2) :
    (halfF N hL).T5all d 1 33 := by
  let L := log N
  let R := exp (L/6-1)
  have hcap' : (d:ℝ)<R^3 := hcap.trans_lt (half_modulus_bound L hL)
  have hR : 4 ≤ R := by dsimp [R,L]; linarith [add_one_le_exp (log N/6-1)]
  intro τ χ hχ
  change ‖twist (infinite L hL).long ((infinite L hL).smooth τ) χ‖ ≤ _ ∧
    ‖twist (infinite L hL).long ((infinite L hL).smooth τ) χ‖ ≤ _
  have hm (p : ℕ) (hp : p ∈ (infinite L hL).long) : R ≤ p :=
    (exp_le_exp.mpr (by linarith : L/6-1 ≤ L/3-1)).trans ((infinite L hL).long_gt hp).le
  have ht : (infinite L hL).T5 d 1 32 := by
    have h := infinite_T5 g hL d
    intro τ r hr χ hχ
    exact (h τ r hr χ hχ).trans (by linarith)
  have h := cell_T5all hR hcap' hm ht τ χ hχ
  exact ⟨by simpa using h,by simpa using h⟩

end
end Second.Frames



