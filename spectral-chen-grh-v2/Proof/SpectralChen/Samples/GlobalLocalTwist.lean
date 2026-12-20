import SpectralChen.Prime.GlobalWindowProgression

/-!
# Preserving the character spectrum as one factor is removed

The Fourier expansion for a single unequal-residue condition has a
principal coefficient 1−1/φ(p). All other coefficients have modulus
1/φ(p). Twisting by a character of a coprime level preserves the
distinction between the principal mode and the nonprincipal modes.
-/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open Finset DirichletCharacter
open scoped Classical
attribute [local instance] complex_roots

variable {p d N : ℕ} {w : ℕ → ℝ} {M ε : ℝ}

def tensor (ψ : DirichletCharacter ℂ p) (χ : DirichletCharacter ℂ d) :
    DirichletCharacter ℂ (p*d) :=
  changeLevel (dvd_mul_right p d) ψ * changeLevel (dvd_mul_left d p) χ

def Support (N d : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ n < N, w n ≠ 0 → n.Coprime d

def Band (N d : ℕ) (w : ℕ → ℝ) (M ε : ℝ) : Prop :=
  ∀ χ : DirichletCharacter ℂ d, ‖transform N w χ - (if χ = 1 then (M:ℂ) else 0)‖ ≤ ε

def off (N p : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ := if p ∣ N-n then 0 else w n

theorem tensor_ne_one [NeZero p] [NeZero d] (hc : p.Coprime d)
    {ψ : DirichletCharacter ℂ p} (hp : ψ ≠ 1) (χ : DirichletCharacter ℂ d) :
    tensor ψ χ ≠ 1 := by
  intro h
  have he := eq_inv_of_mul_eq_one_left h
  change changeLevel (dvd_mul_right p d) ψ = (changeLevel (dvd_mul_left d p) χ)⁻¹ at he
  rw [← map_inv] at he
  have hφ := congrArg DirichletCharacter.conductor he
  rw [conductor_changeLevel,conductor_changeLevel] at hφ
  have hd : ψ.conductor ∣ d := hφ.symm ▸ χ⁻¹.conductor_dvd_level
  have h1 := Nat.dvd_gcd ψ.conductor_dvd_level hd
  rw [hc.gcd_eq_one] at h1
  exact hp (eq_one_iff_conductor_eq_one.mpr (Nat.dvd_one.mp h1))

theorem lift_value (χ : DirichletCharacter ℂ d) {m n : ℕ}
    (h : d ∣ m) (hn : n.Coprime m) : changeLevel h χ n = χ n := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (Nat.isCoprime_iff_coprime.mpr hn)

theorem transform_tensor (hw : Support N (p*d) w)
    (ψ : DirichletCharacter ℂ p) (χ : DirichletCharacter ℂ d) :
    transform N w (tensor ψ χ) =
      ∑ n ∈ range N, ((w n:ℂ) * χ n) * ψ n := by
  refine sum_congr rfl fun n hn => ?_
  by_cases he : w n = 0
  · simp [he]
  have hu := hw n (mem_range.mp hn) he
  rw [tensor,MulChar.mul_apply,lift_value ψ _ hu,lift_value χ _ hu]
  ring

theorem transform_lift (hw : Support N (p*d) w)
    (χ : DirichletCharacter ℂ d) :
    transform N w (tensor (1 : DirichletCharacter ℂ p) χ) = transform N w χ := by
  unfold tensor
  rw [map_one,one_mul]
  apply sum_congr rfl
  intro n hn
  by_cases he : w n = 0
  · simp [he]
  rw [lift_value χ _ (hw n (mem_range.mp hn) he)]

theorem Band.restrict [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    (hw : Support N (p*d) w) : Band N d w M ε := by
  intro χ
  have hχ := h (tensor (1:DirichletCharacter ℂ p) χ)
  rw [transform_lift hw, tensor,map_one,one_mul,changeLevel_eq_one_iff] at hχ
  exact hχ

theorem hit_transform [NeZero p] (hw : Support N (p*d) w) (hN : N.Coprime p)
    (χ : DirichletCharacter ℂ d) :
    ∑ ψ : DirichletCharacter ℂ p, ψ (N : ZMod p)⁻¹ * transform N w (tensor ψ χ) =
      (p.totient:ℂ) * (transform N w χ - transform N (off N p w) χ) := by
  have hu := (ZMod.isUnit_iff_coprime N p).mpr hN
  simp only [transform_tensor hw, mul_sum]
  rw [sum_comm]
  unfold transform
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro n hn
  simp_rw [mul_left_comm _ ((w n:ℂ) * χ n)]
  rw [← mul_sum, sum_char_inv_mul_char_eq ℂ hu]
  have hz : (N : ZMod p) = n ↔ p ∣ N-n := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (mem_range.mp hn).le]
  by_cases hd : p ∣ N-n <;> simp [hz,off,hd,mul_comm]

theorem constant_mode [NeZero p] (hw : Support N (p*d) w) (hN : N.Coprime p)
    (χ : DirichletCharacter ℂ d) :
    (1 : DirichletCharacter ℂ p) (N : ZMod p)⁻¹ * transform N w (tensor
      (1 : DirichletCharacter ℂ p) χ) = transform N w χ := by
  have hu := (ZMod.isUnit_iff_coprime N p).mpr hN
  have hi : IsUnit (N : ZMod p)⁻¹ := by
    have h : IsUnit ((N:ℤ) : ZMod p) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  rw [MulChar.one_apply hi,one_mul,transform_lift hw]

def other (N : ℕ) (w : ℕ → ℝ) (p : ℕ) (χ : DirichletCharacter ℂ d) :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
    ψ (N : ZMod p)⁻¹ * transform N w (tensor ψ χ)

theorem modes [NeZero p] (hw : Support N (p*d) w) (hN : N.Coprime p)
    (χ : DirichletCharacter ℂ d) :
    other N w p χ + transform N w χ =
      (p.totient:ℂ) * (transform N w χ - transform N (off N p w) χ) := by
  rw [← hit_transform hw hN]
  exact (congrArg (other N w p χ + ·) (constant_mode hw hN χ).symm).trans
    (sum_erase_add _ _ (mem_univ _))

theorem Band.nonprincipal [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    (hc : p.Coprime d) (χ : DirichletCharacter ℂ d) :
    ‖other N w p χ‖ ≤ ((p.totient:ℝ)-1)*ε := by
  let S := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  have hp : 0 < p.totient := Nat.totient_pos.mpr (NeZero.pos _)
  have hcard : (S.card:ℝ) = (p.totient:ℝ)-1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,char_card,Nat.cast_sub hp,Nat.cast_one]
  rw [← hcard,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro ψ hψ
  have hb := h (tensor ψ χ)
  rw [ite_eq_right (tensor_ne_one hc (mem_erase.mp hψ).1 χ), sub_zero] at hb
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans hb

#print axioms Band.nonprincipal
end SpectralChen.Intervals.Rows.Quadratic.Local
