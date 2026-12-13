import SpectralChen.SmallRanges

/-!
# Character estimates in the common logarithmic scale

The von Mangoldt estimate is used only on the primitive, nonprincipal
characters. The quantifiers permit every endpoint between N^δ and N.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Filter Real
open scoped Classical Topology

def AbscissaBound : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)*χ n‖ ≤
          M*x*(Real.log x)^(-A)

theorem log_input (h : AbscissaBound) : LogInput := by
  intro A C δ hδ
  obtain ⟨M,hM,x₀,h₀,hs⟩ := h ((A+1:ℕ):ℝ) ((C+1:ℕ):ℝ)
    (by positivity) (by positivity)
  have ht := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (max 2 x₀)),
    uniform_power_error A hδ,rescale_log A hδ M,rescale_log C hδ 1,
    eventually_ge_atTop 2] with N hN hw ha hc h₂
  intro r inst χ hr hQ hχ x hx hxN
  have hLog := log_pos (show 1 < (N:ℝ) by exact_mod_cast h₂)
  have hh : max 2 x₀ ≤ (x:ℝ) := le_trans hN hx
  have h₂x := (le_max_left _ _).trans hh
  have h₀x := (le_max_right _ _).trans hh
  have hX := log_pos (h₀.trans_le h₀x)
  have hq : (r:ℝ) ≤ log x ^ ((C+1:ℕ):ℝ) := by
    have h₁ : (r:ℝ) ≤ log N ^ C := (Nat.cast_le.mpr hQ).trans
      (Nat.floor_le (pow_nonneg hLog.le C))
    simpa only [Real.rpow_natCast,one_mul] using h₁.trans (by simpa using hc x hx :
      log N ^ C ≤ log x ^ (C+1))
  have hχ' : χ ≠ 1 := by
    intro he
    have hh := (DirichletCharacter.isPrimitive_def _).mp hχ
    rw [he,DirichletCharacter.conductor_one] at hh
    omega
  have hb := hs x h₀x r (NeZero.pos _) hq χ hχ hχ'
  rw [Nat.floor_natCast,Real.rpow_neg hX.le,Real.rpow_natCast] at hb
  have hmain : M*x*((log x)^(A+1))⁻¹ ≤ (x:ℝ)/(log N)^A := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (show M*(x:ℝ)*log N^A = (x:ℝ)*(M*log N^A) by ring).le.trans
      (mul_le_mul_of_nonneg_left (ha x hx) (by positivity))
  have ht' := Vaughan.twisted_prime_error χ h₂x (s:=Ioc 0 x)
    (by rw [Nat.floor_natCast])
  unfold prefixLog
  have hnorm (z w : ℂ) : ‖w‖ ≤ ‖z‖ + ‖z-w‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z (z-w)
  exact (le_trans (hnorm _ _)
    (add_le_add (hb.trans hmain) (ht'.trans (hw x hx hxN)))).trans_eq (by ring)

end SpectralChen.Boxes
