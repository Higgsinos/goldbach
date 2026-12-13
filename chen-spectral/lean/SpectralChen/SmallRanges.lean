import SpectralChen.SmallPrimePower

/-!
# The common logarithmic range

Only the nonprincipal primitive modes enter this bound. The principal mode
is accounted for by the mass of the whole sample.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Filter Real
open scoped Classical Topology

def LogInput : Prop :=
  ∀ (A C : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
      1 < r → r ≤ cutoff C N → χ.IsPrimitive →
        ∀ x : ℕ, (N:ℝ)^δ ≤ x → x ≤ N → ‖prefixLog χ x‖ ≤ 2*x/(log N)^A

def noStar (C N : ℕ) : Star N (cutoff C N) := ⟨N+1,1,Or.inl rfl⟩

theorem small_of_log (h : LogInput) : SmallInput := by
  intro C A δ hδ
  refine ⟨noStar C, tendsto_atTop.2 (fun b => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop b] with N hN
    exact le_trans hN (Nat.le_succ _)
  have hu := half_pos hδ
  have ht := (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h (A+1) C _ hu, log_budget A hu 4,
    ht.eventually (eventually_ge_atTop 2),hl.eventually (eventually_ge_atTop 32)]
    with N hw hq hp hh
  change (2:ℝ) ≤ (N:ℝ)^(δ/2) at hp
  change (32:ℝ) ≤ log N at hh
  have hL : 0 < log N := by linarith
  let m := ⌈(N:ℝ)^(δ/2)⌉₊
  have hm : (N:ℝ)^(δ/2) ≤ m := Nat.le_ceil _
  have hm' : 2 ≤ m := by exact_mod_cast hp.trans hm
  have hm'' : (m:ℝ) ≤ 2*(N:ℝ)^(δ/2) := by
    have hc : (m:ℝ) < (N:ℝ)^(δ/2)+1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    linarith
  intro r inst χ hr hQ hχ _ x hx hu'
  have hp' := Real.rpow_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (δ/2)
  have hx' : (N:ℝ)^(δ/2)*(N:ℝ)^(δ/2) ≤ x := by
    have hn : 0 < (N:ℝ) := by
      by_contra! hz
      rw [le_antisymm hz (Nat.cast_nonneg N),Real.zero_rpow hu.ne'] at hp
      norm_num at hp
    rw [← Real.rpow_add hn,add_halves]
    exact hx
  have hmx : m ≤ x := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact hm''.trans ((mul_le_mul_of_nonneg_right hp hp').trans hx')
  have ha : (m:ℝ) * (log N)^A ≤ (x:ℝ)/2 := by
    have h₀ := mul_le_mul_of_nonneg_left hq hp'
    have h₁ := mul_le_mul_of_nonneg_right hm'' (pow_nonneg hL.le A)
    linarith
  have hb : 8*(2*x/(log N)^(A+1)) ≤ ((x:ℝ)/2)/(log N)^A := by
    rw [pow_succ]
    have he : 0 < (log N)^A := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  have hc : (Icc 1 x : Finset ℕ) = Ioc 0 x := by ext; simp only [mem_Icc,mem_Ioc]; omega
  rw [hc]
  refine le_trans (prime_abel χ hm' hmx (C:=2*x/(log N)^(A+1)) (by positivity)
    (fun i hi ht' => (hw r χ hr hQ hχ i (hm.trans (by exact_mod_cast hi))
      (ht'.trans hu')).trans (by gcongr))) ?_
  have hd := (le_div_iff₀ (show 0 < (log N)^A by positivity)).mpr ha
  exact (add_le_add hd hb).trans_eq (by rw [← add_div,add_halves])

end SpectralChen.Boxes
