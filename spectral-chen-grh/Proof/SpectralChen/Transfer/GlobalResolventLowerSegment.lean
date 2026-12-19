import SpectralChen.Transfer.GlobalResolventLowerInitial
import Chen.Estimates.Common.ReciprocalPrimes

/-! The two small prime lists stop before the first block. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SignedReflection.Reciprocal.Clock
open Real

theorem mem_P_low {Z : ℝ} (hz : 4 ≤ Z) {p : ℕ} :
    p ∈ P Z ++ seven ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp Z := by
  rw [List.mem_append,mem_P,mem_seven]
  have h : (20:ℝ) ≤ exp Z := by
    have he := log_bound (a:=4) (b:=1) (x:=20) (by decide) (by decide) (by decide +kernel)
    norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 20)).mp (he.trans hz)
  constructor
  · rintro (⟨hp,h₁,h₂⟩|⟨hp,h₁,h₂⟩)
    · exact ⟨hp,by omega,h₂⟩
    · exact ⟨hp,h₁,(show (p:ℝ) ≤ 20 by exact_mod_cast h₂).trans h⟩
  · intro hs
    rcases le_or_gt p 20 with h₁ | h₁
    · exact Or.inr ⟨hs.1,hs.2.1,h₁⟩
    · exact Or.inl ⟨hs.1,h₁,hs.2.2⟩

private theorem exact_segment {r a x : ℕ} (ha : 64 ≤ a) (hx : 0 < x)
    (hl : x*prec ≤ lower a 16) (hu : 2719^a < 1000^a * (x+1)^16)
    (hs : (segment r).Pairwise (· > ·))
    (hp : ∀ p ∈ segment r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ x)
    (hq : ∀ p : Fin (x+1), Nat.Prime p.val → 3 ≤ p.val → p.val ∈ segment r) :
    P ((a:ℝ)/16) ++ seven = segment r := by
  have h₁ : (x:ℝ) ≤ exp (a/16) := by
    have he := log_bound hx (by decide : 0 < 16) hl
    exact (log_le_iff_le_exp (by positivity : 0 < (x:ℝ))).mp (by simpa only [Nat.cast_ofNat] using he)
  have h₂ : exp (a/16) < (x:ℝ)+1 := by
    by_contra! h
    have hp' := pow_le_pow_left₀ (by positivity) h 16
    rw [← exp_nat_mul,show (↑(16:ℕ):ℝ)*(a/16) = a by push_cast; ring,
      ← mul_one (a:ℝ),exp_nat_mul] at hp'
    have he := hp'.trans (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 2719/1000 by linarith only [Real.exp_one_lt_d9.le]) a)
    rw [div_pow,le_div_iff₀ (by positivity),mul_comm] at he
    exact hu.not_ge (by exact_mod_cast he)
  apply List.Perm.eq_of_pairwise' (P_seven_sorted _) hs
  apply (List.perm_ext_iff_of_nodup (P_seven_nodup _) (hs.imp fun h => ne_of_gt h)).mpr
  intro p
  have h₃ : 4 ≤ (a:ℝ)/16 := by
    have : (64:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  rw [mem_P_low h₃]
  constructor
  · intro h
    exact hq ⟨p,by exact_mod_cast h.2.2.trans_lt h₂⟩ h.1 h.2.1
  · intro h
    have ht := hp p h
    exact ⟨ht.1,ht.2.1,(Nat.cast_le.mpr ht.2.2).trans h₁⟩

set_option maxRecDepth 32768
theorem segment15 : P (65/16) ++ seven = segment 15 := by
  exact exact_segment (r:=15) (a:=65) (x:=58) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem segment20 : P (69/16) ++ seven = segment 20 := by
  exact exact_segment (r:=20) (a:=69) (x:=74) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem segment29 : segment 29 = opening := rfl
end SpectralChen.Resolvent.Finite.Lower
#print axioms SpectralChen.Resolvent.Finite.Lower.segment15
#print axioms SpectralChen.Resolvent.Finite.Lower.segment20
