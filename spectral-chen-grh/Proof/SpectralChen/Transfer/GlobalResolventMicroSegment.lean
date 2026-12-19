import SpectralChen.Transfer.GlobalResolventMicroReplay

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real
open Lower (segment)
def cutoff (a : ℕ) := [12,12,13,14,15,16,17,18,20,21,22,24,25,27,29,31,33,35,37,39,42,45,48,51,54,58,61,65,70,74][a-40]?.getD 0
def small (a : ℕ) :=
  let x := cutoff a
  let P := segment (count a)
  12 ≤ x ∧ x ≤ 239 ∧ x*prec ≤ lower a 16 ∧ 2719^a < 1000^a*(x+1)^16 ∧
    P.Nodup ∧ (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ x) ∧
    (∀ p : Fin (x+1), Nat.Prime p.val → 3 ≤ p.val → p.val ∈ P) ∧
    3*vDen P ≤ 21*vNum P

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem all_small {a : ℕ} (ha : 40 ≤ a) (hb : a ≤ 69) : small a := by
  interval_cases a <;> unfold small <;> decide +kernel

theorem segment_ok {a : ℕ} (ha : 40 ≤ a) (hb : a ≤ 69) :
    let P := segment (count a)
    12 ≤ exp (a/16) ∧ exp (a/16) ≤ 240 ∧ P.Nodup ∧
    (∀ p, p ∈ P ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (a/16)) ∧
    3 ≤ 21*v P := by
  let x := cutoff a
  obtain ⟨hx₁,hx₂,hl,hu,hd,hp,hq,hv⟩ := all_small ha hb
  have hx : 0 < x := lt_of_lt_of_le (by decide : 0 < 12) hx₁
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

  refine ⟨le_trans (by exact_mod_cast hx₁) h₁,le_trans h₂.le ?_,hd,?_,?_⟩
  · have h : (x:ℝ) ≤ 239 := by exact_mod_cast hx₂
    linarith
  · intro p
    constructor
    · intro h
      have ht := hp p h
      exact ⟨ht.1,ht.2.1,(Nat.cast_le.mpr ht.2.2).trans h₁⟩
    · intro h
      exact hq ⟨p,by exact_mod_cast h.2.2.trans_lt h₂⟩ h.1 h.2.1
  · obtain ⟨_,hh,he⟩ := ratio (I:=segment (count a)) fun p h => (hp p h).2.1
    rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast hv

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.segment_ok
