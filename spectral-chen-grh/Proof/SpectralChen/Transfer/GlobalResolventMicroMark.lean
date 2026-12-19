import SpectralChen.Transfer.GlobalResolventMicroPrice
import SpectralChen.Reflection.GlobalOrderedArchBand

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets Real
variable {N b q : ℕ} {z : ℝ} {P : List ℕ}

theorem marked (g : GRH) (hl : 21 ≤ log N) (hu : log N ≤ 43) (hz : z ≤ 240)
    (hp : b.Prime) (hb : 13 ≤ b) (he : q=b ∨ q=b^2)
    (hN : N.Coprime q) : Uniform N q b z (-0.207) := by
  have hq : b ≤ q := by
    rcases he with h|h <;> rw [h]
    rw [sq]
    exact Nat.le_mul_of_pos_right _ hp.pos
  have : NeZero q := ⟨by omega⟩
  have hlq : 1 ≤ log q := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 13)
      (show 13 ≤ (q:ℝ) by exact_mod_cast hb.trans hq))
    rw [← exp_le_exp,exp_log (by norm_num)]
    linarith only [exp_one_lt_d9]
  refine ⟨by unfold eta; linarith only [hlq],?_⟩
  intro d hd hc hx hdel
  exact Mark.band_micro g hl hu hz hp hb he hc hN hx hdel

theorem marked_base (hn : 0 < N) (hl : 21 ≤ log N) (hz : z ≤ 240)
    (hd : P.Nodup) (hv : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hp : b.Prime) (hb : z < (b:ℝ)) (he : q=b ∨ q=b^2)
    (hN : N.Coprime q) : Base N q b z P := by
  have hq : 0 < q := by rcases he with rfl|rfl <;> have := hp.pos <;> positivity
  refine ⟨hn,hl,hz,hd,hv,hq,hN,?_,?_,?_⟩
  · rcases he with rfl|rfl
    · exact dvd_refl _
    rw [sq]; exact dvd_mul_right _ _
  · intro p hpr hdiv
    apply (Nat.prime_dvd_prime_iff_eq hpr hp).mp
    rcases he with rfl|rfl
    · exact hdiv
    exact hpr.dvd_of_dvd_pow hdiv
  · intro p h
    obtain ⟨hpr,_,hu⟩ := (hv p).mp h
    have ht : p < b := by exact_mod_cast hu.trans_lt hb
    have hc := hp.coprime_iff_not_dvd.mpr
      (show ¬b ∣ p from fun hh => ht.not_ge (Nat.le_of_dvd hpr.pos hh))
    rcases he with rfl|rfl
    · exact hc
    exact hc.pow_left 2

theorem plain_base (hn : 0 < N) (hl : 21 ≤ log N) (hz : z ≤ 240)
    (hd : P.Nodup) (hv : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    Base N 1 1 z P :=
  ⟨hn,hl,hz,hd,hv,Nat.one_pos,by simp,dvd_refl _,fun p hp h => (hp.not_dvd_one h).elim,
    fun p _ => by simp⟩

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.marked
