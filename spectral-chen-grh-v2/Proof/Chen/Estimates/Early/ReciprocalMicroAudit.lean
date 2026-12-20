import Chen.Estimates.Early.ReciprocalMicroDigit
import Chen.Estimates.Middle.ReciprocalSmallDebit

noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset Real
open SpectralChen.Intervals.Rows.Ordered.Grid (scale charge charge_le scale_pos)
open SignedReflection.Reciprocal.Small (factorOK hiLog loLog log_hi log_lo)
set_option maxHeartbeats 1400000
variable {i n m b z w k t : ℕ}

def chunk : ℕ := 2^36
def lane (z i : ℕ) := z / chunk^i % chunk
def fee (p : ℕ) := charge p 0
def cls (p : ℕ) := p%105
def audit (m b n a t w : ℕ) : ℕ → Bool
  | 0 => decide (m=n ∧ b=a ∧ t<chunk)
  | k+1 =>
    let d := w%1024
    let u := charge (n+2) d
    decide (factorOK (n+2) d) &&
      audit m b (n+2) (a + u * chunk^(cls (n+2))) (t+u) (w/1024) k

def Supply (n a t : ℕ) (s : Finset ℕ) : Prop :=
  (∀ p ∈ s, p ≤ n) ∧ (∑ p ∈ s, fee p * chunk^(cls p)) = a ∧ (∑ p ∈ s, fee p) = t

lemma supply {a : ℕ} {s : Finset ℕ} (ho : n%2=1) (hs : Supply n a t s)
    (h : audit m b n a t w k = true) :
    ∃ r : Finset ℕ, s ⊆ r ∧ (∀ p, p.Prime → 2 < p → n < p → p ≤ m → p ∈ r) ∧
      (∑ p ∈ r, fee p * chunk^(cls p)) = b ∧ (∑ p ∈ r, fee p) < chunk := by
  induction k generalizing n a t w s with
  | zero =>
    simp only [audit,decide_eq_true_eq] at h
    exact ⟨s,Subset.rfl,fun p _ _ hp hp' => by omega,hs.2.1.trans h.2.1.symm,
      hs.2.2.trans_lt h.2.2⟩
  | succ k ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    let r := if w%1024 = 0 then insert (n+2) s else s
    have he : n+2 ∉ s := fun hm => by have := hs.1 _ hm;omega
    have hr : Supply (n+2) (a + charge (n+2) (w%1024)*chunk^(cls (n+2)))
        (t+charge (n+2) (w%1024)) r := by
      by_cases hd : w%1024=0
      · rw [show r=insert (n+2) s from if_pos hd,hd]
        refine ⟨?_,?_,?_⟩
        · intro p hp
          rcases mem_insert.mp hp with h|h
          · exact h.le
          exact (hs.1 _ h).trans (by omega)
        · rw [sum_insert he,hs.2.1,add_comm];rfl
        rw [sum_insert he,hs.2.2,add_comm];rfl
      rw [show r=s from if_neg hd,show charge (n+2) (w%1024)=0 from if_neg hd,
        zero_mul,add_zero,add_zero]
      exact ⟨fun p hp => (hs.1 p hp).trans (by omega),hs.2⟩
    obtain ⟨q,hsub,hq,hb,ht⟩ := ih (by omega) hr h.2
    refine ⟨q,?_,?_,hb,ht⟩
    · apply Subset.trans _ hsub
      unfold r
      split
      · exact subset_insert _ _
      exact Subset.rfl
    intro p hp h₂ hn hm
    by_cases hh : p=n+2
    · apply hsub
      have hd : w%1024=0 := by
        rcases h.1 with h'|⟨h₁,h₃,h₄⟩
        · exact h'
        have hu : (n+2).Prime := hh ▸ hp
        rcases (Nat.dvd_prime hu).mp (Nat.dvd_of_mod_eq_zero h₄) with h'|h' <;> omega
      rw [show r=insert (n+2) s from if_pos hd]
      exact mem_insert.mpr (Or.inl hh)
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact hq p hp h₂ (by omega) hm
end SignedReflection.Reciprocal.Micro
