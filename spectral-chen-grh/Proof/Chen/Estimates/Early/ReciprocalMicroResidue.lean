import Chen.Estimates.Early.ReciprocalMicroMask
import SpectralChen.Reflection.GlobalOrderedTest
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open SpectralChen.Intervals.Rows.Ordered
variable {N p q r s : ℕ}
def turn (N a : ℕ) := cls (N * a^11)

private def EquivClass (p : ℕ) : Prop :=
  ∀ x y z : Fin p, y.val ≠ 0 →
    ((x.val * (y.val^11 % p))%p = 0 ↔ x.val = 0) ∧
    (x.val ≠ (y.val*z.val)%p → (x.val * (y.val^11 % p))%p ≠ z.val)

private lemma equiv_aux (h : p=3 ∨ p=5 ∨ p=7) : EquivClass p := by
  rcases h with rfl|rfl|rfl <;> unfold EquivClass <;> decide +kernel

private lemma equiv_num (h : p=3 ∨ p=5 ∨ p=7) (hq : q.Prime) (hq' : 7 < q)
    (hr : r.Prime) (hr' : 7 < r) :
    (turn N (q*r)%p = 0 ↔ N%p = 0) ∧
    (N%p ≠ (q*r*s)%p → turn N (q*r)%p ≠ cls s%p) := by
  have hp : p.Prime := by rcases h with rfl|rfl|rfl <;> decide
  have hd : p ∣ 105 := by rcases h with rfl|rfl|rfl <;> decide
  have hb : (q*r)%p ≠ 0 := by
    intro hh
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hh) with h'|h'
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h'; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h'; omega
  have hux := equiv_aux h ⟨N%p,Nat.mod_lt _ hp.pos⟩ ⟨(q*r)%p,Nat.mod_lt _ hp.pos⟩
    ⟨s%p,Nat.mod_lt _ hp.pos⟩ hb
  rw [turn,cls,cls,Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,
    Nat.mul_mod N,Nat.pow_mod (q*r),Nat.mul_mod (q*r) s]
  exact hux

lemma turn_spec (N q r : ℕ) (hq : q.Prime) (hq' : 7 < q)
    (hr : r.Prime) (hr' : 7 < r) :
    score (turn N (q*r)) = score N ∧
      ∀ s, pass N (q*r*s) → pass (turn N (q*r)) (cls s) := by
  have h3 := fun s => equiv_num (N:=N) (s:=s) (p:=3) (by decide) hq hq' hr hr'
  have h5 := fun s => equiv_num (N:=N) (s:=s) (p:=5) (by decide) hq hq' hr hr'
  have h7 := fun s => equiv_num (N:=N) (s:=s) (p:=7) (by decide) hq hq' hr hr'
  refine ⟨by simp only [score,(h3 0).1,(h5 0).1,(h7 0).1], ?_⟩
  intro s hs
  simp only [pass,decide_eq_true_eq] at hs ⊢
  exact ⟨(h3 s).2 hs.1,(h5 s).2 hs.2.1,(h7 s).2 hs.2.2⟩

def test (N t : ℕ) : ℝ := if pass N t then 1 else 0
lemma target (c : Cell) (N : ℕ) : c.Target N 7 (test N) := by
  intro t ht hs _
  obtain ⟨hn,hp,_⟩ := SpectralChen.Intervals.Rows.mem_rows.mp ht
  have h7 : 7 < t := by exact_mod_cast hs
  have h : ∀ p, p.Prime → p ≤ 7 → N%p ≠ (N-t)%p := by
    intro p hpr hl he
    have hd := (Nat.modEq_iff_dvd' (Nat.sub_le N t)).mp (show N-t ≡ N [MOD p] from he.symm)
    rw [Nat.sub_sub_self hn.le] at hd
    have := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hd
    omega
  simp [test,pass,h 3 (by decide) (by decide),h 5 (by decide) (by decide),
    h 7 (by decide) (by decide)]
end SignedReflection.Reciprocal.Micro
