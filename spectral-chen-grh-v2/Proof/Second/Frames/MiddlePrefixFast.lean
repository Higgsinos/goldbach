import Second.Frames.MiddlePrefixCert

/-! The verified prefix recurrence can skip every nonunit modulo 30.
These entries contribute zero to the mass and one to each rounded
positive-degree integer moment, so no factorization is required. -/
namespace Second.Frames
open Finset

def fastPrefixTerm (t n : ℕ) : ℕ :=
  if n.Coprime 30 then prefixTerm t n else if t=0 ∨ (t-1)%3=0 then 0 else 1

theorem fastPrefixTerm_eq (t n : ℕ) : fastPrefixTerm t n=prefixTerm t n := by
  unfold fastPrefixTerm
  by_cases h : n.Coprime 30
  · simp [h]
  · have hn : ¬eligibleInteger n := fun hn=>h hn.2.2
    rw [if_neg h]
    unfold prefixTerm traceInt midMomentTerm midIntWeight fullInt halfInt
    by_cases ht : t=0
    · simp [ht,hn]
    · rw [if_neg ht]
      simp only [ht,false_or]
      by_cases hi : (t-1)%3=0
      · simp [hi,hn]
      · simp [hi,hn]

def PrefixTicket.fastStep (a b : PrefixTicket) : Prop := a.x≤b.x ∧ ∀ t : Fin 13,b.read t=a.read t+∑ n∈Ioc a.x b.x,fastPrefixTerm t n
instance (a b : PrefixTicket) : Decidable (a.fastStep b) := by unfold PrefixTicket.fastStep; infer_instance

theorem PrefixTicket.fastStep_eq (a b : PrefixTicket) : a.fastStep b↔a.step b := by
  unfold PrefixTicket.fastStep PrefixTicket.step
  simp only [fastPrefixTerm_eq]

def PrefixTicket.fastCheck (seed : PrefixTicket) : List PrefixTicket→Bool
  | [] => true
  | r::rs=>decide (seed.fastStep r)&&fastCheck r rs

theorem PrefixTicket.fastCheck_eq (seed : PrefixTicket) (rs : List PrefixTicket) :
    seed.fastCheck rs=seed.check rs := by
  induction rs generalizing seed with
  | nil => rfl
  | cons r rs ih => simp [PrefixTicket.fastCheck,PrefixTicket.check,PrefixTicket.fastStep_eq,ih]

end Second.Frames
