import Second.Frames.MiddlePrefixVector

/-! In the larger integer prefix, use the distinct prime factor list once
also for testing squarefreeness. The list products coincide exactly with
the finite-set products already read in the shared vector proof. -/
open scoped BigOperators Classical
open Finset
namespace Second.Frames

def termVectorFast (n : ℕ) : PrefixVector :=
  if n.Coprime 30 then
    let ps:=n.primeFactorsList
    if ps.Nodup then
      let den:=(ps.map (·-2)).prod
      let phi:=(ps.map (·-1)).prod
      let L:=middleLog n
      let w:=middleScale*phi/den+1
      let h:=middleScale^2*phi/(den*Nat.sqrt (middleScale^2*n))+1
      let a:=weightMoments w L
      let b:=weightMoments h L
      let c:=if 7∣n then zeroMoments++zeroMoments else a++b
      (middleScale/den)::(a++b++c)
    else 0::(zeroMoments++zeroMoments++zeroMoments++zeroMoments)
  else 0::(zeroMoments++zeroMoments++zeroMoments++zeroMoments)

theorem termVectorFast_eq (n : ℕ) : termVectorFast n=termVector n := by
  unfold termVectorFast termVector
  by_cases hc : n.Coprime 30
  · have hn : n≠0 := by intro h; subst n; norm_num at hc
    have he : eligibleInteger n↔n.primeFactorsList.Nodup := by
      unfold eligibleInteger
      rw [Nat.squarefree_iff_nodup_primeFactorsList hn]
      exact ⟨fun h=>h.2.1,fun h=>⟨Nat.pos_of_ne_zero hn,h,hc⟩⟩
    rw [if_pos hc,if_pos hc]
    by_cases h : n.primeFactorsList.Nodup
    · rw [if_pos h,if_pos (he.mpr h)]
      have hd : (∏ p∈n.primeFactors,(p-2))=(n.primeFactorsList.map (·-2)).prod := List.prod_toFinset _ h
      have hp : (∏ p∈n.primeFactors,(p-1))=(n.primeFactorsList.map (·-1)).prod := List.prod_toFinset _ h
      simp only [hd,hp]
    · rw [if_neg h,if_neg (mt he.mp h)]
  · rw [if_neg hc,if_neg hc]

def intervalVectorFast (l : ℕ) : ℕ→PrefixVector
  | 0=>PrefixVector.zero
  | n+1=>(intervalVectorFast l n).add (termVectorFast (l+n+1))

theorem intervalVectorFast_eq (l n : ℕ) : intervalVectorFast l n=intervalVector l n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [intervalVectorFast,intervalVector,ih,termVectorFast_eq]

def PrefixTicket.fastVectorStep (a b : PrefixTicket) : Prop :=
  a.x≤b.x ∧ a.values.length=13 ∧ b.values=PrefixVector.add a.values (intervalVectorFast a.x (b.x-a.x))
instance (a b : PrefixTicket) : Decidable (a.fastVectorStep b) := by unfold PrefixTicket.fastVectorStep;infer_instance

theorem PrefixTicket.fastVectorStep_eq (a b : PrefixTicket) : a.fastVectorStep b↔a.vectorStep b := by
  unfold PrefixTicket.fastVectorStep PrefixTicket.vectorStep
  rw [intervalVectorFast_eq]

def PrefixTicket.fastVectorCheck (seed : PrefixTicket) : List PrefixTicket→Bool
  | []=>true
  | r::rs=>decide (seed.fastVectorStep r)&&fastVectorCheck r rs

theorem PrefixTicket.fastVectorCheck_eq (seed : PrefixTicket) (rs : List PrefixTicket) :
    seed.fastVectorCheck rs=seed.vectorCheck rs := by
  induction rs generalizing seed with
  | nil=>rfl
  | cons r rs ih=>simp [PrefixTicket.fastVectorCheck,PrefixTicket.vectorCheck,PrefixTicket.fastVectorStep_eq,ih]

theorem PrefixTicket.fastVectorCheck_implies {seed : PrefixTicket} {rs : List PrefixTicket} (h : seed.fastVectorCheck rs=true) : seed.check rs=true := by
  rw [PrefixTicket.fastVectorCheck_eq] at h
  exact PrefixTicket.vectorCheck_implies h

end Second.Frames


