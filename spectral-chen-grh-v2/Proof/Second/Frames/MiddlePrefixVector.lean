import Second.Frames.MiddlePrefixFast

/-! Shared integer computation of the thirteen positive prefix
coordinates. Each factorization, logarithm and square root is evaluated
once for the complete vector, including both omission cases. -/
open scoped BigOperators Classical
open Finset
namespace Second.Frames

abbrev PrefixVector := List ℕ

def PrefixVector.get (v : PrefixVector) (i : ℕ) := v[i]?.getD 0

def PrefixVector.zero : PrefixVector := List.replicate 13 0

def PrefixVector.add (a b : PrefixVector) : PrefixVector := List.zipWith (·+·) a b

def weightMoments (w L : ℕ) : List ℕ := [w,w*L/middleScale+1,w*L^2/middleScale^2+1]

def zeroMoments : List ℕ := [0,1,1]

def termVector (n : ℕ) : PrefixVector :=
  if n.Coprime 30 then
    if eligibleInteger n then
      let P:=n.primeFactors
      let den:=∏ p∈P,(p-2)
      let phi:=∏ p∈P,(p-1)
      let L:=middleLog n
      let w:=middleScale*phi/den+1
      let h:=middleScale^2*phi/(den*Nat.sqrt (middleScale^2*n))+1
      let a:=weightMoments w L
      let b:=weightMoments h L
      let c:= if 7∣n then zeroMoments++zeroMoments else a++b
      (middleScale/den)::(a++b++c)
    else 0::(zeroMoments++zeroMoments++zeroMoments++zeroMoments)
  else 0::(zeroMoments++zeroMoments++zeroMoments++zeroMoments)

theorem termVector_length (n : ℕ) : (termVector n).length=13 := by
  unfold termVector
  split_ifs <;> simp [weightMoments,zeroMoments]

theorem termVector_read (n : ℕ) (t : Fin 13) : (termVector n).get t=prefixTerm t n := by
  unfold termVector
  by_cases h : eligibleInteger n
  · have hc:=h.2.2
    have hphi : (∏ p∈n.primeFactors,(p-1))=n.totient := by
      have he : (∏ p∈n.primeFactors,(p-1))=∏ p∈n.primeFactors,p.totient := prod_congr rfl (fun p hp=>(Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)).symm)
      rw [he]
      rw [←card_level (fun p hp=>Nat.prime_of_mem_primeFactors hp)]
      unfold level
      rw [Nat.prod_primeFactors_of_squarefree h.2.1]
    rw [if_pos hc,if_pos h]
    by_cases h7:7∣n <;> simp only [h7,ite_true,ite_false]
    all_goals fin_cases t <;> simp [PrefixVector.get,weightMoments,zeroMoments,prefixTerm,traceInt,midMomentTerm,midIntWeight,fullInt,halfInt,colDen,hphi,h,h7,pow_add,add_assoc]
  · by_cases hc:n.Coprime 30 <;> simp only [hc,h,ite_false,ite_true]
    all_goals fin_cases t <;> simp [PrefixVector.get,zeroMoments,prefixTerm,traceInt,midMomentTerm,midIntWeight,fullInt,halfInt,h]

theorem PrefixVector.add_length {a b : PrefixVector} (ha : a.length=13) (hb : b.length=13) : (a.add b).length=13 := by
  simp [PrefixVector.add,ha,hb]

theorem PrefixVector.add_read {a b : PrefixVector} (ha : a.length=13) (hb : b.length=13) (i : Fin 13) :
    (a.add b).get i=a.get i+b.get i := by
  have hi0 : (i:ℕ)<a.length := by rw [ha]; exact i.isLt
  have hi1 : (i:ℕ)<b.length := by rw [hb]; exact i.isLt
  have hi2 : (i:ℕ)<(a.add b).length := by rw [PrefixVector.add_length ha hb];exact i.isLt
  unfold PrefixVector.get
  change (List.zipWith (·+·) a b)[(i:ℕ)]?.getD 0=_
  change (i:ℕ)<(List.zipWith (·+·) a b).length at hi2
  rw [List.getElem?_eq_getElem hi0,List.getElem?_eq_getElem hi1,List.getElem?_eq_getElem hi2]
  simp [List.getElem_zipWith]

def intervalVector (l : ℕ) : ℕ→PrefixVector
  | 0=>PrefixVector.zero
  | n+1=>(intervalVector l n).add (termVector (l+n+1))

theorem intervalVector_length (l n : ℕ) : (intervalVector l n).length=13 := by
  induction n with
  | zero => simp [intervalVector,PrefixVector.zero]
  | succ n ih => exact PrefixVector.add_length ih (termVector_length _)

theorem intervalVector_read (l n : ℕ) (t : Fin 13) :
    (intervalVector l n).get t=∑ i∈Ioc l (l+n),prefixTerm t i := by
  induction n with
  | zero => fin_cases t <;> simp [intervalVector,PrefixVector.zero,PrefixVector.get]
  | succ n ih =>
    rw [intervalVector,PrefixVector.add_read (intervalVector_length l n) (termVector_length _) t,ih,termVector_read]
    have he : Ioc l (l+(n+1))=insert (l+n+1) (Ioc l (l+n)) := by ext i; simp only [mem_Ioc,mem_insert];omega
    rw [he,sum_insert (by simp),add_comm]

def PrefixTicket.vectorStep (a b : PrefixTicket) : Prop :=
  a.x≤b.x ∧ a.values.length=13 ∧ b.values=PrefixVector.add a.values (intervalVector a.x (b.x-a.x))
instance (a b : PrefixTicket) : Decidable (a.vectorStep b) := by unfold PrefixTicket.vectorStep;infer_instance

theorem PrefixTicket.vectorStep_implies {a b : PrefixTicket} (h : a.vectorStep b) : a.step b := by
  obtain ⟨hab,hl,he⟩:=h
  refine ⟨hab,?_⟩
  intro t
  unfold PrefixTicket.read
  change PrefixVector.get b.values t=PrefixVector.get a.values t+∑ n∈Ioc a.x b.x,prefixTerm t n
  rw [he,PrefixVector.add_read hl (intervalVector_length _ _) t,intervalVector_read,Nat.add_sub_of_le hab]

def PrefixTicket.vectorCheck (seed : PrefixTicket) : List PrefixTicket→Bool
  | []=>true
  | r::rs=>decide (seed.vectorStep r)&&vectorCheck r rs

theorem PrefixTicket.vectorCheck_implies {seed : PrefixTicket} {rs : List PrefixTicket} (h : seed.vectorCheck rs=true) : seed.check rs=true := by
  induction rs generalizing seed with
  | nil => rfl
  | cons a as ih =>
    simp only [PrefixTicket.vectorCheck,PrefixTicket.check,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨PrefixTicket.vectorStep_implies h.1,ih h.2⟩

end Second.Frames


