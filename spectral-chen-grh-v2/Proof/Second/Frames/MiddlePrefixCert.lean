import Second.Frames.MiddlePrefix
import Second.Frames.MiddleLog

/-! Packed endpoint data for the directed prefix moments. Each interval
is checked independently against the actual integer summands. Adjacent
certified endpoints give exact positive prefix differences. -/
open scoped BigOperators Classical
open Finset
namespace Second.Frames

structure PrefixTicket where
  x : ℕ
  values : List ℕ
  deriving DecidableEq

def prefixTerm (t n : ℕ) : ℕ :=
  if t=0 then traceInt n else midMomentTerm (decide ((t-1)/3%2=1)) (decide ((t-1)/6=1)) ((t-1)%3) middleLog n

def prefixValue (t x : ℕ) : ℕ := ∑ n∈Icc 1 x,prefixTerm t n

def PrefixTicket.read (r : PrefixTicket) (t : ℕ) := r.values[t]?.getD 0

def PrefixTicket.valid (r : PrefixTicket) : Prop := ∀ t : Fin 13,r.read t=prefixValue t r.x

def PrefixTicket.step (a b : PrefixTicket) : Prop := a.x≤ b.x ∧ ∀ t : Fin 13,b.read t=a.read t+∑ n∈Ioc a.x b.x,prefixTerm t n
instance (a b : PrefixTicket) : Decidable (a.step b) := by unfold PrefixTicket.step; infer_instance

def PrefixTicket.zero : PrefixTicket := ⟨0,List.replicate 13 0⟩

theorem prefixValue_step (t : ℕ) {l r : ℕ} (h : l≤ r) :
    prefixValue t r=prefixValue t l+∑ n∈Ioc l r,prefixTerm t n := by
  unfold prefixValue
  have hsub : Icc 1 l⊆Icc 1 r := Icc_subset_Icc_right h
  have he : Icc 1 r\Icc 1 l=Ioc l r := by
    ext n
    simp only [mem_sdiff,mem_Icc,mem_Ioc]
    omega
  rw [←he,add_comm,sum_sdiff hsub]

theorem PrefixTicket.zero_valid : PrefixTicket.zero.valid := by
  intro t
  fin_cases t <;> simp [PrefixTicket.zero,PrefixTicket.read,prefixValue]

theorem PrefixTicket.step_valid {a b : PrefixTicket} (ha : a.valid) (h : a.step b) : b.valid := by
  intro t
  rw [h.2 t,ha t,prefixValue_step _ h.1]

def PrefixTicket.check (seed : PrefixTicket) : List PrefixTicket→Bool
  | [] => true
  | r::rs => decide (seed.step r) && check r rs

theorem PrefixTicket.checked_valid {seed : PrefixTicket} {rs : List PrefixTicket}
    (hseed : seed.valid) (h : check seed rs=true) : ∀ r∈rs,r.valid := by
  induction rs generalizing seed with
  | nil => simp
  | cons t rs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have ht:=step_valid hseed h.1
    intro r hr
    exact (List.mem_cons.mp hr).elim (fun he=>he.symm ▸ ht) (ih ht h.2 r)

theorem PrefixTicket.last_valid {seed : PrefixTicket} {rs : List PrefixTicket}
    (hseed : seed.valid) (h : check seed rs=true) : (rs.getLastD seed).valid := by
  by_cases h0 : rs=[]
  · simp [h0,hseed]
  have hh : rs.getLastD seed∈rs := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast h0,Option.getD_some]
    exact List.getLast_mem h0
  exact checked_valid hseed h _ hh

end Second.Frames

