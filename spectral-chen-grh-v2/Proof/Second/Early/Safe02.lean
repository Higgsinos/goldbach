import Second.Early.Relative02
import Second.Early.Data02

/-! In the three-coordinate clock every accepted alternative has a
valid source. The terminal positive branch has a supported empty
prefix, so no large sentinel is needed. -/
namespace Second.Early
open Second.Flow

structure SafeReplayOps (α : Type) where
  cap : α
  source : ℕ → ℕ → ℕ → α
  sourceGate : ℕ → ℕ → Bool
  moveGate : ℕ → ℕ → Bool
  nextD : ℕ → ℕ → ℕ
  nextLog : ℕ → ℕ → ℕ
  choose : α → α → α
  move : ℕ → α → α → α

def safeReplayStep {α : Type} (o : SafeReplayOps α) (n : ℕ)
    (prev : ℕ → ℕ → Bool → α) (d dl : ℕ) (b : Bool) : α :=
  if b then
    let base := if o.sourceGate (n+1) d then o.choose o.cap (o.source (n+1) d dl) else o.cap
    if o.moveGate n d then o.choose base (o.move n (prev d dl true) (prev (o.nextD n d) (o.nextLog n dl) false)) else base
  else
    let y := if o.moveGate n d then prev (o.nextD n d) (o.nextLog n dl) true else o.cap
    let z := o.move n (prev d dl false) y
    if o.sourceGate (n+1) d then o.choose (o.source (n+1) d dl) z else z

def safeReplay {α : Type} (o : SafeReplayOps α) : ℕ → ℕ → ℕ → Bool → α
  | 0 => fun d dl b => if b then o.choose o.cap (o.source 0 d dl) else o.source 0 d dl
  | n+1 => safeReplayStep o n (safeReplay o n)

structure SafeReplayRules {α : Type} (o : SafeReplayOps α) (A : ℕ → Prop)
    (V : ℕ → ℕ → ℕ → Bool → α → Prop) : Prop where
  choose : ∀ n d dl b x y,V n d dl b x → V n d dl b y → V n d dl b (o.choose x y)
  cap : ∀ n d dl,V n d dl true o.cap
  zero : ∀ d dl b,A d → V 0 d dl b (o.source 0 d dl)
  source : ∀ n d dl b,o.sourceGate (n+1) d=true → V (n+1) d dl b (o.source (n+1) d dl)
  shift : ∀ n d,A d → o.moveGate n d=true → A (o.nextD n d)
  move : ∀ n d dl b x y,V n d dl b x → V n (o.nextD n d) (o.nextLog n dl) (!b) y → V (n+1) d dl b (o.move n x y)

theorem SafeReplayRules.step {α : Type} {o : SafeReplayOps α} {A : ℕ → Prop}
    {V : ℕ → ℕ → ℕ → Bool → α → Prop} (h : SafeReplayRules o A V)
    (n : ℕ) (prev : ℕ → ℕ → Bool → α)
    (hprev : ∀ d dl b,A d → V n d dl b (prev d dl b))
    (d dl : ℕ) (b : Bool) (hd : A d) : V (n+1) d dl b (safeReplayStep o n prev d dl b) := by
  cases b
  · let y := if o.moveGate n d then prev (o.nextD n d) (o.nextLog n dl) true else o.cap
    have hy : V n (o.nextD n d) (o.nextLog n dl) true y := by
      unfold y
      split
      · rename_i hh
        exact hprev _ _ true (h.shift n d hd hh)
      · exact h.cap _ _ _
    let z := o.move n (prev d dl false) y
    have hm : V (n+1) d dl false z := h.move n d dl false _ _ (hprev d dl false hd) hy
    change V (n+1) d dl false (if o.sourceGate (n+1) d then o.choose (o.source (n+1) d dl) z else z)
    split
    · rename_i hh
      exact h.choose _ _ _ _ _ _ (h.source n d dl false hh) hm
    · exact hm
  · let base := if o.sourceGate (n+1) d then o.choose o.cap (o.source (n+1) d dl) else o.cap
    have hb : V (n+1) d dl true base := by
      unfold base
      split
      · rename_i hh
        exact h.choose _ _ _ _ _ _ (h.cap _ _ _) (h.source n d dl true hh)
      · exact h.cap _ _ _
    change V (n+1) d dl true (if o.moveGate n d then o.choose base (o.move n (prev d dl true) (prev (o.nextD n d) (o.nextLog n dl) false)) else base)
    split
    · rename_i hh
      exact h.choose _ _ _ _ _ _ hb (h.move n d dl true _ _ (hprev d dl true hd) (hprev _ _ false (h.shift n d hd hh)))
    · exact hb

theorem SafeReplayRules.sound {α : Type} {o : SafeReplayOps α} {A : ℕ → Prop}
    {V : ℕ → ℕ → ℕ → Bool → α → Prop} (h : SafeReplayRules o A V) :
    ∀ n d dl b,A d → V n d dl b (safeReplay o n d dl b) := by
  intro n
  induction n with
  | zero =>
    intro d dl b hd
    cases b
    · exact h.zero d dl false hd
    · exact h.choose 0 d dl true _ _ (h.cap _ _ _) (h.zero d dl true hd)
  | succ n ih => exact h.step n (safeReplay o n) ih

def safe02Ops (logs : Array ℕ) (R Q φ qlog : ℕ) : SafeReplayOps AffineNat where
  cap := Config.cap
  source := fun n d dl => source02 R Q φ qlog d dl n ((List.range n).foldl (fun a i => a+logs[i]?.getD 0) 0)
  sourceGate := fun n d => decide (d*Q*(prefixes02[n]?.getD 0) ≤ R)
  moveGate := fun n d => decide (d*Q*(odds02[n]?.getD 0) ≤ R)
  nextD := fun n d => d*(odds02[n]?.getD 0)
  nextLog := fun n dl => dl+logs[n]?.getD 0
  choose := AffineNat.choose
  move := fun n x y => x.move y (ceilNat (priceScale*flowDen) (flowNum*((odds02[n]?.getD 0)-2)))
    (ceilNat (priceScale*(flowDen+flowNum*((odds02[n]?.getD 0)-2))) (flowDen*(odds02[n]?.getD 0)))

def safe02Piece (logs : Array ℕ) (R Q φ qlog : ℕ) := safeReplay (safe02Ops logs R Q φ qlog)

def safe02Price (logs : Array ℕ) (R Q φ qlog : ℕ) (reverse : Bool) : ℕ :=
  (safe02Piece logs R Q φ qlog 3 1 0 reverse).total

structure Safe02Rules (logs : Array ℕ) (R Q φ qlog : ℕ)
    (V : ℕ → ℕ → ℕ → Bool → AffineNat → Prop) : Prop where
  choose : ∀ n d dl b P P',V n d dl b P → V n d dl b P' → V n d dl b (P.choose P')
  cap : ∀ n d dl,V n d dl true Config.cap
  zero : ∀ d dl b,d*Q ≤ R → V 0 d dl b (source02 R Q φ qlog d dl 0 0)
  source : ∀ n d dl b,d*Q*(prefixes02[n+1]?.getD 0) ≤ R → 
    V (n+1) d dl b (source02 R Q φ qlog d dl (n+1)
      ((List.range (n+1)).foldl (fun a i => a+logs[i]?.getD 0) 0))
  move : ∀ n d dl b P P', V n d dl b P → 
    V n (d*(odds02[n]?.getD 0)) (dl+logs[n]?.getD 0) (!b) P' → 
    V (n+1) d dl b (P.move P'
      (ceilNat (priceScale*flowDen) (flowNum*((odds02[n]?.getD 0)-2)))
      (ceilNat (priceScale*(flowDen+flowNum*((odds02[n]?.getD 0)-2))) (flowDen*(odds02[n]?.getD 0))))

/-- Every accepted price is supported by a valid source or a genuine singleton move. -/
theorem Safe02Rules.sound {logs : Array ℕ} {R Q φ qlog : ℕ}
    {V : ℕ → ℕ → ℕ → Bool → AffineNat → Prop} (h : Safe02Rules logs R Q φ qlog V) :
    ∀ n d dl b,d*Q ≤ R → V n d dl b (safe02Piece logs R Q φ qlog n d dl b) := by
  have hr : SafeReplayRules (safe02Ops logs R Q φ qlog) (fun d => d*Q ≤ R) V := by
    constructor
    · exact h.choose
    · exact h.cap
    · exact h.zero
    · intro n d dl b hg
      exact h.source n d dl b (of_decide_eq_true hg)
    · intro n d hd hg
      change d*(odds02[n]?.getD 0)*Q ≤ R
      rw [mul_right_comm]
      exact of_decide_eq_true hg
    · exact h.move
  exact hr.sound
/-- Directed arithmetic comparison using the actual supported alternatives. -/
def directSafeCost02 (logs : Array ℕ) (row : Row02) (primes : List (ℕ×ℕ)) : ℕ × ℕ :=
  let b := row.left+1
  let B := scale02
  let total := primes.foldl (fun acc p =>
    let (q,ql) := p
    let one := if q ≤ row.y then ceilNat (B*(priceScale+safe02Price logs row.root q (q-1) ql false))
      (priceScale*(q-1)) else 0
    let sq := ceilNat (B*b) (20*q*(q-1))
    let sq := if q*q ≤ row.root then min sq
      (ceilNat (B*(priceScale+safe02Price logs row.root (q*q) (q*(q-1)) (2*ql) false))
        (priceScale*q*(q-1))) else sq
    acc+one+sq*(if q>row.y then 2 else 1)) 0
  let loss := ceilNat (B*safe02Price logs row.root 1 1 0 true) priceScale
  let cost := loss+ceilNat (3*(3*row.baseCount+55)*b*B) (10*row.root*row.root)+row.reflection+
    (if row.endRoot>1500 then ceilNat (B*b) 30000 else 0)
  (cost,total)

def checkSafeRow02 (logs : Array ℕ) (row : Row02) (primes : List (ℕ×ℕ)) : Bool :=
  let (cost,total) := directSafeCost02 logs row primes
  decide (10000*(2*cost+total)+23*2*scale02 < 10000*2*scale02)
end Second.Early
