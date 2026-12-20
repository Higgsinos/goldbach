import SpectralChen.Transfer.GlobalResolventReceipt

/-! Integer replay of the first 29 odd prime coordinates. The log
approximations only propose shifts. All shifts are checked by inequalities
against the lower exponential. -/
namespace SpectralChen.Resolvent.Finite
open Lanes

structure OpeningGroup where
  lo : ℕ
  H : ℕ
  K : ℕ
  n : ℕ
  m : ℕ
  W : ℕ
  G : ℕ
  d : ℕ
  a : ℕ
  b : ℕ
  deriving Repr

def proposed (p : ℕ) : ℕ :=
  match p with
  | 3 => 1179625963
  | 5 => 1728120800
  | 7 => 2089405113
  | 11 => 2574720444
  | 13 => 2754093402
  | 17 => 3042139664
  | 19 => 3161567281
  | 23 => 3366711279
  | 29 => 3615606367
  | 31 => 3687215685
  | 37 => 3877193586
  | 41 => 3987417645
  | 43 => 4038557873
  | 47 => 4134064509
  | 53 => 4263068482
  | 59 => 4378222493
  | 61 => 4414017202
  | 67 => 4514754323
  | 71 => 4577017667
  | 73 => 4606845747
  | 79 => 4691658907
  | 83 => 4744693975
  | 89 => 4819636603
  | 97 => 4912058511
  | 101 => 4955447922
  | 103 => 4976502358
  | 107 => 5017411756
  | 109 => 5037296433
  | 113 => 5075994020
  | _ => 0

def proposedPrefix : ℕ → ℕ
  | 1 => 1179625963
  | 2 => 2907746763
  | 3 => 4997151876
  | 4 => 7571872320
  | 5 => 10325965721
  | 6 => 13368105385
  | 7 => 16529672665
  | _ => 0

def ceilQuot (x y : ℕ) := (x+(y-1))/y

namespace OpeningGroup
variable (z : OpeningGroup) (ref : Bool) (fast slow : ℕ)

def capInt := if ref then ceilQuot (1007*S) 1000 else ceilQuot (10005*S) 10000
def seed := (if ref then 13 else 2)*z.H*S
def pay : Rule := if ref then ProductPay z.H z.m z.a z.b else PrimePay z.H

def coeff (I : List ℕ) : ℕ × ℕ :=
  if ref then
    let f := 2^I.length * vDen I * 100001 * 3 * z.H * S * polynomial z.H
    let d := vNum I * 100000 * 2 * z.m * 400000
    (ceilQuot (f*z.a) d,ceilQuot (f*z.b) d)
  else (ceilQuot (S*6*100001*2^I.length*(25000*z.H+601*193)) (100000*193000),0)

def checkPay (I : List ℕ) (A B : ℕ) : Bool :=
  if ref then
    let f := 2^I.length * vDen I * 100001 * 3 * z.H * S * polynomial z.H
    let d := vNum I * 100000 * 2 * z.m * 400000
    decide (f*z.a ≤ A*d ∧ f*z.b ≤ B*d)
  else decide (S*6*100001*2^I.length*(25000*z.H+601*193) ≤ A*(100000*193000))

def shift (p : ℕ) := ceilQuot (z.K*proposed p) (2^30)
def gate (I : List ℕ) := ceilQuot (z.K*proposedPrefix I.length) (2^30)
def rate (p : ℕ) := ceilQuot S (p-2)

def checkRate (p : ℕ) := decide (3 ≤ p ∧ rate p ≤ S ∧ S ≤ (p-2)*rate p ∧
  p*prec ≤ lower (z.shift p) z.K)

def checkPrice (I : List ℕ) :=
  let P := z.coeff ref I
  decide (P.1 < 2^98 ∧ P.2 < 2^98 ∧ I.prod*prec ≤ lower (z.gate I) z.K) &&
    z.checkPay ref I P.1 P.2

def readjust (I : List ℕ) (X : Pair) :=
  let P := z.coeff ref I
  refresh z.n (z.gate I) P.1 P.2 fast slow X

def next (p : ℕ) (X : Pair) := move z.n (capInt ref) (rate p) (z.shift p) X

def replay : List ℕ → Pair × Bool
  | [] =>
    (z.readjust ref fast slow [] (Lanes.start z.n (capInt ref) (z.seed ref)),z.checkPrice ref [])
  | p::I =>
    let R := replay I
    let Y := z.next ref p R.1
    let ok := R.2 && R.1.check z.n && z.checkRate p
    if p ≤ 19 then
      (z.readjust ref fast slow (p::I) Y,ok && z.checkPrice ref (p::I))
    else (Y,ok)

def first := (z.replay ref fast slow opening).1
def check := (z.replay ref fast slow opening).2 && (z.first ref fast slow).check z.n

theorem pay_ok {I : List ℕ} {A B : ℕ} (h : z.checkPay ref I A B = true) : z.pay ref I A B := by
  cases ref <;> simpa [checkPay,pay,PrimePay,ProductPay] using h

theorem price_ok {I : List ℕ} (h : z.checkPrice ref I = true) :
    QuoteOk z.K (z.pay ref) I (z.gate I) (z.coeff ref I).1 (z.coeff ref I).2 := by
  simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,z.pay_ok ref h.2,h.1.2.2⟩

theorem rate_ok {p : ℕ} (h : z.checkRate p = true) :
    RateOk z.K p (z.shift p) (rate p) := by
  simp only [checkRate,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem replay_ok {I : List ℕ} (h : (z.replay ref fast slow I).2 = true) :
    Receipt z.K z.n (capInt ref) (z.seed ref) fast slow (z.pay ref) I
      (z.replay ref fast slow I).1 := by
  induction I with
  | nil =>
    simp only [replay] at h ⊢
    have e : z.gate [] = 0 := by simp [gate,proposedPrefix,ceilQuot]
    have ho := z.price_ok ref h
    rw [readjust,e]
    rw [e] at ho
    exact .nil ho
  | cons p I ih =>
    by_cases hp : p ≤ 19
    · simp only [replay,ite_eq_left hp,Bool.and_eq_true] at h ⊢
      exact .cons (ih h.1.1.1) h.1.1.2 (z.rate_ok h.1.2) (z.price_ok ref h.2)
    · simp only [replay,ite_eq_right hp,Bool.and_eq_true] at h ⊢
      exact .plain (ih h.1.1) h.1.2 (z.rate_ok h.2)

theorem check_ok (h : z.check ref fast slow = true) :
    Receipt z.K z.n (capInt ref) (z.seed ref) fast slow (z.pay ref) opening
      (z.first ref fast slow) ∧ (z.first ref fast slow).bounded z.n :=
  ⟨z.replay_ok ref fast slow (Bool.and_eq_true _ _ |>.mp h).1,
    Pair.check_spec (Bool.and_eq_true _ _ |>.mp h).2⟩

end OpeningGroup
end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.OpeningGroup.check_ok
