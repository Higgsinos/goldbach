import SpectralChen.Transfer.GlobalResolventLowerRates

namespace SpectralChen.Resolvent.Finite.Lower
open Real Lanes
variable (z : OpeningGroup) {fast slow : ℕ}

def valid := decide (0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    22*(S*prec)^2 ≤ 100*(z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ seed z true < lim ∧ seed z false < lim)

theorem valid_spec (h : valid z = true) :
    0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    22*(S*prec)^2 ≤ 100*(z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ seed z true < lim ∧ seed z false < lim :=
  of_decide_eq_true h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_valid (i : ℕ) (hi : i < 9) : valid (groups i) = true := by
  interval_cases i <;> decide +kernel

theorem covers_range (h : valid z = true) (ht : Tables z.K z.n fast slow)
    (k : ℕ) (hk : k*(1/(z.K:ℝ)) ≤ z.H/2) : k < z.n := by
  have hm : (z.H:ℝ)*z.K < 2*z.n := by exact_mod_cast (valid_spec z h).2.2.2.2.1
  have hp := ht.pos
  rw [←div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)] at hk
  exact_mod_cast (show (k:ℝ) < z.n by linarith)



variable (ref mark : Bool) (x y : ℕ)
def pay (s : ℕ) : Rule :=
  if ref then RefPay z.H (z.H-s) z.m z.a z.b else if mark then MarkPay (z.H-s) else PrimePay (z.H-s)

def checkPay (s : ℕ) (I : List ℕ) (A B : ℕ) : Bool :=
  let u := z.H-s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    decide (f*z.a ≤ A*d ∧ f*z.b ≤ B*d)
  else if mark then decide (2719^(floor8 I) ≤ 1000^(floor8 I) * I.prod^8 ∧
    S*6*100001*2^I.length*reduction u I ≤ A*(100000*8*193000))
  else decide (S*6*100001*2^I.length*(25000*u+601*193) ≤ A*(100000*193000))

def checkPrice (I : List ℕ) (s : ℕ) :=
  let P := coeff z ref mark s I
  decide (P.1 < 2^98 ∧ P.2 < 2^98 ∧ I.prod*prec ≤ lower (z.gate I) z.K) &&
    checkPay z ref mark s I P.1 P.2

def check : List ℕ → Bool
  | [] => saves.all (checkPrice z ref mark [])
  | p::I =>
    check I && (replay z ref mark x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then saves.all (checkPrice z ref mark (p::I)) else true)

def verified (r : ℕ) :=
  check z ref mark (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) (segment r) &&
    (initial z ref mark r).check z.n && antiCheck z.n (initial z ref mark r)

def certificate (r : ℕ) :=
  checkTables z.K z.n && verified z true false 29 &&
    verified z false true r && verified z false false r

theorem pay_ok {I : List ℕ} {A B s : ℕ} (h : checkPay z ref mark s I A B = true) :
    pay z ref mark s I A B := by
  cases ref <;> cases mark <;> simpa [checkPay,pay,MarkPay,PrimePay,RefPay,Middle.rest,apply_ite List.length] using h

theorem price_ok {I : List ℕ} {s : ℕ} (h : checkPrice z ref mark I s = true) :
    QuoteOk z.K (pay z ref mark s) I (z.gate I) (coeff z ref mark s I).1 (coeff z ref mark s I).2 := by
  simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,pay_ok z ref mark h.2,h.1.2.2⟩


variable {z} {r : ℕ} {cap : ℝ}

theorem tables (h : certificate z r = true) :
    Tables z.K z.n (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) := by
  simp only [certificate,Bool.and_eq_true] at h
  exact tables_spec h.1.1.1

theorem prime_ok (h : certificate z r = true) (mark : Bool) :
    verified z false mark r = true := by
  simp only [certificate,Bool.and_eq_true] at h
  cases mark
  · exact h.2
  · exact h.1.2

theorem ref_ok (h : certificate z r = true) : verified z true false 29 = true := by
  simp only [certificate,Bool.and_eq_true] at h
  exact h.1.1.2

variable {ref mark}
theorem head_ok (h : verified z ref mark r = true) :
    check z ref mark (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) (segment r) = true ∧
    (initial z ref mark r).check z.n = true ∧ antiCheck z.n (initial z ref mark r) = true := by
  simp only [verified,Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem bounded (h : verified z ref mark r = true) :
    (initial z ref mark r).bounded z.n :=
  Pair.check_spec (head_ok h).2.1

theorem antitone (h : verified z ref mark r = true) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref mark r)) :=
  anti_spec hc (head_ok h).2.2

theorem seed_val (z : OpeningGroup) (ref : Bool) :
    val (seed z ref) = (if ref then 17 else 2) * (z.H:ℝ) := by
  have hs := positive
  cases ref <;> simp [seed,val,hs.ne',mul_div_cancel_right₀]

theorem cap_le (ref : Bool) :
    (if ref then (1.01:ℝ) else 1.0005) ≤ val (capInt ref) := by
  cases ref <;> norm_num [val,capInt,ceilQuot,S]

end SpectralChen.Resolvent.Finite.Lower
#print axioms SpectralChen.Resolvent.Finite.Lower.all_valid
