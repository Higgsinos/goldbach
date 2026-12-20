import SpectralChen.Transfer.GlobalResolventMiddleRates

namespace SpectralChen.Resolvent.Finite.Middle
open Real Lanes
variable (z : OpeningGroup) {fast slow : ℕ}

def valid := decide (0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    12*(S*prec)^2 ≤ 100*(z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ z.seed true < lim ∧ z.seed false < lim)

theorem valid_spec (h : valid z = true) :
    0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    12*(S*prec)^2 ≤ 100*(z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ z.seed true < lim ∧ z.seed false < lim :=
  of_decide_eq_true h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_valid (i : ℕ) (hi : i < 7) : valid (groups i) = true := by
  interval_cases i <;> decide +kernel

theorem covers_range (h : valid z = true) (ht : Tables z.K z.n fast slow)
    (k : ℕ) (hk : k*(1/(z.K:ℝ)) ≤ z.H/2) : k < z.n := by
  have hm : (z.H:ℝ)*z.K < 2*z.n := by exact_mod_cast (valid_spec z h).2.2.2.2.1
  have hp := ht.pos
  rw [←div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)] at hk
  exact_mod_cast (show (k:ℝ) < z.n by linarith)



variable (ref : Bool) (x y : ℕ)
def pay (s : ℕ) : Rule :=
  if ref then RefPay z.H (z.H-2*s) z.m z.a z.b else PrimePay (z.H-2*s)

def checkPay (s : ℕ) (I : List ℕ) (A B : ℕ) : Bool :=
  let u := z.H-2*s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    decide (f*z.a ≤ A*d ∧ f*z.b ≤ B*d)
  else decide (S*6*100001*2^I.length*(25000*u+601*193) ≤ A*(100000*193000))

def checkPrice (I : List ℕ) (s : ℕ) :=
  let P := coeff z ref s I
  decide (P.1 < 2^98 ∧ P.2 < 2^98 ∧ I.prod*prec ≤ lower (z.gate I) z.K) &&
    checkPay z ref s I P.1 P.2

def check : List ℕ → Bool
  | [] => saves.all (checkPrice z ref [])
  | p::I =>
    check I && (replay z ref x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then saves.all (checkPrice z ref (p::I)) else true)

def verified :=
  check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening &&
    (initial z ref).check z.n && antiCheck z.n (initial z ref)

def certificate := checkTables z.K z.n && verified z true && verified z false

theorem pay_ok {I : List ℕ} {A B s : ℕ} (h : checkPay z ref s I A B = true) :
    pay z ref s I A B := by
  cases ref <;> simpa [checkPay,pay,PrimePay,RefPay,rest,apply_ite List.length] using h

theorem price_ok {I : List ℕ} {s : ℕ} (h : checkPrice z ref I s = true) :
    QuoteOk z.K (pay z ref s) I (z.gate I) (coeff z ref s I).1 (coeff z ref s I).2 := by
  simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,pay_ok z ref h.2,h.1.2.2⟩

variable {z ref} {cap : ℝ}
theorem tables (h : certificate z = true) :
    Tables z.K z.n (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) := by
  simp only [certificate,Bool.and_eq_true] at h
  exact tables_spec h.1.1

theorem head_ok (h : certificate z = true) (ref : Bool) :
    check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening = true ∧
    (initial z ref).check z.n = true ∧ antiCheck z.n (initial z ref) = true := by
  simp only [certificate,verified,Bool.and_eq_true] at h
  cases ref
  · exact ⟨h.2.1.1,h.2.1.2,h.2.2⟩
  · exact ⟨h.1.2.1.1,h.1.2.1.2,h.1.2.2⟩

theorem bounded (h : certificate z = true) (ref : Bool) :
    (initial z ref).bounded z.n :=
  Pair.check_spec (head_ok h ref).2.1

theorem antitone (h : certificate z = true) (ref : Bool) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref)) :=
  anti_spec hc (head_ok h ref).2.2

end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.all_valid
