import SpectralChen.Clocks.GlobalLaneCharge
import SpectralChen.Reflection.GlobalOrderedMarked

/-! The exact initial segment of the prime marks, with the squared
marks on the same list. A shift is used only as an upper bound for
a logarithm. -/
noncomputable section
namespace SpectralChen.Lanes.Short
open SpectralChen.Resolvent.Finite (lower prec log_bound inverse_bound)
open SpectralChen.Intervals.Rows.Ordered.Grid (up tick)
open Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
def primes : List ℕ := (List.range 1097).filter fun q =>
  decide (3 ≤ q) && divisors.all (fun p => decide (1 < p ∧ p < q → ¬ p ∣ q))

def shifts : ℕ := 0xe000e0000000e00000000000000000000000000000000000e00000000000e000df000000000000000000df00df000000000000000000df0000000000df00df000000000000000000de00de0000000000de000000de0000000000000000000000dd0000000000dd00000000000000dd0000000000dd0000000000dd000000dc00000000000000000000000000dc0000000000dc0000000000dc000000db00000000000000db000000000000000000db00000000000000db000000da00000000000000000000000000000000000000da000000da00d9000000d900000000000000000000000000d9000000d900d9000000d800000000000000000000000000d8000000000000000000d800d7000000d700d7000000000000000000d700d70000000000000000000000d6000000000000000000d600000000000000000000000000d5000000d500000000000000d5000000d50000000000d400000000000000d4000000d40000000000d40000000000d300000000000000d3000000000000000000d300000000000000d2000000000000000000d200000000000000d10000000000d1000000d10000000000000000000000d000d00000000000d00000000000d0000000cf00cf000000000000000000cf0000000000000000000000ce00ce000000ce0000000000ce0000000000cd00cd0000000000cd0000000000cd000000000000000000cc0000000000cc00cc0000000000cb0000000000cb000000000000000000ca0000000000ca0000000000000000000000000000000000c900c90000000000000000000000c80000000000c8000000c700000000000000c7000000c700000000000000c60000000000000000000000c5000000c500c5000000c400000000000000c40000000000c3000000c30000000000c300c3000000000000000000c200c2000000000000000000c100000000000000c0000000c000000000000000bf0000000000bf000000bf0000000000be0000000000bd00000000000000bd0000000000bc000000bc00bc000000000000000000bb0000000000ba00000000000000000000000000b9000000b800b8000000b800000000000000000000000000b6000000000000000000b500b5000000b40000000000b400b40000000000b30000000000b20000000000b1000000000000000000b000b00000000000af000000ae00ae000000ae0000000000000000000000ac0000000000000000000000aa00aa000000a900a9000000000000000000a700a60000000000a50000000000a4000000a40000000000a20000000000a100a10000000000000000009e009e00000000009d0000009c000000000000000000000000009800000097009600000095009400000093000000000000009000000000008e0000008c00000000008a008900000087000000000084008300000000008000000000007c0000007900770000007400000000006e006c0000000000650000005f005b00000053004d0000003f00340024000000
def jump (q : ℕ) := (shifts >>> (8*q)) &&& 255

def light (b : ℕ) := primes.filter (fun p => b < p)
def fee (q : ℕ) (sq : Bool) := SpectralChen.Intervals.Rows.Ordered.Grid.up
  S (if sq then q*(q-1) else q-1)

def jumpBy (q : ℕ) (sq : Bool) := if sq then 2*jump q else jump q

def initialCost (b X k : ℕ) (sq : Bool) :=
  ((light b).map (fun q => fee q sq * (S+fetch X (k-jumpBy q sq)))).sum

def squareFee (j : ℕ) :=
  SpectralChen.Intervals.Rows.Ordered.Grid.up (tick 32 j * prec) (lower (j-1) 32)

def extraCost (X k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let j := 224+(n+1)
    extraCost X k n + squareFee j * (S+fetch X (k-2*j))

def markedCost (b X k y : ℕ) := initialCost b X k false + charge 32 X k 224 y
def squaredCost (b X k J : ℕ) := initialCost b X k true + extraCost X k (J-224)

theorem nodup : primes.Nodup := List.nodup_range.filter _
theorem complete : ∀ q : Fin 1097, 3 ≤ q.val → q.val.Prime → q.val ∈ primes := by
  intro q hq hp
  refine List.mem_filter.mpr ⟨List.mem_range.mpr q.isLt,
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hq,List.all_eq_true.mpr ?_⟩⟩
  intro a _
  apply decide_eq_true
  intro h hd
  exact (Nat.dvd_prime hp).mp hd |>.elim (ne_of_gt h.1) (ne_of_lt h.2)
set_option Elab.async false
theorem grades : ∀ q ∈ primes, 3 ≤ q ∧ jump q ≤ 224 ∧ q*prec ≤ lower (jump q) 32 ∧
    S ≤ fee q false * (q-1) ∧ S ≤ fee q true * (q*(q-1)) := by decide +kernel

theorem quantity : ∀ j : Fin 417, 225 ≤ j.val →
    tick 32 j.val * prec ≤ squareFee j.val * lower (j.val-1) 32 := by decide +kernel

theorem end_bound : exp 7 < 1097 := by
  have h := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 7
  rw [←exp_nat_mul] at h
  norm_num at h
  linarith

theorem present {q b : ℕ} (hq : q.Prime) (hb : 2 ≤ b) (hl : b < q) (hu : (q:ℝ) ≤ exp 7) :
    q ∈ light b := by
  have hq' : q < 1097 := by exact_mod_cast hu.trans_lt end_bound
  exact List.mem_filter.mpr ⟨complete ⟨q,hq'⟩ (by change 3 ≤ q;omega) hq,decide_eq_true hl⟩

theorem scale {q b : ℕ} (h : q ∈ light b) :
    log q ≤ (jump q:ℝ)/32 ∧ jump q ≤ 224 ∧
    1/((q:ℝ)-1) ≤ val (fee q false) ∧
    1/((q:ℝ)*(q-1)) ≤ val (fee q true) := by
  obtain ⟨ht,hu,hc,hf,hg⟩ := grades q (List.mem_filter.mp h).1
  have hq : (3:ℝ) ≤ q := by exact_mod_cast ht
  have hp : (0:ℝ) < q-1 := by linarith
  have hh := positive
  refine ⟨by simpa using log_bound (by omega : 0 < q) (by decide : 0 < 32) hc,hu,?_,?_⟩
  · rw [val,div_le_div_iff₀ hp hh,one_mul]
    exact_mod_cast (show (S:ℝ) ≤ ↑(fee q false) * (↑q-1) by
      have hx := Nat.cast_le (α:=ℝ) |>.mpr hf
      rwa [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hx)
  · rw [val,div_le_div_iff₀ (by positivity) hh,one_mul]
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    rwa [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hx

theorem square_fee {j : ℕ} (hj : 225 ≤ j) (hu : j ≤ 416) :
    val (tick 32 j) * exp (-(↑(j-1:ℕ)/32)) ≤ val (squareFee j) := by
  have he := inverse_bound (by decide : 0 < 32) (quantity ⟨j,by omega⟩ hj)
  rw [val,val,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by simpa using he) positive.le

#print axioms complete
#print axioms scale
#print axioms square_fee
end SpectralChen.Lanes.Short
