import SpectralChen.Clocks.GlobalLaneTransfer

/-! Charges in units of 2^(-104). The endpoint mark and the ordinary
marks use the same signed profile. -/
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open Finset

def fetch (x i : ℕ) := (x >>> (width*i)) &&& (B-1)

def tally (K X k z : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 =>
    let j := z + (m+1)
    tally K X k z m + tick K j * (S + fetch X (k-j))

def charge (K X k z y : ℕ) :=
  tally K X k z (y-z) + extra K y * (S + fetch X (k-y))

def units (x : ℕ) := (x:ℝ) / (S:ℝ)^2

theorem fetch_lane (x i : ℕ) : fetch x i = lane x i := by
  rw [fetch,B,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rfl

theorem units_add (x y : ℕ) : units (x+y) = units x + units y := by
  rw [units,Nat.cast_add,add_div]
  rfl

theorem units_mul (m x : ℕ) : units (m*(S+x)) = val m * (1+val x) := by
  have hs := positive
  rw [units,Nat.cast_mul,Nat.cast_add]
  unfold val
  field_simp

theorem tally_cost (K X k z m : ℕ) :
    (∑ j ∈ Ioc z (z+m), val (tick K j)*(1+val (lane X (k-j)))) =
      units (tally K X k z m) := by
  induction m with
  | zero => simp [tally,units]
  | succ m ih =>
    rw [← Nat.add_assoc,sum_Ioc_succ_top (Nat.le_add_right z m),ih]
    simp only [tally,units_add,units_mul,fetch_lane,Nat.add_assoc]

theorem charge_cost (K X k z y : ℕ) (hz : z ≤ y) :
    (∑ j ∈ Ioc z y, val (tick K j)*(1+val (lane X (k-j)))) +
    val (extra K y)*(1+val (lane X (k-y))) = units (charge K X k z y) := by
  have hh := tally_cost K X k z (y-z)
  rw [Nat.add_sub_of_le hz] at hh
  rw [charge,units_add,units_mul,fetch_lane,hh]

/-- The final comparison uses no separately rounded partial costs. -/
def fitsBudget (D X A M Z K T : ℕ) :=
  decide (1000*(2*D*S+X)*(738*128*T) + 2*1001*743*M*Z*K*(S+A)
      ≤ 2*997*S^2*(738*128*T))

#print axioms charge_cost
end SpectralChen.Lanes
