/-! The short-prime sum is majorized on a geometric grid. At step i
the two factors bound exp(i/256) and exp(-i/128), respectively. -/
namespace SpectralChen.Intervals.Rows.Ordered.ShortGrid

def T : Nat := 1000000000000000

def step (a u : Nat) := (a*u+99999999)/100000000

def density (y i : Nat) :=
  if i+2048 ≤ y then 1004 else
  if i+1664 ≤ y then 1011 else
  if i+1152 ≤ y then 1040 else 1387

def fee (y z i a : Nat) :=
  let d := max z (y-i)
  ((a-T)*128+(d-1))/d

def run (y z u i a r h b : Nat) : Nat → Bool
  | 0 => decide (10*b ≤ u*T*T)
  | n+1 =>
    let a' := step a 100391389
    let r' := step r 99221794
    let h' := fee y z (i+1) a'
    decide (h ≤ h') &&
      run y z u (i+1) a' r' h' (b+(h'-h)*density y i*r) n

def valid (y z u : Nat) := run y z u 0 T T 0 0 2560 = true

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem upper08 : run 2608 800 598 0 T T 0 0 2560 = true := by decide +kernel
theorem upper08b : run 2912 800 523 0 T T 0 0 2560 = true := by decide +kernel
theorem upper08c : run 3296 800 449 0 T T 0 0 2560 = true := by decide +kernel
theorem upper08d : run 3680 800 399 0 T T 0 0 2560 = true := by decide +kernel
theorem upper07 : run 2320 624 698 0 T T 0 0 2560 = true := by decide +kernel
theorem upper06 : run 2096 624 809 0 T T 0 0 2560 = true := by decide +kernel

end SpectralChen.Intervals.Rows.Ordered.ShortGrid
