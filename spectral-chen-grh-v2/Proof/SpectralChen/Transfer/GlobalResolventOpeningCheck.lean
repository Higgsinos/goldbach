import SpectralChen.Clocks.GlobalLaneTables
import SpectralChen.Transfer.GlobalResolventGroups
import SpectralChen.Transfer.GlobalResolventAntitone

namespace SpectralChen.Resolvent.Finite.OpeningGroup
open Lanes

def initial (z : OpeningGroup) (ref : Bool) := z.first ref (fast z.K z.n) (slow z.K z.n)
def verified (z : OpeningGroup) (ref : Bool) :=
  z.check ref (fast z.K z.n) (slow z.K z.n) && antiCheck z.n (z.initial ref)
def both (z : OpeningGroup) := z.verified true && z.verified false

def certificate (z : OpeningGroup) := checkTables z.K z.n && z.both

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem cert0 : (s09Group 0).certificate = true := by decide +kernel
theorem cert1 : (s09Group 1).certificate = true := by decide +kernel
theorem cert2 : (s09Group 2).certificate = true := by decide +kernel
theorem cert3 : (s09Group 3).certificate = true := by decide +kernel
theorem cert4 : (s09Group 4).certificate = true := by decide +kernel
theorem cert5 : (s09Group 5).certificate = true := by decide +kernel
theorem cert6 : (s09Group 6).certificate = true := by decide +kernel
theorem cert7 : (s09Group 7).certificate = true := by decide +kernel
theorem cert8 : (s09Group 8).certificate = true := by decide +kernel
theorem cert9 : (s09Group 9).certificate = true := by decide +kernel

theorem all_checked (i : ℕ) (hi : i < 10) : (s09Group i).certificate = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9

variable {z : OpeningGroup} {ref : Bool} {cap : ℝ}

theorem tables (h : z.certificate = true) :
    Tables z.K z.n (fast z.K z.n) (slow z.K z.n) :=
  tables_spec (Bool.and_eq_true _ _ |>.mp h).1

theorem head_ok (h : z.certificate = true) (ref : Bool) :
    z.check ref (fast z.K z.n) (slow z.K z.n) = true ∧
    antiCheck z.n (z.initial ref) = true := by
  have ha := (Bool.and_eq_true _ _ |>.mp h).2
  have hb := Bool.and_eq_true _ _ |>.mp ha
  cases ref
  · exact (Bool.and_eq_true _ _ |>.mp hb.2)
  · exact (Bool.and_eq_true _ _ |>.mp hb.1)

theorem bounded (h : z.certificate = true) (ref : Bool) :
    (z.initial ref).bounded z.n :=
  (z.check_ok _ _ _ (head_ok h ref).1).2

theorem antitone (h : z.certificate = true) (ref : Bool) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (z.initial ref)) :=
  anti_spec hc (head_ok h ref).2

open Real SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_initial (hv : z.valid = true) (h : z.certificate = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ opening)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J opening
      (view z.n 1.0005 (z.initial false)) :=
  z.prime_cover hv (tables h) (head_ok h false).1 B G htime hr he hmin

theorem reflected_initial (hv : z.valid = true) (h : z.certificate = true)
    (hs : ReflectInput c N P C M)
    (r : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (z.initial true)) :=
  z.reflected_cover hv (tables h) (head_ok h true).1 hs r he

end SpectralChen.Resolvent.Finite.OpeningGroup
#print axioms SpectralChen.Resolvent.Finite.OpeningGroup.all_checked
#print axioms SpectralChen.Resolvent.Finite.OpeningGroup.prime_initial
#print axioms SpectralChen.Resolvent.Finite.OpeningGroup.reflected_initial
