import SpectralChen.Clocks.GlobalLaneTransfer
import SpectralChen.Transfer.GlobalResolventLowerCheck

/-! First-prime and triple readings on the lower logarithmic grids. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.Clock (P)
open SignedReflection.Targets
open Real

def accept (z : OpeningGroup) (ref mark : Bool) (k m r : ℕ) :=
  validStream z.n (Lower.capInt ref) m z.K (initial z ref mark k) (lengthTo z.K r)

def terminal (z : OpeningGroup) (ref mark : Bool) (k m r : ℕ) :=
  finish z.n (Lower.capInt ref) m z.K (initial z ref mark k) r

def ceiling (ref : Bool) : ℝ := if ref then 1.01 else 1.0005

def result (z : OpeningGroup) (ref mark : Bool) (k m r : ℕ) :=
  view z.n (ceiling ref) (terminal z ref mark k m r)

variable {z : OpeningGroup} {ref mark : Bool} {r R m k q : ℕ} {Z t s : ℝ} {D : Sample}

theorem initial_bound (hi : certificate z q = true) (hZ : 4.875 ≤ Z)
    (he : Z = (r:ℝ)/z.K) : firstBin z.K ≤ r := by
  have h := (Lower.tables hi).pos
  have hk : (0:ℝ) < z.K := by positivity
  have hz : (153:ℝ)/32 ≤ (r:ℝ)/z.K := by linarith
  rw [div_le_div_iff₀ (by norm_num) hk] at hz
  have hh : z.K*153 ≤ r*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
  unfold firstBin
  exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])

theorem transfer (G : GRH) (hvalid : valid z = true) (hi : certificate z q = true)
    (hh₀ : verified z ref mark k = true) (hh : z.K ∣ 32) (hZ : 4.875 ≤ Z) (he : Z = (r:ℝ)/z.K)
    (ht : t ≤ z.H/2) (hv : accept z ref mark k m R = true) (hle : r ≤ R)
    (hp : pays (extra z.K r) = true) (hs : 0 < s)
    (h0 : Covers D s t (1/z.K) (outerList Z) opening (view z.n (ceiling ref) (initial z ref mark k)))
    (hc : Cap D s (ceiling ref) (P Z ++ seven)) :
    Covers D s t (1/z.K) [] (P Z ++ seven) (result z ref mark k m r) := by
  have hT := Lower.tables hi
  have hK := hT.pos
  have hR := initial_bound hi hZ he
  have hmax := Lower.covers_range z hvalid hT
  have hce : Lower.capInt ref < lim := by cases ref <;> decide
  have hL : 0 ≤ ceiling ref := by cases ref <;> norm_num [ceiling]
  have hl : lengthTo z.K r ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (Lower.cap_le ref) hmax hR hv hl hp
  have hodd : ∀ p ∈ P Z ++ seven, 3 ≤ p := fun _ h =>
    ((Intervals.Rows.Ordered.Grid.mem_P_base hZ).mp h).2.1
  have h' := Covers.guarded (J:=[]) (B:=outerList Z) h0 hs (Lanes.split_base hZ)
    hodd hc (view_valid _ hL _) (Lower.antitone hh₀ hL)
    (fun p _ => shift_time hK p) (shift_sorted_base hZ _) hguard
    (transport_mass_base G hh hK hZ he hR) (by positivity) ht
  rw [← Lanes.split_base hZ] at h'
  exact h'

#print axioms transfer
end SpectralChen.Resolvent.Finite.Lower
