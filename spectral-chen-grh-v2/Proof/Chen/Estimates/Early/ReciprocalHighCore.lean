import Chen.Estimates.Early.ReciprocalHighActual
import Chen.Estimates.Early.ReciprocalHighRows
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Real SpectralChen.Intervals.Rows SignedReflection.Targets
open Ordered (Cell)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def highD (p : Ordered.Lower.Row) := 4*p.hi/25
def highY (p : Ordered.Lower.Row) := 4*p.iy-4
def highZ (p : Ordered.Lower.Row) := 4*p.iz
def highEnough (p : Ordered.Lower.Row) (D : ℕ) := decide
  (6*p.hi * upperPay (highZ p) (highY p) (highD p) D * 2^52 ≤ 64*400*E^4*highM p)

def highOK (p : Ordered.Lower.Row) : Bool :=
  let z := highZ p
  let y := highY p
  let d := highD p
  let b := d-z-2*y
  decide (152 ≤ z ∧ 256 ≤ y ∧ y+4 = 4*p.iy ∧ d*400 = 64*p.hi ∧
    d*400 ≤ 64*p.lo+3200 ∧ d ≤ 2*y+8+834 ∧ b<1024 ∧ 8 ≤ d ∧ p.hi ≤ 43*400 ∧
    vec 1 (upperR y) b * (1024*2^32) < R ∧
    vec 1 (upperQ z (d-2*y-8-z)) (d-2*y-8-z) * vec 1 (upperR y) b *
      vec 1 (upperFn y b) (b+1) < radix) &&
    highEnough p d && highEnough p (d-2) && highEnough p (d-4) && highEnough p (d-6)

theorem high_row (G : GRH) {p : Ordered.Lower.Row} {c : Ordered.Cell}
    (h : highOK p = true) (hm : Ordered.Micro.Matches c p)
    (N : ℕ) (hn : 0 < N) (ha : (p.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (p.hi:ℝ)/400) :
    c.L N (fun _ => 1) ≤ (N:ℝ)/6 * ((highM p:ℝ)/2^52) := by
  simp only [highOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hz,hy,hY,hD,hA,hq,hu,hl,hh,hcap,hsafe⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  have hD' : (highD p:ℝ)*400=64*p.hi := by exact_mod_cast hD
  have hA' : (highD p:ℝ)*400≤64*p.lo+3200 := by exact_mod_cast hA
  obtain ⟨hH,hb',hy',hz'⟩ := hm
  have hg : GridBox c (highZ p) (highY p) (highD p) 4 := by
    refine ⟨hz,hy,?_,?_,?_,?_,by omega,hq⟩
    · simp [hz',highZ];ring
    · rw [hy',hH]
      linarith [show (highY p:ℝ)+4 = 4*p.iy by exact_mod_cast hY]
    · rw [hb']; linarith
    · rw [hH];norm_num
  have hw : ∃ D, D ≤ highD p ∧ highEnough p D = true ∧ Window c N D 5 w43 := by
    have hwin : ∃ C T : ℕ, c.b ≤ C ∧ Prices C 5 T w43 := by
      refine ⟨43,31,?_,prices43⟩
      rw [hb'];push_cast
      linarith [show (p.hi:ℝ) ≤ 43*400 by exact_mod_cast hh]
    rcases le_total (highD p:ℝ) (64*log N+2) with h₀|h₀
    · exact ⟨_,le_rfl,h₁,by push_cast;linarith,by linarith,hwin⟩
    rcases le_total (highD p:ℝ) (64*log N+4) with h₀'|h₀'
    · refine ⟨highD p-2,by omega,h₂,?_,?_,hwin⟩ <;>
        rw [Nat.cast_sub (by omega : 2 ≤ highD p)] <;> push_cast <;> linarith
    rcases le_total (highD p:ℝ) (64*log N+6) with h₀''|h₀''
    · refine ⟨highD p-4,by omega,h₃,?_,?_,hwin⟩ <;>
        rw [Nat.cast_sub (by omega : 4 ≤ highD p)] <;> push_cast <;> linarith
    · refine ⟨highD p-6,by omega,h₄,?_,?_,hwin⟩ <;>
        rw [Nat.cast_sub (by omega : 6 ≤ highD p)] <;> push_cast <;> linarith
  obtain ⟨D,hD,hfit,hw⟩ := hw
  apply (upper_actual G hg hw hn hD hu hcap hsafe).trans
  have hcost : 6*p.hi * upperPay (highZ p) (highY p) (highD p) D * 2^52 ≤
      64*400*E^4*highM p := of_decide_eq_true hfit
  have he : 6*(p.hi:ℝ) * upperPay (highZ p) (highY p) (highD p) D * 2^52 ≤
      64*400*(E:ℝ)^4*highM p := by exact_mod_cast hcost
  rw [hb']
  have hE := E_pos
  field_simp
  linarith
end SignedReflection.Reciprocal.Micro
