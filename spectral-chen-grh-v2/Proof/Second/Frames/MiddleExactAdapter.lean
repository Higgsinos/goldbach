import Second.Frames.MiddleExactFinal
import Second.Frames.MiddleSource
import Second.Frames.MiddleVRead

/-! Exact-prefix reflected row with its verified T5, T9, principal mass
and true active normalization attached to the same arithmetic geometry. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.ExactMiddleRow
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows
open SignedReflection.Targets
open SignedReflection.Reciprocal.Window.Fast

def source (r : ExactMiddleRow) : MiddleSourceRow := ⟨r.lo,r.hi,r.iz,r.iy,r.oldmass,r.sigma,r.mass⟩

def sourceGood (r : ExactMiddleRow) : Prop := 5376≤ r.hi ∧ r.source.good ∧ middleVGood r.iz r.v=true
instance (r : ExactMiddleRow) : Decidable r.sourceGood := by unfold sourceGood; infer_instance

set_option maxHeartbeats 3000000 in
theorem reflected_row (G : GRH) (r : ExactMiddleRow) {rs : List PrefixTicket} (hp : ∀ t∈rs,t.valid)
    (hr : r.good rs.toArray) (hs : r.sourceGood) {N : ℕ} (hN : 0< N) (heven : 2∣N)
    (c : Second.Rows.Cell N) (ha : (r.lo:ℝ)/128≤ log N) (hb : log N≤(r.hi:ℝ)/128)
    (hZ : c.Z=(r.iz:ℝ)/128) (hY : c.Y=(r.iy:ℝ)/128) (hc : c.b=(r.hi:ℝ)/128)
    (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z)) :
    c.F₃≤(r.fee:ℝ)/middleScale+(if r.hi≤67*128 then Second.Early.inactiveMark N c.Z c.Y/2 else 0) := by
  have hhi : (5376:ℝ)≤ r.hi := by exact_mod_cast hs.1
  have hb0 : 25/12< c.b := by rw [hc];linarith
  let d : Cell := ⟨c.Z,c.Y,c.b,1/64,by norm_num,hb0,c.Z_le_M.trans c.M_le_Y⟩
  have hfit : Fits d r.hi r.iz r.iy := ⟨rfl,hc,hZ,hY⟩
  have hfit' : Fits d r.source.hi r.source.iz r.source.iy := hfit
  have hmass :=r.source.principal_and_short hs.2.1 G hN d hfit' (by simpa [d,hc] using hb)
  have hprim :=r.source.primitive_inputs hs.2.1 G d hfit'
  have hv :=middleV_read G hs.2.2
  have hV : (r.V0:ℝ)≤ V 1 d.z := by simpa [V0,d,Cell.z,hZ] using hv
  have hp' : (∀ m,d.T5 m (middleConstantsAt r.band).J (middleConstantsAt r.band).B) ∧
      (∀ N,SpectralChen.Intervals.Fourier.spacing (d.short N) d.Q≤(middleConstantsAt r.band).beta*exp (d.b-2*d.Y)) := by
    by_cases h56 : r.lo<56*128
    · simpa only [band,source,h56,if_pos] using hprim
    · by_cases h67 : r.lo<67*128
      · simpa only [band,source,h56,h67,if_neg,if_pos] using hprim
      · simpa only [band,source,h56,h67,if_neg] using hprim
  have hshort : SpectralChen.Intervals.Fourier.mass (d.short N)≤(r.S:ℝ) := by simpa [SpectralChen.Intervals.Fourier.mass,S,source] using hmass.2
  have hprincipal : d.L N (fun _=>1)≤(N:ℝ)/6*(r.M:ℝ) := by simpa [M,source] using hmass.1
  exact exact_reflected_row r hp hr hN heven c d rfl rfl rfl rfl
    (by simpa [d,Z] using hZ) (by simpa [d,Y] using hY) (by simpa [d,b] using hc)
    (by simpa [a] using ha) (by simpa [b] using hb) hB hV hp'.1 hprincipal hshort (hp'.2 N)

end
end Second.Frames.ExactMiddleRow



