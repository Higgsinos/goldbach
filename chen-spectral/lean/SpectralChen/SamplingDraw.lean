import SpectralChen.SamplingMixture

/-!
# Ordered draws and their exact normalizing factors

In a state with preceding product d the internal law is proportional to
log p / p, the terminal law to one. Dividing by the logarithm of the
actual remaining product makes every finite identity exact.
-/

noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Shape Real
open scoped Classical

def nextPrime (N d : ℕ) (u : ℝ) := pick (options N d) bias u
def finalPrime (N d : ℕ) (u : ℝ) := pick (lastPrimes N d) (fun _ => 1) u
def budget (N d : ℕ) := accum N d (height N d)

def draws : ℕ → ℕ → ℕ → Stream → List ℕ
  | 0,N,d,r => [finalPrime N d (r 0)]
  | n+1,N,d,r =>
      let p := nextPrime N d (r 0)
      p :: draws n N (d*p) (rest r)

def score : ℕ → ℕ → ℕ → Stream → ℝ
  | 0,N,d,r => if finalPrime N d (r 0) = 0 then 0 else lastWeight N d
  | n+1,N,d,r =>
      let p := nextPrime N d (r 0)
      budget N d * score n N (d*p) (rest r) / log (draws (n+1) N d r).prod

def readout (n N d : ℕ) (F : ℕ → ℝ) (r : Stream) :=
  score n N d r * F (draws n N d r).prod

def shiftTest (p : ℕ) (F : ℕ → ℝ) (m : ℕ) := F (p*m) / log (↑(p*m : ℕ))

theorem readout_zero (N d : ℕ) (F : ℕ → ℝ) (r : Stream) :
    readout 0 N d F r =
      if finalPrime N d (r 0) = 0 then 0 else lastWeight N d * F (finalPrime N d (r 0)) := by
  simp only [readout,score,draws,List.prod_singleton,ite_mul,zero_mul]

theorem readout_step (n N d : ℕ) (F : ℕ → ℝ) (r : Stream) :
    readout (n+1) N d F r =
      budget N d * readout n N (d*nextPrime N d (r 0))
        (shiftTest (nextPrime N d (r 0)) F) (rest r) := by
  simp only [readout,score,draws,List.prod_cons,shiftTest]
  ring

theorem readout_integrable (n N d : ℕ) (F : ℕ → ℝ) :
    Measurable (readout n N d F) ∧ Integrable (readout n N d F) (cube (n+1)) := by
  induction n generalizing d F with
  | zero =>
    let f (p : ℕ) (_ : Stream) := if p = 0 then 0 else lastWeight N d * F p
    have h := (positive_last N d).mixture 0 f (by simp [f])
      (fun _ => measurable_const) (fun _ _ => integrable_const _)
    have he : readout 0 N d F = fun r => f (finalPrime N d (r 0)) (rest r) :=
      funext (readout_zero N d F)
    rw [he]
    exact ⟨h.1,h.2.1⟩
  | succ n ih =>
    let f (p : ℕ) (r : Stream) := budget N d * readout n N (d*p) (shiftTest p F) r
    have h := (positive_bias N d).mixture (n+1) f (by simp [f,readout,shiftTest])
      (fun p => (ih (d*p) (shiftTest p F)).1.const_mul (budget N d)) (fun p _ => (ih (d*p) (shiftTest p F)).2.const_mul (budget N d))
    have he : readout (n+1) N d F = fun r => f (nextPrime N d (r 0)) (rest r) :=
      funext (readout_step n N d F)
    rw [he]
    exact ⟨h.1,h.2.1⟩

theorem draw_terminal (N d : ℕ) (F : ℕ → ℝ) :
    (∫ r, readout 0 N d F r ∂cube 1) =
      normFactor N d * ∑ p ∈ lastPrimes N d, F p := by
  let f (p : ℕ) (_ : Stream) := if p = 0 then 0 else lastWeight N d * F p
  have h := (positive_last N d).mixture 0 f (by simp [f])
    (fun _ => measurable_const) (fun _ _ => integrable_const _)
  have he : readout 0 N d F = fun r => f (finalPrime N d (r 0)) (rest r) :=
    funext (readout_zero N d F)
  rw [he]
  simp only [finalPrime]
  rw [h.2.2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≠ 0 := ((positive_last N d).index p hp).ne'
  have hc : ((lastPrimes N d).card:ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show (lastPrimes N d).Nonempty from ⟨p,hp⟩)).ne'
  simp only [f,ite_eq_right hp',cube,integral_dirac,Finset.sum_const,nsmul_eq_mul,
    mul_one,lastWeight,normFactor]
  field_simp

theorem draw_step (n N d : ℕ) (F : ℕ → ℝ) :
    (∫ r, readout (n+1) N d F r ∂cube (n+2)) =
      ∑ p ∈ options N d, bias p * ∫ r, readout n N (d*p) (shiftTest p F) r ∂cube (n+1) := by
  let f (p : ℕ) (r : Stream) := budget N d * readout n N (d*p) (shiftTest p F) r
  have h := (positive_bias N d).mixture (n+1) f (by simp [f,readout,shiftTest])
    (fun p => (readout_integrable n N (d*p) (shiftTest p F)).1.const_mul (budget N d))
    (fun p _ => (readout_integrable n N (d*p) (shiftTest p F)).2.const_mul (budget N d))
  have he : readout (n+1) N d F = fun r => f (nextPrime N d (r 0)) (rest r) :=
    funext (readout_step n N d F)
  rw [he]
  simp only [nextPrime]
  rw [h.2.2]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hb : 0 < ∑ q ∈ options N d, bias q := (positive_bias N d).total ⟨p,hp⟩
  change _ * (∫ r, budget N d * readout n N (d*p) (shiftTest p F) r ∂cube (n+1)) = _
  rw [integral_const_mul,← mul_assoc]
  change bias p / (∑ q ∈ options N d, bias q) * (∑ q ∈ options N d, bias q) * _ = _
  rw [div_mul_cancel₀ _ hb.ne']

end SpectralChen.Sampling
