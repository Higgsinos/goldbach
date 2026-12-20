import Second.Operators.PairTrace
import Second.Operators.Signals

/-! Relative traces on the actual factor-pair vectors. The radial
representative can be eliminated by equality before evaluating the signed
response, regardless of the sign of its low-frequency weight. -/
noncomputable section
namespace Second.Operators

open Finset Real Second.Rows Second.Frequencies
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def traceCVector (θ : ℝ) (ell : ℕ) (w : ι → ℝ) : ℝ :=
  cPlus θ*ell - 2*cPlus θ*relative 2 (√(deltaSq θ)) (star w)

def traceBVector (θ : ℝ) (ell : ℕ) (w : ι → ℝ) : ℝ :=
  cMinus θ*ell + cMinus θ*relative 1 (√(epsilonSq θ)) (star w)

/-- A singleton spectral mass can be read on its original star matrix. -/
theorem mode_readC_vector {m : ℕ} {Z M Y θ : ℝ} (r : ModeRow m Z M Y θ)
    (w : ι → ℝ) (hs : r.indices = {0}) (hw : r.DC = powerMass w)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    readC θ (ellC m Z M) r.indices r.freqSq = traceCVector θ (ellC m Z M) w := by
  have hx : r.freqSq 0 = powerMass w := by
    simpa [ModeRow.DC,pairMass,hs] using hw
  have hc := r.capC
  change deltaSq θ*r.DC ≤ 896/1000 at hc
  rw [hw] at hc
  have hp : deltaSq θ*powerMass w < (2:ℝ)^2 := hc.trans_lt (by norm_num)
  unfold readC traceCVector
  rw [hs,Finset.sum_singleton,hx,radial_read w (a:=2) (s:=deltaSq θ)
    (by norm_num) (parameter_bounds ht hu).2.2.1 hp]

theorem mode_readB_vector {m : ℕ} {Z M Y θ : ℝ} (r : ModeRow m Z M Y θ)
    (w : ι → ℝ) (hw : r.DB = powerMass w) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    readB θ (ellB m M Y) r.massB = traceBVector θ (ellB m M Y) w := by
  have hc := r.capB
  change epsilonSq θ*r.DB ≤ 55/10000 at hc
  rw [hw] at hc
  have hp : epsilonSq θ*powerMass w < (1:ℝ)^2 := hc.trans_lt (by norm_num)
  have he : r.massB = powerMass w := hw
  unfold readB traceBVector
  rw [he,radial_read w (a:=1) (s:=epsilonSq θ)
    (by norm_num) (parameter_bounds ht hu).2.2.2.1 hp]

/-- The high sample reads the skew couplings on its true factor pairs. -/
theorem highSample_readC_eq (N : ℕ) (Z M Y T θ : ℝ)
    (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (hsize : log N < 13*Z)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    let r := HighRows.mode N Z M Y T θ hZ hZT hTM hsize ht hu t
    readC θ (ellC (N-t) Z M) r.indices r.freqSq =
      traceCVector θ (ellC (N-t) Z M) (highVector N Z T (N-t)) := by
  intro r
  exact mode_readC_vector r _ rfl
    (highSample_DC_eq_squareMass N Z M Y T θ hZ hZT hTM hsize ht hu t) ht hu

theorem highSample_readB_eq (N : ℕ) (Z M Y T θ : ℝ)
    (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (hsize : log N < 13*Z)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    let r := HighRows.mode N Z M Y T θ hZ hZT hTM hsize ht hu t
    readB θ (ellB (N-t) M Y) r.massB =
      traceBVector θ (ellB (N-t) M Y) (fun _ : Fin 0 => 0) := by
  intro r
  apply mode_readB_vector r _ _ ht hu
  exact (highSample_DB_zero N Z M Y T θ hZ hZT hTM hsize ht hu t).trans
    (by simp [powerMass])

/-- Both residue windows give the matrix with the original cross-pair
coordinates of the completed sample. -/
theorem residueSample_readC_eq {N t : ℕ} {Z M Y θ : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    let r := residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t
    readC θ (ellC (N-t) Z M) r.indices r.freqSq =
      traceCVector θ (ellC (N-t) Z M) (residueVector (PC.filter fun q => q ∣ N-t)) := by
  intro r
  have hi : r.indices = {0} := by
    dsimp [r,residueRows]
    rw [dif_pos hrow]
    rfl
  exact mode_readC_vector r _ hi (residueSample_DC_eq_squareMass ht hu PC PB hPC hPB hdim hrow)
    ht (by linarith)

theorem residueSample_readB_eq {N t : ℕ} {Z M Y θ : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    let r := residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t
    readB θ (ellB (N-t) M Y) r.massB =
      traceBVector θ (ellB (N-t) M Y) (residueVector (PB.filter fun q => q ∣ N-t)) := by
  intro r
  exact mode_readB_vector r _ (residueSample_DB_eq_squareMass ht hu PC PB hPC hPB hdim hrow)
    ht (by linarith)

/-- The actual row trace is the relative matrix trace on its factor vector. -/
theorem highSample_EC_eq (N : ℕ) (Z M Y T θ : ℝ)
    (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (hsize : log N < 13*Z)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    (HighRows.mode N Z M Y T θ hZ hZT hTM hsize ht hu t).EC =
      traceCVector θ (ellC (N-t) Z M) (highVector N Z T (N-t)) :=
  highSample_readC_eq N Z M Y T θ hZ hZT hTM hsize ht hu t

/-- The high row assigns no B pairs, so the leaf set of that matrix is empty. -/
theorem highSample_EB_eq (N : ℕ) (Z M Y T θ : ℝ)
    (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (hsize : log N < 13*Z)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    (HighRows.mode N Z M Y T θ hZ hZT hTM hsize ht hu t).EB =
      traceBVector θ (ellB (N-t) M Y) (fun _ : Fin 0 => 0) :=
  highSample_readB_eq N Z M Y T θ hZ hZT hTM hsize ht hu t

theorem residueSample_EC_eq {N t : ℕ} {Z M Y θ : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    (residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t).EC =
      traceCVector θ (ellC (N-t) Z M) (residueVector (PC.filter fun q => q ∣ N-t)) :=
  residueSample_readC_eq ht hu PC PB hPC hPB hdim hrow

theorem residueSample_EB_eq {N t : ℕ} {Z M Y θ : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    (residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t).EB =
      traceBVector θ (ellB (N-t) M Y) (residueVector (PB.filter fun q => q ∣ N-t)) :=
  residueSample_readB_eq ht hu PC PB hPC hPB hdim hrow
/-- The high response is evaluated on the original factor coordinates.
No sign assumption is made on the low-frequency weight. -/
theorem highSample_response_read (N : ℕ) (Z M Y T θ h : ℝ)
    (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (hsize : log N < 13*Z)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    let r := HighRows.mode N Z M Y T θ hZ hZT hTM hsize ht hu t
    response h (K (N-t) Z) (readC θ (ellC (N-t) Z M) r.indices r.freqSq)
      (readB θ (ellB (N-t) M Y) r.massB) (squareTrace (N-t) θ Z M Y) =
    lowF (h*K (N-t) Z) - lowV (h*K (N-t) Z)*
      (traceCVector θ (ellC (N-t) Z M) (highVector N Z T (N-t)) +
        traceBVector θ (ellB (N-t) M Y) (fun _ : Fin 0 => 0) + squareTrace (N-t) θ Z M Y) := by
  dsimp only
  rw [highSample_readC_eq N Z M Y T θ hZ hZT hTM hsize ht hu t,
    highSample_readB_eq N Z M Y T θ hZ hZT hTM hsize ht hu t]
  rfl

/-- The residue response is likewise an equality prior to any sign test. -/
theorem residueSample_response_read {N t : ℕ} {Z M Y θ : ℝ} (h : ℝ)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    let r := residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t
    response h (K (N-t) Z) (readC θ (ellC (N-t) Z M) r.indices r.freqSq)
      (readB θ (ellB (N-t) M Y) r.massB) (squareTrace (N-t) θ Z M Y) =
    lowF (h*K (N-t) Z) - lowV (h*K (N-t) Z)*
      (traceCVector θ (ellC (N-t) Z M) (residueVector (PC.filter fun q => q ∣ N-t)) +
        traceBVector θ (ellB (N-t) M Y) (residueVector (PB.filter fun q => q ∣ N-t)) +
          squareTrace (N-t) θ Z M Y) := by
  dsimp only
  rw [residueSample_readC_eq ht hu PC PB hPC hPB hdim hrow,
    residueSample_readB_eq ht hu PC PB hPC hPB hdim hrow]
  rfl

/-- These are the response equalities for the actual ModeRow values. -/
theorem highSample_value_eq (N : ℕ) (Z M Y T θ h : ℝ)
    (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (hsize : log N < 13*Z)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    (HighRows.mode N Z M Y T θ hZ hZT hTM hsize ht hu t).value h =
    lowF (h*K (N-t) Z) - lowV (h*K (N-t) Z)*
      (traceCVector θ (ellC (N-t) Z M) (highVector N Z T (N-t)) +
        traceBVector θ (ellB (N-t) M Y) (fun _ : Fin 0 => 0) + squareTrace (N-t) θ Z M Y) :=
  highSample_response_read N Z M Y T θ h hZ hZT hTM hsize ht hu t

theorem residueSample_value_eq {N t : ℕ} {Z M Y θ : ℝ} (h : ℝ)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    (residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t).value h =
    lowF (h*K (N-t) Z) - lowV (h*K (N-t) Z)*
      (traceCVector θ (ellC (N-t) Z M) (residueVector (PC.filter fun q => q ∣ N-t)) +
        traceBVector θ (ellB (N-t) M Y) (residueVector (PB.filter fun q => q ∣ N-t)) +
          squareTrace (N-t) θ Z M Y) :=
  residueSample_response_read h ht hu PC PB hPC hPB hdim hrow

end Second.Operators
