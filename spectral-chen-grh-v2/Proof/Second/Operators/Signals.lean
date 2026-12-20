import Second.Rows.Assembly
import Second.Rows.ResidueRows

/-! Real vector coordinates of the two actual alternating signals.
The ordered high pairs include the zero diagonal, and division by
sqrt two counts each unoriented pair once. -/
noncomputable section
namespace Second.Operators

open Finset Real Second.Rows Second.Frequencies
open scoped Classical

def squareMass {ι : Type} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i ^ 2

def highFactors (N : ℕ) (Z T : ℝ) (n : ℕ) : Finset ℕ :=
  (trueWindow N Z T).filter fun p => p ∣ n

abbrev HighIndex (N : ℕ) (Z T : ℝ) (n : ℕ) :=
  ↥(highFactors N Z T n) × ↥(highFactors N Z T n)

def highVector (N : ℕ) (Z T : ℝ) (n : ℕ) : HighIndex N Z T n → ℝ := fun i =>
  if 0 < n then skew (rotation Z T i.1.val - rotation Z T i.2.val) / √(2:ℝ) else 0

theorem squareMass_highVector (N : ℕ) (Z T : ℝ) (n : ℕ) :
    squareMass (highVector N Z T n) = activeSignal N Z T n := by
  classical
  by_cases hn : 0 < n
  · unfold squareMass highVector activeSignal
    rw [if_pos hn,Fintype.sum_prod_type]
    simp only [if_pos hn,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    let S := highFactors N Z T n
    let f : ℕ → ℕ → ℝ := fun q r =>
      skew (rotation Z T q - rotation Z T r)^2 / 2
    change (∑ q : ↥S, ∑ r : ↥S, f q.val r.val) = _
    calc
      _ = ∑ q : ↥S, ∑ r ∈ S, f q.val r := by
        apply Finset.sum_congr rfl
        intro q _
        exact Finset.sum_coe_sort (s:=S) (f:=fun r => f q.val r)
      _ = ∑ q ∈ S, ∑ r ∈ S, f q r :=
        Finset.sum_coe_sort (s:=S) (f:=fun q => ∑ r ∈ S, f q r)
      _ = _ := by simp [f,S,signal,pairEnergy,highFactors,Finset.sum_div]
  · simp [squareMass,highVector,activeSignal,hn]

abbrev ResidueIndex (P : Finset ℕ) := ↥(residueOne P) × ↥(residueTwo P)

def residueVector (P : Finset ℕ) : ResidueIndex P → ℝ := fun _ => 1

theorem squareMass_residueVector (P : Finset ℕ) :
    squareMass (residueVector P) = crossMass P := by
  classical
  simp [squareMass,residueVector,crossMass,crossNat,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]

theorem highMode_DC_eq_squareMass {N n : ℕ} {Z T M θ : ℝ}
    (hn : n ≤ N) (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (Y : ℝ)
    (hsize : log N < 13*Z) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    (highMode hn hZ hZT hTM Y hsize ht hu).DC = squareMass (highVector N Z T n) := by
  rw [squareMass_highVector]
  exact highMode_DC hn hZ hZT hTM Y hsize ht hu

theorem highMode_DB_zero {N n : ℕ} {Z T M θ : ℝ}
    (hn : n ≤ N) (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (Y : ℝ)
    (hsize : log N < 13*Z) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    (highMode hn hZ hZT hTM Y hsize ht hu).DB = 0 := rfl

theorem residueMode_DC_eq_squareMass {m : ℕ} {Z M Y θ : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ bandC m Z M) (hPB : PB ⊆ bandB m M Y)
    (hdim : ellC m Z M + ellB m M Y ≤ 18) :
    (residueMode ht hu PC PB hPC hPB hdim).DC = squareMass (residueVector PC) := by
  rw [squareMass_residueVector]
  exact residueMode_C ht hu PC PB hPC hPB hdim

theorem residueMode_DB_eq_squareMass {m : ℕ} {Z M Y θ : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ bandC m Z M) (hPB : PB ⊆ bandB m M Y)
    (hdim : ellC m Z M + ellB m M Y ≤ 18) :
    (residueMode ht hu PC PB hPC hPB hdim).DB = squareMass (residueVector PB) := by
  rw [squareMass_residueVector]
  exact residueMode_B ht hu PC PB hPC hPB hdim

/-- On a completed high sample the vector is indexed by the factors of
N-t in the genuine harmonic window. -/
theorem highSample_DC_eq_squareMass (N : ℕ) (Z M Y T θ : ℝ)
    (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (hsize : log N < 13*Z)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    (HighRows.mode N Z M Y T θ hZ hZT hTM hsize ht hu t).DC =
      squareMass (highVector N Z T (N-t)) := by
  rw [squareMass_highVector]
  exact HighRows.mode_C N Z M Y T θ hZ hZT hTM hsize ht hu t

theorem highSample_DB_zero (N : ℕ) (Z M Y T θ : ℝ)
    (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hTM : T ≤ M) (hsize : log N < 13*Z)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    (HighRows.mode N Z M Y T θ hZ hZT hTM hsize ht hu t).DB = 0 :=
  HighRows.mode_B N Z M Y T θ hZ hZT hTM hsize ht hu t

/-- The residue vectors on a real sample contain only factors of its
completed integer, in the assigned C or B window. -/
theorem residueSample_DC_eq_squareMass {N t : ℕ} {Z M Y θ : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    (residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t).DC =
      squareMass (residueVector (PC.filter fun q => q ∣ N-t)) := by
  rw [squareMass_residueVector]
  exact residueRows_C ht hu PC PB hPC hPB hdim hrow

theorem residueSample_DB_eq_squareMass {N t : ℕ} {Z M Y θ : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    (residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t).DB =
      squareMass (residueVector (PB.filter fun q => q ∣ N-t)) := by
  rw [squareMass_residueVector]
  exact residueRows_B ht hu PC PB hPC hPB hdim hrow

end Second.Operators
