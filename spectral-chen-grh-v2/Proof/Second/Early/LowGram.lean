import Second.Early.LowFrame
import Second.Frames.Gram

/-! Complete finite-group columns on the actual ordered prime triples.
The measured vector has the square-root row-density amplitude. Its
spectral projection is tested through the real Gram form, on the
entire sample and the genuine reflected-prime subsample. -/
namespace Second.Early
noncomputable section
open Finset Real Second.Rows Second.Rows.Reflection
open scoped Classical
open Second.Frames (synth gram energy trueMass trueRows reflectedPrime)

set_option maxHeartbeats 2000000

/-- A complex Fourier mode with its directed spectral coefficient.
Taking the real part gives a real column of the actual Gram frame. -/
def lowColumn (N : ℕ) (j : ZMod 105) (i : Triple) : ℝ :=
  ((105:ℂ)⁻¹ • (ZMod.stdAddChar (j*(SpectralChen.Intervals.Rows.Ordered.Cell.prod i:ZMod 105)) • mod105Coeffs N j)).re

def lowResponse (N : ℕ) (i : Triple) : ℝ :=
  synth univ (lowColumn N) (fun _=>1) i

def lowGram (f : Frame) (N : ℕ) : ℝ :=
  ∑ j : ZMod 105,∑ k : ZMod 105,gram (f.sample N) (f.density N) (lowColumn N) j k

theorem lowResponse_fourier (N : ℕ) (i : Triple) :
    lowResponse N i=mod105Synthesis N (SpectralChen.Intervals.Rows.Ordered.Cell.prod i) := by
  unfold lowResponse synth lowColumn mod105Synthesis
  rw [ZMod.invDFT_apply,smul_sum,Complex.re_sum]
  simp only [one_mul,Nat.cast_ofNat]

/-- The genuine sample has unit projection at every retained reflected
prime. This follows from the full cyclic Fourier sum. -/
theorem lowResponse_true (f : Frame) (N : ℕ) (i : Triple) (hi : i∈trueRows f N 7) :
    lowResponse N i=1 := by
  obtain ⟨_,hp,hu⟩ := mem_filter.mp hi
  let u := SpectralChen.Intervals.Rows.Ordered.Cell.prod i
  have huN : u≤N := by omega
  have hmod (p : ℕ) (hpr : p.Prime) (h7 : p≤7) : N%p≠u%p := by
    intro he
    have hd := (Nat.modEq_iff_dvd' huN).mp (show u ≡ N [MOD p] from he.symm)
    have hh := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hd
    omega
  rw [lowResponse_fourier,mod105Synthesis_eq]
  change SignedReflection.Reciprocal.Micro.test N u=1
  simp [SignedReflection.Reciprocal.Micro.test,SignedReflection.Reciprocal.Micro.pass,
    hmod 3 (by decide) (by decide),hmod 5 (by decide) (by decide),hmod 7 (by decide) (by decide)]

theorem lowGram_energy (f : Frame) (N : ℕ) :
    energy (f.sample N) (f.density N) (lowResponse N)=lowGram f N := by
  unfold lowResponse lowGram
  rw [Second.Frames.energy_synth]
  simp only [mul_one]

/-- The true physical mass is at most the energy of the measured
projection. The omitted rows add a nonnegative squared amplitude. -/
theorem low_true_mass_le_gram (f : Frame) (N : ℕ) :
    trueMass (trueRows f N 7) (f.density N)≤lowGram f N := by
  rw [←lowGram_energy]
  unfold trueMass energy
  calc
    _=∑ i∈trueRows f N 7,f.density N i*(lowResponse N i)^2 := by
      apply sum_congr rfl
      intro i hi
      rw [lowResponse_true f N i hi]
      ring
    _≤∑ i∈f.sample N,f.density N i*(lowResponse N i)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _=>mul_nonneg (f.density_nonneg N i) (sq_nonneg _))

theorem reflected_mass_true (f : Frame) (N : ℕ) :
    f.L N (reflectedPrime N 7)=trueMass (trueRows f N 7) (f.density N) := by
  unfold SpectralChen.Intervals.Rows.Ordered.Cell.L reflectedPrime trueMass trueRows
  rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> ring

/-- Evaluate the Gram through precisely the independent finite residue
integral. Fourier coefficients and row masses are not approximated
separately; the identity retains the full two-frequency sum. -/
theorem lowGram_integral (f : Frame) (N : ℕ) :
    lowGram f N=f.L N (SignedReflection.Reciprocal.Micro.test N) := by
  rw [←lowGram_energy]
  unfold energy SpectralChen.Intervals.Rows.Ordered.Cell.L
  apply sum_congr rfl
  intro i hi
  rw [lowResponse_fourier,mod105Synthesis_eq]
  unfold SignedReflection.Reciprocal.Micro.test
  split <;> ring

/-- The actual reflected charge, including its finite endpoint, is paid
by the complete measured spectral Gram. -/
theorem frame_F3_gram105 {N : ℕ} (c : Cell N) (f : Frame)
    (hZ : ∀ p : ℕ,p.Prime → c.Z<log p → f.Z<log p) (hY : f.Y=c.Y) (hb : f.b=c.b) :
    c.F₃≤(c.b*7+lowGram f N)/c.Bstar := by
  refine (F₃_frame_cutoff c f hZ hY hb 7).trans ?_
  apply div_le_div_of_nonneg_right _ c.positiveNorm.le
  rw [reflected_mass_true]
  exact add_le_add le_rfl (low_true_mass_le_gram f N)

end
end Second.Early

