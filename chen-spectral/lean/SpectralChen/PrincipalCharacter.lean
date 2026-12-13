import SpectralChen.SingleMeans
import SpectralChen.ConductorRatio
import SpectralChen.FixedLow

/-!
# The three conductor ranges of the signed minorant

The principal character has the product of the separate means. All other
coefficients retain their sign on the same modulus, including χ(-1).
-/

noncomputable section
namespace SpectralChen.Matrix
open Filter Wave Band LargeSieve
open scoped Topology Classical ComplexConjugate

variable {N : ℕ} [NeZero N]

def highChars (N : ℕ) [NeZero N] (δ : ℝ) : Finset (DirichletCharacter ℂ N) :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
    (N:ℝ)^(1-δ) < (χ.conductor:ℝ))

def signedMass (s : Finset (DirichletCharacter ℂ N)) :=
  (∑ χ ∈ s, (reflectedWaves N).signedKernel χ) / ((H N:ℂ) * N.totient)

theorem signedMass_univ :
    signedMass (Finset.univ : Finset (DirichletCharacter ℂ N)) =
      ((reflectedWaves N).net N (H N) : ℂ) :=
  (reflectedWaves N).signedKernel_sum (H N)

theorem partition (f : DirichletCharacter ℂ N → ℂ) {δ : ℝ} (hd : δ < 1) :
    (∑ χ, f χ) = f 1 + (∑ χ ∈ middleChars N δ, f χ) +
      ∑ χ ∈ highChars N δ, f χ := by
  have hx : (1:ℝ) ≤ (N:ℝ)^(1-δ) :=
    Real.one_le_rpow (by exact_mod_cast NeZero.one_le (n := N)) (by linarith)
  have hp : f 1 = ∑ χ : DirichletCharacter ℂ N, if χ = 1 then f χ else 0 := by simp
  rw [hp,middleChars,highChars,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases h : χ = 1
  · subst χ
    simp [DirichletCharacter.conductor_one,not_lt_of_ge hx]
  · have hr : 1 < χ.conductor := by
      have hn := χ.conductor_ne_zero
      have hh := mt χ.eq_one_iff_conductor_eq_one.mpr h
      omega
    rcases le_or_gt (χ.conductor:ℝ) ((N:ℝ)^(1-δ)) with hc | hc
    · simp [h,hr,hc,not_lt_of_ge hc]
    · simp [h,hc,not_le_of_gt hc]

omit [NeZero N] in
theorem tensor_congr (χ : DirichletCharacter ℂ N) {J D J' D' : ℕ → ℝ}
    (hJ : ∀ m ∈ center N, J m = J' m) (hD : ∀ m ∈ center N, D m = D' m) :
    signedTensor J D χ = signedTensor J' D' χ := by
  have h (A B : ℕ → ℝ) (h : ∀ m ∈ center N, A m = B m) :
      unitTransform (center N) A χ = unitTransform (center N) B χ := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [h m hm]
  rw [signedTensor,h _ _ hJ,h _ _ hD,signedTensor]

omit [NeZero N] in
theorem asBands (χ : DirichletCharacter ℂ N) :
    (reflectedWaves N).signedKernel χ =
      3/20 * signedTensor (AB.weight N) (primes N) χ -
       signedTensor (linearRow N) (UV.weight N) χ -
       signedTensor (squareRow N) (UU.weight N) χ -
      3/10 * signedTensor (AA.weight N) (highColumn N) χ := by
  rw [WaveData.signedKernel]
  rw [tensor_congr χ (D := primeWeight) (J' := AB.weight N) (D' := primes N)
        (fun m hm => (actual hm).1.symm) (fun _ _ => rfl),
      tensor_congr χ (J := (reflectedWaves N).G)
        (D := fun y => (reflectedWaves N).U y * (reflectedWaves N).V y) (J' := linearRow N) (D' := UV.weight N)
        (fun _ _ => rfl) (fun _ hm => (actual hm).2.1.symm),
      tensor_congr χ (J := (reflectedWaves N).G₂)
        (D := fun y => (reflectedWaves N).U y ^ 2) (J' := squareRow N) (D' := UU.weight N)
        (fun _ _ => rfl) (fun _ hm => (actual hm).2.2.1.symm),
      tensor_congr χ (J := fun m => (reflectedWaves N).A m ^ 2)
        (D := (reflectedWaves N).longColumn) (J' := AA.weight N) (D' := highColumn N)
        (fun _ hm => (actual hm).2.2.2.1.symm) (fun _ _ => rfl)]

omit [NeZero N] in
theorem unit_one (f : Sample) (hN : 1 < N) :
    unitTransform (center N) (f N) (1 : DirichletCharacter ℂ N) =
      ((volume N * mass f N : ℝ) : ℂ) := by
  rw [mass,mul_div_cancel₀ _ (volume_pos hN).ne',Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (mem_center.mp hm).2.2.2
  rw [MulChar.one_apply hu,map_one,mul_one]

omit [NeZero N] in
theorem tensor_one (f g : Sample) (hN : 1 < N) :
    signedTensor (f N) (g N) (1 : DirichletCharacter ℂ N) =
      ((volume N ^ 2 * (mass f N * mass g N) : ℝ) : ℂ) := by
  rw [signedTensor, MulChar.one_apply (by simp),unit_one f hN,unit_one g hN,
    Complex.conj_ofReal]
  push_cast
  ring

theorem fraction_identity (N : ℕ) (hN : 1 < N) :
    volume N ^ 2 / (H N * N.totient) = principalFraction N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  have hs := singularSeries_pos N
  unfold volume H scale principalFraction
  field_simp

omit [NeZero N] in
theorem principal_exact (hN : 1 < N) :
    signedMass ({1} : Finset (DirichletCharacter ℂ N)) =
      ((principalFraction N * independent N : ℝ) : ℂ) := by
  rw [signedMass,Finset.sum_singleton,asBands,
    tensor_one AB.weight primes hN,tensor_one linearRow UV.weight hN,
    tensor_one squareRow UU.weight hN,tensor_one AA.weight highColumn hN,
    ← fraction_identity N hN,independent]
  push_cast
  ring

theorem conductor_split {δ : ℝ} (hd : δ < 1) (hN : 1 < N) :
    signedMass (highChars N δ) =
      ((reflectedWaves N).net N (H N) : ℂ) -
        ((principalFraction N * independent N : ℝ) : ℂ) -
          signedMass (middleChars N δ) := by
  rw [← signedMass_univ,← principal_exact hN]
  unfold signedMass
  rw [partition _ hd,Finset.sum_singleton,add_div,add_div]
  ring

end SpectralChen.Matrix
