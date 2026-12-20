import Second.Frames.AsymGram
import Second.Frames.UniformPhysical

/-! Bessel bounds for the true reflected primes in either ordered rectangle.
The endpoint may be charged separately by its genuine representation rows. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.AsymFrame
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

variable (f : AsymFrame)

def selected (N U : ℕ) : Finset Triple :=
  f.sample.filter fun i => (N-prod i).Prime ∧ U < N-prod i

def largeMass (N U : ℕ) : ℝ := ∑ i ∈ f.selected N U, f.density N i

theorem selected_mass {N K U : ℕ} (hN : 0 < N) (hK : 0 < K) (hKU : K ≤ U)
    {α : ℝ} (hα : 0 < α) :
    f.largeMass N U = α*((N:ℝ)/6) *
      trueMass (f.selected N U) (f.maskedWeight N K α) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold largeMass trueMass
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hh := (mem_filter.mp hi).2
  have hc : (N-prod i).Coprime K := by
    apply hh.1.coprime_iff_not_dvd.mpr
    intro h
    exact (Nat.not_le_of_gt hh.2) ((Nat.le_of_dvd hK h).trans hKU)
  rw [maskedWeight, ite_eq_left hc]
  field_simp [hN'.ne', hα.ne']

theorem mask_nonneg {N K : ℕ} {α : ℝ} (hf : f.nonnegative) (hα : 0 < α)
    {i : Triple} (hi : i ∈ f.sample) :
    0 ≤ f.maskedWeight N K α i := by
  unfold maskedWeight
  split_ifs
  · exact div_nonneg (f.density_nonneg N hf hi) (by positivity)
  · rfl

theorem loss_three_columns {N K U : ℕ} (hf : f.primes) {z : ℝ} (hz : 2 ≤ z)
    (hq : ∀ q ∈ f.short, z < q) (hr : ∀ r ∈ f.long₁, z < r)
    (hs : ∀ r ∈ f.long₂, z < r) (i : Triple) (hi : i ∈ f.sample) :
    (∑ d ∈ (labels K N U).filter (fun d => lost d (prod i)), (colH d)^2) ≤
      columnMass (labels K N U) colH * (3/(z-1)) := by
  obtain ⟨hq',hrs⟩ := mem_product.mp hi
  obtain ⟨hr',hs'⟩ := mem_product.mp hrs
  have hq3 : 3 ≤ i.1 := by have h : (2:ℝ) < i.1 := hz.trans_lt (hq _ hq'); exact_mod_cast h
  have hr3 : 3 ≤ i.2.1 := by have h : (2:ℝ) < i.2.1 := hz.trans_lt (hr _ hr'); exact_mod_cast h
  have hs3 : 3 ≤ i.2.2 := by have h : (2:ℝ) < i.2.2 := hz.trans_lt (hs _ hs'); exact_mod_cast h
  refine (loss_triple K N U i.1 i.2.1 i.2.2
    (hf.1 _ hq') (hf.2.1 _ hr') (hf.2.2 _ hs') hq3 hr3 hs3).trans ?_
  have Hq : 1/((i.1:ℝ)-1) ≤ 1/(z-1) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [hq _ hq'])
  have Hr : 1/((i.2.1:ℝ)-1) ≤ 1/(z-1) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [hr _ hr'])
  have Hs : 1/((i.2.2:ℝ)-1) ≤ 1/(z-1) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [hs _ hs'])
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [Hq,Hr,Hs,show 3/(z-1) = 3*(1/(z-1)) by ring]

theorem largeMass_uniform {N K U : ℕ} (hN : 0 < N) (hK : 0 < K) (hKU : K ≤ U)
    (hf : f.nonnegative) {α D ε : ℝ} (hα : 0 < α) (hD : 0 < D) (hε : ε < 1)
    (hrow : ∀ i ∈ f.sample, (∑ d ∈ (labels K N U).filter
      (fun d => lost d (prod i)), (colH d)^2) ≤ columnMass (labels K N U) colH * ε)
    (hgram : ∀ v : Finset ℕ → ℝ, Second.Frames.energy f.sample (f.maskedWeight N K α)
      (synth (labels K N U) (fun d i => column N d (prod i)) v) ≤
        D*(∑ d ∈ labels K N U, (v d)^2)) :
    f.largeMass N U ≤ α*((N:ℝ)/6)* (D/(columnMass (labels K N U) colH*(1-ε)^2)) := by
  rw [f.selected_mass hN hK hKU hα]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact physical_uniform_bound f.sample (f.selected N U) (f.maskedWeight N K α)
    prod N K U (filter_subset _ _) (fun i hi => f.mask_nonneg hf hα hi)
    (fun i hi => (mem_filter.mp hi).2) D ε hD hε (by omega)
    (fun i hi => hrow i (mem_filter.mp hi).1) hgram

theorem largeMass_diagonal {N K U : ℕ} (hN : 0 < N) (hK : 0 < K) (hKU : K ≤ U)
    (hf : f.nonnegative) {α M ε : ℝ} (hα : 0 < α) (hM : 0 < M)
    (E : Finset ℕ → ℝ) (hE : ∀ d ∈ labels K N U, 0 ≤ E d)
    (hrow : ∀ i ∈ f.sample, (∑ d ∈ (labels K N U).filter
      (fun d => lost d (prod i)), (colH d)^2) ≤ columnMass (labels K N U) colH * ε)
    (hden : 0 < 1-2*ε*(1+meanPrice (labels K N U) colH E/M))
    (hgram : ∀ v : Finset ℕ → ℝ, Second.Frames.energy f.sample (f.maskedWeight N K α)
      (synth (labels K N U) (fun d i => column N d (prod i)) v) ≤
        ∑ d ∈ labels K N U, (M+E d)*(v d)^2) :
    f.largeMass N U ≤ α*((N:ℝ)/6)*
      ((M+meanPrice (labels K N U) colH E)/
      (columnMass (labels K N U) colH *(1-2*ε*(1+meanPrice (labels K N U) colH E/M)))) := by
  rw [f.selected_mass hN hK hKU hα]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact physical_diagonal_bound f.sample (f.selected N U) (f.maskedWeight N K α)
    prod N K U (filter_subset _ _) (fun i hi => f.mask_nonneg hf hα hi)
    (fun i hi => (mem_filter.mp hi).2) E M ε hM hE (by omega)
    (fun i hi => hrow i (mem_filter.mp hi).1) hden hgram

end
end Second.Frames.AsymFrame

