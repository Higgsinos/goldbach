import SpectralChen.SamplingSections
import SpectralChen.ShapeBox

/-!
# Finite summation of the fixed-length sampling laws

The arithmetic pools and the continuous cubes use depth n for n+1
prime factors. At depth zero a constant profile selects exactly the
primes in the central interval.
-/

noncomputable section
namespace SpectralChen.Sampling
open Shape ShapeBox SpectralChen.Matrix Filter Finset MeasureTheory
open scoped Classical Topology

theorem center_pool {N n : ℕ} (hn : 5 ≤ N) :
    pool n N 1 = (center N).filter (fun m =>
      m.primeFactorsList.Nodup ∧ m.primeFactorsList.length = n+1) := by
  ext m
  simp only [pool,mem_filter,mem_Icc,mul_one,one_mul,mem_center]
  constructor
  · rintro ⟨_,hd,hl,hc,h₁,h₂⟩
    exact ⟨⟨by omega,h₁,h₂,hc⟩,hd,hl⟩
  rintro ⟨⟨hm,h₁,h₂,hc⟩,hd,hl⟩
  exact ⟨⟨by omega,by omega⟩,hd,hl,hc,h₁,h₂⟩

def finiteLimit (F : Form) (j : ℕ) :=
  ∑ n ∈ range (j+1), ∫ r, layerFunction F j n r ∂cube n

theorem add_layers (F : Form) (j : ℕ) {N : ℕ} (hn : 5 ≤ N) :
    mass (sample j F) N = ∑ n ∈ range (j+1), layerMean F j n N := by
  have he : normFactor N 1 = (Matrix.volume N)⁻¹ := by
    simp [normFactor,Matrix.volume]
  simp only [layerMean,center_pool hn,sum_filter,← mul_sum]
  rw [Matrix.mass,he,div_eq_inv_mul,sum_comm]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  by_cases hc : compactRow j N m
  · have hp := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr (center_gt_one hn hm))
    have hl := hc.2.1
    rw [sum_eq_single_of_mem (m.primeFactorsList.length-1) (mem_range.mpr (by omega))]
    · simp [hc.1,Nat.sub_add_cancel hp]
    intro k _ hk
    simp [show m.primeFactorsList.length ≠ k+1 by omega]
  simp [sample,restrictTo,hc]

theorem LayerLaw.limit (h : LayerLaw) {F : Form} (hf : Stable F) (j : ℕ) :
    Tendsto (mass (sample j F)) evenInfinity (𝓝 (finiteLimit F j)) := by
  have ht : Tendsto (fun N => ∑ n ∈ range (j+1), layerMean F j n N)
      atTop (𝓝 (finiteLimit F j)) :=
    tendsto_finsetSum _ (fun n hn => (h F hf j n (Nat.le_of_lt_succ (mem_range.mp hn))).2)
  refine (ht.mono_left (show evenInfinity ≤ (atTop : Filter ℕ) from inf_le_left)).congr' ?_
  filter_upwards [eventually_even_ge 5] with N hN
  exact (add_layers F j hN).symm

theorem section_eq (j : ℕ) (F : Form) (hi : Integrable (liftShape 1 F) law) :
    sectionMean j (liftShape 1 F) = finiteLimit F j := by
  have hp := hi.indicator (measurable_compactSet j)
  rw [sectionMean,← integral_indicator (measurable_compactSet j)]
  unfold law at hp ⊢
  rw [integral_sum_measure hp]
  have he (n : ℕ) :
      (∫ w, (compactSet j).indicator (liftShape 1 F) w ∂(cube n).map (Prod.mk n)) =
        ∫ r, layerFunction F j n r ∂cube n := by
    have hm : MeasurableEmbedding (Prod.mk n : Stream → Shape.Sample) :=
      MeasurableEmbedding.prodMk_left n MeasurableEmbedding.id
    rw [hm.integral_map]
    rfl
  simp_rw [he]
  refine tsum_eq_sum (s:=range (j+1)) ?_
  intro n hn
  have ht : ¬ n ≤ j := by rw [mem_range] at hn; omega
  simp [layerFunction,compactSet,ht]

theorem prime_layer (h : LayerLaw) :
    Tendsto (mass primes) evenInfinity (𝓝 1) := by
  have hs : finiteLimit (fun _ => 1) 0 = 1 := by
    norm_num [finiteLimit,layerFunction,compactSet,Shape.lengths,liftShape,Shape.residual,cube]
  rw [← hs]
  refine (h.limit (Stable.const 1) 0).congr' ?_
  filter_upwards [eventually_even_ge 1024] with N hN
  apply congrArg (· / Matrix.volume N)
  apply sum_congr rfl
  intro m hm
  have he : compactRow 0 N m ↔ m.Prime := by
    refine ⟨fun hc => prime_iff_length.mpr ?_,primes_compact hN hm⟩
    have hp := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr
      (center_gt_one (by omega) hm))
    have := hc.2.1
    omega
  simp [sample,restrictTo,primes,primeWeight,he]

end SpectralChen.Sampling
