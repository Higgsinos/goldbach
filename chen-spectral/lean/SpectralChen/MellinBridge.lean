import SpectralChen.MellinEval
import SpectralChen.MellinDouble
import SpectralChen.SingleMeans

/-! # Identification of the normalized arithmetic limits -/
noncomputable section
namespace SpectralChen.Mellin
open SpectralChen.Matrix Filter
open scoped Topology

variable {b c : Band} {f g u v : ℝ → ℂ} {N : ℕ} {m k : ℝ}

lemma Realizes.kernel_eq (h : Realizes b f g) (hn : 1 < N) :
    (kernel b N:ℂ) = (Real.log N:ℂ) * I₁ f g N / singularSeries N := by
  rw [h.I₁_eq hn,kernel,density,Complex.ofReal_div,Complex.ofReal_div]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma Realizes.slice_eq (h : Realizes b f g) (r : ℕ → ℕ) (hn : 1 < N) (he : 2 ∣ N)
    (hr : Squarefree (r N)) (hc : (r N).Coprime N) :
    (slice b r N:ℂ) = (Real.log N:ℂ) * IStar f g N (r N) / singularSeries N := by
  rw [h.IStar_eq hn he hr hc,slice,density,Complex.ofReal_div,Complex.ofReal_div]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma Realizes.one_eq (h : Realizes b f g) (hn : 1 < N) :
    (oneKernel b N:ℂ) = (Real.log N:ℂ) * I₀ f g N := by
  rw [h.I₀_eq hn,oneKernel,volume]
  push_cast
  simp only [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma Realizes.double_eq (h : Realizes b f g) (j : Realizes c u v) (hn : 1 < N) :
    (doubleKernel b c N:ℂ) = (Real.log N:ℂ)^2 * I₂ f g u v N / singularSeries N := by
  rw [h.I₂_eq j hn,doubleKernel,Matrix.response,H,scale]
  unfold longPrincipal expected
  push_cast
  simp only [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun d _ => ?_
  split
  · push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · simp

private lemma even_top : Tendsto (fun N : ℕ => N) evenInfinity atTop :=
  tendsto_id.mono_left inf_le_left

private lemma even_two : ∀ᶠ N in evenInfinity, 2 ∣ N :=
  eventually_even_iff.mpr ⟨0,fun _ _ h => even_iff_two_dvd.mp h⟩

local instance : evenInfinity.IsCountablyGenerated := by unfold evenInfinity; infer_instance

theorem Realizes.single (h : Realizes b f g) (hp : Pair f g (m:ℂ)) :
    Tendsto (oneKernel b) evenInfinity (𝓝 m) := by
  rcases eq_or_neBot evenInfinity with he|he
  · rw [he]; exact tendsto_bot
  apply tendsto_ofReal_iff.mp
  apply (I₀_limit h.first.toDecay h.second.toDecay hp even_top).congr'
  filter_upwards [eventually_even_ge 2] with N hn
  exact (h.one_eq hn).symm

theorem Realizes.double (h : Realizes b f g) (j : Realizes c u v) (hp : Pair f g (m:ℂ))
    (hq : Pair u v (k:ℂ)) :
    Tendsto (doubleKernel b c) evenInfinity (𝓝 (m*k)) := by
  rcases eq_or_neBot evenInfinity with he|he
  · rw [he]; exact tendsto_bot
  apply tendsto_ofReal_iff.mp
  rw [Complex.ofReal_mul]
  apply (I₂_limit h.first.toDecay h.second.toDecay j.first.toDecay j.second.toDecay
    hp hq even_top even_two).congr'
  filter_upwards [eventually_even_ge 2] with N hn
  exact (h.double_eq j hn).symm

theorem Realizes.mellin (h : Realizes b f g) (hp : Pair f g (m:ℂ)) :
    Matrix.Mellin b m := by
  constructor
  · rcases eq_or_neBot evenInfinity with he|he
    · rw [he]; exact tendsto_bot
    apply tendsto_ofReal_iff.mp
    apply (I₁_limit h.first.toDecay h.second.toDecay hp even_top even_two).congr'
    filter_upwards [eventually_even_ge 2] with N hn
    exact (h.kernel_eq hn).symm
  intro r hr
  let S : Set ℕ := {N | Squarefree (r N) ∧ (r N).Coprime N}
  let l := evenInfinity ⊓ principal S
  have ht : Tendsto (slice b r) l (𝓝 0) := by
    rcases eq_or_neBot l with he|he
    · rw [he]; exact tendsto_bot
    have hl : l ≤ evenInfinity := inf_le_left
    have hs : ∀ᶠ i in l, 2 ∣ i ∧ Squarefree (r i) ∧ (r i).Coprime i :=
      (even_two.filter_mono hl).and (eventually_inf_principal.mpr
        (Eventually.of_forall fun _ hi => hi))
    apply tendsto_ofReal_iff.mp
    rw [Complex.ofReal_zero]
    apply (IStar_limit h.first.toDecay h.second.toDecay (even_top.mono_left hl)
      (hr.mono_left hl) hs).congr'
    filter_upwards [(eventually_even_ge 2).filter_mono hl,hs] with N hn he'
    exact (h.slice_eq r hn he'.1 he'.2.1 he'.2.2).symm
  intro U hU
  have hv : ∀ᶠ N in evenInfinity, N ∈ S → slice b r N ∈ U :=
    eventually_inf_principal.mp (ht.eventually hU)
  change ∀ᶠ N in evenInfinity, slice b r N ∈ U
  filter_upwards [hv] with N hh
  by_cases hS : N ∈ S
  · exact hh hS
  have hz : slice b r N = 0 := by
    unfold slice
    rw [Finset.sum_eq_zero,zero_div]
    intro q hq
    obtain ⟨_,hs,hc,_⟩ := Band.mem.mp hq
    split
    · next hd => exact (hS ⟨hs.squarefree_of_dvd hd,hc.of_dvd_left hd⟩).elim
    · rfl
  change slice b r N ∈ U
  rw [hz]
  exact mem_of_mem_nhds hU

open Band

theorem realizesAA : Realizes AA hatA hatA :=
  ⟨transformA,transformA,by have := sizes; linarith⟩
theorem realizesAB : Realizes AB hatA hatB :=
  ⟨transformA,transformB,by have := sizes; linarith⟩
theorem realizesBB : Realizes BB hatB hatB :=
  ⟨transformB,transformB,by have := sizes; linarith⟩
theorem realizesUU : Realizes UU hatU hatU :=
  ⟨transformU,transformU,by have := sizes; linarith⟩
theorem realizesUV : Realizes UV hatU hatV :=
  ⟨transformU,transformV,by have := sizes; linarith⟩
theorem realizesVV : Realizes VV hatV hatV :=
  ⟨transformV,transformV,by have := sizes; linarith⟩

theorem singleKernels : SingleKernels :=
  ⟨realizesAA.single (by simpa using pairAA),realizesBB.single pairBB,
   realizesAB.single (by simpa using pairAB),realizesUU.single (by simpa using pairUU),
   realizesUV.single (by simpa using pairUV),realizesVV.single pairVV⟩

theorem kernelEstimates : KernelEstimates := by
  have aa : Pair hatA hatA ((1:ℝ):ℂ) := by simpa using pairAA
  have uu : Pair hatU hatU ((1:ℝ):ℂ) := by simpa using pairUU
  exact ⟨realizesAB.mellin (by simpa using pairAB),realizesUV.mellin (by simpa using pairUV),
    realizesUU.mellin uu,realizesAA.mellin aa,
    by simpa using realizesBB.double realizesUU pairBB uu,
    by simpa using realizesAA.double realizesUU aa uu,
    by simpa using realizesVV.double realizesAA pairVV aa⟩

end SpectralChen.Mellin
