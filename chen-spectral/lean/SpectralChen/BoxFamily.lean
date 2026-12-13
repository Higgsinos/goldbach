import SpectralChen.BoxData

/-!
# A common exceptional amplitude for a family of boxes
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter SpectralChen.Matrix
open scoped ComplexConjugate Classical Topology

variable {N Q : ℕ}

theorem amplitude_bound (S : Star N Q) (f : ℕ → ℝ) {C : ℝ}
    (hN : 1 < N) (hf : (∑ m ∈ center N, |f m|) ≤ C*volume N) :
    |amplitude S f| ≤ C := by
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume
    positivity
  rw [amplitude,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (S.ξ.norm_le_one _)).trans ?_
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hf)
  intro m _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (S.ξ.norm_le_one _)

theorem family_residual (S : Star N Q) (f : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ m ∈ center N, f m = ∑ i ∈ s, g i m) (q : ℕ) :
    residual S f q = ∑ i ∈ s, residual S (g i) q := by
  have hp : (∑ m ∈ center N, if q ∣ N-m then f m else 0) =
      ∑ i ∈ s, ∑ m ∈ center N, if q ∣ N-m then g i m else 0 := by
    rw [sum_comm (s:=s)]
    refine sum_congr rfl fun m hm => ?_
    rw [hf m hm]
    split <;> simp_all only [sum_const_zero]
  have hs : (∑ m ∈ center N, f m) = ∑ i ∈ s, ∑ m ∈ center N, g i m := by
    rw [sum_comm (s:=s)]
    exact sum_congr rfl hf
  have ha : amplitude S f = ∑ i ∈ s, amplitude S (g i) := by
    have ht : (∑ m ∈ center N, (f m:ℂ)*S.ξ m) =
        ∑ i ∈ s, ∑ m ∈ center N, (g i m:ℂ)*S.ξ m := by
      rw [sum_comm (s:=s)]
      refine sum_congr rfl fun m hm => ?_
      rw [hf m hm,Complex.ofReal_sum,sum_mul]
    simp only [amplitude,ht,mul_sum,Complex.re_sum,sum_div]
  unfold residual
  rw [hp, hs, ha]
  by_cases h : S.r ∣ q <;>
    simp [h, mul_sum, sum_sub_distrib, ← sum_div, sum_add_distrib, add_div]

theorem weighted_family (S : Star N Q) (f : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ m ∈ center N, f m = ∑ i ∈ s, g i m) (j : ℕ) :
    weightedError S f j ≤ ∑ i ∈ s, weightedError S (g i) j := by
  unfold weightedError
  rw [sum_comm (s:=s)]
  refine sum_le_sum fun q _ => ?_
  rw [family_residual S f s g hf, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem Uniform.family (h : Uniform) (A j J : ℕ) (δ B : ℝ) (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ C : ℕ, ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, IsFamily N δ B J f →
        weightedError (S N) f j ≤ N/(log N)^A := by
  obtain ⟨C,S,ht,he⟩ := h (A+J) j δ B hδ hB
  refine ⟨C,S,ht,?_⟩
  filter_upwards [he,eventually_ge_atTop 2] with N hN hp
  intro f hf
  obtain ⟨s,g,hs,hg,hf⟩ := hf
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hp)
  refine (weighted_family _ _ _ _ hf j).trans ?_
  refine (sum_le_sum fun i hi => hN _ (hg i hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (N:ℝ)/(log N)^(A+J))).trans_eq ?_
  rw [pow_add]
  field_simp

theorem Uniform.estimate (h : Uniform) (f : Sample) {δ B C : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hB : 1 ≤ B)
    (hf : ∀ᶠ N in evenInfinity, IsFamily N δ B J (f N))
    (hm : ∀ᶠ N in evenInfinity, (∑ m ∈ center N, |f N m|) ≤ C*volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
      Tendsto (normError (error f r E)) evenInfinity (𝓝 0) := by
  obtain ⟨D,S,ht,he⟩ := h.family 3 2 J δ B hδ hB
  have hi : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left
  refine ⟨fun N => (S N).r,fun N => amplitude (S N) (f N),ht.mono_left hi,?_,?_⟩
  · filter_upwards [hm,eventually_even_ge 2] with N hN hn
    exact amplitude_bound _ _ hn hN
  · have hl := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left hi
    apply bounded_zero ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hl)
    filter_upwards [hf,he.filter_mono hi,eventually_even_ge 2] with N hN hp hn
    have hb := hp (f N) hN
    have hv := H_pos hn
    have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    have hu : (N:ℝ)/(2*log N^2) ≤ H N :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (singularSeries_lower N)) (by positivity)
    change |weightedError (S N) (f N) 2 / H N| ≤ 2/log N
    rw [abs_of_nonneg (by unfold weightedError; positivity)]
    exact (div_le_div₀ (by positivity) hb (by positivity) hu).trans_eq
      (by field_simp)

end SpectralChen.Boxes