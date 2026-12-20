import Second.Frames.MellinSource

/-! The short Parseval estimate with an individual long-factor bound at
each character. The quadratic spectral moment is then integrated using
T8 and the same Mellin kernel as the original signal. -/
open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier

variable (c : Cell)

theorem weighted_height_source {N d : ℕ} [NeZero d] (hz : 2≤c.z) (hd : Odd d)
    (τ : ℝ) (R : DirichletCharacter ℂ d→ℝ) (H : ℝ) (hH : 0≤H)
    (hR : ∀ χ,χ≠1 → ‖twist c.long (c.smooth τ) χ‖^2≤R χ)
    (hmoment : (∑ χ : DirichletCharacter ℂ d,(R χ)^2)≤(d.totient:ℝ)*H^2) :
    (∑ χ∈univ.erase (1:DirichletCharacter ℂ d),‖complexIntegrand c N (fun n=>χ n) τ‖)≤
      (d.totient:ℝ)*c.cost N d*(H*‖c.transform N τ‖) := by
  let C:=univ.erase (1:DirichletCharacter ℂ d)
  let P (χ : DirichletCharacter ℂ d):=‖twist (c.short N) (SpectralChen.Intervals.Fourier.mellin τ) χ‖
  have h1 (χ : DirichletCharacter ℂ d) (hχ : χ∈C) :
      ‖complexIntegrand c N (fun n=>χ n) τ‖≤P χ*R χ*‖c.transform N τ‖ := by
    rw [complexIntegrand_char,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR χ (mem_erase.mp hχ).1) (norm_nonneg _)) (norm_nonneg _)
  refine (sum_le_sum h1).trans ?_
  rw [←sum_mul]
  have hs := sum_mul_sq_le_sq_mul_sq C P R
  have hp : (∑ χ∈C,(P χ)^2)≤(d.totient:ℝ)*c.cost N d^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun _ _ _=>sq_nonneg _)).trans ?_
    have h := second_moment hd (c.short_odd hz N) (c.short_le N)
      (fun p hp=>(SpectralChen.Intervals.Fourier.mellin_norm τ p).le)
    unfold cost
    have hs : 0≤spacing (c.short N) c.Q := by
      unfold spacing
      refine mul_nonneg (by norm_num) (sum_nonneg fun p hp=>?_)
      have h1 : (1:ℝ)≤(c.Q:ℝ)/p := (one_le_div (by exact_mod_cast (mem_filter.mp hp).2.1.pos)).mpr (by exact_mod_cast c.short_le N p hp)
      exact sub_nonneg.mpr ((le_sqrt (by norm_num) (by positivity)).mpr (by simpa using h1))
    have hm : 0≤SpectralChen.Intervals.Fourier.mass (c.short N) := by unfold SpectralChen.Intervals.Fourier.mass; positivity
    rw [sq_sqrt (add_nonneg hm (div_nonneg hs (Nat.cast_nonneg _)))]
    exact h
  have hr : (∑ χ∈C,(R χ)^2)≤(d.totient:ℝ)*H^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun _ _ _=>sq_nonneg _)).trans hmoment
  have hh := mul_le_mul hp hr (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
  have hbound : (∑ χ∈C,P χ*R χ)≤(d.totient:ℝ)*c.cost N d*H := by
    have he : (∑ χ∈C,P χ*R χ)^2≤((d.totient:ℝ)*c.cost N d*H)^2 := hs.trans (hh.trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by unfold cost; positivity))
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

theorem weighted_integrated_source {N d : ℕ} [NeZero d] (hN : 0<N)
    (hz : 2≤c.z) (hd : Odd d)
    (R : ℝ→DirichletCharacter ℂ d→ℝ) (H : ℝ→ℝ) (hH : ∀ τ,0≤H τ)
    (hR : ∀ τ χ,χ≠1 → ‖twist c.long (c.smooth τ) χ‖^2≤R τ χ)
    (hmoment : ∀ τ,(∑ χ : DirichletCharacter ℂ d,(R τ χ)^2)≤(d.totient:ℝ)*(H τ)^2)
    (hi : Integrable (fun τ=>H τ*‖c.transform N τ‖)) :
    (∑ χ∈univ.erase (1:DirichletCharacter ℂ d),‖complexMass c N (fun n=>χ n)‖)≤
      c.b/4*(d.totient:ℝ)*c.cost N d*((1/(2*π))*∫ τ,H τ*‖c.transform N τ‖) := by
  let C:=univ.erase (1:DirichletCharacter ℂ d)
  have hconst : 0≤c.b/4*(1/(2*π)) := by have hb:=c.bpos; positivity
  have hh (χ : DirichletCharacter ℂ d) (hχ : χ∈C) :
      ‖complexMass c N (fun n=>χ n)‖≤c.b/4*(1/(2*π))*∫ τ,‖complexIntegrand c N (fun n=>χ n) τ‖ := by
    rw [complex_mellin c hN,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by have:=c.bpos; positivity),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤(1/(2*π):ℝ)),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
      (by have:=c.bpos; positivity)
  refine (sum_le_sum hh).trans ?_
  rw [←mul_sum,←integral_finsetSum C (fun χ _=>(complex_integrable c hN (fun n=>χ n)).norm)]
  have hmajor:=hi.const_mul ((d.totient:ℝ)*c.cost N d)
  have hfi : Integrable (fun τ=>∑ χ∈C,‖complexIntegrand c N (fun n=>χ n) τ‖) :=
    integrable_finsetSum C (fun χ _=>(complex_integrable c hN (fun n=>χ n)).norm)
  have hu:=integral_mono hfi hmajor (fun τ=>weighted_height_source c hz hd τ (R τ) (H τ) (hH τ) (hR τ) (hmoment τ))
  rw [integral_const_mul] at hu
  exact (mul_le_mul_of_nonneg_left hu hconst).trans_eq (by ring)

def groupedMajor (C J E τ : ℝ) : ℝ := (Moment.major C J τ)^2+E

theorem groupedMajor_nonneg (C J E : ℝ) (hE : 0≤E) (τ : ℝ) : 0≤groupedMajor C J E τ :=
  add_nonneg (sq_nonneg _) hE

theorem grouped_energy {N : ℕ} (hN : 0<N) {C J E : ℝ} (hC : 0≤C) (hJ : 0≤J) (hE : 0≤E) :
    Integrable (fun τ=>groupedMajor C J E τ*‖c.transform N τ‖) ∧
    ((1/(2*π))*∫ τ,groupedMajor C J E τ*‖c.transform N τ‖)≤
      √(N:ℝ)*(Moment.price C J+0.259*E) := by
  have h1:=Moment.T8 hC hJ
  have h2:=c.kernel_energy hN (Moment.major_continuous C J) h1.1
  have h0:=Moment.T8 (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤0)
  have h3:=c.kernel_energy hN (Moment.major_continuous 1 0) h0.1
  have h4 : Integrable (fun τ=>‖c.transform N τ‖) := by simpa [Moment.major] using h3.1
  have hsum:=h2.1.add (h4.const_mul E)
  have he : (fun τ=>groupedMajor C J E τ*‖c.transform N τ‖)=
      fun τ=>(Moment.major C J τ)^2*‖c.transform N τ‖+E*‖c.transform N τ‖ := by
    funext τ; unfold groupedMajor; ring
  refine ⟨by rw [he]; exact hsum,?_⟩
  rw [he,integral_add h2.1 (h4.const_mul E),integral_const_mul]
  have h5:=h2.2.trans (mul_le_mul_of_nonneg_left h1.2 (sqrt_nonneg _))
  have h6:=h3.2.trans (mul_le_mul_of_nonneg_left h0.2 (sqrt_nonneg _))
  unfold Cell.energy at h5 h6
  simp only [Moment.major,zero_mul,add_zero,one_pow,one_mul,Moment.price,mul_zero,zero_pow (by decide : 2≠0),add_zero] at h6
  have h7:=mul_le_mul_of_nonneg_left h6 hE
  nlinarith only [h5,h7]

theorem grouped_T8_T9 {N d : ℕ} [NeZero d] (hN : 0<N) (hz : 2≤c.z) (hd : Odd d)
    {C J E : ℝ} (hC : 0≤C) (hJ : 0≤J) (hE : 0≤E)
    (R : ℝ→DirichletCharacter ℂ d→ℝ)
    (hR : ∀ τ χ,χ≠1 → ‖twist c.long (c.smooth τ) χ‖^2≤R τ χ)
    (hmoment : ∀ τ,(∑ χ : DirichletCharacter ℂ d,(R τ χ)^2)≤(d.totient:ℝ)*(groupedMajor C J E τ)^2) :
    (∑ χ∈univ.erase (1:DirichletCharacter ℂ d),‖complexMass c N (fun n=>χ n)‖)≤
      c.b/4*(d.totient:ℝ)*c.cost N d*(√(N:ℝ)*(Moment.price C J+0.259*E)) := by
  have he:=grouped_energy c hN hC hJ hE
  refine (weighted_integrated_source c hN hz hd R (groupedMajor C J E)
    (groupedMajor_nonneg C J E hE) hR hmoment he.1).trans ?_
  apply mul_le_mul_of_nonneg_left he.2
  have hb:=c.bpos
  unfold cost
  positivity

end
end Second.Frames

