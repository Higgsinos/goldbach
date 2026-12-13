import SpectralChen.MellinPhase
import SpectralChen.MellinDivisors
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A logarithmic bound for the reciprocal prime sum at the modulus -/
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def damp (a : ℝ) (p : ℕ) := (1/(p:ℝ))*Real.exp (-Real.log p*a)

theorem damp_nonneg (a : ℝ) (p : ℕ) : 0 ≤ damp a p := by
  unfold damp; positivity

lemma damp_prime {a : ℝ} (ha : 0 < a) (p : Nat.Primes) :
    Real.exp (damp a p) ≤ ‖(1-(p:ℂ)^(-(1+(a:ℂ))))⁻¹‖ := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast p.prop.two_le
  have h₁ : damp a p ≤ 1/2 := by
    unfold damp
    apply le_trans _ (one_div_le_one_div_of_le (by norm_num) hp)
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (Real.log_natCast_nonneg _) ha.le)
  have he : (p:ℂ)^(-(1+(a:ℂ))) = (damp a p : ℂ) := by
    rw [phase_shift p.prop.pos,phase,damp]
    push_cast
    rfl
  rw [he,norm_inv,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  have hd : 0 < 1-damp a p := by linarith
  rw [← Real.exp_log (inv_pos.mpr hd),Real.exp_le_exp,Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hd]

theorem damp_sum {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ p ∈ N.primeFactors, damp a p ≤ Real.log ‖riemannZeta (1+(a:ℂ))‖ := by
  let f : {p // p ∈ N.primeFactors} → Nat.Primes :=
    fun i => ⟨i.val,Nat.prime_of_mem_primeFactors i.property⟩
  have hf : Function.Injective f := fun i j hij => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) hij)
  let U := N.primeFactors.attach.image f
  have hu : ∑ p ∈ N.primeFactors, damp a p = ∑ p ∈ U, damp a p := by
    rw [Finset.sum_image hf.injOn]
    exact (Finset.sum_attach _ _).symm
  have ha' : 1 < (1+(a:ℂ)).re := by simpa using ha
  apply (Real.le_log_iff_exp_le (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re ha'))).mpr
  rw [hu]
  have ht := Tendsto.norm (riemannZeta_eulerProduct_hasProd ha')
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop U] with V hV
  apply le_trans (Real.exp_le_exp.mpr
    (Finset.sum_le_sum_of_subset_of_nonneg (show U ⊆ V from hV)
      (fun p _ _ => damp_nonneg a p)))
  rw [Real.exp_sum,norm_prod]
  exact Finset.prod_le_prod₀ (by intros; positivity) (fun p _ => damp_prime ha p)

lemma split_recip {L : ℝ} (hL : 1 < L) {p : ℕ} (hp : 2 ≤ p) :
    1/(p:ℝ) ≤ 3*damp (1/Real.log L) p + Real.log p / (Real.log 2*L) := by
  have hl := Real.log_pos hL
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp' : 0 < (p:ℝ) := by linarith
  rcases le_total (p:ℝ) L with h|h
  · apply le_add_of_le_of_nonneg _ (div_nonneg (Real.log_natCast_nonneg _) (by positivity))
    have he : Real.exp (-1) ≤ Real.exp (-Real.log p*(1/Real.log L)) := by
      rw [Real.exp_le_exp,neg_mul,← div_eq_mul_one_div,neg_le_neg_iff]
      exact (div_le_one hl).mpr (Real.log_le_log hp' h)
    rw [Real.exp_neg] at he
    have h3 := (one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le)
    rw [one_div (Real.exp 1)] at h3
    have h4 := le_trans h3 he
    unfold damp
    calc
      _ = 3*(1/(p:ℝ)*(1/3)) := by ring
      _ ≤ _ := by gcongr
  · apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (damp_nonneg _ _))
    apply le_trans (one_div_le_one_div_of_le (by linarith : 0 < L) h)
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((one_le_div h2).mpr
      (Real.log_le_log (by norm_num) ht)) (by linarith)

theorem reciprocal_sum {N : ℕ} (hN : 0 < N) (hL : 1 < Real.log N) :
    ∑ p ∈ N.primeFactors, 1/(p:ℝ) ≤
      3*Real.log ‖riemannZeta (1+((1/Real.log (Real.log N):ℝ):ℂ))‖ + 1 / Real.log 2 := by
  have hl := Real.log_pos hL
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_trans (Finset.sum_le_sum (fun p hp =>
    split_recip hL (Nat.prime_of_mem_primeFactors hp).two_le))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  refine add_le_add (mul_le_mul_of_nonneg_left (damp_sum (by positivity) N) (by norm_num)) ?_
  have hh : 0 < Real.log N := by linarith
  apply le_trans (div_le_div_of_nonneg_right (log_budget hN)
    (show 0 ≤ Real.log 2 * Real.log N by positivity))
  exact le_of_eq (by field_simp)

lemma zeta_upper : ∀ᶠ L : ℝ in atTop,
    ‖riemannZeta (1+((1/Real.log L:ℝ):ℂ))‖ ≤ 2*Real.log L := by
  have hl : ∀ᶠ L : ℝ in atTop, 0 < Real.log L :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun L : ℝ => ((1/Real.log L:ℝ):ℂ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).div_atTop Real.tendsto_log_atTop |>.ofReal
  have hh := pole_limit ht (by
    filter_upwards [hl] with L hL
    exact_mod_cast (by positivity : (1:ℝ)/Real.log L ≠ 0))
  filter_upwards [hl,hh.norm.eventually (gt_mem_nhds (by simp : ‖(1:ℂ)‖ < 2))] with L hl hh
  rw [pole,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    one_div,inv_mul_eq_div] at hh
  simpa only [one_div] using ((div_lt_iff₀ hl).mp hh).le

theorem reciprocal_sum_bound : ∀ᶠ N : ℕ in atTop,
    ∑ p ∈ N.primeFactors, 1/(p:ℝ) ≤
      3*Real.log (2*Real.log (Real.log N)) + 1 / Real.log 2 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 1),
    ht.eventually zeta_upper] with N hN hL hz
  change 1 < Real.log N at hL
  apply (reciprocal_sum hN hL).trans
  have hn : 1 < (1+((1/Real.log (Real.log N):ℝ):ℂ)).re := by
    simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,lt_add_iff_pos_right]
    exact one_div_pos.mpr (Real.log_pos hL)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.log_le_log (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hn)) hz)
    (by norm_num)) le_rfl

end SpectralChen.Mellin
