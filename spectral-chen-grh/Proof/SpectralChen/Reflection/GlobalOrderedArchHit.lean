import SpectralChen.Reflection.GlobalOrderedArchAverage
import SpectralChen.Samples.GlobalLocalSample
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SignedReflection.Targets Local DirichletCharacter
open scoped Classical
attribute [local instance] complex_roots
set_option maxHeartbeats 1800000
variable {N m d q : ℕ} [NeZero m] [NeZero d] {z ε K B : ℝ}

theorem hit {w : ℕ → ℝ} (hw : Support N (m*d) w) (hN : N.Coprime m)
    (hc : m.Coprime d) (χ : DirichletCharacter ℂ d) :
    ∑ ψ : DirichletCharacter ℂ m, ψ (N : ZMod m)⁻¹ *
      (transform N w (tensor ψ χ) - centerTerm N (tensor ψ χ).conductor) =
    (m.totient:ℂ) * (transform N (fun n => if m ∣ N-n then w n else 0) χ -
      @ite ℂ (χ = 1) (Classical.propDecidable _) (((N:ℝ)/6/m.totient:ℝ):ℂ) 0) := by
  have hi : IsUnit (N : ZMod m)⁻¹ := by
    have hu := (ZMod.isUnit_iff_coprime N m).mpr hN
    have h : IsUnit ((N:ℤ) : ZMod m) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  have h₁ : transform N w χ - transform N (off N m w) χ =
      transform N (fun n => if m ∣ N-n then w n else 0) χ := by
    unfold transform
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : m ∣ N-n <;> simp [off,h]
  have ht : (m.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  simp only [mul_sub, sum_sub_distrib]
  rw [hit_transform hw hN,h₁]
  congr 1
  by_cases hχ : χ = 1
  · simp [centerTerm,delta,tensor_one hc,hχ,ite_mul,apply_ite Complex.ofReal,mul_ite,MulChar.one_apply hi,
      mul_div_cancel₀ _ ht]
  simp [centerTerm,delta,tensor_one hc,hχ]

theorem band (g : GRH) (hN : 16 ≤ (N:ℝ)) (ht : Cost N z q ε)
    (hm : 13 ≤ m) (hsmall : ∀ n ∈ small, n.Coprime m)
    (hc : m.Coprime d) (hunit : N.Coprime m) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (0.5305*(100/193)-ε-B)*m.totient) :
    Local.Band N d (fun n => if m ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/m.totient) (√N*(eta*log ((m*d:ℕ):ℝ)-B)) := by
  intro χ
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  apply le_of_mul_le_mul_left _ hφ
  conv_lhs => lhs; rw [← Complex.norm_natCast]
  rw [← norm_mul]
  refine le_trans (le_of_eq (congrArg norm (hit (star_support he) hunit hc χ).symm)) ?_
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (average g hN ht hm hsmall hc h he hk hk₀ hb χ)
  refine sum_le_sum fun ψ _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)


end SpectralChen.Intervals.Rows.Quadratic.Mark
