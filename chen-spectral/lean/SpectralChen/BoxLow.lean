import SpectralChen.BoxHigh

/-!
# Small primitive conductors away from the exceptional character

The prime factor is summed after the product of all remaining factors
is fixed. The extra coprimality condition removes only primes that
divide the restricted modulus.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical

set_option maxRecDepth 4000
set_option maxHeartbeats 600000

variable {N Q h r x y m n : ℕ} {Z W δ B : ℝ} {f : ℕ → ℝ}

def PrimeBound (N : ℕ) (Z W : ℝ) (χ : DirichletCharacter ℂ r) :=
  ∀ x : ℕ, W ≤ x → x ≤ N →
    ‖∑ p ∈ Icc 1 x with p.Prime, χ p‖ ≤ x/Z^200

theorem box_convolve (x y : ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) :
    rectangle x y a i = convolve a (single x y) i := by
  rw [rectangle_conv x y a hi,convolve,convolve,
    ← Nat.sum_divisorsAntidiagonal (fun d u => single x y d * a u),
    Nat.sum_divisorsAntidiagonal' (fun d u => single x y d * a u)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem restricted_atom (H x y m n : ℕ) (χ : DirichletCharacter ℂ r) :
    twisted (Ioc m n) (coeff H (single x y)) χ =
    ∑ i ∈ Ioc (max m x) (min n y) with i.Prime ∧ i.Coprime H, χ i := by
  have he : (Ioc (max m x) (min n y)).filter (fun i => i.Prime ∧ i.Coprime H) =
      (Ioc m n).filter (fun i => i ∈ Ioc x y ∧ i.Prime ∧ i.Coprime H) := by
    ext i
    simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [he, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.Coprime H
  · rw [coeff, ite_eq_left hi]
    simp only [and_iff_left hi,single]
    split <;> simp
  · simp [coeff,hi]

theorem restricted_prime (p : Frame N Z W) (hh : h ∈ Icc 1 N) (χ : DirichletCharacter ℂ r)
    (hc : PrimeBound N Z W χ) (hx : W^3 ≤ x) (hy : y ≤ N) :
    ‖∑ i ∈ Ioc x y with i.Prime ∧ i.Coprime (N*h), χ i‖ ≤ 3*y/Z^200 := by
  have hz := p.zpos
  have hw := p.wpos
  rcases le_total y x with hxy|hxy
  · simp only [Ioc_eq_empty_of_le hxy,filter_empty,sum_empty,norm_zero]; positivity
  have h₁ : W ≤ x := (le_self_pow₀ p.wone (by decide : (3:ℕ) ≠ 0)).trans hx
  have h₂ : W ≤ y := h₁.trans (by exact_mod_cast hxy)
  have hsum : ‖∑ i ∈ Ioc x y with i.Prime, χ i‖ ≤ 2*y/Z^200 := by
    have he : (∑ i ∈ Ioc x y with i.Prime, χ i) =
        (∑ i ∈ Icc 1 y with i.Prime, χ i) - ∑ i ∈ Icc 1 x with i.Prime, χ i := by
      have h₀ (u : ℕ) : Icc 1 u = Ioc 0 u := by ext; simp only [mem_Icc,mem_Ioc]; omega
      simp only [h₀, sum_filter]
      exact eq_sub_of_add_eq (by rw [add_comm, sum_Ioc_consecutive _ (Nat.zero_le _) hxy])
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (hc y h₂ hy)
      (hc x h₁ (hxy.trans hy))).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : y+x ≤ 2*y)) (by positivity)
  have ht : tau (N*h) ≤ W^2 := (tau_mul _ _).trans (by
    rw [sq]
    exact mul_le_mul p.tauN (p.ht h (mem_Icc.mp hh).1 (mem_Icc.mp hh).2) (tau_nonneg _) hw.le)
  have he : (∑ i ∈ Ioc x y with i.Prime ∧ i.Coprime (N*h), χ i) =
      (∑ i ∈ Ioc x y with i.Prime, χ i) -
      ∑ i ∈ (Ioc x y).filter Nat.Prime with ¬i.Coprime (N*h), χ i := by
    rw [← filter_filter, eq_sub_iff_add_eq,sum_filter_add_sum_filter_not]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have he' : ((Ioc x y).filter Nat.Prime).filter (fun i => ¬i.Coprime (N*h)) ⊆
      (N*h).divisors := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    have hp := (mem_filter.mp hi).2
    have hN := p.npos
    have hh' : 0 < h := (mem_Icc.mp hh).1
    exact Nat.mem_divisors.mpr ⟨(hp.dvd_iff_not_coprime).mpr hv,by positivity⟩
  have hh' : W^2*Z^200 ≤ y := by
    calc
      _ ≤ W^2*W := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ p.zone (by decide : 200 ≤ 500)).trans p.hw) (sq_nonneg _)
      _ = W^3 := by ring
      _ ≤ _ := hx.trans (by exact_mod_cast hxy)
  have hs : ‖∑ i ∈ (Ioc x y).filter Nat.Prime with ¬i.Coprime (N*h), χ i‖ ≤ y/Z^200 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun (i : ℕ) _ => χ.norm_le_one i)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact ((Nat.cast_le.mpr (card_le_card he')).trans ht).trans ((le_div_iff₀ (by positivity)).mpr hh')
  exact (add_le_add hsum hs).trans_eq (by ring)

theorem large_endpoint (p : Frame N Z W) : W^3 ≤ (((N-1)/4:ℕ):ℝ) := by
  have h₁ := (pow_le_pow_right₀ p.wone (by decide : 4 ≤ 2000)).trans p.room
  have h₂ : 1000 ≤ W := p.hz.trans p.zw
  have h₃ : 1 ≤ W^3 := one_le_pow₀ p.wone
  have h₄ : N ≤ ((N-1)/4)*4+4 := by omega
  have h₅ : (N:ℝ) ≤ (((N-1)/4:ℕ):ℝ)*4+4 := by exact_mod_cast h₄
  nlinarith only [h₁,h₂,h₃,h₅,mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ W^3)]

theorem sample_low (p : Frame N Z W) (hh : h ∈ Icc 1 N)
    (χ : DirichletCharacter ℂ r) (hc : PrimeBound N Z W χ)
    (hf : IsBox N δ B f) (hb : B ≤ Z) (hd : W^4 ≤ (N:ℝ)^δ) :
    ‖sample N h f r χ‖ ≤ 3*N/Z^198 := by
  have hz := p.zpos
  have hw := p.wpos
  rcases hf.shape with ⟨x,y,_,hy,he⟩|⟨x,y,a,_,hy,hx,ha,he⟩
  · rw [sample_congr p.npos h he, sample,window]
    rw [restricted_atom]
    refine (restricted_prime p hh χ hc ((large_endpoint p).trans (by
      exact_mod_cast le_max_left ((N-1)/4) x)) ((min_le_right _ y).trans hy)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((min_le_right _ y).trans hy)) (by norm_num))
      (by positivity) (pow_le_pow_right₀ p.zone (by decide))
  · have he' : ∀ i ∈ center N, f i = convolve a (single x y) i := fun i hi =>
      (he _ hi).trans (box_convolve x y a (center_nonzero hi))
    have h₁ : W^3 ≤ (x:ℝ) := by
      have ht : 1000 ≤ W := p.hz.trans p.zw
      nlinarith only [hd,hx,one_le_pow₀ (n:=3) p.wone,
        mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ W^3)]
    rw [sample_congr p.npos h he',sample,window_convolution _ _ _ (show 3*N/4 ≤ N by omega)]
    unfold prodSum productWindow
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ Icc 1 N, (3*N/Z^199) * (d:ℝ)⁻¹ := by
        refine sum_le_sum fun d hd => ?_
        rw [norm_mul,norm_mul,restricted_atom]
        have hu := ((coeff_bound (N*h) a d).trans (ha d hd).1).trans hb
        have hmin : (min (3*N/4/d) y:ℕ) ≤ N/d :=
          (min_le_left _ _).trans (Nat.div_le_div_right (by omega))
        refine (mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
          (χ.norm_le_one _)).trans hu) (restricted_prime p hh χ hc (h₁.trans
          (by exact_mod_cast le_max_right _ _)) ((min_le_right _ y).trans hy))
          (norm_nonneg _) hz.le).trans ?_
        have hpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
        have hle : ((min (3*N/4/d) y:ℕ):ℝ) ≤ (N:ℝ)/d := (le_div_iff₀ hpos).mpr
          (by exact_mod_cast (Nat.mul_le_mul_right d hmin).trans (Nat.div_mul_le_self N d))
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 3))
          (by positivity : 0 ≤ Z^200)) hz.le).trans_eq ?_
        field_simp
      _ ≤ _ := by
        have hL : (∑ d ∈ Icc 1 N, (d:ℝ)⁻¹) ≤ Z := by
          simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
            using (harmonic_le_one_add_log N).trans p.log_one
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left hL (by positivity :
          0 ≤ 3*N/Z^199)).trans_eq (by field_simp)

end SpectralChen.Boxes