import SpectralChen.BoxVaughan

/-!
# Returning from the von Mangoldt function to primes
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed ArithmeticFunction
open scoped Classical

variable {N h r m n : ℕ} {Z W : ℝ}

def primeLog (i : ℕ) := if i.Prime then Real.log i else 0
def primeOne (i : ℕ) : ℝ := if i.Prime then 1 else 0

theorem prime_correction {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hn : n ≤ N) (m : ℕ) :
    blockCost T h (window (N*h) m n primeLog - window (N*h) m n Λ) ≤ cap N h Z := by
  refine summing_small p ht hh _ ?_
  intro r _ χ _
  rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev,window_eq,window_eq]
  have hN := p.hn
  have hu := Vaughan.twisted_prime_error χ (by exact_mod_cast (show 2 ≤ N by omega) :
    (2:ℝ) ≤ N) (s:=(Ioc m n).filter (fun i => i.Coprime (N*h))) (by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hi).1
      exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt h₁,by simpa using h₂.trans hn⟩)
  rw [sum_filter Nat.Prime] at hu
  simp only [primeLog, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  have hw := p.wpos
  have hl : Real.log N ≤ W := by linarith [p.zw,p.log_one]
  have h₂ : Real.log N / Real.log 2 ≤ 2*W := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have hx := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    nlinarith
  refine hu.trans ?_
  calc
    _ ≤ 2*W*(√(N:ℝ)*W) := mul_le_mul h₂ (mul_le_mul_of_nonneg_left hl
      (by positivity)) (mul_nonneg (by positivity) p.hL) (by positivity)
    _ = 2*W^2*√(N:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ p.wone (by decide : 2 ≤ 7)) (by norm_num)) (by positivity)

theorem prime_log_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n primeLog) ≤ 4*cap N h Z := by
  rw [← sub_add_cancel (window (N*h) m n primeLog) (window (N*h) m n Λ)]
  exact (blockCost_add _ _ _ _).trans ((add_le_add
    (prime_correction p ht hh hn m) (vaughan_cost p ht hh hu hm hn)).trans_eq (by ring))

def primeAtom (H i : ℕ) : Spectrum := fun _ χ => coeff H primeLog i * χ i

theorem atom_sum (H m n : ℕ) :
    (∑ i ∈ Ioc m n, primeAtom H i) = window H m n primeLog := by
  funext r χ
  rw [spectrum_apply]
  rfl

theorem inv_atom_sum (H m n : ℕ) :
    (∑ i ∈ Ioc m n, (Real.log i)⁻¹ • primeAtom H i) = window H m n primeOne := by
  funext r χ
  rw [spectrum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,Complex.real_smul,primeAtom,coeff,primeOne,primeLog]
  by_cases hv : i.Coprime H
  · rw [ite_eq_left hv,ite_eq_left hv]
    by_cases hi : i.Prime
    · have hx := Real.log_pos (show 1 < (i:ℝ) by exact_mod_cast hi.one_lt)
      rw [ite_eq_left hi,ite_eq_left hi,Complex.ofReal_inv,Complex.ofReal_one,
        ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hx.ne')]
    · simp [hi]
  · simp [hv]

theorem prime_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n primeOne) ≤ 16*cap N h Z := by
  have hz := p.zpos
  have hk : 2 ≤ m := by
    refine le_trans (Nat.le_floor ?_) hu
    exact (by norm_cast; linarith [p.hz] : ((2:ℕ):ℝ) ≤ Z).trans
      (le_self_pow₀ p.zone (by decide : (80:ℕ) ≠ 0))
  have hd (i : ℕ) (hi : m ≤ i) : (1:ℝ)/2 ≤ Real.log i := by
    have hx := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    exact hx.trans (log_le_log (by norm_num) (by exact_mod_cast hk.trans hi))
  have hi (i : ℕ) (h : m ≤ i) : 0 < Real.log i := by linarith [hd i h]
  have h₂ (i : ℕ) (h : m ≤ i) : (Real.log i)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (hi i h)]
    linarith [hd i h]
  rw [← inv_atom_sum]
  have hh' := hi n hm
  refine le_trans (abel_bound (blockCost T h) (cost_zero _ _) (blockCost_add _ _)
    (cost_smul _ _) hm (primeAtom (N*h)) (fun i => (Real.log i)⁻¹)
    (fun i => 2-(Real.log i)⁻¹) (C:=4*cap N h Z) (A:=2)
    (by unfold cap; positivity)
    (by rw [abs_of_pos (by positivity)]; exact h₂ n hm)
    (by simp [inv_nonneg,hh'.le]) (sub_nonneg.mpr (h₂ m le_rfl)) ?_ ?_) (by ring_nf; exact le_rfl)
  · intro i hi' _
    have hc : (Real.log (↑(i+1:ℕ)))⁻¹ ≤ (Real.log i)⁻¹ :=
      by simpa only [one_div] using one_div_le_one_div_of_le (hi i hi') (log_le_log
        (by have : 2 ≤ i := hk.trans hi'; positivity) (by norm_cast; omega))
    rw [abs_of_nonneg (sub_nonneg.mpr hc)]
    linarith
  · intro i hi' hi''
    rw [atom_sum]
    exact prime_log_cost p ht hh hu hi' (hi''.trans hn)

end SpectralChen.Boxes