import SpectralChen.BoxBilinear

/-!
# Product coefficients on a restricted interval

The convolution identity keeps the coprimality restriction with both
the ambient integer and the complementary divisor.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical

variable {N h r m n d : ℕ} {Z W : ℝ}

def coeff (H : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℂ := if i.Coprime H then a i else 0

theorem coeff_bound (H : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    ‖coeff H a i‖ ≤ |a i| := by
  unfold coeff
  split <;> simp

def convolve (a b : ℕ → ℝ) (i : ℕ) :=
  ∑ d ∈ i.divisors, a d * b (i/d)

theorem convolve_eq (a b : ArithmeticFunction ℝ) (i : ℕ) :
    convolve a b i = (a*b) i := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d u => a d * b u)]
  rfl

def window (H m n : ℕ) (f : ℕ → ℝ) : Spectrum :=
  fun _ χ => twisted (Ioc m n) (coeff H f) χ

theorem window_eq (H m n : ℕ) (f : ℕ → ℝ) (χ : DirichletCharacter ℂ r) :
    window H m n f r χ = ∑ i ∈ Ioc m n with i.Coprime H, (f i:ℂ) * χ i := by
  simp [window,twisted,coeff,sum_filter,ite_mul]

theorem row_of_convolution (H m n : ℕ) (a b : ℕ → ℝ) (χ : DirichletCharacter ℂ r)
    {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ Ioc m n with d ∣ i,
      (if i.Coprime H then ((a d * b (i/d):ℝ):ℂ) else 0) * χ i) =
      coeff H a d * χ d * twisted (Ioc (m/d) (n/d)) (coeff H b) χ := by
  rw [twisted,mul_sum]
  symm
  apply sum_bij (fun u _ => d*u)
  · intro u hu
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
    rw [mul_comm]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp h₁,
      (Nat.le_div_iff_mul_le hd).mp h₂⟩,dvd_mul_left _ _⟩
  · exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hd hh
  · intro i hi
    obtain ⟨hw,hv⟩ := mem_filter.mp hi
    refine ⟨i/d,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_,
      Nat.div_le_div_right (mem_Ioc.mp hw).2⟩,Nat.mul_div_cancel' hv⟩
    rw [Nat.div_mul_cancel hv]
    exact (mem_Ioc.mp hw).1
  · intro u _
    rw [Nat.mul_div_cancel_left _ hd,Nat.cast_mul,map_mul,Complex.ofReal_mul]
    simp only [coeff,Nat.coprime_mul_iff_left]
    by_cases h₁ : d.Coprime H <;> by_cases h₂ : u.Coprime H
    · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (And.intro h₁ h₂)]
      ring
    all_goals simp [h₁,h₂]

theorem window_convolution (H : ℕ) (a b : ℕ → ℝ) (hn : n ≤ N) :
    window H m n (convolve a b) = prodSum (coeff H a) (coeff H b)
      (fun d => m/d) (fun d => n/d) (Icc 1 N) := by
  funext r χ
  have he (i : ℕ) (hi : i ∈ Ioc m n) :
      coeff H (convolve a b) i * χ i =
      ∑ d ∈ Icc 1 N, if d ∣ i then
        (if i.Coprime H then ((a d * b (i/d):ℝ):ℂ) else 0) * χ i else 0 := by
    have hp : 0 < i := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1
    have hh : (Icc 1 N).filter (fun d => d ∣ i) = i.divisors := by
      ext d
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hp.ne'⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,
          (Nat.le_of_dvd hp h.1).trans ((mem_Ioc.mp hi).2.trans hn)⟩,h.1⟩⟩
    rw [← sum_filter,hh]
    unfold coeff convolve
    split <;> simp [sum_mul]
  unfold window twisted
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter]
  exact row_of_convolution H m n a b χ (mem_Icc.mp hd).1

def factors (N : ℕ) (Z : ℝ) :=
  (Icc 1 N).filter (fun d : ℕ => Z^80 ≤ d ∧ Z^80*d ≤ N)

theorem window_restrict (H : ℕ) (a b : ℕ → ℝ) (hn : n ≤ N) (m : ℕ)
    (ha : ∀ i ∈ Icc 1 N, a i ≠ 0 → Z^80 ≤ i)
    (hb : ∀ i ∈ Icc 1 N, b i ≠ 0 → Z^80 ≤ i) :
    window H m n (convolve a b) = prodSum (coeff H a) (coeff H b)
      (fun d => m/d) (fun d => n/d) (factors N Z) := by
  rw [window_convolution H a b hn]
  funext r χ
  symm
  unfold prodSum productWindow factors
  refine sum_subset (filter_subset _ _) ?_
  intro d hd hdn
  by_cases he : a d = 0
  · simp [coeff,he]
  have hh : ¬ Z^80*d ≤ N := fun h => hdn (mem_filter.mpr ⟨hd,ha _ hd he,h⟩)
  have hz : twisted (Ioc (m/d) (n/d)) (coeff H b) χ = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have hp : i ∈ Icc 1 N := mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h₁,
      h₂.trans ((Nat.div_le_self _ _).trans hn)⟩
    have hv : b i = 0 := by
      by_contra hv
      apply hh
      have h₃ := ((Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mp h₂).trans hn
      exact (mul_le_mul_of_nonneg_right (hb i hp hv) (Nat.cast_nonneg d)).trans
        (by exact_mod_cast h₃)
    simp [coeff,hv]
  rw [hz,mul_zero]

def High (N : ℕ) (Z : ℝ) (T : Finset ℕ+) :=
  ∀ r ∈ T, (r:ℕ) ≤ N ∧ Z^40 ≤ (r:ℕ) ∧ Z^80*((r:ℕ):ℝ)^2 ≤ N

def cap (N h : ℕ) (Z : ℝ) := 1/(h.totient:ℝ) * (320*Z^5*N/Z^40)

theorem balanced_cost (p : Frame N Z W) {T : Finset ℕ+} (ht : High N Z T)
    (hh : 0 < h) (H : ℕ) (a b : ℕ → ℝ) (hm : m ≤ n) (hn : n ≤ N)
    (ha : ∀ i ∈ Icc 1 N, a i ≠ 0 → Z^80 ≤ i) (ha' : ∀ i ∈ Icc 1 N, |a i| ≤ Z)
    (hb : ∀ i ∈ Icc 1 N, b i ≠ 0 → Z^80 ≤ i)
    (hb' : ∀ K ≤ N, charge (Icc 1 K) (coeff H b) ≤ K*Z^2) :
    blockCost T h (window H m n (convolve a b)) ≤ cap N h Z := by
  rw [window_restrict H a b hn m ha hb]
  apply box_high p hh _ _ hb' ht
  · intro i hi
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨mem_Icc.mp hi,h₁,h₂,Nat.div_le_div_right hm,(Nat.mul_div_le _ _).trans hn⟩
  · exact fun i hi => (coeff_bound H a i).trans (ha' i (mem_filter.mp hi).1)

end SpectralChen.Boxes