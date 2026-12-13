import SpectralChen.BoxConvolution
import SpectralChen.BoxAbel

/-!
# The short factors in Vaughan's identity

The logarithmic short-factor cutoff is chosen after fixing the desired
saving. The gap below the square root in the modulus range absorbs
the cost of these factors, including the complementary divisor.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed ArithmeticFunction DirichletCharacter
open scoped Classical ArithmeticFunction.Moebius

variable {N h r m n : ℕ} {Z W : ℝ}

def Sharp (N : ℕ) (Z W : ℝ) (T : Finset ℕ+) :=
  ∀ r ∈ T, (r:ℕ) ≤ N ∧ Z^40 ≤ (r:ℕ) ∧ W^80*((r:ℕ):ℝ)^2 ≤ N

theorem Sharp.high {T : Finset ℕ+} (ht : Sharp N Z W T) (p : Frame N Z W) :
    High N Z T := by
  intro d hd
  obtain ⟨h₁,h₂,h₃⟩ := ht d hd
  exact ⟨h₁,h₂,(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.zpos.le p.zw 80)
    (sq_nonneg _)).trans h₃⟩

theorem primitive_partial [NeZero r] (p : Frame N Z W) (hh : h ∈ Icc 1 N)
    (hr : 1 < r) (hl : r ≤ N) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (m n : ℕ) :
    ‖twisted (Ioc m n) (cutRight N h) χ‖ ≤ W^3 * √(N:ℝ) := by
  have hz := p.wpos
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hn := p.npos
  have hne : χ ≠ 1 := by
    intro he
    have hc : χ.conductor = r := hχ
    exact hr.ne (by rw [← hc, he, conductor_one])
  have ht : tau (N*h) ≤ W^2 := (tau_mul _ _).trans (by
    rw [sq]
    exact mul_le_mul p.tauN (p.ht h hp (mem_Icc.mp hh).2)
      (tau_nonneg _) hz.le)
  have he : twisted (Ioc m n) (cutRight N h) χ =
      ∑ i ∈ Ioc m n with i.Coprime (N*h), χ i := by
    simp [twisted, cutRight, sum_filter, ite_mul]
  rw [he,coprime_interval_eq χ (show N*h ≠ 0 by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (N*h).divisors, (√(N:ℝ)*W) := by
      refine sum_le_sum fun d _ => ?_
      rw [norm_mul,norm_mul]
      have hm : ‖(μ d:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
      refine (mul_le_of_le_one_left (by positivity) hm).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_)
      have hs : Ioc (m/d) (n/d) = Ico (m/d+1) (n/d+1) := by
        ext i; simp only [mem_Ioc,mem_Ico]; omega
      rw [hs]
      have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
      have hsqrt : √(r:ℝ) ≤ √(N:ℝ) := sqrt_le_sqrt (by exact_mod_cast hl)
      have hg : 1+Real.log r ≤ W := (add_le_add_right
        (log_le_log (by positivity) (Nat.cast_le.mpr hl)) 1).trans (p.log_one.trans p.zw)
      refine (primitive_interval hχ hne _ _).trans ?_
      exact mul_le_mul hsqrt hg (by have := log_nonneg hr'; positivity) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (√(N:ℝ)*W))).trans_eq (by ring)


theorem log_partial [NeZero r] (p : Frame N Z W) (hh : h ∈ Icc 1 N)
    (hr : 1 < r) (hl : r ≤ N) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hm : m ≤ n) (hn : n ≤ N) :
    ‖twisted (Ioc m n) (coeff (N*h) ArithmeticFunction.log) χ‖ ≤
      2*W^4*√(N:ℝ) := by
  let f (i : ℕ) := cutRight N h i * χ i
  have hw := p.wpos
  have hlog : ∀ i : ℕ, 0 ≤ Real.log i := by
    intro i
    by_cases hi : i = 0
    · simp [hi]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
  have hu : |Real.log n| ≤ W := by
    rw [abs_of_nonneg (hlog n)]
    by_cases hx : n = 0
    · simpa [hx] using hw.le
    exact (log_le_log (by positivity) (Nat.cast_le.mpr hn)).trans
      (by linarith [p.log_one,p.zw])
  have hd (i : ℕ) (_ : m ≤ i) (_ : i < n) :
      |Real.log i - Real.log (↑(i+1:ℕ))| ≤ Real.log (↑(i+1:ℕ))- Real.log i := by
    have he : Real.log i ≤ Real.log (↑(i+1:ℕ)) := by
      by_cases hi : i = 0
      · simp [hi]
      exact log_le_log (by positivity) (by norm_cast; omega)
    rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
  have h := abel_bound (fun z : ℂ => ‖z‖) (by simp) norm_add_le
    (fun z x => by rw [norm_smul,Real.norm_eq_abs]) hm f
    (fun i => Real.log i) (fun i => Real.log i)
    (by positivity : 0 ≤ W^3*√(N:ℝ)) hu ((le_abs_self _).trans hu)
    (hlog m) hd (fun i _ _ => primitive_partial p hh hr hl χ hχ m i)
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [f, coeff, cutRight, ArithmeticFunction.log_apply,Complex.real_smul]
  split <;> simp

theorem summing_small {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (G : Spectrum)
    (hb : ∀ r ∈ T, ∀ χ ∈ primitiveChars r, ‖G r χ‖ ≤ 2*W^7*√(N:ℝ)) :
    blockCost T h G ≤ cap N h Z := by
  have hw := p.wpos
  have hz := p.zpos
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hp' : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hc : (T.card:ℝ) ≤ √(N:ℝ)/W^40 := by
    rw [← card_image_of_injective T PNat.coe_injective]
    refine card_real _ (by positivity) fun i hi => ?_
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    refine ⟨r.pos,(le_div_iff₀ (by positivity)).mpr ?_⟩
    apply le_sqrt_of_sq_le
    rw [mul_pow,← pow_mul,mul_comm]
    exact (ht r hr).2.2
  calc
    _ ≤ ∑ _ ∈ T, (1/(h.totient:ℝ)) * (2*W^7*√(N:ℝ)) := by
      refine sum_le_sum fun r hr => ?_
      have hq : 0 < (((h*(r:ℕ)).totient):ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hp r.pos)
      rw [div_le_iff₀ hq]
      have hn : (primitiveChars r).card ≤ (r:ℕ).totient := by
        refine (card_le_univ _).trans_eq ?_
        rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
      refine (sum_le_sum (hb r hr)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      calc
        _ ≤ ((r:ℕ).totient:ℝ)*(2*W^7*√(N:ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
        _ = (1/(h.totient:ℝ)) * (2*W^7*√(N:ℝ)) * ((h.totient:ℝ) * (r:ℕ).totient) :=
          by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.totient_super_multiplicative h (r:ℕ)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity :
        0 ≤ 1/(h.totient:ℝ) * (2*W^7*√(N:ℝ)))).trans ?_
      calc
        _ = (1/(h.totient:ℝ)) * (2*N/W^33) := by
          rw [show (N:ℝ) = √(N:ℝ)^2 from (sq_sqrt (Nat.cast_nonneg N)).symm]
          simp only [sqrt_sq (sqrt_nonneg _)]
          field_simp
        _ ≤ _ := by
          unfold cap
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hu : Z^40 ≤ W^33 :=
            ((pow_le_pow_right₀ p.zone (by decide : 40 ≤ 500)).trans p.hw).trans
              (le_self_pow₀ p.wone (by decide))
          have hv := one_le_pow₀ (n:=5) p.zone
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) (by positivity) hu

theorem high_nonprincipal {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    {r : ℕ+} (hr : r ∈ T) : 1 < (r:ℕ) := by
  have hz : 1 < Z := by linarith [p.hz]
  exact_mod_cast hz.trans_le ((le_self_pow₀ p.zone (by decide : (40:ℕ) ≠ 0)).trans
    (ht r hr).2.1)

def cut (Z : ℝ) := ⌊Z^80⌋₊

theorem cut_bound (p : Frame N Z W) : ((cut Z:ℕ):ℝ)^2 ≤ W := by
  have hz := p.zpos
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity :
    0 ≤ Z^80)) 2).trans ?_
  rw [← pow_mul]
  exact (pow_le_pow_right₀ p.zone (by decide : 80*2 ≤ 500)).trans p.hw

theorem short_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hm : m ≤ n) (hn : n ≤ N)
    (a b : ℕ → ℝ) (ha : ∀ d ∈ Icc 1 N, |a d| ≤ W^2)
    (ha' : ∀ d : ℕ, (cut Z)^2 < d → a d = 0)
    (hb : b = ArithmeticFunction.log ∨ ∀ i : ℕ, 0 < i → b i = 1) :
    blockCost T h (window (N*h) m n (convolve a b)) ≤ cap N h Z := by
  have hw := p.wpos
  rw [window_convolution _ _ _ hn]
  refine summing_small p ht hh _ ?_
  intro r hr χ hχ
  have hr' := high_nonprincipal p ht hr
  have hp : χ.IsPrimitive := (mem_filter.mp hχ).2
  unfold prodSum productWindow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 N, if d ≤ (cut Z)^2 then W^2*(2*W^4*√(N:ℝ)) else 0 := by
      refine sum_le_sum fun d hd => ?_
      by_cases hv : d ≤ (cut Z)^2
      · rw [ite_eq_left hv,norm_mul,norm_mul]
        have h₁ := ((coeff_bound (N*h) a d).trans (ha d hd))
        have h₂ : ‖twisted (Ioc (m/d) (n/d)) (coeff (N*h) b) χ‖ ≤
            2*W^4*√(N:ℝ) := by
          rcases hb with rfl|hb
          · exact log_partial p hh hr' (ht r hr).1 χ hp (Nat.div_le_div_right hm)
              ((Nat.div_le_self n d).trans hn)
          have he : twisted (Ioc (m/d) (n/d)) (coeff (N*h) b) χ =
              twisted (Ioc (m/d) (n/d)) (cutRight N h) χ := by
            refine sum_congr rfl fun i hi => ?_
            have hi' : 0 < i := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1
            simp [coeff,cutRight,hb i hi']
          rw [he]
          exact (primitive_partial p hh hr' (ht r hr).1 χ hp _ _).trans
            (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (by positivity)
              (by norm_num : (1:ℝ) ≤ 2)).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ p.wone (by decide : 3 ≤ 4)) (by norm_num))) (by positivity))
        exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
          (χ.norm_le_one _)).trans h₁) h₂ (norm_nonneg _) (by positivity)
      · simp [hv,coeff,ha' d (lt_of_not_ge hv)]
    _ ≤ _ := by
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      have hc : ((Icc 1 N).filter (fun d => d ≤ (cut Z)^2)).card ≤ (cut Z)^2 := by
        refine (card_le_card (t:=Icc 1 ((cut Z)^2)) ?_).trans_eq (by simp)
        exact fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
      have he : (((cut Z)^2:ℕ):ℝ) ≤ W := by simpa using cut_bound p
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans he)
        (by positivity : 0 ≤ W^2*(2*W^4*√(N:ℝ)))).trans_eq (by ring)

end SpectralChen.Boxes