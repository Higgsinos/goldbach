import SpectralChen.DispersionHigh

/-!
# The small-conductor contribution

Orthogonality at the original modulus retains the complementary factor
in both coprimality conditions. For small primitive conductors the
interval estimate alone is sufficient.
-/

noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

set_option maxRecDepth 4000

variable {N h r : ℕ} {Z : ℝ} {b : Band}

theorem card_real (S : Finset ℕ) {A : ℝ} (ha : 0 ≤ A)
    (hs : ∀ i ∈ S, 1 ≤ i ∧ (i:ℝ) ≤ A) : (S.card:ℝ) ≤ A := by
  have h₁ : S ⊆ Icc 1 ⌊A⌋₊ := fun i hi =>
    mem_Icc.mpr ⟨(hs i hi).1,Nat.le_floor (hs i hi).2⟩
  have h₂ : S.card ≤ ⌊A⌋₊ := (card_le_card h₁).trans_eq (by simp)
  exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le ha)

theorem long_card (p : Prepared b N Z) :
    ((longSet b N Z).card:ℝ) ≤ N/Z^400 := by
  have hz := p.pos
  refine card_real _ (by positivity) fun i hi => ?_
  have hd := long_sub b N Z hi
  exact ⟨(Band.mem.mp hd).1.1,(le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact p.hL i hd)⟩

theorem low_interval [NeZero r] (p : Prepared b N Z) (hh : h ∈ Icc 1 N)
    (hr : 1 < r) (hl : (r:ℝ) ≤ Z^40) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (m n : ℕ) :
    ‖twisted (Ioc m n) (cutRight N h) χ‖ ≤ Z^82 := by
  have hz := p.pos
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hn := p.npos
  have hne : χ ≠ 1 := by
    intro he
    have hc : χ.conductor = r := hχ
    exact hr.ne (by rw [← hc, he, conductor_one])
  have ht : tau (N*h) ≤ Z^2 := (tau_mul _ _).trans (by
    rw [sq]
    exact mul_le_mul p.tauN (p.ht h hp (mem_Icc.mp hh).2)
      (tau_nonneg _) hz.le)
  have he : twisted (Ioc m n) (cutRight N h) χ =
      ∑ i ∈ Ioc m n with i.Coprime (N*h), χ i := by
    simp [twisted, cutRight, sum_filter, ite_mul]
  rw [he,coprime_interval_eq χ (show N*h ≠ 0 by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (N*h).divisors, Z^80 := by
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
      have hsqrt : √(r:ℝ) ≤ r := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hg : 1+Real.log r ≤ (r:ℝ) := by linarith [log_le_sub_one_of_pos (show 0 < (r:ℝ) by positivity)]
      refine (primitive_interval hχ hne _ _).trans ?_
      exact (mul_le_mul (hsqrt.trans hl) (hg.trans hl)
        (by have := log_nonneg hr'; positivity) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ Z^80)).trans_eq (by ring)

theorem low_primitive [NeZero r] (p : Prepared b N Z) (hh : h ∈ Icc 1 N)
    (hr : 1 < r) (hl : (r:ℝ) ≤ Z^40) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) :
    ‖primitiveBand b N h (longSet b N Z) r χ‖ ≤ N / Z^317 := by
  have hz := p.pos
  unfold primitiveBand productWindow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ longSet b N Z, Z^83 := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul,norm_mul]
      exact (mul_le_mul (mul_le_mul (cutLeft_bound p h (long_sub b N Z hd))
        (χ.norm_le_one _) (norm_nonneg _) hz.le) (low_interval p hh hr hl χ hχ _ _)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (long_card p) (by positivity : 0 ≤ Z^83)).trans_eq
        (by field_simp)

theorem low_cost (p : Prepared b N Z) (hh : h ∈ Icc 1 N)
    {T : Finset ℕ+} (ht : ∀ r ∈ T, 1 < (r:ℕ) ∧ ((r:ℕ):ℝ) ≤ Z^40) :
    blockCost T h (primitiveBand b N h (longSet b N Z)) ≤
      (1/(h.totient:ℝ)) * (N/Z^277) := by
  have hz := p.pos
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hp' : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hc : (T.card:ℝ) ≤ Z^40 := by
    rw [← card_image_of_injective T PNat.coe_injective]
    refine card_real _ (by positivity) fun i hi => ?_
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact ⟨r.pos,(ht _ hr).2⟩
  calc
    _ ≤ ∑ _ ∈ T, (1/(h.totient:ℝ)) * (N/Z^317) := by
      refine sum_le_sum fun r hr => ?_
      have ht' := ht r hr
      have hq : 0 < (((h*(r:ℕ)).totient):ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hp r.pos)
      rw [div_le_iff₀ hq]
      have hn : (primitiveChars r).card ≤ (r:ℕ).totient := by
        refine (card_le_univ _).trans_eq ?_
        rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
      refine (sum_le_sum fun χ hχ => low_primitive p hh ht'.1 ht'.2 χ
        (mem_filter.mp hχ).2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((r:ℕ).totient:ℝ)*(N/Z^317) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
        _ = (1/(h.totient:ℝ)) * (N/Z^317) * ((h.totient:ℝ) * (r:ℕ).totient) :=
          by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_super_multiplicative h (r:ℕ)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity :
        0 ≤ 1/(h.totient:ℝ) * (N/Z^317))).trans_eq ?_
      field_simp

theorem all_cost (p : Prepared b N Z) (hh : h ∈ Icc 1 N)
    {T : Finset ℕ+} (ht : ∀ r ∈ T, 1 < (r:ℕ) ∧ (r:ℕ) ≤ N ∧
      Z^80*((r:ℕ):ℝ)^2 ≤ N) :
    blockCost T h (primitiveBand b N h (longSet b N Z)) ≤
      (1/(h.totient:ℝ)) * (321*N/Z^36) := by
  have hz := p.pos
  let f (r : ℕ+) := ((r:ℕ):ℝ) ≤ Z^40
  have ha := low_cost p hh (T:=T.filter f) (fun r hr =>
    ⟨(ht r (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩)
  have hb := high_cost p (h:=h) (mem_Icc.mp hh).1 (T:=T.filter (fun r => ¬f r))
    (fun r hr => by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
      exact ⟨(ht _ h₁).2.1, le_of_not_ge h₂, (ht _ h₁).2.2⟩)
  unfold blockCost
  rw [← sum_filter_add_sum_filter_not _ f]
  refine (add_le_add ha hb).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm : (N:ℝ)/Z^277 ≤ N/Z^36 := div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ p.one (by decide))
  exact (add_le_add_left hm _).trans_eq (by field_simp; ring)

end SpectralChen.Mixed