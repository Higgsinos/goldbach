import SpectralChen.PrincipalCharacter

/-! # Conductor blocks of reflection at twice an odd prime or its square

The conductor loses the factor two because reduction to the odd modulus
preserves the number of characters. Conjugation pairs the signed terms
inside each block, so the full complex sum has zero imaginary part.
-/

noncomputable section
namespace SpectralChen.Matrix
open LargeSieve Filter DirichletCharacter
open scoped Classical ComplexConjugate

variable {N ℓ : ℕ} [NeZero N] [NeZero ℓ]

def conductorChars (N : ℕ) [NeZero N] (r : ℕ) : Finset (DirichletCharacter ℂ N) :=
  Finset.univ.filter fun χ => χ.conductor = r

omit [NeZero N] in
private theorem transform_inv (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) :
    conj (unitTransform (center N) J χ) = unitTransform (center N) J χ⁻¹ := by
  rw [unitTransform,unitTransform,map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_mul,Complex.conj_ofReal,← conj_char]

omit [NeZero N] in
private theorem tensor_inv (J D : ℕ → ℝ) (χ : DirichletCharacter ℂ N) :
    conj (signedTensor J D χ) = signedTensor J D χ⁻¹ := by
  rw [signedTensor,signedTensor,map_mul,map_mul,conj_char,transform_inv,← transform_inv D χ]

omit [NeZero N] in
private theorem signed_inv (χ : DirichletCharacter ℂ N) :
    conj ((reflectedWaves N).signedKernel χ) = (reflectedWaves N).signedKernel χ⁻¹ := by
  simp only [WaveData.signedKernel,map_sub,map_mul,map_div₀,map_ofNat,tensor_inv]

omit [NeZero N] in
theorem signedMass_real (s : Finset (DirichletCharacter ℂ N))
    (h : ∀ χ ∈ s, χ⁻¹ ∈ s) : (signedMass s).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [signedMass,map_div₀,map_mul,Complex.conj_ofReal,map_natCast,map_sum]
  congr 1
  refine Finset.sum_bij' (fun χ _ => χ⁻¹) (fun χ _ => χ⁻¹) h h
    (fun χ _ => inv_inv χ) (fun χ _ => inv_inv χ) (fun χ _ => signed_inv χ)

theorem conductorMass_real (N r : ℕ) [NeZero N] :
    (signedMass (conductorChars N r)).im = 0 := by
  apply signedMass_real
  intro χ hχ
  simpa [conductorChars,conductor_inv] using hχ

theorem highMass_real (N : ℕ) [NeZero N] (δ : ℝ) :
    (signedMass (highChars N δ)).im = 0 := by
  apply signedMass_real
  intro χ hχ
  simpa [highChars,conductor_inv] using hχ

theorem middleMass_real (N : ℕ) [NeZero N] (δ : ℝ) :
    (signedMass (middleChars N δ)).im = 0 := by
  apply signedMass_real
  intro χ hχ
  simpa [middleChars,conductor_inv] using hχ

theorem conductor_dvd_odd (ho : Odd ℓ) (χ : DirichletCharacter ℂ (2*ℓ)) :
    χ.conductor ∣ ℓ := by
  have hc : Fintype.card (DirichletCharacter ℂ ℓ) =
      Fintype.card (DirichletCharacter ℂ (2*ℓ)) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      card_eq_totient_of_hasEnoughRootsOfUnity,card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_mul ho.coprime_two_left]
    simp
  have hs := (changeLevel_injective (R := ℂ) (dvd_mul_left ℓ 2)).surjective_of_finite
    (Fintype.equivOfCardEq hc)
  obtain ⟨ξ,rfl⟩ := hs χ
  rw [conductor_changeLevel]
  exact ξ.conductor_dvd_level

private lemma middle_half_iff (χ : DirichletCharacter ℂ N) :
    χ ∈ middleChars N (1/2) ↔ 1 < χ.conductor ∧ χ.conductor^2 ≤ N := by
  rw [middleChars,Finset.mem_filter,and_iff_right (Finset.mem_univ χ),
    show (1:ℝ)-1/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow,
    Real.le_sqrt (by positivity) (by positivity)]
  norm_cast

private lemma high_half_iff (χ : DirichletCharacter ℂ N) :
    χ ∈ highChars N (1/2) ↔ N < χ.conductor^2 := by
  rw [highChars,Finset.mem_filter,and_iff_right (Finset.mem_univ χ),
    show (1:ℝ)-1/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow,
    Real.sqrt_lt (by positivity) (by positivity)]
  norm_cast

private lemma two_lt_sq {l : ℕ} (hl : 3 ≤ l) : 2*l < l^2 := by
  rw [sq]
  exact Nat.mul_lt_mul_of_pos_right hl (by omega)

private lemma prime_cases (hp : ℓ.Prime) (hl : 3 ≤ ℓ)
    (χ : DirichletCharacter ℂ (2*ℓ)) : χ.conductor = 1 ∨ χ.conductor = ℓ :=
  (Nat.dvd_prime hp).mp (conductor_dvd_odd (hp.odd_of_ne_two (by omega)) χ)

private lemma square_cases (hp : ℓ.Prime) (hl : 3 ≤ ℓ)
    (χ : DirichletCharacter ℂ (2*ℓ^2)) :
    χ.conductor = 1 ∨ χ.conductor = ℓ ∨ χ.conductor = ℓ^2 := by
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow hp).mp
    (conductor_dvd_odd ((hp.odd_of_ne_two (by omega)).pow) χ)
  interval_cases k <;> simp [h]

theorem middle_twice_prime (hp : ℓ.Prime) (hl : 3 ≤ ℓ) :
    middleChars (2*ℓ) (1/2) = ∅ := by
  ext χ
  simp only [middle_half_iff,Finset.notMem_empty,iff_false]
  rcases prime_cases hp hl χ with h|h
  · simp [h]
  · simp [h,not_le.mpr (two_lt_sq hl)]

theorem high_twice_prime (hp : ℓ.Prime) (hl : 3 ≤ ℓ) :
    highChars (2*ℓ) (1/2) = conductorChars (2*ℓ) ℓ := by
  ext χ
  rw [high_half_iff,conductorChars,Finset.mem_filter,and_iff_right (Finset.mem_univ χ)]
  rcases prime_cases hp hl χ with h|h
  · rw [h,one_pow]; omega
  · simp [h,two_lt_sq hl]

theorem nonprincipal_twice_prime (hp : ℓ.Prime) (hl : 3 ≤ ℓ) :
    conductorChars (2*ℓ) ℓ = Finset.univ.erase 1 := by
  ext χ
  simp only [conductorChars,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_erase,and_true,ne_eq,χ.eq_one_iff_conductor_eq_one]
  rcases prime_cases hp hl χ with h|h <;> omega

theorem middle_twice_square (hp : ℓ.Prime) (hl : 3 ≤ ℓ) :
    middleChars (2*ℓ^2) (1/2) = conductorChars (2*ℓ^2) ℓ := by
  have hs : 3 ≤ ℓ^2 := by nlinarith
  ext χ
  rw [middle_half_iff,conductorChars,Finset.mem_filter,and_iff_right (Finset.mem_univ χ)]
  rcases square_cases hp hl χ with h|h|h
  · rw [h,one_pow]; omega
  · rw [h]; omega
  · rw [h]
    have := two_lt_sq hs
    have := two_lt_sq hl
    omega

theorem high_twice_square (hp : ℓ.Prime) (hl : 3 ≤ ℓ) :
    highChars (2*ℓ^2) (1/2) = conductorChars (2*ℓ^2) (ℓ^2) := by
  have hs : 3 ≤ ℓ^2 := by nlinarith
  ext χ
  rw [high_half_iff,conductorChars,Finset.mem_filter,and_iff_right (Finset.mem_univ χ)]
  rcases square_cases hp hl χ with h|h|h
  · rw [h,one_pow]; omega
  · rw [h]
    have := two_lt_sq hl
    omega
  · simp [h,two_lt_sq hs]

theorem exact_twice_prime (hp : ℓ.Prime) (hl : 3 ≤ ℓ) :
    signedMass (conductorChars (2*ℓ) ℓ) =
      (((reflectedWaves (2*ℓ)).net (2*ℓ) (H (2*ℓ)) -
        principalFraction (2*ℓ) * independent (2*ℓ) : ℝ) : ℂ) := by
  rw [← high_twice_prime hp hl,conductor_split (by norm_num) (by omega),
    middle_twice_prime hp hl]
  simp [signedMass]

theorem exact_twice_square (hp : ℓ.Prime) (hl : 3 ≤ ℓ) :
    signedMass (conductorChars (2*ℓ^2) (ℓ^2)) =
      (((reflectedWaves (2*ℓ^2)).net (2*ℓ^2) (H (2*ℓ^2)) -
        principalFraction (2*ℓ^2) * independent (2*ℓ^2) : ℝ) : ℂ) -
      signedMass (conductorChars (2*ℓ^2) ℓ) := by
  rw [← high_twice_square hp hl,conductor_split (by norm_num) (by nlinarith),
    middle_twice_square hp hl,Complex.ofReal_sub]

/-- A numerical tolerance requiring only a lower estimate on the full sum
and upper estimates on the principal and intermediate contributions. -/
private lemma top_margin {d e : ℝ} (he : Even N) (hd : 0.001602 ≤ d)
    (hn : d - 0.000003 < (reflectedWaves N).net N (H N))
    (hi : independent N < d + 0.000003) (hm : e ≤ 0.000003) :
    1/6000 < (reflectedWaves N).net N (H N) - principalFraction N * independent N - e := by
  have hw := mul_le_mul_of_nonneg_left hi.le (fraction_nonneg N)
  linarith only [hw,hn,hm,residual_fraction (NeZero.ne N) he hd,fraction_le (NeZero.ne N) he]

/-- No intermediate estimate is needed at twice an odd prime. -/
theorem bound_twice_prime (hp : ℓ.Prime) (hl : 3 ≤ ℓ) {d : ℝ} (hd : 0.001602 ≤ d)
    (hn : d - 0.000003 < (reflectedWaves (2*ℓ)).net (2*ℓ) (H (2*ℓ)))
    (hi : independent (2*ℓ) < d + 0.000003) :
    1/6000 < (signedMass (conductorChars (2*ℓ) ℓ)).re := by
  rw [exact_twice_prime hp hl,Complex.ofReal_re]
  simpa using top_margin (even_two_mul ℓ) hd hn hi (by norm_num : (0:ℝ) ≤ 0.000003)

/-- For the square only the characters of conductor exactly ℓ intervene. -/
theorem bound_twice_square (hp : ℓ.Prime) (hl : 3 ≤ ℓ) {d : ℝ} (hd : 0.001602 ≤ d)
    (hn : d - 0.000003 < (reflectedWaves (2*ℓ^2)).net (2*ℓ^2) (H (2*ℓ^2)))
    (hi : independent (2*ℓ^2) < d + 0.000003)
    (hm : (signedMass (conductorChars (2*ℓ^2) ℓ)).re ≤ 0.000003) :
    1/6000 < (signedMass (conductorChars (2*ℓ^2) (ℓ^2))).re := by
  rw [exact_twice_square hp hl,Complex.sub_re,Complex.ofReal_re]
  exact top_margin (even_two_mul (ℓ^2)) hd hn hi hm

theorem family_positive
    (h : ∀ᶠ N : ℕ in evenInfinity, ∀ [NeZero N],
      1/6000 < (signedMass (highChars N (1/2))).re) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ℓ.Prime →
        1/6000 < (signedMass (conductorChars (2*ℓ) ℓ)).re ∧
        1/6000 < (signedMass (conductorChars (2*ℓ^2) (ℓ^2))).re := by
  obtain ⟨M,hM⟩ := eventually_even_iff.mp h
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 3] with ℓ hℓ hl
  intro _ hp
  rw [← high_twice_prime hp hl,← high_twice_square hp hl]
  exact ⟨hM _ (by omega) (even_two_mul ℓ),hM _ (by nlinarith) (even_two_mul (ℓ^2))⟩

/- The principal fraction is constant across all powers of a fixed odd prime. -/
omit [NeZero ℓ] in
theorem fraction_twice_power (hp : ℓ.Prime) (hl : 3 ≤ ℓ) {k : ℕ} (hk : k ≠ 0) :
    principalFraction (2*ℓ^k) =
      (ℓ:ℝ)*(ℓ-2)/(2*primeProduct*((ℓ:ℝ)-1)^2) := by
  have hf : (2*ℓ^k).primeFactors = {2,ℓ} := by
    rw [Nat.primeFactors_mul (by decide) (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow hk hp,Nat.prime_two.primeFactors]
    simp
  have h2 : 2 < ℓ := hl
  have hm : 2 ∉ ({ℓ} : Finset ℕ) := by simp [ne_of_lt h2]
  have hfilter : ({2,ℓ} : Finset ℕ).filter (fun p => 2 < p) = {ℓ} := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    omega
  have hpos : 2 < (ℓ:ℝ) := by exact_mod_cast h2
  have hpp : 0 < primeProduct := by linarith [primeProduct_lower]
  have ha : 0 < (ℓ:ℝ)-1 := by linarith
  have hb : 0 < (ℓ:ℝ)-2 := by linarith
  have hc : 0 < 1-(ℓ:ℝ)⁻¹ := by
    rw [← one_div,sub_pos,div_lt_iff₀ (by linarith : 0 < (ℓ:ℝ))]
    linarith
  rw [principalFraction,totient_real,singularSeries,localCorrection,hf,hfilter,
    Finset.prod_insert hm,Finset.prod_singleton,Finset.prod_singleton]
  push_cast
  field_simp
  ring

end SpectralChen.Matrix
