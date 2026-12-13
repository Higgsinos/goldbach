import SpectralChen.DivisorDyadic
import SpectralChen.LargeSieveMultiplicative

/-!
# Simultaneous conductor and modulus blocks

We reindex a pair consisting of a modulus and a divisor by the
complementary divisor and the conductor. For a given complementary
divisor, the large sieve acts on a single Liouville coefficient sequence.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset DirichletCharacter
open scoped Classical

def liouvilleCoeff (N h n : ℕ) : ℂ :=
  if n.Coprime (N*h) then (ArithmeticFunction.liouville n : ℂ) else 0

theorem liouvilleCoeff_bound (N h n : ℕ) : ‖liouvilleCoeff N h n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [liouvilleCoeff, hn]
  simp [liouvilleCoeff, ArithmeticFunction.liouville_apply hn, norm_pow, apply_ite norm]
  split <;> norm_num

theorem quotient_twisted {r : ℕ} (N h : ℕ) (s : Finset ℕ) (χ : DirichletCharacter ℂ r) :
    primitiveQuotient N h s χ = twisted s (liouvilleCoeff N h) χ := by
  simp [primitiveQuotient, sum_filter, twisted, liouvilleCoeff, ite_mul]

def primitiveMoment (N h i j r : ℕ) : ℝ :=
  ∑ χ ∈ primitiveChars r, ‖primitiveQuotient N h (Ico i j) χ‖^2

theorem primitiveMoment_nonneg (N h i j r : ℕ) : 0 ≤ primitiveMoment N h i j r :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem primitiveMoment_bound (T : Finset ℕ+) {P M : ℕ} (hP : 0 < P) (hM : 0 < M)
    (hT : ∀ r ∈ T, (r:ℕ) ≤ P) (N h : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M+1) :
    (∑ r ∈ T, ((r:ℕ):ℝ) / (r:ℕ).totient * primitiveMoment N h i j r) ≤
      ((P:ℝ)^2 + 4*Real.pi*M) * ((j:ℝ) - i) := by
  simp only [primitiveMoment, quotient_twisted]
  refine (multiplicative hP hT (Ico i j) (liouvilleCoeff N h) hM
    (fun n hn => by have := mem_Ico.mp hn; omega)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ Ico i j, (1:ℝ) := sum_le_sum fun n _ =>
      by simpa using pow_le_pow_left₀ (norm_nonneg _) (liouvilleCoeff_bound N h n) 2
    _ = _ := by simp [Nat.cast_sub hij]

abbrev DivisorPair := Σ q : ℕ+, {r // r ∈ (q:ℕ).divisors}

def splitPair (p : DivisorPair) : ℕ × ℕ+ :=
  ((p.1:ℕ) / p.2.val, ⟨p.2.val, Nat.pos_of_mem_divisors p.2.property⟩)

theorem recover_pair (p : DivisorPair) :
    ((splitPair p).2:ℕ) * (splitPair p).1 = (p.1:ℕ) :=
  Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors p.2.property)

theorem splitPair_injective : Function.Injective splitPair := by
  intro p p' he
  have hq : p.1 = p'.1 := PNat.coe_injective (by
    rw [← recover_pair p, ← recover_pair p', he])
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := p'
  change a = c at hq
  subst c
  have hd : b.val = d.val := congrArg (fun z : ℕ × ℕ+ => (z.2:ℕ)) he
  exact congrArg (Sigma.mk a) (Subtype.ext hd)

def levelPairs (Q T : Finset ℕ+) : Finset DivisorPair :=
  Q.sigma (fun q => (q:ℕ).divisors.attach.filter (fun d =>
    d.val ∈ T.image (fun r : ℕ+ => (r:ℕ))))

def coeffWeight (D q : ℕ) : ℝ := (1 + (D:ℝ)/q)/q.totient

def pairCost (N D i j : ℕ) (p : DivisorPair) : ℝ :=
  coeffWeight D p.1 * primitiveMoment N ((p.1:ℕ)/p.2.val) i j p.2.val

theorem sum_pairCost (Q T : Finset ℕ+) (N D i j : ℕ) :
    (∑ q ∈ Q, coeffWeight D q * blockMoment q N (T.image (fun r : ℕ+ => (r:ℕ))) i j) =
    ∑ p ∈ levelPairs Q T, pairCost N D i j p := by
  rw [levelPairs, sum_sigma]
  apply sum_congr rfl
  intro q _
  unfold blockMoment
  rw [← sum_filter, mul_sum]
  rfl

theorem splitPair_maps {Q T : Finset ℕ+} {p : DivisorPair} (hp : p ∈ levelPairs Q T) :
    (splitPair p).2 ∈ T := by
  obtain ⟨r,hr,he⟩ := mem_image.mp (mem_filter.mp (mem_sigma.mp hp).2).2
  have he' : r = (splitPair p).2 := PNat.coe_injective he
  rwa [← he']

theorem splitPair_bound {Q T : Finset ℕ+} {p : DivisorPair} (hp : p ∈ levelPairs Q T)
    {D : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A) (hT : ∀ r ∈ T, R ≤ (r:ℕ)) :
    coeffWeight D p.1 ≤ (A / R) * (1 / ((splitPair p).1.totient:ℝ)) *
        (((splitPair p).2:ℕ):ℝ) / ((splitPair p).2:ℕ).totient := by
  let r := ((splitPair p).2:ℕ)
  let h := (splitPair p).1
  have he : r*h = (p.1:ℕ) := recover_pair p
  have hr : 0 < r := (splitPair p).2.pos
  have hh : 0 < h := Nat.pos_of_ne_zero fun e =>
    (p.1.pos.ne' (by rw [← he, e, mul_zero]))
  have hφ : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hψ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have ht : (r.totient:ℝ) * h.totient ≤ ((p.1:ℕ).totient:ℝ) := by
    exact_mod_cast (he ▸ Nat.totient_super_multiplicative r h :
      r.totient * h.totient ≤ (p.1:ℕ).totient)
  have hm : R ≤ (r:ℝ) := hT _ (splitPair_maps hp)
  calc
    _ ≤ A / ((r.totient:ℝ) * h.totient) :=
      div_le_div₀ hA (hQ _ (mem_sigma.mp hp).1) (by positivity) ht
    _ ≤ A / ((r.totient:ℝ) * h.totient) * ((r:ℝ)/R) :=
      le_mul_of_one_le_right (by positivity) ((one_le_div hR).mpr hm)
    _ = _ := by
      change _ = A / R * (1 / (h.totient:ℝ)) * r / r.totient
      ring

theorem modulus_block (Q T : Finset ℕ+) (H : Finset ℕ)
    {N D P M : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hP : 0 < P) (hM : 0 < M)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ)) (hT' : ∀ r ∈ T, (r:ℕ) ≤ P)
    (hH : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) → (q:ℕ)/(r:ℕ) ∈ H)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M+1) :
    (∑ q ∈ Q, coeffWeight D q * blockMoment q N (T.image (fun r : ℕ+ => (r:ℕ))) i j) ≤
    (A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*M) * ((j:ℝ) - i) := by
  rw [sum_pairCost]
  let G (z : ℕ × ℕ+) :=
    (A / R) * (1/(z.1.totient:ℝ)) * ((((z.2:ℕ):ℝ) / (z.2:ℕ).totient) *
      primitiveMoment N z.1 i j z.2)
  calc
    _ ≤ ∑ z ∈ H ×ˢ T, G z := by
      apply sum_le_sum_of_injOn splitPair splitPair_injective.injOn
      · intro z hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        have hrt := splitPair_maps hp
        exact mem_product.mpr ⟨hH p.1 (mem_sigma.mp hp).1 _ hrt
          (Nat.dvd_of_mem_divisors p.2.property), hrt⟩
      · intro p hp
        unfold pairCost G
        have he := mul_le_mul_of_nonneg_right (splitPair_bound hp hA hR hQ hT)
          (primitiveMoment_nonneg N (splitPair p).1 i j (splitPair p).2)
        apply le_trans he
        exact le_of_eq (by simp only [mul_assoc, mul_div_assoc])
      · intro z _ _
        unfold G
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (primitiveMoment_nonneg _ _ _ _ _))
    _ ≤ _ := by
      rw [sum_product, mul_sum, sum_mul, sum_mul]
      apply sum_le_sum
      intro h _
      dsimp only [G]
      rw [← mul_sum, mul_assoc (A / R * (1/(h.totient:ℝ)))]
      exact mul_le_mul_of_nonneg_left (primitiveMoment_bound T hP hM hT' N h hij hj)
        (by positivity)

/-- Joint moving-interval estimate for an entire block of moduli and
conductors. The set H need only contain the complementary divisors which
actually occur in the block. -/
theorem rectangle_moment (Q T : Finset ℕ+) (H : Finset ℕ) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ)
    {P : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (hP : 0 < P)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ)) (hT' : ∀ r ∈ T, (r:ℕ) ≤ P)
    (hH : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) → (q:ℕ)/(r:ℕ) ∈ H)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k) :
    (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
        ‖blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2) ≤
    4*((k:ℝ)+1)^2 * ((A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*2^k)) * 2^k := by
  let C := T.image (fun r : ℕ+ => (r:ℕ))
  let S := Q.sigma (fun q => (Ico D (2*D)).filter fun d : ℕ => d.Coprime (q:ℕ))
  let F (x : Σ _ : ℕ+, ℕ) := blockKernel x.1 N C x.2
  let cost := (A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*2^k)
  have hf : ∀ x ∈ S, Consecutive (F x) := fun _ _ _ _ _ h₁ h₂ =>
    divisor_additive _ _ _ h₁ h₂
  have ht : ∀ x ∈ S, 1 ≤ m x.1 x.2 ∧ m x.1 x.2 ≤ n x.1 x.2 ∧ n x.1 x.2 ≤ 1+2^k := by
    intro x hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    exact hm _ hq _ (mem_filter.mp hd).1 (mem_filter.mp hd).2
  have hc : ∀ i j, 1 ≤ i → i < j → j ≤ 1+2^k →
      ∑ x ∈ S, energy (F x) i j ≤ cost * ((j:ℝ)-i) := by
    intro i j _ hij hj
    have hb := modulus_block Q T H (N:=N) hA hR hP (M:=2^k)
      (by positivity) hQ hT hT' hH hij.le (by omega)
    push_cast at hb
    unfold S
    rw [sum_sigma]
    exact (sum_le_sum (fun q (_ : q ∈ Q) => dParseval_quotient (q:=(q:ℕ)) N D
      (Ico i j) C)).trans hb
  have h := tree_consolidation S F hf k 1 (fun x => m x.1 x.2) (fun x => n x.1 x.2) ht cost hc
  unfold S at h
  rw [sum_sigma] at h
  exact h

end SpectralChen.LargeSieve
