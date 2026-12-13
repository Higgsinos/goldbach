import SpectralChen.DispersionSmall
import SpectralChen.DispersionLift

/-!
# Summing over the complementary divisor
-/

noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter
open scoped Classical ComplexConjugate
variable {N q : ℕ} {Z : ℝ} {b : Band}

def pairCost (b : Band) (N : ℕ) (Z : ℝ) (h : ℕ) (r : ℕ+) :=
  (∑ ξ ∈ primitiveChars r, ‖primitiveBand b N h (longSet b N Z) r ξ‖) /
      (h*(r:ℕ)).totient

def modulusCost (b : Band) (N : ℕ) (Z : ℝ) (q : ℕ) :=
  ∑ r ∈ q.divisors.attach with 1 < r.val,
    pairCost b N Z (q/r.val) ⟨r.val,Nat.pos_of_mem_divisors r.property⟩

theorem remainder_bound [NeZero q] (b : Band) (N : ℕ) (Z : ℝ) :
    ‖remainder b N Z q‖ ≤ modulusCost b N Z q := by
  rw [remainder, norm_div, Complex.norm_natCast]
  refine le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
  rw [← filter_ne' univ 1, sum_filter, conductor_sum, sum_div, modulusCost, sum_filter]
  refine sum_le_sum fun r _ => ?_
  have hd := Nat.dvd_of_mem_divisors r.property
  have hp := Nat.pos_of_mem_divisors r.property
  by_cases hr : 1 < r.val
  · rw [ite_eq_left hr]
    unfold pairCost
    change _ ≤ (∑ ξ ∈ primitiveChars r.val,
      ‖primitiveBand b N (q/r.val) (longSet b N Z) r.val ξ‖) / (q/r.val*r.val).totient
    rw [Nat.div_mul_cancel hd]
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
    intro ξ hξ
    have hne : changeLevel hd ξ ≠ 1 := by
      intro he
      have hh := induced_conductor ξ (mem_filter.mp hξ).2 hd
      rw [he,conductor_one] at hh
      exact hr.ne hh
    rw [ite_eq_left hne, norm_mul, RCLike.norm_conj,
      qBand_induced (Nat.mul_div_cancel' hd).symm]
    exact mul_le_of_le_one_left (norm_nonneg _) ((changeLevel hd ξ).norm_le_one _)
  · rw [ite_eq_right hr, sum_eq_zero, zero_div]
    intro ξ hξ
    have he : changeLevel hd ξ = 1 := by
      rw [eq_one_iff_conductor_eq_one, induced_conductor ξ (mem_filter.mp hξ).2 hd]
      omega
    simp [he]

abbrev Occurrence := Σ q : ℕ, {r // r ∈ q.divisors}

def occurrences (N : ℕ) : Finset Occurrence :=
  (moduli N).sigma (fun q => q.divisors.attach.filter (fun r => 1 < r.val))

def separate (x : Occurrence) : ℕ × ℕ+ :=
  (x.1/x.2.val,⟨x.2.val,Nat.pos_of_mem_divisors x.2.property⟩)

theorem separate_mul (x : Occurrence) : (separate x).1 * ((separate x).2:ℕ) = x.1 :=
  Nat.div_mul_cancel (Nat.dvd_of_mem_divisors x.2.property)

theorem separate_injective : Function.Injective separate := by
  intro x y he
  have hq : x.1 = y.1 := by rw [← separate_mul x, ← separate_mul y, he]
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a = c at hq
  subst c
  have hd : b.val = d.val := congrArg (fun z : ℕ × ℕ+ => (z.2:ℕ)) he
  exact congrArg (Sigma.mk a) (Subtype.ext hd)

def conductors (N : ℕ) := (occurrences N).image fun x => (separate x).2

theorem occurrence_bounds (p : Prepared b N Z) {x : Occurrence} (hx : x ∈ occurrences N) :
    (separate x).1 ∈ Icc 1 N ∧ 1 < ((separate x).2:ℕ) ∧
    ((separate x).2:ℕ) ≤ N ∧ Z^80*(((separate x).2:ℕ):ℝ)^2 ≤ N := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have he := Nat.dvd_of_mem_divisors x.2.property
  have h₃ := Nat.le_of_dvd h₁ he
  refine ⟨mem_Icc.mpr ⟨Nat.div_pos h₃ (separate x).2.pos,
    (Nat.div_le_self _ _).trans h₂⟩,(mem_filter.mp hr).2,h₃.trans h₂,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr h₃) 2) (by positivity)).trans (p.hR _ hq)

theorem total_cost (p : Prepared b N Z) :
    (∑ q ∈ moduli N, modulusCost b N Z q) ≤ 321*N/Z^35 := by
  have hz := p.pos
  let G (z : ℕ × ℕ+) := pairCost b N Z z.1 z.2
  have hr : ∀ r ∈ conductors N, 1 < (r:ℕ) ∧ (r:ℕ) ≤ N ∧
      Z^80*((r:ℕ):ℝ)^2 ≤ N := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (occurrence_bounds p hx).2
  calc
    _ = ∑ x ∈ occurrences N, G (separate x) := by rw [occurrences, sum_sigma]; rfl
    _ ≤ ∑ z ∈ Icc 1 N ×ˢ conductors N, G z := by
      apply sum_le_sum_of_injOn separate separate_injective.injOn
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨(occurrence_bounds p hx).1,mem_image_of_mem _ hx⟩
      · exact fun _ _ => le_rfl
      · intro z _ _
        unfold G pairCost
        positivity
    _ ≤ ∑ h ∈ Icc 1 N, (1/(h.totient:ℝ)) * (321*N/Z^36) := by
      rw [sum_product]
      exact sum_le_sum fun h hh => all_cost p hh hr
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right p.harmonic (by positivity :
        0 ≤ 321*N/Z^36)).trans_eq (by field_simp)

end SpectralChen.Mixed