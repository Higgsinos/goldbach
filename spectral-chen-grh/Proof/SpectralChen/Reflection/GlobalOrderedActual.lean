import SpectralChen.Reflection.GlobalOrderedSpectrum

/-!
# The two projections of the ordered product

`residue_eq` identifies the inverse transform at the unit N.
`reference_eq` extracts its constant character, with the coprimality
test on the short prime intact. Their difference is estimated by the
orthogonal projection in `Fourier.Rectangle.centered_bound` and the
spacing of the odd integers in each residue class.
-/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory SpectralChen.Intervals.Fourier
variable (c : Cell) {N d : ℕ} {D : ℝ}

theorem short_odd (hz : 2 ≤ c.z) (N : ℕ) : ∀ q ∈ c.short N, Odd q := by
  intro q hq
  obtain ⟨_,hp,hl,_⟩ := mem_filter.mp hq
  exact hp.odd_of_ne_two (by intro h; subst q; norm_num at hl; linarith)

theorem short_le (N : ℕ) : ∀ q ∈ c.short N, q ≤ c.Q :=
  fun _ hq => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)

theorem long_unit (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ P D) :
    ∀ r ∈ c.long, r.Coprime d := by
  intro r hr
  have hu := prime_unit hD (mem_filter.mp hr).2.1 (hY.trans_lt (c.long_gt hr))
  exact hu.of_dvd_right (hd.trans (dvd_mul_left _ _))

theorem modulus_odd (hd : d ∣ P D) : Odd d := by
  have hp : Odd (P D) := by
    unfold P
    apply Finset.prod_induction _ Odd
    · exact fun _ _ ha hb => ha.mul hb
    · exact odd_one
    intro p hp
    obtain ⟨_,hp',hl⟩ := mem_filter.mp hp
    exact hp'.odd_of_ne_two (by omega)
  exact hp.of_dvd_nat hd

def smooth (τ : ℝ) (p : ℕ) := (c.G (log p):ℂ) * Fourier.mellin τ p

def cost (N d : ℕ) :=
  Real.sqrt (Fourier.mass (c.short N) + spacing (c.short N) c.Q / d)

theorem T9 (hz : 2 ≤ c.z) (hd : d ∣ P D) (N : ℕ) (τ : ℝ) [NeZero d] :
    (∑ χ : DirichletCharacter ℂ d, ‖twist (c.short N) (Fourier.mellin τ) χ‖^2) /
      (d.totient:ℝ) ≤ Fourier.mass (c.short N) + spacing (c.short N) c.Q / d :=
  mellin_second_moment (modulus_odd hd) (c.short_odd hz N) (c.short_le N) τ

theorem actual (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (τ : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist c.long (c.smooth τ) χ‖ ≤ K) :
    ‖(c.rectangle N τ).original N d - (c.rectangle N τ).main d‖ ≤ c.cost N d * K^2 := by
  have ho := modulus_odd hd
  have : NeZero d := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  exact (c.rectangle N τ).actual_bound ho hc (c.long_unit hD hY hd) (c.short_odd hz N)
    (c.short_le N) (fun p _ => (Fourier.mellin_norm τ p).le) hk ht

def residue (N d u : ℕ) : ℝ := if (N:ZMod d) = u then 1 else 0

def reference (d u : ℕ) : ℝ := if u.Coprime d then 1/(d.totient:ℝ) else 0

theorem residue_eq (N d : ℕ) (τ : ℝ) :
    c.integrand N (residue N d) τ =
      (c.rectangle N τ).original N d * c.transform N τ := by
  simp only [integrand,sample,sum_product,Rectangle.original,rectangle,sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  dsimp only [multiplier,prod,wave,residue]
  simp only [Nat.cast_mul,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> push_cast <;> ring

theorem reference_eq (N d : ℕ) (τ : ℝ) (hu : ∀ p ∈ c.long, p.Coprime d) :
    c.integrand N (reference d) τ = (c.rectangle N τ).main d * c.transform N τ := by
  simp only [integrand,sample,sum_product,Rectangle.main,rectangle]
  rw [sum_filter,mul_sum,sum_div,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_two,sum_mul,sum_mul,sum_div,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_sum,sum_mul,sum_div,sum_mul]
  refine sum_congr rfl fun s hs => ?_
  dsimp only [multiplier,prod,wave,reference]
  have h₁ := hu r hr
  have h₂ := hu s hs
  simp only [Nat.coprime_mul_iff_left,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> first | (exfalso; tauto) | (push_cast; ring)

end SpectralChen.Intervals.Rows.Ordered.Cell
