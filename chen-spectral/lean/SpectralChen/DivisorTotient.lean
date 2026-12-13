import SpectralChen.DivisorBlock
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Summation over complementary divisors

Euler's identity for the sum of the totients gives the divisor majorant
directly, without any estimate for the distribution of prime numbers.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset

theorem totient_card_lower (n : ℕ) : n ≤ n.divisors.card * n.totient := by
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _ ∈ n.divisors, n.totient := by
      refine sum_le_sum fun d hd => Nat.le_of_dvd ?_ (Nat.totient_dvd_of_dvd
        (Nat.dvd_of_mem_divisors hd))
      exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    _ = _ := by simp

theorem totient_majorant {n : ℕ} (hn : 0 < n) :
    1 / (n.totient:ℝ) ≤
    ∑ x ∈ n.divisorsAntidiagonal, (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ := by
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  calc
    _ ≤ (n.divisors.card:ℝ) / n := by
      rw [div_le_div_iff₀ ht (by positivity), one_mul]
      exact_mod_cast totient_card_lower n
    _ = ∑ _ ∈ n.divisors, (n:ℝ)⁻¹ := by simp [div_eq_mul_inv]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (a:ℝ)⁻¹ * (b:ℝ)⁻¹)]
      apply sum_congr rfl
      intro d hd
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

theorem totient_harmonic (H : ℕ) :
    (∑ n ∈ Icc 1 H, 1 / (n.totient:ℝ)) ≤ (1 + Real.log H)^2 := by
  have hd : Set.PairwiseDisjoint (↑(Icc 1 H) : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro x hx hy
    exact hab ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have hmem : ∀ {n d : ℕ}, n ∈ Icc 1 H → d ∈ n.divisors → d ∈ Icc 1 H := by
    intro n d hn hd'
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd',
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd')).trans
      (mem_Icc.mp hn).2⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ :=
      sum_le_sum fun _ hn => totient_majorant (mem_Icc.mp hn).1
    _ ≤ ∑ x ∈ (Icc 1 H) ×ˢ (Icc 1 H), (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ := by
      rw [← sum_biUnion hd]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨n,hn,hd'⟩ := mem_biUnion.mp hx
      exact mem_product.mpr ⟨hmem hn (Nat.fst_mem_divisors_of_mem_antidiagonal hd'),
        hmem hn (Nat.snd_mem_divisors_of_mem_antidiagonal hd')⟩
    _ = (∑ n ∈ Icc 1 H, (n:ℝ)⁻¹)^2 := by rw [sum_product, sq, sum_mul_sum]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log H

/-- A block of moduli and conductors with real dyadic endpoints.
The cutoff in the harmonic weight may be smaller than one when the
actual set of complementary divisors is empty. -/
theorem rectangle_explicit (Q T : Finset ℕ+) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ) {Y R X : ℝ}
    (hY : 0 < Y) (hR : 1 ≤ R) (hX : (2:ℝ)^k ≤ 2*X)
    (hQ : ∀ q ∈ Q, Y ≤ (q:ℕ) ∧ ((q:ℕ):ℝ) ≤ 2*Y)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ ((r:ℕ):ℝ) ≤ 2*R)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k) :
    (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
        ‖blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2) ≤
    64*Real.pi*((k:ℝ)+1)^2 * (1+Real.log ↑⌊2*Y/R⌋₊)^2 *
      ((1+D/Y)/R) * (X+R^2) * X := by
  have hr : 0 < R := by linarith
  have hx : 0 < X := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hp : 0 < ⌊2*R⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hq : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ 1+(D:ℝ)/Y := by
    intro q h
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) hY (hQ q h).1) _
  have hh : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) →
      (q:ℕ)/(r:ℕ) ∈ Icc 1 ⌊2*Y/R⌋₊ := by
    intro q hq' r hr' hd
    have he := Nat.div_mul_cancel hd
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.pos hd) r.pos,
      Nat.le_floor ((le_div_iff₀ hr).mpr ?_)⟩
    calc
      _ ≤ (((q:ℕ)/(r:ℕ):ℕ):ℝ) * (r:ℕ) :=
        mul_le_mul_of_nonneg_left (hT _ hr').1 (by positivity)
      _ ≤ _ := by rw [← Nat.cast_mul, he]; exact (hQ _ hq').2
  have hg : (↑⌊2*R⌋₊:ℝ)^2 + 4*Real.pi*2^k ≤ 8*Real.pi*(X+R^2) := by
    have hb := pow_le_pow_left₀ (by positivity) (Nat.floor_le (show 0 ≤ 2*R by positivity)) 2
    have hc := mul_le_mul_of_nonneg_left hX (show 0 ≤ 4*Real.pi by positivity)
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg R)]
  refine (rectangle_moment Q T _ N D k m n (by positivity) hr hp hq
    (fun r h => (hT r h).1) (fun r h => Nat.le_floor (hT r h).2) hh hm).trans ?_
  calc
    _ ≤ 4*((k:ℝ)+1)^2 * (((1+(D:ℝ)/Y)/R) * (1+Real.log ↑⌊2*Y/R⌋₊)^2 *
        (8*Real.pi*(X+R^2))) * (2*X) := by
      gcongr
      exact totient_harmonic _
    _ = _ := by ring

theorem norm_bilinear_sq {α : Type*} (s : Finset α) (a b : α → ℂ) :
    ‖∑ x ∈ s, a x * b x‖^2 ≤ (∑ x ∈ s, ‖a x‖^2) * (∑ x ∈ s, ‖b x‖^2) := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem last_block_scaling {D X Y R : ℝ} (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y)
    (hR : 0 < R) (W Z : ℝ) :
    W*Y*D * (Z*((1+D/Y)/R)*(X+R^2)*X) =
      W*Z*(D*X)^2*((1+Y/D)*(1/R+R/X)) := by
  field_simp
  ring

/-- The weighted form keeps arbitrary joint coefficients on the pairs
of a modulus and a divisor. Its square exhibits all four terms that
must be estimated near the two cutoffs. -/
theorem last_block (Q T : Finset ℕ+) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ) (c : ℕ+ → ℕ → ℂ) {Y R X W : ℝ}
    (hD : 0 < D) (hY : 0 < Y) (hR : 1 ≤ R) (hX : (2:ℝ)^k ≤ 2*X)
    (hQ : ∀ q ∈ Q, Y ≤ (q:ℕ) ∧ ((q:ℕ):ℝ) ≤ 2*Y)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ ((r:ℕ):ℝ) ≤ 2*R)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k)
    (hc : (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
      ‖c q d‖^2) ≤ W*Y*D) :
    ‖∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
      c q d * blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2 ≤
    W * (64*Real.pi*((k:ℝ)+1)^2 * (1+Real.log ↑⌊2*Y/R⌋₊)^2) *
      (D*X)^2 * ((1+Y/D)*(1/R+R/X)) := by
  let S := Q.sigma (fun q => (Ico D (2*D)).filter fun d : ℕ => d.Coprime (q:ℕ))
  let K (q : ℕ+) (d : ℕ) :=
    blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)
  have h := norm_bilinear_sq S (fun x => c x.1 x.2) (fun x => K x.1 x.2)
  simp only [S, sum_sigma] at h
  have hx : 0 < X := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hr : 0 < R := by linarith
  refine h.trans ?_
  rw [← last_block_scaling hd hx hY hr]
  exact mul_le_mul hc (rectangle_explicit Q T N D k m n hY hR hX hQ hT hm)
    (by positivity) ((by positivity : 0 ≤ ∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with
      d.Coprime (q:ℕ), ‖c q d‖^2).trans hc)

open Real

/-- The four interior bounds. The two parameters B and C stand for the
positive factors by which the lower and upper square-root cutoffs are
divided, respectively. -/
theorem interior_four_terms {D X Y R B C : ℝ}
    (hD : 0 < D) (hX : D ≤ X) (_hY : 0 ≤ Y) (hR : 0 < R)
    (hB : 0 < B) (hC : 0 < C) (hlo : √X / B ≤ R)
    (hy : Y ≤ √(D*X) / C) (hr : R ≤ √(D*X) / C) :
    1/R ≤ B/√(√(D*X)) ∧ Y/(D*R) ≤ B/(C*√D) ∧
    R/X ≤ 1/C ∧ Y*R/(D*X) ≤ 1/C^2 := by
  have hx := hD.trans_le hX
  have hu : √(D*X) ≤ X := (sqrt_le_iff.mpr
    ⟨hx.le, by rw [sq]; exact mul_le_mul_of_nonneg_right hX hx.le⟩)
  have ht : √X ≤ R*B := (div_le_iff₀ hB).mp hlo
  have hy' : Y*C ≤ √(D*X) := (le_div_iff₀ hC).mp hy
  have hr' : R*C ≤ √(D*X) := (le_div_iff₀ hC).mp hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hR (by positivity), one_mul, mul_comm B]
    exact (sqrt_le_sqrt hu).trans ht
  · rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    calc
      _ ≤ √(D*X) * √D := mul_le_mul_of_nonneg_right hy' (by positivity)
      _ = √X * D := by rw [sqrt_mul hD.le, mul_comm (√D), mul_assoc, mul_self_sqrt hD.le]
      _ ≤ R*B*D := mul_le_mul_of_nonneg_right ht hD.le
      _ = _ := by ring
  · rw [div_le_div_iff₀ hx hC, one_mul]
    exact hr'.trans hu
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq C,
      mul_mul_mul_comm Y R C C]
    exact (mul_le_mul hy' hr' (by positivity) (by positivity)).trans_eq
      (mul_self_sqrt (by positivity))

theorem interior_bound {D X Y R B C : ℝ}
    (hD : 0 < D) (hX : D ≤ X) (hY : 0 ≤ Y) (hR : 0 < R)
    (hB : 0 < B) (hC : 0 < C) (hlo : √X / B ≤ R)
    (hy : Y ≤ √(D*X) / C) (hr : R ≤ √(D*X) / C) :
    (1+Y/D)*(1/R+R/X) ≤ B/√(√(D*X)) + B/(C*√D) + 1/C + 1/C^2 := by
  obtain ⟨a,b,c,d⟩ := interior_four_terms hD hX hY hR hB hC hlo hy hr
  calc
    _ = 1/R + Y/(D*R) + R/X + Y*R/(D*X) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add a b) c) d

end SpectralChen.LargeSieve