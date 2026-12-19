import SpectralChen.Reflection.GlobalOrderedBound

/-! Exact expansion including the forced misses. Errors are billed on
the selected packet of moduli only. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real Fourier.Signed
variable (c : Cell) {N d : ℕ} {D J B₁ : ℝ}

def coeff (d : ℕ) := (monomial ∅ 0 d).re

theorem avoid_eq (N : ℕ) (D : ℝ) (u : ℕ) :
    avoid N D u = ∑ d ∈ (P D).divisors, coeff d * residue N d u := by
  have h := avoid_projection N u D
  rw [projection_eq (P_sqfree D)] at h
  have he := congrArg Complex.re h
  rw [Complex.ofReal_re,Complex.re_sum] at he
  refine he.trans (sum_congr rfl fun d _ => ?_)
  unfold coeff hit residue
  split <;> simp_all only [mul_one,mul_zero,Complex.zero_re]

theorem forced_zero (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ P D)
    (hc : ¬ N.Coprime d) : c.L N (residue N d) = 0 := by
  obtain ⟨p,hp,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  refine sum_eq_zero fun i hi => ?_
  apply mul_eq_zero_of_right
  unfold residue
  refine ite_eq_right ?_
  intro he
  rw [ZMod.natCast_eq_natCast_iff] at he
  have hu : p ∣ prod i := Nat.modEq_zero_iff_dvd.mp
    ((he.symm.of_dvd hpd).trans (Nat.modEq_zero_iff_dvd.mpr hpn))
  obtain ⟨hq,hm⟩ := mem_product.mp hi
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have aux (r : ℕ) (hr : r ∈ c.long) (h : p ∣ r) : False :=
    hp.ne_one (((c.long_unit hD hY hd r hr).of_dvd_left h).eq_one_of_dvd hpd)
  rw [prod,hp.dvd_mul,hp.dvd_mul] at hu
  rcases hu with (h|h)|h
  · obtain ⟨_,hq',_,hqn⟩ := mem_filter.mp hq
    exact hqn ((Nat.prime_dvd_prime_iff_eq hp hq').mp h ▸ hpn)
  · exact aux _ hr h
  exact aux _ hs h

def active (N : ℕ) (D : ℝ) := (P D).divisors.filter fun d => N.Coprime d

theorem spectrum_expansion (hn : 0 < N) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) :
    c.spectralMass N D = ∑ d ∈ active N D, coeff d * c.L N (residue N d) := by
  rw [c.spectralMass_eq hn]
  have he : c.L N (avoid N D) = ∑ d ∈ (P D).divisors, coeff d * c.L N (residue N d) := by
    simp only [L,avoid_eq,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro d hd hm
  have hc : ¬ N.Coprime d := fun h => hm (mem_filter.mpr ⟨hd,h⟩)
  rw [c.forced_zero hD hY (Nat.dvd_of_mem_divisors hd) hc,mul_zero]

theorem packet_bound (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    {A : Finset ℕ} (ha : A ⊆ active N D)
    (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : ∀ d ∈ A, c.T5 d J B₁) (a : ℕ → ℝ) :
    |(∑ d ∈ A, a d * c.L N (residue N d)) -
      (∑ d ∈ A, a d * c.L N (reference d))| / B .first N c.z ≤
    3*c.b / (2*√(N:ℝ)*V N c.z) *
      ∑ d ∈ A, |a d| * c.cost N d * Moment.price (B₁+J*log d) J := by
  rw [← sum_sub_distrib]
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (B_pos hn .first c.z).le).trans ?_
  rw [sum_div,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd',hc⟩ := mem_filter.mp (ha hd)
  rw [← mul_sub,abs_mul,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left
    (c.F1_modulus hn hz hD hY (Nat.dvd_of_mem_divisors hd') hc hj hb (ht d hd))
    (abs_nonneg _)).trans_eq (by ring)

end SpectralChen.Intervals.Rows.Ordered.Cell
