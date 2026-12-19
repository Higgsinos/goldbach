import SpectralChen.Prime.GlobalStarCosts
import Chen.Estimates.Common.ReciprocalShift

/-! Square marks in S09. The short range uses the same spectral table
as the prime marks. Beyond the square-root cutoff a lattice estimate
suffices. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Corrections
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open scoped Classical

variable {N q : ℕ} {z y u U : ℝ}

theorem split_outer (N : ℕ) (hy : z ≤ y) (f : ℕ → ℝ) :
    (∑ q ∈ band N z y, f q) + ∑ q ∈ outer N y, f q = ∑ q ∈ outer N z, f q := by
  have he : (outer N z).filter (fun p : ℕ => ¬ (p:ℝ) ≤ y) = outer N y := by
    ext p
    simp only [outer,mem_filter,not_le]
    constructor
    · exact fun ⟨⟨hp,hq,_⟩,h⟩ => ⟨hp,hq,h⟩
    · exact fun ⟨hp,hq,h⟩ => ⟨⟨hp,hq,hy.trans_lt h⟩,h⟩
  unfold band
  rw [← he]
  exact sum_filter_add_sum_filter_not _ _ _

theorem split_debit (N : ℕ) (hy : z ≤ y) (hu : z ≤ u) :
    SpectralChen.Intervals.Rows.debit .first N z y ≤
    (∑ q ∈ band N z y, S .first N z q)/2 +
    ((∑ q ∈ band N z u, S .first N z (q^2)) +
      ∑ q ∈ outer N u, S .first N z (q^2)) := by
  simp only [SpectralChen.Intervals.Rows.debit,SpectralChen.Intervals.Rows.sq]
  apply add_le_add le_rfl
  have hh := split_outer N hy (fun q => S .first N z (q^2))
  have hu' := split_outer N hu (fun q => S .first N z (q^2))
  have hn : 0 ≤ ∑ q ∈ band N z y, S .first N z (q^2) :=
    sum_nonneg fun _ _ => S_nonneg _ _ _
  linarith only [hh,hu',hn]

theorem inactive_square (hq : q ∈ band N z y) (hd : q ∣ N) :
    S .first N z (q^2) = 0 := by
  have hp : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2.1
  apply sum_eq_zero
  intro t ht
  have ht' := mem_rows.mp ht
  apply ite_eq_right
  intro h
  have h' : q ∣ N-t := (dvd_pow_self q (by decide : 2 ≠ 0)).trans h
  have hqt : q ∣ t := (Nat.dvd_sub_iff_right ht'.1.le hd).mp h'
  exact hp.not_dvd_one (by rw [← ht'.2.2.1.gcd_eq_one]; exact Nat.dvd_gcd hqt hd)

theorem marked_squares (N : ℕ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    ∑ q ∈ band N z u, S .first N z (q^2) ≤
      (∑ q ∈ activeBand N z u, starred N z (q^2)) + (u+1)*((z+1)*(log N/4)) := by
  have he : ∑ q ∈ band N z u, S .first N z (q^2) =
      ∑ q ∈ activeBand N z u, S .first N z (q^2) := by
    unfold activeBand
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    split
    · rfl
    · exact inactive_square hq (by tauto)
  rw [he]
  apply (sum_le_sum (s:=activeBand N z u) (fun q _ => marked_le_star N (q^2) z)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  push_cast
  have h := log_natCast_nonneg N
  exact add_le_add le_rfl (mul_le_mul (bound_active_card N z hu)
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.floor_le hz) le_rfl)
      (by positivity)) (by positivity) (by positivity))

theorem reciprocal_bound {F : Finset ℕ} (hz : 2 ≤ z) (hn : z ≤ N) (hf : F ⊆ outer N z) :
    (∑ q ∈ F, (1/((q:ℝ)-1)-1/(q:ℝ))) ≤ 2 / z := by
  have hu := SignedReflection.Reciprocal.reciprocal_tail (by linarith : 0 < z/2)
    (by linarith : z/2 ≤ N) F (by
      intro p hp
      obtain ⟨hi,_,hh⟩ := mem_filter.mp (hf hp)
      exact ⟨by linarith,by exact_mod_cast (mem_range.mp hi).le⟩)
  rw [show 1/(z/2) = 2/z by ring] at hu
  exact hu.trans (sub_le_self _ (by positivity))

theorem inverse_totient (hp : Nat.Prime q) :
    (1:ℝ)/(q^2 : ℕ).totient = 1/((q:ℝ)-1)-1/(q:ℝ) := by
  have hq : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hq' : (0:ℝ) < q := by linarith
  have hq'' : 0 < (q:ℝ)-1 := by linarith
  rw [show (2:ℕ) = 1+1 by decide, Nat.totient_prime_pow_succ hp,
    pow_one,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  field_simp
  ring

theorem small_squares (hN : 4 ≤ N) (hz : 2 ≤ z) (hn : z ≤ N) (hu : 0 ≤ u)
    (hU : 0 ≤ U)
    (hs : ∀ q ∈ activeBand N z u,
      starred N z (q^2) ≤ B .first N z * (1+U) / (q^2 : ℕ).totient) :
    ∑ q ∈ band N z u, S .first N z (q^2) ≤
      B .first N z * (1+U) * (2/z) + (u+1)*((z+1)*(log N/4)) := by
  apply (marked_squares N (by linarith : 0 ≤ z) hu).trans
  apply add_le_add _ le_rfl
  have hf : activeBand N z u ⊆ outer N z :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hb := B_pos hN .first z
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal_bound hz hn hf) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [←inverse_totient (mem_filter.mp (hf hq)).2.1,←div_eq_mul_one_div]
  exact hs q hq

theorem large_squares (hu : 2 ≤ u) (hn : u ≤ N) (z : ℝ) :
    (∑ q ∈ outer N u, S .first N z (q^2)) ≤ (N:ℝ)*(log N/4)*(2/u) := by
  have hl := log_natCast_nonneg N
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal_bound hu hn (Subset.refl _))
    (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun q hq => square_piece (mem_filter.mp hq).2.1

end SpectralChen.Resolvent.Finite.Corrections
#print axioms SpectralChen.Resolvent.Finite.Corrections.small_squares
#print axioms SpectralChen.Resolvent.Finite.Corrections.large_squares
