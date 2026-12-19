import Chen.Tail.HalfMarked
import Chen.Count.Density

/-!
# The two row corrections for log N ≥ 4600

Their common unit is N log(N) / z. A single comparison with B pays
for the proper powers, the unit endpoint, the deleted first primes
and all square marks. No prime counting estimate is needed here.
-/
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open High Real Finset

variable {N : ℕ}

theorem z_large (hL : 4600 ≤ log N) : 53 ≤ halfZ N := by
  unfold halfZ
  linarith only [hL,add_one_le_exp (0.089*log N)]

theorem safe_scale (hL : 4600 ≤ log N) :
    1000000000000 * (log N)^2 ≤ halfZ N := by
  have hp : (2500000000000000:ℝ) ≤ exp (0.049 * log N) := calc
    _ ≤ (2:ℝ)^60 := by norm_num
    _ ≤ (exp 1)^60 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [exp_one_gt_d9]) _
    _ = exp ((60:ℕ)* (1:ℝ)) := (exp_nat_mul 1 60).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hL])
  have hl : 0.02 * log N ≤ exp (0.02*log N) := by
    linarith only [add_one_le_exp (0.02*log N)]
  have h := mul_le_mul hp (pow_le_pow_left₀ (by linarith only [hL]) hl 2)
    (sq_nonneg _) (exp_pos _).le
  rw [pow_two, pow_two,← exp_add,← exp_add,
    show 0.049 * log N + (0.02 * log N + 0.02 * log N) = 0.089 * log N by ring] at h
  unfold halfZ
  linarith only [h]

theorem unit_small (hL : 4600 ≤ log N) (_he : Even N) :
    (N:ℝ)/halfZ N * log N ≤ 0.000000001 * B .first N (halfZ N) := by
  have hz : 0 < halfZ N := exp_pos _
  have hh : 0 < log N := by linarith only [hL]
  have hV := V_pos N (halfZ N)
  have hd := Quantitative.density N (by linarith only [hL]) (halfZ N)
    (exp_le_exp.mpr (by linarith only [hL]))
  have hm : log N ≤ 0.000000001 * V N (halfZ N) * halfZ N / 6 := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [mul_le_mul_of_nonneg_right hd hz.le,safe_scale hL,sq_nonneg (log N)]
  simp only [B]
  rw [div_mul_eq_mul_div,div_le_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N)]

theorem sizes (hN : 4 ≤ N) :
    1 ≤ √N ∧ √N ≤ (N:ℝ)/halfZ N ∧
      (halfY N+1)*(halfZ N+1) ≤ 4*√N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h0 := log_natCast_nonneg N
  have h1 : (1:ℝ) ≤ √N := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ N by omega))
  have hyz : halfZ N ≤ halfY N := exp_le_exp.mpr (by linarith only [h0])
  have hy : 1 ≤ halfZ N := one_le_exp_iff.mpr (by linarith only [h0])
  have hz : 0 < halfZ N := exp_pos _
  have hb : halfY N * halfZ N ≤ √N := by
    rw [Real.le_sqrt (mul_nonneg (show 0 ≤ halfY N from (exp_pos _).le) hz.le) hp.le]
    unfold halfY halfZ
    rw [← exp_add,pow_two,← exp_add]
    exact (exp_le_exp.mpr (show log N / 3 + 0.089*log N + (log N / 3 + 0.089*log N)
      ≤ log N by linarith only [h0])).trans_eq (exp_log hp)
  have hx : halfZ N ≤ √N :=
    (le_mul_of_one_le_left hz.le (hy.trans hyz)).trans hb
  refine ⟨h1,(le_div_iff₀ hz).mpr ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _)).trans_eq (mul_self_sqrt hp.le)
  · have h := mul_le_mul (show halfY N + 1 ≤ 2*halfY N by linarith)
      (show halfZ N + 1 ≤ 2*halfZ N by linarith) (by linarith) (by linarith)
    linarith only [h,hb]

theorem unmarked_lower (hN : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N)
    (h : NegativeReading N) :
    (1-0.000616)*B .first N (halfZ N) ≤ S .first N (halfZ N) 1 := by
  obtain ⟨h1,h2,-⟩ := sizes hN
  have hm : (⌊√N⌋₊:ℝ)+2 ≤ (N:ℝ)/halfZ N * 4 := by
    linarith only [h1,h2,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  have hc := mul_le_mul_of_nonneg_right hm (log_natCast_nonneg N)
  have hu := unmarked_le_row (by omega : 0 < N) (z_large hL)
  have hp : SpectralChen.Resolvent.points true 177 = 612550 := by decide +kernel
  unfold NegativeReading at h
  rw [hp] at h
  push_cast at h
  linarith only [hu,h,hc,unit_small hL he,B_pos hN .first (halfZ N)]

theorem square_upper (hN : 4 ≤ N) (hL : 4600 ≤ log N) :
    (∑ q ∈ outer N (halfZ N), (1/((q:ℝ)-1) - 1/(q:ℝ))) ≤ 2 / halfZ N := by
  have hz : 0 < halfZ N := exp_pos _
  have hlt : halfZ N ≤ N := by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact (exp_le_exp.mpr (show 0.089*log N ≤ log N by linarith)).trans_eq (exp_log hn)
  have hu := Reciprocal.reciprocal_tail (by positivity : 0 < halfZ N / 2)
    (by linarith : halfZ N/2 ≤ N) (outer N (halfZ N)) (by
      intro p hp
      obtain ⟨hi,_,hh⟩ := mem_filter.mp hp
      exact ⟨by linarith only [hh,z_large hL],by exact_mod_cast (mem_range.mp hi).le⟩)
  rw [show 1/(halfZ N / 2) = 2 / halfZ N by ring] at hu
  exact hu.trans (sub_le_self _ (by positivity))

theorem ordinary_upper (g : Targets.GRH) (hN : 4 ≤ N) (hL : 4600 ≤ log N)
    (he : Even N) (h : PositiveReadings N) :
    debit .first N (halfZ N) (halfY N) ≤ 0.797727*B .first N (halfZ N) := by
  obtain ⟨_,h2,h3⟩ := sizes hN
  have hl := log_natCast_nonneg N
  have h0 := debit_sq_le (z:=halfZ N) (y:=halfY N) (cut_tail hN).2.1 N
  have h4 := marked_total N (show 0 ≤ halfZ N from (exp_pos _).le)
    (show 0 ≤ halfY N from (exp_pos _).le)
  have h5 := marked_half g hN hL h
  unfold marks at h5
  have h6 := mul_le_mul_of_nonneg_right (h3.trans
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4))) hl
  have h7 := mul_le_mul_of_nonneg_left (square_upper hN hL)
    (by positivity : 0 ≤ (N:ℝ)*(log N/4))
  rw [show (N:ℝ) * (log N/4) * (2 / halfZ N) = (N:ℝ)/halfZ N * log N / 2 by ring] at h7
  linarith only [h0,h4,h5,h6,h7,unit_small hL he,B_pos hN .first (halfZ N)]

#print axioms unmarked_lower
#print axioms ordinary_upper
end SignedReflection.Packets.HalfLine
