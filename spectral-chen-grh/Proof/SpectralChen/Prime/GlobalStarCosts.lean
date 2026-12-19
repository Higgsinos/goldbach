import SpectralChen.Prime.GlobalStarRows

/-! The integer lattice costs outside the starred transform. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open scoped Classical

variable {N d : ℕ} {z y : ℝ}

theorem progression_cap (N : ℕ) (z : ℝ) (hd : 0 < d) :
    S .first N z d ≤ ((N:ℝ)/d) * (log N/4) := by
  let s := (rows .first N z).filter (fun t => d ∣ N-t)
  have ht (t : ℕ) (h : t ∈ s) : t < N ∧ d ∣ N-t :=
    ⟨(mem_rows.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hc : s.card ≤ N / d := by
    have hi : s.card ≤ (Icc 1 (N/d)).card := by
      refine card_le_card_of_injOn (fun t => (N-t)/d) ?_ ?_
      · intro t h
        obtain ⟨hl,he⟩ := ht t h
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
          (by simpa using Nat.le_of_dvd (by omega : 0 < N-t) he),
          Nat.div_le_div_right (Nat.sub_le _ _)⟩
      · intro t h u h' e
        obtain ⟨hl,he⟩ := ht t h
        obtain ⟨hl',he'⟩ := ht u h'
        have hmul := congrArg (fun n : ℕ => d*n) e
        change d*((N-t)/d) = d*((N-u)/d) at hmul
        rw [Nat.mul_div_cancel' he,Nat.mul_div_cancel' he'] at hmul
        omega
    simpa using hi
  have hc' : (s.card:ℝ) ≤ (N:ℝ)/d := (Nat.cast_le.mpr hc).trans (Nat.cast_div_le)
  unfold S
  rw [← sum_filter]
  calc
    _ ≤ ∑ _t ∈ s, log N/4 := sum_le_sum fun t h => weight_first_cap (mem_filter.mp h).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (div_nonneg (log_natCast_nonneg _) (by norm_num))

theorem square_piece {q : ℕ} (hp : q.Prime) :
    S .first N z (sq q) ≤
      (N:ℝ) * (log N/4) * (1/((q:ℝ)-1) - 1/(q:ℝ)) := by
  have hq : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hq' : (0:ℝ) < q := by linarith
  have hq'' : 0 < (q:ℝ)-1 := by linarith
  have h : 1/(q:ℝ)^2 ≤ 1/((q:ℝ)-1)-1/(q:ℝ) := by
    field_simp
    linarith
  apply (progression_cap N z (pow_pos hp.pos 2)).trans
  rw [Nat.cast_pow, show (N:ℝ)/(q:ℝ)^2 * (log N/4) =
      (N:ℝ)*(log N/4)*(1/(q:ℝ)^2) by ring]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity)
    (div_nonneg (log_natCast_nonneg _) (by norm_num)))

theorem S_nonneg (N : ℕ) (z : ℝ) (d : ℕ) : 0 ≤ S .first N z d :=
  sum_nonneg fun _ h => ite_nonneg (weight_nonneg h) le_rfl

theorem debit_sq_le (hy : z ≤ y) (N : ℕ) :
    debit .first N z y ≤ (∑ q ∈ band N z y, S .first N z q)/2 +
        (N:ℝ) * (log N/4) * ∑ q ∈ outer N z, (1/((q:ℝ)-1) - 1/(q:ℝ)) := by
  have he : (outer N z).filter (fun p : ℕ => ¬ (p:ℝ) ≤ y) = outer N y := by
    ext p
    simp only [outer,mem_filter,not_le]
    constructor
    · exact fun ⟨⟨hp,hq,_⟩,h⟩ => ⟨hp,hq,h⟩
    · exact fun ⟨hp,hq,h⟩ => ⟨⟨hp,hq,hy.trans_lt h⟩,h⟩
  have hsum : ∑ q ∈ band N z y, S .first N z (sq q) +
      ∑ q ∈ outer N y, S .first N z (sq q) = ∑ q ∈ outer N z, S .first N z (sq q) := by
    unfold band
    rw [← he]
    exact sum_filter_add_sum_filter_not _ _ _
  simp only [debit]
  apply add_le_add le_rfl
  refine le_trans (b := ∑ q ∈ outer N z, S .first N z (sq q)) ?_ ?_
  · have hne : 0 ≤ ∑ q ∈ band N z y, S .first N z (sq q) :=
      sum_nonneg fun _ _ => S_nonneg _ _ _
    linarith only [hne,hsum]
  rw [mul_sum]
  exact sum_le_sum fun _ h => square_piece (mem_filter.mp h).2.1

def activeBand (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (band N z y).filter fun p => ¬ p ∣ N

theorem active_sum (N : ℕ) (z y : ℝ) :
    ∑ q ∈ band N z y, S .first N z q = ∑ q ∈ activeBand N z y, S .first N z q := by
  unfold activeBand
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  split
  · rfl
  · exact band_zero hq (by tauto)

theorem bound_active_card (N : ℕ) (z : ℝ) (hy : 0 ≤ y) :
    ((activeBand N z y).card:ℝ) ≤ y+1 := by
  have hs : activeBand N z y ⊆ range (⌊y⌋₊+1) := by
    intro q hq
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor
      (mem_filter.mp (mem_filter.mp hq).1).2))
  have hc := card_le_card hs
  rw [card_range] at hc
  apply (Nat.cast_le.mpr hc).trans
  push_cast
  exact add_le_add (Nat.floor_le hy) le_rfl

theorem marked_total (N : ℕ) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    ∑ q ∈ band N z y, S .first N z q ≤
      (∑ q ∈ activeBand N z y, starred N z q) + (y+1)*((z+1)*(log N/4)) := by
  rw [active_sum]
  apply (sum_le_sum (s:=activeBand N z y) (fun q _ => marked_le_star N q z)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  push_cast
  have h := log_natCast_nonneg N
  exact add_le_add le_rfl (mul_le_mul (bound_active_card N z hy)
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.floor_le hz) le_rfl)
      (by positivity)) (by positivity) (by positivity))

#print axioms debit_sq_le
#print axioms marked_total
end SpectralChen.Intervals.Rows.Quadratic
