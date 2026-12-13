import SpectralChen.DispersionReindex

/-!
# The complete two-modulus discrepancy estimate
-/

noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix Filter
open scoped Classical Topology

set_option maxRecDepth 4000

variable {N q : ℕ} {Z : ℝ} {b : Band}

theorem short_error (p : Prepared b N Z) (hq : q ∈ moduli N) :
    |bandPart b N q (shortSet b N Z)| ≤ 4*Z^82 := by
  have hz := p.pos
  have hc : ((shortSet b N Z).card:ℝ) ≤ Z^80 :=
    card_real _ (by positivity) (fun i hi =>
      ⟨(Band.mem.mp (short_sub b N Z hi)).1.1,(mem_filter.mp hi).2.le⟩)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ shortSet b N Z, Z*(4*Z) := by
      refine sum_le_sum fun i hi => ?_
      have hd := short_sub b N Z hi
      have ht := Band.mem.mp hd
      rw [abs_mul]
      exact mul_le_mul (p.hA _ hd) ((inter_error p.npos ht.1.1
        (mem_Icc.mp (mem_filter.mp hq).1).1 ht.2.2.1 (mem_filter.mp hq).2.1).trans
        (mul_le_mul_of_nonneg_left p.tauN (by norm_num))) (abs_nonneg _) hz.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Z*(4*Z))).trans_eq (by ring)

theorem long_error (p : Prepared b N Z) (hq : q ∈ moduli N) :
    |bandPart b N q (longSet b N Z)| ≤
      1/(q.totient:ℝ) * (4*N/Z^397) + modulusCost b N Z q := by
  have hz := p.pos
  have hp : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  let _ : NeZero q := ⟨hp.ne'⟩
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    band_split p.npos (mem_filter.mp hq).2.1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (remainder_bound b N Z))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ longSet b N Z, Z*(4*Z^2/q.totient) := by
      refine sum_le_sum fun i hi => ?_
      have hd := long_sub b N Z hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (p.hA _ hd) (principal_bound p hd hq) (norm_nonneg _) hz.le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (long_card p) (by positivity :
        0 ≤ Z*(4*Z^2/q.totient))).trans_eq ?_
      field_simp

theorem one_modulus (p : Prepared b N Z) (hq : q ∈ moduli N) :
    |longDiscrepancy b N q| ≤ 4*Z^82 +
      1/(q.totient:ℝ) * (4*N/Z^397) + modulusCost b N Z q := by
  have he : longDiscrepancy b N q =
      bandPart b N q (shortSet b N Z) + bandPart b N q (longSet b N Z) :=
    (sum_filter_add_sum_filter_not (b.mods N) (fun d : ℕ => (d:ℝ) < Z^80) _).symm
  rw [he,add_assoc]
  exact (abs_add_le _ _).trans (add_le_add (short_error p hq) (long_error p hq))

theorem summed_error (p : Prepared b N Z) :
    (∑ q ∈ moduli N, |longDiscrepancy b N q|) ≤ 329*N/Z^35 := by
  have hz := p.pos
  have hc : ((moduli N).card:ℝ) ≤ N/Z^160 := by
    refine card_real _ (by positivity) fun q hq => ?_
    exact ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,(le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact p.hQ q hq)⟩
  have ht : (∑ q ∈ moduli N, 1/(q.totient:ℝ)) ≤ Z :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      p.harmonic
  refine (sum_le_sum (fun q hq => one_modulus p hq)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
  have h₁ : ((moduli N).card:ℝ)*(4*Z^82) ≤ 4*N/Z^35 := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*Z^82)).trans ?_
    calc
      _ = 4*N/Z^78 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ p.one (by decide))
  have h₂ : (∑ q ∈ moduli N, 1/(q.totient:ℝ))*(4*N/Z^397) ≤ 4*N/Z^35 := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 4*N/Z^397)).trans ?_
    calc
      _ = 4*N/Z^396 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ p.one (by decide))
  exact (add_le_add (add_le_add h₁ h₂) (total_cost p)).trans_eq (by ring)

theorem normalized_error (p : Prepared b N Z) :
    |normError (longDiscrepancy b) N| ≤ 658/Z^32 := by
  have hz := p.pos
  have hn := p.hn
  have hp : 0 < (N:ℝ) := by positivity
  have hH := H_pos hn
  have hlog := log_nonneg (show 1 ≤ (N:ℝ) by norm_cast; omega)
  have hlog' : (log N)^2 ≤ Z := (pow_le_pow_left₀ hlog (by linarith :
    log N ≤ 1+log N) 2).trans p.hsum
  unfold normError
  rw [abs_of_nonneg (by positivity)]
  have hg : (∑ q ∈ moduli N, (q.divisors.card:ℝ)^2 * |longDiscrepancy b N q|) ≤
      Z^2*(329*N/Z^35) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (summed_error p) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg q) (p.ht q h₁ h₂) 2)
      (abs_nonneg _)
  have ht : (N:ℝ)/(2*Z) ≤ H N := by
    have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    unfold H scale
    exact div_le_div₀ (by have := singularSeries_pos N; positivity)
      (le_mul_of_one_le_left hp.le (singularSeries_lower N)) (by positivity)
      (mul_le_mul_of_nonneg_left hlog' (by norm_num))
  exact (div_le_div₀ (by positivity) hg (by positivity) ht).trans_eq
    (by field_simp; ring)

end SpectralChen.Mixed

namespace SpectralChen.Matrix
open Filter Mixed
open scoped Topology

/-- An explicit power saving for the sum of the absolute discrepancies.
The implied threshold depends on the two fixed profiles. -/
theorem dispersion_power (b : Band) (hb : b.size ≤ 4/5) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ moduli N, |longDiscrepancy b N q|) ≤
      329*(N:ℝ)^(1-exponent*35) := by
  filter_upwards [prepared_eventually b hb] with N p
  have hp : 0 < (N:ℝ) := by exact_mod_cast p.npos
  refine (summed_error p).trans_eq ?_
  rw [Real.rpow_sub hp, Real.rpow_one, Real.rpow_mul hp.le,
    show (35:ℝ) = ((35:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_div_assoc]

theorem dispersion_of_size (b : Band) (hb : b.size ≤ 4/5) : Dispersion b := by
  have hl := ((tendsto_rpow_atTop exponent_pos).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_pow₀ (by decide : (32:ℕ) ≠ 0)
  have hu := tendsto_const_nhds (x:=(658:ℝ)) |>.div_atTop hl
  have he : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left
  exact bounded_zero (hu.mono_left he)
    ((prepared_eventually b hb).filter_mono he |>.mono fun _ hp => normalized_error hp)

/-- Unnormalized two-modulus expansion at the actual wave coefficients.
The long sum remains inside the absolute value in the dispersion bound. -/
theorem two_divisor_power (a b : Band) (ha : a.size ≤ 4/5)
    (hb : b.size ≤ 1/2 - Wave.gap) :
    ∀ᶠ N : ℕ in atTop,
      |H N * bracket a.weight b.weight N -
        ((N.totient:ℝ)/2 *
          ∑ q ∈ b.mods N, ∑ l ∈ a.mods N,
            if l.Coprime q then a.cf N l * b.cf N q / (l*(q:ℝ)) else 0)| ≤
        329*(N:ℝ)^(1-exponent*34) := by
  filter_upwards [dispersion_power a ha, LargeSieve.cf_subpower b exponent_pos,
    eventually_ge_atTop 2] with N h hcf hN
  have ht := H_pos hN
  have hp : 0 < (N:ℝ) := by positivity
  rw [two_split, double_kernel_eq, response, mul_add, mul_div_cancel₀ _ ht.ne',
    mul_div_cancel₀ _ ht.ne', add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ (N:ℝ)^exponent * ∑ q ∈ b.mods N, |longDiscrepancy a N q| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcf q hq) (abs_nonneg _)
    _ ≤ (N:ℝ)^exponent * (329*(N:ℝ)^(1-exponent*35)) :=
      mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (sub_moduli hb N)
          (fun _ _ _ => abs_nonneg _)).trans h) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hp]
      congr 2
      ring

end SpectralChen.Matrix