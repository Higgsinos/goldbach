import Second.Rows.CommonTransfer

/-! The marked coordinate of the common Mangoldt row is evaluated
before restoration. This gives one signed restoration payment for the
complete diagonal observable. -/
noncomputable section
namespace Second.Rows
open Finset
open scoped Classical

theorem star_support {N t : ℕ} {Z : ℝ} (ht : t < N)
    (hw : starWeight N Z t ≠ 0) : 0 < t ∧ (N-t).Coprime N := by
  unfold starWeight at hw
  split at hw
  · contradiction
  rename_i hdel
  have hpow : IsPrimePow t := by
    by_contra hp
    simp [vonWeighted,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp] at hw
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff t).mp hpow
  rw [Nat.pow_minFac hk.ne',hp.minFac_eq] at hdel
  refine ⟨pow_pos hp.pos _,(Nat.coprime_self_sub_left ht.le).mpr ?_⟩
  exact ((hp.coprime_iff_not_dvd).mpr (fun h => hdel (Or.inr h))).pow_left _

theorem star_factor_active {N t q : ℕ} {Z : ℝ} (ht : t < N)
    (hw : starWeight N Z t ≠ 0) (hq : q ∈ (N-t).primeFactors)
    (hZ : Z < Real.log q) : q ∈ activePrimes N Z := by
  have hs := star_support ht hw
  have hpr := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hnd : ¬q ∣ N := fun h => hpr.ne_one ((hs.2.of_dvd_left hd).eq_one_of_dvd h)
  have hle := Nat.le_of_mem_primeFactors hq
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,hnd,hZ⟩

theorem star_active_of_dvd {N t q : ℕ} {Z : ℝ} (ht : t < N)
    (hq : q ∈ activePrimes N Z) (hd : q ∣ N-t) :
    q ∈ (N-t).primeFactors :=
  (mem_filter.mp hq).2.1.mem_primeFactors hd (by omega)

theorem star_band_coordinates {N t : ℕ} {Z M : ℝ} (ht : t < N)
    (hw : starWeight N Z t ≠ 0) :
    bandC (N-t) Z M = (activeBand N Z M).filter fun q => q ∣ N-t := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq,hZ,hM⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨star_factor_active ht hw hq hZ,hM⟩,
      Nat.dvd_of_mem_primeFactors hq⟩
  · intro hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    obtain ⟨hq,hM⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨star_active_of_dvd ht hq hd,(mem_filter.mp hq).2.2.2,hM⟩

theorem star_square_coordinates {N t : ℕ} {Z : ℝ} (ht : t < N)
    (hw : starWeight N Z t ≠ 0) :
    squareCoordinates (N-t) Z = (activePrimes N Z).filter fun q => q^2 ∣ N-t := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq,hZ,hd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨star_factor_active ht hw hq hZ,hd⟩
  · intro hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    have hqd : q ∣ N-t := dvd_trans (dvd_pow_self q (by norm_num)) hd
    exact mem_filter.mpr ⟨star_active_of_dvd ht hq hqd,(mem_filter.mp hq).2.2.2,hd⟩

theorem star_marked_sum_swap (N : ℕ) (Z : ℝ) (P : Finset ℕ) (a f : ℕ → ℝ) (d : ℕ → ℕ) :
    ∑ t ∈ range N, starWeight N Z t*f t*(∑ q ∈ P.filter (fun q => d q ∣ N-t), a q) =
      ∑ q ∈ P, a q*starProgression N Z (d q) f := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [starProgression,mul_sum]
  apply sum_congr rfl
  intro t ht
  split <;> ring

theorem star_band_count_swap (N : ℕ) (Z M : ℝ) (f : ℕ → ℝ) :
    ∑ t ∈ range N, starWeight N Z t*f t*(ellC (N-t) Z M) =
      ∑ q ∈ activeBand N Z M, starProgression N Z q f := by
  have h := star_marked_sum_swap N Z (activeBand N Z M) (fun _ => 1) f id
  simp only [id_eq,one_mul] at h
  rw [← h]
  apply sum_congr rfl
  intro t ht
  by_cases hw : starWeight N Z t = 0
  · simp [hw]
  · rw [← star_band_coordinates (mem_range.mp ht) hw]
    simp [ellC]

theorem star_square_sum_swap (N : ℕ) (θ Z M Y : ℝ) (f : ℕ → ℝ) :
    ∑ t ∈ range N, starWeight N Z t*f t*squareTrace (N-t) θ Z M Y =
      ∑ q ∈ activePrimes N Z,(1-factorCost θ M Y q)*starProgression N Z (q^2) f := by
  rw [← star_marked_sum_swap N Z _ _ _ (fun q => q^2)]
  apply sum_congr rfl
  intro t ht
  by_cases hw : starWeight N Z t = 0
  · simp [hw]
  · rw [← star_square_coordinates (mem_range.mp ht) hw]
    rfl

namespace Cell
variable {N : ℕ} (c : Cell N)

theorem star_diagonal_mark_prices :
    c.starAverage (fun t => Jraw (N-t) c.θ c.Z c.M c.Y * c.VV t) =
      cMinus c.θ * (∑ q ∈ activeBand N c.Z c.Y,c.starNormProgression c.VV q) +
      2*c.θ * (∑ q ∈ activeBand N c.Z c.M,c.starNormProgression c.VV q) +
      ∑ q ∈ activePrimes N c.Z,
        (1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2) := by
  have he (t : ℕ) :
      Jraw (N-t) c.θ c.Z c.M c.Y =
        cMinus c.θ * ellC (N-t) c.Z c.Y + 2*c.θ*ellC (N-t) c.Z c.M +
        squareTrace (N-t) c.θ c.Z c.M c.Y := by
    have h := medium_count_decompose (N-t) c.Z_le_M c.M_le_Y
    have hr : (ellC (N-t) c.Z c.M:ℝ)+ellB (N-t) c.M c.Y =
        ellC (N-t) c.Z c.Y := by exact_mod_cast h
    unfold Jraw cPlus cMinus
    rw [← hr]
    ring
  have hsum :
      ∑ t ∈ range N, starWeight N c.Z t*(Jraw (N-t) c.θ c.Z c.M c.Y*c.VV t) =
        cMinus c.θ*(∑ t ∈ range N, starWeight N c.Z t*c.VV t*ellC (N-t) c.Z c.Y) +
        2*c.θ*(∑ t ∈ range N, starWeight N c.Z t*c.VV t*ellC (N-t) c.Z c.M) +
        (∑ t ∈ range N, starWeight N c.Z t*c.VV t*squareTrace (N-t) c.θ c.Z c.M c.Y) := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [he t]
    ring
  unfold starAverage starNormProgression
  rw [hsum,star_band_count_swap,star_band_count_swap,star_square_sum_swap]
  simp only [add_div]
  have h₁ : cMinus c.θ*(∑ q ∈ activeBand N c.Z c.Y,starProgression N c.Z q c.VV)/c.Bstar =
      cMinus c.θ*(∑ q ∈ activeBand N c.Z c.Y,starProgression N c.Z q c.VV/c.Bstar) := by
    simp only [div_eq_mul_inv,← sum_mul]
    ring
  have h₂ : 2*c.θ*(∑ q ∈ activeBand N c.Z c.M,starProgression N c.Z q c.VV)/c.Bstar =
      2*c.θ*(∑ q ∈ activeBand N c.Z c.M,starProgression N c.Z q c.VV/c.Bstar) := by
    simp only [div_eq_mul_inv,← sum_mul]
    ring
  rw [h₁,h₂]
  congr 1
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro q hq
  ring

/-- Price each signed marked progression with its true nonnegative
coefficient before combining the common diagonal. -/
theorem star_diagonal_upper {P : ℕ → ℝ}
    (hP : ∀ q ∈ activeBand N c.Z c.Y,c.starNormProgression c.VV q ≤ P q)
    (hP2 : ∀ q ∈ activePrimes N c.Z,c.starNormProgression c.VV (q^2) ≤ P (q^2)) :
    c.starAverage (fun t => Jraw (N-t) c.θ c.Z c.M c.Y*c.VV t) ≤
      cMinus c.θ*(∑ q ∈ activeBand N c.Z c.Y,P q) +
      2*c.θ*(∑ q ∈ activeBand N c.Z c.M,P q) +
      ∑ q ∈ activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*P (q^2) := by
  rw [c.star_diagonal_mark_prices]
  have hsub : activeBand N c.Z c.M ⊆ activeBand N c.Z c.Y := by
    intro q hq
    obtain ⟨hp,hq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hp,hq.trans c.M_le_Y⟩
  have hm := (parameter_bounds c.theta_nonneg c.theta_max).2.1
  have ht := c.theta_nonneg
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum hP) hm)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun q hq => hP q (hsub hq)) (by positivity))) ?_
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hP2 q hq)
    (sub_nonneg.mpr (factorCost_bounds c.theta_nonneg c.theta_max q).2)

end Cell
end Second.Rows
