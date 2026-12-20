import Second.Rows.Counting

/-! Exact sums of the first and square coordinates. All progressions
are formed at their genuine modulus and with the same signed response. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical

def activePrimes (N : ℕ) (Z : ℝ) : Finset ℕ :=
  (range N).filter fun q => q.Prime ∧ ¬q ∣ N ∧ Z < Real.log q

def activeBand (N : ℕ) (Z M : ℝ) : Finset ℕ :=
  (activePrimes N Z).filter fun q => Real.log q ≤ M

def progression (N : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ t ∈ sample N, if d ∣ N-t then weight N t*f t else 0

theorem factors_mem_active {N t q : ℕ} {Z : ℝ}
    (ht : t ∈ sample N) (hq : q ∈ (N-t).primeFactors) (hZ : Z < Real.log q) :
    q ∈ activePrimes N Z := by
  have hpr := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hnd : ¬ q ∣ N := fun h => hpr.ne_one ((sample_coprime ht).of_dvd_left hd |>.eq_one_of_dvd h)
  have hqN : q < N := by
    have hle := Nat.le_of_mem_primeFactors hq
    have htp := (mem_sample.mp ht).2.1.pos
    have hlt := (mem_sample.mp ht).1
    omega
  exact mem_filter.mpr ⟨mem_range.mpr hqN,hpr,hnd,hZ⟩

theorem active_of_dvd {N t q : ℕ} {Z : ℝ} (ht : t ∈ sample N)
    (hq : q ∈ activePrimes N Z) (hd : q ∣ N-t) :
    q ∈ (N-t).primeFactors := by
  exact (mem_filter.mp hq).2.1.mem_primeFactors hd (by
    have := (mem_sample.mp ht).2.2.2.2
    omega)

theorem band_coordinates {N t : ℕ} {Z M : ℝ} (ht : t ∈ sample N) :
    bandC (N-t) Z M = (activeBand N Z M).filter fun q => q ∣ N-t := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq,hZ,hM⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨factors_mem_active ht hq hZ,hM⟩,Nat.dvd_of_mem_primeFactors hq⟩
  · intro hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    obtain ⟨hq,hM⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨active_of_dvd ht hq hd,(mem_filter.mp hq).2.2.2,hM⟩

theorem square_coordinates {N t : ℕ} {Z : ℝ} (ht : t ∈ sample N) :
    squareCoordinates (N-t) Z = (activePrimes N Z).filter fun q => q^2 ∣ N-t := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq,hZ,hd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨factors_mem_active ht hq hZ, hd⟩
  · intro hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    have hqd : q ∣ N-t := dvd_trans (dvd_pow_self q (by norm_num)) hd
    exact mem_filter.mpr ⟨active_of_dvd ht hq hqd,(mem_filter.mp hq).2.2.2,hd⟩

theorem marked_sum_swap (N : ℕ) (P : Finset ℕ) (a f : ℕ → ℝ) (d : ℕ → ℕ) :
    ∑ t ∈ sample N, weight N t*f t*(∑ q ∈ P.filter (fun q => d q ∣ N-t), a q) =
      ∑ q ∈ P, a q*progression N f (d q) := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [progression,mul_sum]
  apply sum_congr rfl
  intro t ht
  split <;> ring

theorem band_count_swap (N : ℕ) (Z M : ℝ) (f : ℕ → ℝ) :
    ∑ t ∈ sample N, weight N t*f t*(ellC (N-t) Z M) =
      ∑ q ∈ activeBand N Z M, progression N f q := by
  have h := marked_sum_swap N (activeBand N Z M) (fun _ => 1) f id
  simp only [id_eq,one_mul] at h
  rw [← h]
  apply sum_congr rfl
  intro t ht
  rw [← band_coordinates ht]
  simp [ellC]

theorem square_sum_swap (N : ℕ) (θ Z M Y : ℝ) (f : ℕ → ℝ) :
    ∑ t ∈ sample N, weight N t*f t*squareTrace (N-t) θ Z M Y =
      ∑ q ∈ activePrimes N Z, (1-factorCost θ M Y q)*progression N f (q^2) := by
  rw [← marked_sum_swap N _ _ _ (fun q => q^2)]
  apply sum_congr rfl
  intro t ht
  rw [← square_coordinates ht]
  rfl

theorem medium_count_decompose (m : ℕ) {Z M Y : ℝ} (hZM : Z ≤ M) (hMY : M ≤ Y) :
    ellC m Z M + ellB m M Y = ellC m Z Y := by
  unfold ellC ellB bandC bandB
  simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  by_cases h1 : Real.log q ≤ Z
  · simp [h1, not_lt.mpr h1,not_lt.mpr (h1.trans hZM)]
  by_cases h2 : Real.log q ≤ M
  · simp [not_le.mp h1,h2,not_lt.mpr h2,h2.trans hMY]
  · have h3 := (hZM.trans_lt (not_le.mp h2))
    by_cases h4 : Real.log q ≤ Y
    · simp [h2,not_le.mp h2,h3,h4]
    · simp [h2,h4]

namespace Cell
variable {N : ℕ} (c : Cell N)

def normalizedProgression (f : ℕ → ℝ) (Q : ℕ) : ℝ :=
  progression N f Q / c.Bstar

theorem diagonal_mark_prices :
    c.average (fun t => c.J t * c.VV t) =
      cMinus c.θ * (∑ q ∈ activeBand N c.Z c.Y, c.normalizedProgression c.VV q) +
      2*c.θ * (∑ q ∈ activeBand N c.Z c.M, c.normalizedProgression c.VV q) +
      (∑ q ∈ activePrimes N c.Z,
          (1-factorCost c.θ c.M c.Y q)*c.normalizedProgression c.VV (q^2)) := by
  have he (t : ℕ) :
      c.J t = cMinus c.θ * ellC (N-t) c.Z c.Y + 2*c.θ*ellC (N-t) c.Z c.M +
        squareTrace (N-t) c.θ c.Z c.M c.Y := by
    have h := medium_count_decompose (N-t) c.Z_le_M c.M_le_Y
    have hr : (ellC (N-t) c.Z c.M : ℝ) + ellB (N-t) c.M c.Y =
        ellC (N-t) c.Z c.Y := by exact_mod_cast h
    unfold J ModeRow.ESq cPlus cMinus
    rw [← hr]
    ring
  have hsum :
      ∑ t ∈ sample N, weight N t*(c.J t*c.VV t) =
        cMinus c.θ*(∑ t ∈ sample N, weight N t*c.VV t*ellC (N-t) c.Z c.Y) +
        2*c.θ*(∑ t ∈ sample N, weight N t*c.VV t*ellC (N-t) c.Z c.M) +
        (∑ t ∈ sample N, weight N t*c.VV t*squareTrace (N-t) c.θ c.Z c.M c.Y) := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [he t]
    ring
  unfold average normalizedProgression
  rw [hsum,band_count_swap,band_count_swap,square_sum_swap]
  simp only [add_div]
  have h₁ : cMinus c.θ*(∑ q ∈ activeBand N c.Z c.Y, progression N c.VV q)/c.Bstar =
      cMinus c.θ*(∑ q ∈ activeBand N c.Z c.Y, progression N c.VV q/c.Bstar) := by
    simp only [div_eq_mul_inv, ← sum_mul]
    ring
  have h₂ : 2*c.θ*(∑ q ∈ activeBand N c.Z c.M, progression N c.VV q)/c.Bstar =
      2*c.θ*(∑ q ∈ activeBand N c.Z c.M, progression N c.VV q/c.Bstar) := by
    simp only [div_eq_mul_inv, ← sum_mul]
    ring
  rw [h₁,h₂]
  congr 1
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro q hq
  ring

/-- An upper progression bound is applied with each true nonnegative
coefficient before enlarging a price. -/
theorem diagonal_upper {P : ℕ → ℝ}
    (hP : ∀ q ∈ activeBand N c.Z c.Y, c.normalizedProgression c.VV q ≤ P q)
    (hP2 : ∀ q ∈ activePrimes N c.Z, c.normalizedProgression c.VV (q^2) ≤ P (q^2)) :
    c.average (fun t => c.J t*c.VV t) ≤
      cMinus c.θ*(∑ q ∈ activeBand N c.Z c.Y,P q) +
      2*c.θ*(∑ q ∈ activeBand N c.Z c.M,P q) +
      ∑ q ∈ activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*P (q^2) := by
  rw [c.diagonal_mark_prices]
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

