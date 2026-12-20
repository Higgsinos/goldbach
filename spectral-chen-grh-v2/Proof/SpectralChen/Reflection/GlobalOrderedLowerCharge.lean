import SpectralChen.Reflection.GlobalOrderedLowerNear
import SpectralChen.Reflection.GlobalOrderedLowerAbel
/-! Interval pricing for the ordinary reciprocal of a short prime. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real SignedReflection.Targets
open SpectralChen.Lanes (shift shift_le)
open Grid (up_le)
set_option maxHeartbeats 1000000
variable {i j : ℕ}

def cap (j : ℕ) := Grid.up (103175^j) (100000^j)

def price (j : ℕ) :=
  if j ≤ 416 then Grid.up (2^52*datum j*(cap j-2)) (10^14*cap j)
  else Grid.cubic (j-1) + Grid.err 32 (j-1) - Grid.err 32 j

def bucket (s : Finset ℕ) (j : ℕ) :=
  ∑ p ∈ s.filter (fun p => shift 32 p = j), 1/(p:ℝ)

lemma near_price (hl : 81 ≤ j) (hh : j ≤ 416) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (((j:ℝ)-1)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (price j:ℝ)/2^52 := by
  have hc : exp ((j:ℝ)/32) ≤ (cap j:ℝ) := by
    rw [show (j:ℝ)/32 = (j:ℝ)*(1/32) by ring,exp_nat_mul]
    refine le_trans (pow_le_pow_left₀ (exp_pos _).le
      (show exp (1/32) ≤ 103175/100000 by linarith only [Ticks.step_exp.2]) j) ?_
    rw [div_pow]
    simpa only [Nat.cast_pow,Nat.cast_ofNat,cap] using
      up_le (103175^j) (100000^j) (by positivity)
  have hj : (81:ℝ) ≤ j := by exact_mod_cast hl
  have hc₀ : (2:ℝ)<cap j := by linarith only [hj,hc,add_one_le_exp ((j:ℝ)/32)]
  have hm (p : ℕ) (hp : p ∈ s) :
      1/(p:ℝ) ≤ (((cap j:ℝ)-2)/cap j)*(1/((p:ℝ)-2)) := by
    have hp₀ : (2:ℝ)<p := by
      linarith only [hj,(hs p hp).2.1,add_one_le_exp (((j:ℝ)-1)/32)]
    have hpc := (hs p hp).2.2.trans hc
    have hpc₀ : 0 < (cap j:ℝ) := by linarith
    have hpp : 0 < (p:ℝ) := by linarith
    have hpp' : 0 < (p:ℝ)-2 := by linarith
    field_simp
    linarith
  apply le_trans (sum_le_sum hm)
  rw [← mul_sum,price,ite_eq_left hh,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (near j hl hh s hs) (div_nonneg (by linarith) (by positivity))) (by positivity)) ?_
  have hi : 2 ≤ cap j := by exact_mod_cast hc₀.le
  apply le_trans _ (up_le _ _ (Nat.mul_pos (by positivity) (by omega)))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_pow,Nat.cast_pow]
  push_cast
  have hc' : 0 < (cap j:ℝ) := by linarith
  field_simp
  exact le_of_eq (by ring)

lemma near_bucket (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hl : 81 ≤ j) (hh : j ≤ 416) :
    bucket s j ≤ (price j:ℝ)/2^52 := by
  apply near_price hl hh
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have h := hs p hp
  have hu : shift 32 p ≤ j := he.le
  have hl' : ¬ shift 32 p ≤ j-1 := by omega
  rw [shift_le (by decide) h.pos] at hu hl'
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hl'
  norm_num only [Nat.cast_ofNat] at hl' hu
  exact ⟨h,not_le.mp hl',hu⟩

lemma bucket_sum (s : Finset ℕ) (i j : ℕ) :
    (∑ k ∈ Ioc i j, bucket s k) =
      ∑ p ∈ s.filter (fun p => shift 32 p ∈ Ioc i j), 1/(p:ℝ) := by
  simp only [bucket,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq]

lemma err_le (hj : 416 ≤ j) : (Grid.extra 32 j:ℝ)/2^52 ≤ 0.00201 := by
  rw [Grid.extra]
  split
  swap
  · norm_num
  have he : Grid.err 32 j ≤ 4503599627371 := by
    unfold Grid.err Grid.up
    rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul (by positivity)]
    have ht := Nat.pow_le_pow_left hj 5
    omega
  have he' := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at he' ⊢
  linarith only [he']

end SpectralChen.Intervals.Rows.Ordered.Shell
