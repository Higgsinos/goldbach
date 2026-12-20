import Second.Frequencies.Deletion
import Second.Frequencies.Pairs
import Mathlib.Data.Nat.Totient

/-! # Measurement on actual distinct product progressions

One common coefficient is projected before using any of the mode estimates.
The two samples in the endpoint error may differ and may be signed. -/

noncomputable section
namespace Second.Frequencies
open Finset Real
open SignedReflection.Targets

variable {q r N : ℕ} {Z T : ℝ}

theorem true_prime (hq : q ∈ trueWindow N Z T) : q.Prime :=
  (mem_filter.mp hq).2.1

theorem true_band (hq : q ∈ trueWindow N Z T) :
    Z < log q ∧ log q ≤ T := by
  obtain ⟨h,h'⟩ := mem_window.mp (mem_filter.mp hq).1
  exact ⟨(lt_log_iff_exp_lt ((exp_pos _).trans h)).mpr h,
    (log_le_iff_le_exp ((exp_pos _).trans h)).mpr h'⟩

theorem true_product (hq : q ∈ trueWindow N Z T) (hr : r ∈ trueWindow N Z T) :
    Nat.Coprime (q*r) N ∧ log ((q*r : ℕ) : ℝ) ≤ 2*T := by
  have hcq := (true_prime hq).coprime_iff_not_dvd.mpr (mem_filter.mp hq).2.2
  have hcr := (true_prime hr).coprime_iff_not_dvd.mpr (mem_filter.mp hr).2.2
  refine ⟨hcq.mul_left hcr, ?_⟩
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (true_prime hq).ne_zero)
    (Nat.cast_ne_zero.mpr (true_prime hr).ne_zero)]
  linarith [(true_band hq).2, (true_band hr).2]

theorem product_price {b : ℝ} (hb : 0 ≤ b) (hq : q.Prime) (hr : r.Prime) :
    b * (1/(q:ℝ) * (1/(r:ℝ))) ≤ b / (Nat.totient (q*r) : ℝ) := by
  have hp : 0 < (Nat.totient (q*r) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq.pos hr.pos)
  have hle : (Nat.totient (q*r) : ℝ) ≤ (q:ℝ)*r := by
    exact_mod_cast Nat.totient_le (q*r)
  rw [div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_left hb hp hle

def threePrice (a : ℝ) : ℝ :=
   (37/54*a^2 - 4/9*0.060^2 - 2/9*0.102^2 - 1/54*0.144^2)/2

def measure (N : ℕ) (Z T : ℝ) (S : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
   ∑ t ∈ S, f t * signal (trueWindow N Z T) (rotation Z T) (N-t)

theorem three_measurement (g : GRH) (hN : 2 ≤ N) (hZ : 9.875 ≤ Z)
    (hZT : Z < T) (hsize : log N < 13*Z)
    (S : Finset ℕ) (f : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hA : a ≤ log (T/Z)-0.019)
    (hb : 0 ≤ b)
    (hprice : ∀ q ∈ trueWindow N Z T, ∀ r ∈ trueWindow N Z T, q ≠ r →
      b / (Nat.totient (q*r) : ℝ) ≤ progression S f N (q*r)) :
    b * threePrice a ≤ measure N Z T S f := by
  have hd := deletion_bound hN hZ hZT.le hsize
  have hm := active_total g hZ hZT hd
  have h := signal_three_modes (trueWindow N Z T) S (rotation Z T) f (fun p => 1/(p:ℝ)) N
    (fun _ h => true_prime h) hb
    (fun q hq r hr he => (product_price hb (true_prime hq) (true_prime hr)).trans
      (hprice q hq r hr he)) ha (hA.trans hm)
    (mode_bound g hZ hZT hd (j:=1) (by decide) (by norm_num))
    (mode_bound g hZ hZT hd (j:=2) (by decide) (by norm_num))
    (mode_bound g hZ hZT hd (j:=3) (by decide) (by norm_num))
    (e:=0) (z:=measure N Z T S f) (by simp [measure])
  simpa only [sub_zero,threePrice] using h

/-- The endpoint is removed on the original sample, once for all modes. -/
theorem three_measurement_transfer (g : GRH) (hN : 2 ≤ N) (hZ : 9.875 ≤ Z)
    (hZT : Z < T) (hsize : log N < 13*Z)
    (S : Finset ℕ) (f f₀ : ℕ → ℝ) {a b e : ℝ} (ha : 0 ≤ a) (hA : a ≤ log (T/Z)-0.019)
    (hb : 0 ≤ b)
    (hprice : ∀ q ∈ trueWindow N Z T, ∀ r ∈ trueWindow N Z T, q ≠ r →
      b / (Nat.totient (q*r) : ℝ) ≤ progression S f N (q*r))
    (hrange : ∀ t ∈ S, 2 ≤ N-t)
    (hcost : 50 * ∑ t ∈ S, |f t - f₀ t| ≤ e) :
    b * threePrice a - e ≤ measure N Z T S f₀ := by
  have hc : ∀ t ∈ S, ((trueWindow N Z T).filter fun q => q ∣ N-t).card ≤ 12 := by
    intro t ht
    apply window_factor_card (hrange t ht) (by linarith : 0 ≤ Z) hZT.le
    · have hpos : 0 < ((N-t : ℕ) : ℝ) := by exact_mod_cast (by have := hrange t ht; omega : 0 < N-t)
      exact (log_le_log hpos (Nat.cast_le.mpr (Nat.sub_le N t))).trans_lt hsize
    · intro q hq
      obtain ⟨hp,hdiv⟩ := mem_filter.mp hq
      exact ⟨true_prime hp, hdiv, (mem_filter.mp hp).1⟩
  have h := (le_abs_self _).trans ((signal_cost_abs _ S (rotation Z T)
    (fun t => f t - f₀ t) N hc).trans hcost)
  simp only [sub_mul, sum_sub_distrib] at h
  have hv : measure N Z T S f - measure N Z T S f₀ ≤ e := h
  linarith [three_measurement g hN hZ hZT hsize S f ha hA hb hprice]

end Second.Frequencies

#print axioms Second.Frequencies.three_measurement_transfer

