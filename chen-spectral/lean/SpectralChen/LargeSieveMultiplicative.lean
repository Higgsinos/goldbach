import SpectralChen.LargeSieve
import SpectralChen.LargeSieveCharacters

/-!
# Multiplicative large sieve

Use the representative in (0, r] so that even the unique residue for
modulus one is sampled at a right endpoint in the unit interval.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Real

variable {r : ℕ} [NeZero r]

def numerator (a : ZMod r) := if a.val = 0 then r else a.val

theorem numerator_cast (a : ZMod r) : (numerator a : ZMod r) = a := by
  unfold numerator
  split
  · next h => rw [(ZMod.val_eq_zero a).mp h, ZMod.natCast_self]
  · exact ZMod.natCast_zmod_val _

theorem numerator_range (a : ZMod r) : 0 < numerator a ∧ numerator a ≤ r := by
  unfold numerator
  split
  · exact ⟨NeZero.pos _, le_rfl⟩
  · next h => exact ⟨Nat.pos_of_ne_zero h, a.val_lt.le⟩

theorem numerator_coprime {a : ZMod r} (h : a ∈ residues r) :
    (numerator a).Coprime r := by
  rw [← ZMod.isUnit_iff_coprime, numerator_cast]
  exact (Finset.mem_filter.mp h).2

theorem fraction_phase (a : ZMod r) (n : ℕ) :
    ZMod.stdAddChar ((n : ZMod r) * a) = phase n ((numerator a : ℝ) / r) := by
  have he := ZMod.stdAddChar_coe (N := r) ((n:ℤ) * numerator a)
  push_cast at he
  rw [numerator_cast] at he
  rw [he, phase]
  push_cast
  congr 1
  ring

theorem sample_bound (s : Finset ℕ) (b : ℕ → ℂ) :
    (r:ℝ) / r.totient * (∑ χ ∈ primitiveChars r, ‖twisted s b χ‖^2) ≤
      ∑ a ∈ residues r, ‖poly s b ((numerator a : ℝ) / r)‖^2 := by
  simpa only [additiveImage, fraction_phase, poly] using primitive_bound (r := r) s b

abbrev FractionIndex := Σ d : ℕ+, ZMod (d:ℕ)
def indices (T : Finset ℕ+) : Finset FractionIndex :=
  T.sigma (fun d => residues (d:ℕ))
def point (i : FractionIndex) : ℝ := (numerator i.2 : ℝ) / (i.1 : ℕ)

theorem cross_ne {d e : ℕ+} {a : ZMod (d:ℕ)} {b : ZMod (e:ℕ)}
    (ha : a ∈ residues (d:ℕ)) (hb : b ∈ residues (e:ℕ))
    (hne : (⟨d, a⟩ : FractionIndex) ≠ ⟨e, b⟩) :
    numerator a * (e:ℕ) ≠ numerator b * (d:ℕ) := by
  intro h
  have hde : (d:ℕ) ∣ (e:ℕ) :=
    (numerator_coprime ha).symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _)
  have hed : (e:ℕ) ∣ (d:ℕ) :=
    (numerator_coprime hb).symm.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _)
  have he := PNat.coe_injective (Nat.dvd_antisymm hde hed)
  subst e
  have hab := Nat.eq_of_mul_eq_mul_right d.pos h
  have hx := congrArg (fun n : ℕ => (n : ZMod (d:ℕ))) hab
  simp only [numerator_cast] at hx
  subst b
  exact hne rfl

theorem rational_gap {a b d e Q : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdQ : d ≤ Q) (heQ : e ≤ Q) (hne : a*e ≠ b*d) :
    ((Q:ℝ)^2)⁻¹ ≤ |(a:ℝ)/d - (b:ℝ)/e| := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have h₁ : (1:ℝ) ≤ |(a:ℝ)*e - b*d| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have ht : (a:ℝ)*e + 1 ≤ b*d := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_abs.mpr (.inr (by linarith))
    · have ht : (b:ℝ)*d + 1 ≤ a*e := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_abs.mpr (.inl (by linarith))
  have h₂ : (d:ℝ)*e ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hdQ heQ
  rw [div_sub_div _ _ hd'.ne' he'.ne', abs_div, abs_of_pos (mul_pos hd' he'), ← one_div]
  rw [mul_comm (d:ℝ) b]
  exact div_le_div₀ (abs_nonneg _) h₁ (mul_pos hd' he') h₂

variable {T : Finset ℕ+} {Q : ℕ}

theorem points_separated (hT : ∀ d ∈ T, (d:ℕ) ≤ Q) :
    ∀ i ∈ indices T, ∀ j ∈ indices T, i ≠ j → ((Q:ℝ)^2)⁻¹ ≤ |point i - point j| := by
  rintro ⟨d, a⟩ hi ⟨e, b⟩ hj hne
  obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hi
  obtain ⟨he, hb⟩ := Finset.mem_sigma.mp hj
  exact rational_gap d.pos e.pos (hT d hd) (hT e he) (cross_ne ha hb hne)

theorem points_range (hT : ∀ d ∈ T, (d:ℕ) ≤ Q) :
    ∀ i ∈ indices T, ((Q:ℝ)^2)⁻¹ ≤ point i ∧ point i ≤ 1 := by
  rintro ⟨d, a⟩ hi
  have hd : (d:ℕ) ≤ Q := hT d (Finset.mem_sigma.mp hi).1
  have hd' : 0 < ((d:ℕ):ℝ) := by exact_mod_cast d.pos
  have hdQ : (d:ℕ) ≤ Q^2 := hd.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨ha, hb⟩ := numerator_range a
  change _ ≤ (numerator a : ℝ) / (d:ℕ) ∧ (numerator a : ℝ) / (d:ℕ) ≤ _
  rw [← one_div]
  exact ⟨div_le_div₀ (by positivity) (by exact_mod_cast ha) hd' (by exact_mod_cast hdQ),
    (div_le_one hd').mpr (by exact_mod_cast hb)⟩

/-- The moduli can be any subset of the positive integers up to `Q`. -/
theorem multiplicative (hQ : 0 < Q) (hT : ∀ d ∈ T, (d:ℕ) ≤ Q)
    (s : Finset ℕ) (b : ℕ → ℂ) {M : ℕ} (hM : 0 < M) (hm : ∀ n ∈ s, n ≤ M) :
    (∑ d ∈ T, ((d:ℕ):ℝ) / (d:ℕ).totient *
      ∑ χ ∈ primitiveChars (d:ℕ), ‖twisted s b χ‖^2) ≤
      ((Q:ℝ)^2 + 4*π*M) * ∑ n ∈ s, ‖b n‖^2 := by
  have h := additive (indices T) point (by positivity : 0 < ((Q:ℝ)^2)⁻¹)
    (points_range hT) (points_separated hT) s b hM hm
  rw [inv_inv, indices, Finset.sum_sigma] at h
  exact (Finset.sum_le_sum (fun d (_ : d ∈ T) => sample_bound (r := (d:ℕ)) s b)).trans h

end SpectralChen.LargeSieve
