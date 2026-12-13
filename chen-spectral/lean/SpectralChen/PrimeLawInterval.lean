import SpectralChen.PrimeLawFactors

/-!
# Endpoints of the final prime interval

The lower endpoint can be opened without a correction. Equality
there forces the prime to divide the modulus.
-/

noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter
open scoped Classical Topology

variable {N d p : ℕ} {X : ℝ}

theorem mem_primesTo (hX : 0 ≤ X) :
    p ∈ primesTo N d X ↔ (p:ℝ) ≤ X ∧ p.Prime ∧ p.Coprime (N*d) := by
  rw [primesTo_eq,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hX,and_assoc]

theorem last_as_sdiff (hd : 1 ≤ d) (hd' : d ≤ N) :
    lastPrimes N d =
      primesTo N d (3/4*height N d) \ primesTo N d (1/4*height N d) := by
  have hn : 0 < N := hd.trans hd'
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hx : 0 < height N d := by unfold height; positivity
  ext p
  have h₁ : (p:ℝ) ≤ 1/4*height N d ↔ 4*(d*p) ≤ N := by
    rw [height,← mul_div_assoc,le_div_iff₀ hd₀]
    have ht : 4*((d:ℝ)*p) ≤ N ↔ 4*(d*p) ≤ N := by norm_cast
    rw [← ht]; constructor <;> intro h <;> linarith
  have h₂ : (p:ℝ) ≤ 3/4*height N d ↔ 4*(d*p) ≤ 3*N := by
    rw [height,← mul_div_assoc,le_div_iff₀ hd₀]
    have ht : 4*((d:ℝ)*p) ≤ 3*N ↔ 4*(d*p) ≤ 3*N := by norm_cast
    rw [← ht]; constructor <;> intro h <;> linarith
  rw [lastPrimes,mem_filter,mem_Icc,Finset.mem_sdiff,mem_primesTo (by positivity),
    mem_primesTo (by positivity),h₂,h₁]
  constructor
  · rintro ⟨_,hp,hc,hl,hu⟩
    refine ⟨⟨hu,hp,hc⟩,fun h => hp.coprime_iff_not_dvd.mp hc ?_⟩
    have he := hl.antisymm h.1
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left p d) 4) d
  · rintro ⟨⟨hu,hp,hc⟩,hl⟩
    have hv := Nat.le_mul_of_pos_left p hd
    exact ⟨⟨hp.pos,by omega⟩,hp,hc,le_of_not_gt (fun h => hl ⟨h.le,hp,hc⟩),hu⟩

theorem primesTo_mono (N d : ℕ) {X Y : ℝ} (h : X ≤ Y) :
    primesTo N d X ⊆ primesTo N d Y := by
  intro p hp
  rw [primesTo_eq,mem_filter,Nat.mem_primesLE] at hp ⊢
  exact ⟨⟨hp.1.1.trans (Nat.floor_mono h),hp.1.2⟩,hp.2⟩

theorem last_card (hd : 1 ≤ d) (hd' : d ≤ N) :
    ((lastPrimes N d).card:ℝ) =
      ((primesTo N d (3/4*height N d)).card:ℝ) - (primesTo N d (1/4*height N d)).card := by
  have h₁ : 1/4*height N d ≤ 3/4*height N d :=
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold height; positivity)
  have ht := primesTo_mono N d h₁
  rw [last_as_sdiff hd hd',card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]

theorem last_card_le (hd : 1 ≤ d) (hd' : d ≤ N) :
    (lastPrimes N d).card ≤ Nat.primeCounting ⌊height N d⌋₊ := by
  have hx : 3/4*height N d ≤ height N d :=
    mul_le_of_le_one_left (by unfold height; positivity) (by norm_num)
  rw [last_as_sdiff hd hd',← Nat.primesLE_card_eq_primeCounting]
  refine card_le_card ((sdiff_subset.trans (primesTo_mono N d hx)).trans ?_)
  rw [primesTo_eq]
  exact filter_subset _ _

theorem primesTo_card_error (hd : 1 ≤ d) (hd' : d ≤ N) (X : ℝ) :
    |(Nat.primeCounting ⌊X⌋₊:ℝ) - (primesTo N d X).card| ≤ 2*log N/log 2 := by
  have hs : primesTo N d X ⊆ Nat.primesLE ⌊X⌋₊ := by rw [primesTo_eq]; exact filter_subset _ _
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.cast_sub (card_le_card hs),
    ← card_sdiff_of_subset hs,abs_of_nonneg (by positivity)]
  exact (Nat.cast_le.mpr (card_le_card (excluded_subset hd hd' X))).trans (factor_card hd hd')

end SpectralChen.Sampling