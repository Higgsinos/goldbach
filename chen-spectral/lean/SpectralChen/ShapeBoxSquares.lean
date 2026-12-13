import SpectralChen.ShapeBoxMark

/-!
# The exceptional set of repeated rough factors

No distribution theorem is needed for large squares. Counting their
multiples and using the harmonic sum suffices, even with the divisor
loss in the numerator of the progression norm.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes LargeSieve Finset Real
open scoped Classical

variable {i N : ℕ} {Z W : ℝ}

def badSet (i N : ℕ) := (center N).filter (Bad i N)

theorem bad_count (i : ℕ) (hN : 5 ≤ N) :
    ((badSet i N).card : ℝ) ≤ (N:ℝ) / (N:ℝ)^δ i * (1+log N) := by
  let s := (Icc 1 N).filter fun p : ℕ => (N:ℝ)^δ i ≤ p
  let A (p : ℕ) := (Ioc 0 N).filter fun m => p^2 ∣ m
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : badSet i N ⊆ s.biUnion A := by
    intro m hm
    obtain ⟨hm,p,hp,hr,hd⟩ := mem_filter.mp hm
    have hu := center_gt_one hN hm
    have hv := (mem_center.mp hm).1.le
    have hq := Nat.le_of_dvd (by omega : 0 < m) hd
    have hl : p ≤ N := by nlinarith [hp.pos]
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hl⟩,hr⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hv⟩,hd⟩⟩
  have hc : (badSet i N).card ≤ ∑ p ∈ s, (A p).card :=
    (card_le_card hs).trans card_biUnion_le
  have hd : (0:ℝ) < (N:ℝ)^δ i := by positivity
  refine (Nat.cast_le (α:=ℝ)).mpr hc |>.trans ?_
  rw [Nat.cast_sum]
  have hh : (∑ p ∈ s, (1:ℝ)/p) ≤ 1+log N := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans ?_
    simpa using tau_harmonic N 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (N:ℝ)/(N:ℝ)^δ i))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hr⟩ := mem_filter.mp hp
  have hp' := hd.trans_le hr
  unfold A
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  have hq : ((N/(p^2):ℕ):ℝ) * (p:ℝ)^2 ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (p^2)
  refine ((le_div_iff₀ (pow_pos hp' 2)).mpr hq).trans ?_
  rw [div_mul_div_comm,mul_one,sq]
  exact div_le_div_of_nonneg_left hn.le (mul_pos hd hp') (mul_le_mul_of_nonneg_right hr hp'.le)

theorem frame_square (i : ℕ) (h : Frame N Z ((N:ℝ)^powerIndex (δ i))) :
    ((N:ℝ)^powerIndex (δ i))^8 ≤ (N:ℝ)^δ i := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast h.npos
  rw [← rpow_natCast _ 8,← rpow_mul (by positivity)]
  apply rpow_le_rpow_of_exponent_le hn
  have hd := δ_pos i
  have he := min_le_left (δ i / 2000) Mixed.exponent
  unfold powerIndex
  push_cast
  linarith

theorem small_set (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i) :
    ((badSet i N).card:ℝ) * W^3 ≤ (N:ℝ) / Z^3 := by
  have hw := h.wpos
  have hz := h.zpos
  have hd : 0 < (N:ℝ)^δ i := (pow_pos hw 8).trans_le hr
  have hb := bad_count i (show 5 ≤ N by have := h.hn; omega)
  refine (mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left
    h.log_one (by positivity))) (pow_pos hw 3).le).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hd (pow_pos hz 3)]
  have hu : Z^4 * W^3 ≤ (N:ℝ)^δ i := by
    refine le_trans ?_ hr
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le h.zw 4) (pow_pos hw 3).le).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h.wone (by decide)
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

end SpectralChen.ShapeBox
