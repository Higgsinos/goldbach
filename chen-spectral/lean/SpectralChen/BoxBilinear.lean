import SpectralChen.BoxScale

/-!
# The balanced terms for one complementary divisor

Both the prime product and the final convolution of Vaughan's identity
have a bounded first coefficient and a second coefficient whose energy
is bounded on each initial segment.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed
open scoped Classical

variable {N h : ℕ} {Z W : ℝ} {a b : ℕ → ℂ} {x y : ℕ → ℕ} {S₀ : Finset ℕ}

def prodSum (a b : ℕ → ℂ) (x y : ℕ → ℕ) (s : Finset ℕ) := productWindow s a b x y

theorem box_block (p : Frame N Z W) (hh : 0 < h)
    (hmix : ∀ i ∈ S₀, (1 ≤ i ∧ i ≤ N) ∧ Z^80 ≤ i ∧ Z^80*i ≤ N ∧ x i ≤ y i ∧ i*y i ≤ N)
    (ha : ∀ i ∈ S₀, ‖a i‖ ≤ Z) (hb : ∀ K ≤ N, charge (Icc 1 K) b ≤ K*Z^2)
    {T : Finset ℕ+} {R : ℕ} (hr : 0 < R)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ (r:ℕ) ≤ 2*R)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    {S : Finset ℕ} (hs : S ⊆ S₀) {L : ℕ} (hl : 0 < L)
    (hS : ∀ d ∈ S, L ≤ d ∧ d ≤ 2*L) :
    blockCost T h (prodSum a b x y S) ≤ 1/(h.totient:ℝ) * (320*Z^3*N/Z^40) := by
  have hz := p.zpos
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he, blockCost, prodSum, productWindow]
    positivity
  obtain ⟨d,hd⟩ := he
  have h₁ := hmix d (hs hd)
  have h₂ := (hS _ hd).1
  have h₃ := (hS _ hd).2
  have h₄ := h₂.trans h₁.1.2
  have h₅ := h₁.2.1
  have h₆ := h₁.2.2.1
  let K := N/L
  have hK : 0 < K := Nat.div_pos h₄ hl
  have hkn : K ≤ N := Nat.div_le_self _ _
  have hprod : (L:ℝ)*K ≤ N := by exact_mod_cast Nat.mul_div_le N L
  have hM : Z^80*((2*L:ℕ):ℝ) ≤ 2*N := by
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul
      (le_refl (Z^80)) (Nat.cast_le.mpr h₂)
      (by positivity) (by positivity)).trans h₆) (by positivity)
  have hu : Z^80*K ≤ 2*N := by
    have hau : Z^80 ≤ 2*(L:ℝ) := h₅.trans (by exact_mod_cast h₃)
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_right hau (Nat.cast_nonneg K)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2))
  have hm : ∀ d ∈ S, x d ≤ y d ∧ y d ≤ K := by
    intro j hj
    have hj' := (hS j hj).1
    obtain ⟨he,ht⟩ := (hmix j (hs hj)).2.2.2
    refine ⟨he,(Nat.le_div_iff_mul_le hl).mpr ?_⟩
    exact (Nat.mul_le_mul_left _ hj').trans ((mul_comm _ _).le.trans ht)
  have hsc : S.card ≤ 2*L := by
    refine (card_le_card (show S ⊆ Icc 1 (2*L) from fun i hi =>
      mem_Icc.mpr ⟨hl.trans_le (hS i hi).1, (hS i hi).2⟩)).trans_eq (by simp)
  have hac : charge S a ≤ ((2*L:ℕ):ℝ)*Z^2 := by
    refine (sum_le_sum (fun i (hi : i ∈ S) => pow_le_pow_left₀ (norm_nonneg _)
      (ha i (hs hi)) 2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsc) (by positivity)
  refine energy_power hr hh hT S _ _ (show 0 < 2*L by omega) hK
    (fun j hj => mem_Icc.mpr ⟨hl.trans_le (hS j hj).1,(hS j hj).2⟩) hz
    hac (hb K hkn)
    _ _ hm (by positivity) ?_ hM hu hR hL ?_
  · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  · exact (add_le_add_left (Nat.cast_le.mpr (Nat.log_mono_right (b:=2) hkn)) 2).trans p.hlog

theorem box_range (p : Frame N Z W) (hh : 0 < h)
    (hmix : ∀ i ∈ S₀, (1 ≤ i ∧ i ≤ N) ∧ Z^80 ≤ i ∧ Z^80*i ≤ N ∧ x i ≤ y i ∧ i*y i ≤ N)
    (ha : ∀ i ∈ S₀, ‖a i‖ ≤ Z) (hb : ∀ K ≤ N, charge (Icc 1 K) b ≤ K*Z^2)
    {T : Finset ℕ+} {R : ℕ} (hr : 0 < R)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ (r:ℕ) ≤ 2*R)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R) :
    blockCost T h (prodSum a b x y (S₀)) ≤
      Z * (1/(h.totient:ℝ) * (320*Z^3*N/Z^40)) := by
  let S j := (S₀).filter (fun i => Nat.log 2 i = j)
  have hs : ∀ i ∈ S₀, Nat.log 2 i ∈ logs N := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (hmix i hi).1.2))
  have he : prodSum a b x y (S₀) =
      ∑ j ∈ logs N, prodSum a b x y (S j) := by
    funext r χ
    rw [spectrum_apply]
    unfold prodSum productWindow
    rw [← sum_fiberwise_of_maps_to (g:=Nat.log 2) hs]
  rw [he]
  refine (blockCost_sum _ _ _ _).trans ?_
  have hv (j : ℕ) (_ : j ∈ logs N) := box_block p hh hmix ha hb hr hT hR hL
    (S:=S j) (filter_subset _ _) (L:=2^j) (by positivity) (fun i hi =>
      log_point (hmix i (mem_filter.mp hi).1).1.1 (mem_filter.mp hi).2)
  refine (sum_le_sum hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hz := p.zpos
  exact mul_le_mul_of_nonneg_right (p.logs_size) (by positivity)

theorem box_high (p : Frame N Z W) (hh : 0 < h)
    (hmix : ∀ i ∈ S₀, (1 ≤ i ∧ i ≤ N) ∧ Z^80 ≤ i ∧ Z^80*i ≤ N ∧ x i ≤ y i ∧ i*y i ≤ N)
    (ha : ∀ i ∈ S₀, ‖a i‖ ≤ Z) (hb : ∀ K ≤ N, charge (Icc 1 K) b ≤ K*Z^2)
    {T : Finset ℕ+} (ht : ∀ r ∈ T, (r:ℕ) ≤ N ∧ Z^40 ≤ (r:ℕ) ∧
      Z^80*((r:ℕ):ℝ)^2 ≤ N) :
    blockCost T h (prodSum a b x y (S₀)) ≤
      (1/(h.totient:ℝ)) * (320*Z^5*N/Z^40) := by
  have hz := p.zpos
  let f (r : ℕ+) := Nat.log 2 (r:ℕ)
  let S j := T.filter (fun r => f r = j)
  have hs : ∀ r ∈ T, f r ∈ logs N := fun r hr =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (ht r hr).1))
  have hv (j : ℕ) (_ : j ∈ logs N) :
      blockCost (S j) h (prodSum a b x y (S₀)) ≤
        Z * (1/(h.totient:ℝ) * (320*Z^3*N/Z^40)) := by
    rcases (S j).eq_empty_or_nonempty with he|⟨r,hr⟩
    · simp only [he,blockCost,sum_empty]; positivity
    have hi (d : ℕ+) (hd : d ∈ S j) := log_point d.pos (mem_filter.mp hd).2
    have hh' := ht r (mem_filter.mp hr).1
    exact box_range p hh hmix ha hb (R:=2^j) (by positivity) hi
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (hi r hr).1) 2) (by positivity)).trans hh'.2.2)
      (hh'.2.1.trans (by exact_mod_cast (hi r hr).2))
  unfold blockCost
  rw [← sum_fiberwise_of_maps_to (g:=f) hs]
  refine (sum_le_sum hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (p.logs_size) (by positivity : 0 ≤
    Z * (1/(h.totient:ℝ) * (320*Z^3*N/Z^40)))).trans_eq (by ring)

end SpectralChen.Boxes