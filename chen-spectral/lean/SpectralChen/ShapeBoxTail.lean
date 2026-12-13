import SpectralChen.ShapeBoxApprox
import SpectralChen.ShapeBoxErrors
import SpectralChen.ShapeBoxSquares

/-!
# Summed errors of the short interval approximation
-/

noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes LargeSieve Finset Real
open scoped Classical

variable {N Q i L : ℕ} {Z W C : ℝ} {F : Form}

def remainder (i N L : ℕ) (F : Form) (m : ℕ) :=
  sample i F N m - approximation i N L F m

private theorem weighted_sum {f g : ℕ → ℝ}
    (hf : ∀ m ∈ center N, |f m| ≤ C / L + if Bad i N m then budget i C else 0)
    (hc : 1 ≤ C)
    (hg : ∀ m ∈ center N, 0 ≤ g m ∧ g m ≤ W^3) :
    (∑ m ∈ center N, |f m| * g m) ≤
      (C/L) * (∑ m ∈ center N, g m) + budget i C * ((badSet i N).card * W^3) := by
  have hn := (zero_le_one.trans hc).trans (budget_ge i hc)
  refine (sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hf m hm) (hg m hm).1).trans ?_
  simp only [add_mul,sum_add_distrib,← mul_sum]
  apply add_le_add le_rfl
  simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hn
  exact (sum_le_sum fun m hm => (hg m (mem_filter.mp hm).1).2).trans_eq
    (by rw [sum_const,nsmul_eq_mul]; rfl)

theorem frame_eight (h : Frame N Z W) : (1+log N)^8 ≤ Z^2 := by
  rw [show 8 = 4*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h.hsum 2

theorem size_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) :
    size N (remainder i N L F) ≤ (C+budget i C) * N / Z^3 := by
  have hb := hc.pos
  have hn := zero_le_one.trans hb
  have hz := h.zpos
  have hL : (0:ℝ) < L := (pow_pos hz 3).trans_le hl
  have hp : 0 < L := by exact_mod_cast hL
  have ht := weighted_sum (f:=remainder i N L F)
    (fun _ hm => approximation_error hf hc hp hN hm) hb (g:=fun _ => 1)
    (fun _ _ => ⟨zero_le_one,one_le_pow₀ h.wone⟩)
  simp only [mul_one,sum_const,nsmul_eq_mul] at ht
  have hs : ((center N).card:ℝ) ≤ N :=
    Nat.cast_le.mpr ((card_le_card (show center N ⊆ range N from filter_subset _ _)).trans_eq
      (card_range N))
  exact ht.trans ((add_le_add (mul_le_mul (div_le_div_of_nonneg_left hn (pow_pos hz 3) hl)
    hs (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (small_set h hr) (hn.trans (budget_ge _ hb)))).trans_eq (by ring))

theorem shifted_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) :
    shifted N (remainder i N L F) ≤ (C+budget i C) * N / Z := by
  have hb := hc.pos
  have hn := zero_le_one.trans hb
  have hz := h.zpos
  have hL : (0:ℝ) < L := (pow_pos hz 3).trans_le hl
  have hp : 0 < L := by exact_mod_cast hL
  have hs : center N ⊆ Icc 1 N := fun m hm => mem_Icc.mpr
    ⟨(center_gt_one (by omega) hm).le,(mem_center.mp hm).1.le⟩
  have ht := weighted_sum (f:=remainder i N L F)
    (fun _ hm => approximation_error hf hc hp hN hm) hb (g:=fun m => tau (N-m)^3)
    (fun m hm => by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs (reflect_center hm))
      exact ⟨pow_nonneg (tau_nonneg _) _,pow_le_pow_left₀ (tau_nonneg _) (h.ht _ h₁ h₂) _⟩)
  have hu : (∑ m ∈ center N, tau (N-m)^3) ≤ N * Z^2 := by
    refine (reflect_sum N (fun _ m => tau m ^ 3)).le.trans ?_
    refine (sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => pow_nonneg (tau_nonneg _) _)).trans ?_
    exact (tau_moment N 3).trans (mul_le_mul_of_nonneg_left (frame_eight h) (Nat.cast_nonneg _))
  have hv := (small_set h hr).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz
    (le_self_pow₀ h.zone (by decide : (3:ℕ) ≠ 0)))
  refine ht.trans ((add_le_add (mul_le_mul (div_le_div_of_nonneg_left hn (pow_pos hz 3) hl)
    hu (sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) _) (by positivity))
    (mul_le_mul_of_nonneg_left hv (hn.trans (budget_ge _ hb)))).trans_eq ?_)
  field_simp

theorem remainder_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) (S : Star N Q) :
    weightedError S (remainder i N L F) 2 ≤ 3 * (C+budget i C) * N / Z := by
  have hz := h.zpos
  refine (weighted_le (by omega) S _).trans ?_
  refine (add_le_add (shifted_bound hN h hr hl hf hc) (mul_le_mul
    (mul_le_mul_of_nonneg_left (size_bound hN h hr hl hf hc) (by norm_num : (0:ℝ) ≤ 2))
    (frame_eight h) (by positivity) ?_)).trans_eq ?_
  · have hn := zero_le_one.trans hc.pos
    have := hn.trans (budget_ge i hc.pos)
    positivity
  field_simp
  ring

end SpectralChen.ShapeBox
