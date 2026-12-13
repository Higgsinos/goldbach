import SpectralChen.AbsoluteRegular

/-!
# A quadratic cap on the row gain

An affine variational formula gives uniform continuity at the origin.
The optimizer is allowed to hit the endpoint 1/2.
-/
noncomputable section
namespace SpectralChen.Absolute

def cap (x t : ℝ) := let h := min x (t/2); h - h^2/t

theorem cap_bounds {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ cap x t ∧ cap x t ≤ x := by
  let g := min x (t/2)
  have hg : 0 ≤ g := le_min hx (by positivity)
  have hu : g ≤ t/2 := min_le_right _ _
  change 0 ≤ g - g^2/t ∧ g - g^2/t ≤ x
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (by positivity)).trans (min_le_left _ _)⟩
  rcases ht.eq_or_lt with h|h
  · simpa [← h] using hg
  exact (div_le_iff₀ h).mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hg)

theorem cap_support {x t z : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hz : z ≤ 1/2) :
    cap x t ≤ (1-2*z)*x + z^2*t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h]
    simp only [cap,zero_div,min_eq_right hx,div_zero,sub_zero,mul_zero,add_zero]
    exact mul_nonneg (by linarith) hx
  let g := min x (t/2)
  have hu : g ≤ x := min_le_left _ _
  have hsq : g - g^2/t ≤ (1-2*z)*g + z^2*t := by
    rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ h]
    linarith only [sq_nonneg (g-z*t)]
  exact hsq.trans (add_le_add_left (mul_le_mul_of_nonneg_left hu (by linarith)) _)

theorem cap_best {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1/2 ∧ cap x t = (1-2*z)*x + z^2*t := by
  rcases ht.eq_or_lt with h|h
  · refine ⟨1/2,by norm_num,le_rfl,?_⟩
    rw [← h]
    norm_num [cap,min_eq_right hx]
  rcases le_total x (t/2) with hu|hu
  · refine ⟨x/t,by positivity,(div_le_iff₀ h).mpr (by linarith),?_⟩
    simp only [cap,min_eq_left hu]
    field_simp
    ring
  refine ⟨1/2,by norm_num,le_rfl,?_⟩
  simp only [cap,min_eq_right hu]
  field_simp
  ring

theorem cap_one_side {x y t s u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u) (hd : x-y ≤ u) :
    cap x t - cap y s ≤ u + |t-s| := by
  obtain ⟨z,hz,hz',he⟩ := cap_best hy hs
  have hc := cap_support hx ht hz'
  have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1-2*z by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (show 1-2*z ≤ 1 by linarith) hu
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (t-s)) (sq_nonneg z)
  have h₄ := mul_le_mul_of_nonneg_right (show z^2 ≤ 1 by nlinarith) (abs_nonneg (t-s))
  linarith only [he,hc,h₁,h₂,h₃,h₄]

def extended (x y : ℝ) := cap (max x 0) (max y 0)

theorem extended_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : extended x y = cap x y := by
  rw [extended,max_eq_left hx,max_eq_left hy]

theorem cap_change (x y z t : ℝ) : |extended x y - extended z t| ≤ |x-z| + |y-t| := by
  suffices h : ∀ a b c d, extended a b - extended c d ≤ |a-c| + |b-d| by
    refine abs_sub_le_iff.mpr ⟨h _ _ _ _,?_⟩
    simpa only [abs_sub_comm z x,abs_sub_comm t y] using h z t x y
  intro a b c d
  exact (cap_one_side (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (abs_nonneg (a-c))
    ((le_abs_self _).trans (abs_max_sub_max_le_abs _ _ _))).trans
    (add_le_add le_rfl (abs_max_sub_max_le_abs _ _ _))

end SpectralChen.Absolute
