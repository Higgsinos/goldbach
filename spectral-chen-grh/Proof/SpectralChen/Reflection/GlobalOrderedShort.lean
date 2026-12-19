import SpectralChen.Reflection.GlobalOrderedShortRun
import SpectralChen.Reflection.GlobalOrderedSpacing

/-! The short-prime spacing bound at the six finite scales. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered
open Real Finset SignedReflection.Targets SpectralChen.Intervals.Fourier

namespace ShortGrid

theorem low {s : Finset ℕ} {x : ℝ} (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s.filter (fun p : ℕ => (p:ℝ)<exp (x-20)), √(exp x/(p:ℝ))) ≤ exp x/10000 := by
  let M := ⌊exp (x-20)⌋₊
  let A := s.filter (fun p : ℕ => (p:ℝ)<exp (x-20))
  have hsub : A ⊆ range (M+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (mem_filter.mp hp).2.le))
  have h (p : ℕ) (hp : p ∈ A) :
      √(exp x/(p:ℝ)) ≤ √(exp x) * (2*(√(p:ℝ)-√(↑(p-1:ℕ):ℝ))) := by
    rw [Real.sqrt_div (exp_pos _).le,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (Cell.step (hs _ (mem_filter.mp hp).1).pos) (sqrt_nonneg _)
  have hh := sum_le_sum h
  rw [← mul_sum,← mul_sum] at hh
  have hg := sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun p : ℕ => √(p:ℝ) - √(↑(p-1:ℕ):ℝ)) (fun p _ _ => sub_nonneg.mpr
      (sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)))
  rw [Cell.telescoping] at hg
  have hg' := hg.trans (sqrt_le_sqrt (Nat.floor_le (exp_pos (x-20)).le))
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg'
    (by norm_num : (0:ℝ) ≤ 2)) (sqrt_nonneg _)).trans ?_)
  rw [SignedReflection.Reciprocal.sqrt_exp,SignedReflection.Reciprocal.sqrt_exp,mul_left_comm,
    ← exp_add,show x/2+(x-20)/2 = x-10 by ring,exp_sub,← mul_div_assoc]
  have he : 20000 ≤ exp 10 := by
    have hr := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) 10
    rw [← exp_nat_mul] at hr
    norm_num at hr
    linarith only [hr]
  rw [div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos x).le]

theorem total (g : GRH) {y z u : ℕ} (he : valid y z u) {x : ℝ} (hy : (y:ℝ) ≤ 128*x)
    (hz : 0 < z) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ (z:ℝ) ≤ 128*log p ∧ (p:ℝ) ≤ exp x) :
    2*(∑ p ∈ s, raw x p) ≤ ((u:ℝ)+1)/5000 * exp x := by
  have hp (p : ℕ) (h : p ∈ s) : 0 ≤ raw x p := sub_nonneg.mpr
    (one_le_sqrt.mpr ((one_le_div (by exact_mod_cast (hs p h).1.pos : 0 < (p:ℝ))).mpr
      (hs p h).2.2))
  have hc : Cost x s 0 0 := by
    have h (p : ℕ) (h' : p ∈ s) : clipped x 0 p = 0 := by
      simp only [clipped,Nat.cast_zero,zero_mul,min_eq_right (mul_nonneg T_pos.le (hp _ h'))]
    rw [Cost,sum_eq_zero h]
    simp
  have hc' : ∀ p ∈ s, exp (x-(↑(0:ℕ):ℝ)/128) ≤ (p:ℝ) → T*raw x p ≤ (↑(0:ℕ):ℝ)*log p := by
    intro p h ht
    have := raw_le (hs p h).1.pos ht
    norm_num at this ⊢
    exact mul_nonpos_of_nonneg_of_nonpos T_pos.le this
  obtain ⟨l,h₁,h₂⟩ := sound g hy hz (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)
    (by simp) (by simp) hc hc' (by decide) he
  have point (p : ℕ) (h : p ∈ s) : T*raw x p ≤ clipped x l p +
      (T:ℝ)*(if (p:ℝ)<exp (x-20) then √(exp x/(p:ℝ)) else 0) := by
    split
    · have he : 0 ≤ clipped x l p := le_min (mul_nonneg T_pos.le (hp p h))
        (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
      unfold raw
      linarith only [he,T_pos]
    rename_i hh
    rw [clipped,min_eq_left (h₂ p h (not_lt.mp hh)),mul_zero,add_zero]
  have h₃ := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter] at h₃
  apply le_of_mul_le_mul_left _ T_pos
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (low (x:=x) (fun p h => (hs p h).1)) T_pos.le]

end ShortGrid

namespace Cell
open ShortGrid
variable (c : Cell)

theorem spacing_grid (g : GRH) {y z' u : ℕ} (he : valid y z' u)
    (hy : (y:ℝ) ≤ 128*(c.b-2*c.Y)) (hz : 0 < z') (hl : (z':ℝ) ≤ 128*c.Z)
    (N : ℕ) :
    spacing (c.short N) c.Q ≤ ((u:ℝ)+1)/5000 * exp (c.b-2*c.Y) := by
  have hq : (c.Q:ℝ) ≤ exp (c.b-2*c.Y) := Nat.floor_le (exp_pos _).le
  have hs (p : ℕ) (hp : p ∈ c.short N) :
      p.Prime ∧ (z':ℝ) ≤ 128*log p ∧ (p:ℝ) ≤ exp (c.b-2*c.Y) := by
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hp
    have hu := (lt_log_iff_exp_lt (by exact_mod_cast h₁.pos : 0 < (p:ℝ))).mpr h₂
    exact ⟨h₁,by linarith,(Nat.cast_le.mpr (c.short_le N p hp)).trans hq⟩
  refine le_trans ?_ (total g he hy hz _ hs)
  unfold spacing raw
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun p _ =>
    sub_le_sub (sqrt_le_sqrt (div_le_div_of_nonneg_right hq (Nat.cast_nonneg p))) le_rfl))
    (by norm_num)

theorem spacing_S08 (g : GRH) (hy : 20.375 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.12 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=2608) (z':=800) (u:=598) g upper08
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S08b (g : GRH) (hy : 22.75 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.105 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=2912) (z':=800) (u:=523) g upper08b
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S08c (g : GRH) (hy : 25.75 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.09 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=3296) (z':=800) (u:=449) g upper08c
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S08d (g : GRH) (hy : 28.75 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.08 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=3680) (z':=800) (u:=399) g upper08d
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S07 (g : GRH) (hy : 18.125 ≤ c.b-2*c.Y) (hz : 4.875 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.14 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=2320) (z':=624) (u:=698) g upper07
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S06 (g : GRH) (hy : 16.375 ≤ c.b-2*c.Y) (hz : 4.875 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.162 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=2096) (z':=624) (u:=809) g upper06
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

end Cell
end SpectralChen.Intervals.Rows.Ordered
