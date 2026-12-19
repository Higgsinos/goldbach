import SpectralChen.Reflection.GlobalOrderedMicroData
import SpectralChen.Reflection.GlobalOrderedLowerCubes
/-! The higher-power contribution when the lower endpoint is near seven. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Finset Real
open Lower (cube cube_geom telescope)
set_option maxHeartbeats 1500000
variable {p m : ℕ} {u : ℝ}

lemma first_le (hu : 7 ≤ u) (k : ℕ) (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    32 ≤ √(↑(p^(k+3):ℕ):ℝ) := by
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  have ht : 0 < (↑(p^(k+3):ℕ):ℝ) := by
    by_contra! hh
    rw [le_antisymm hh (Nat.cast_nonneg _),log_zero] at h
    linarith
  apply (log_le_log_iff (by positivity) ht).mp
  rw [show (32:ℝ)^2 = 2^10 by norm_num,log_pow]
  push_cast at h ⊢
  linarith only [log_two_lt_d9,h,hu]

lemma power_le (hp : p.Prime) (k : ℕ) :
    (p:ℝ)*√p ≤ √(↑(p^(k+3):ℕ):ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [Nat.cast_pow,Real.le_sqrt (by positivity) (by positivity),mul_pow,
    Real.sq_sqrt (by positivity),← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by omega)

lemma small_cube (hp : p.Prime) (hl : p ≤ 1024) (hu : 7 ≤ u) :
    (∑ k ∈ range m, cube u p k) ≤ (fee p:ℝ)/10^9 := by
  obtain ⟨hf,hy,hy'⟩ := valid hp hl
  have hy₁ : (10000:ℝ) < Y p := by exact_mod_cast hy
  have hy₀ : (0:ℝ) < Y p := by linarith
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hb : (0:ℝ) < base p := by unfold base; exact_mod_cast (show 0 < max 320000 (p*Y p) by omega)
  have hroot : (Y p:ℝ) ≤ 10000*√(p:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp₀.le,show (10000:ℝ)^2=100000000 by norm_num]
    exact_mod_cast hy'
  have hratio : 1/√(p:ℝ) ≤ 10000/Y p := by
    rw [div_le_div_iff₀ (by positivity) hy₀,one_mul]
    exact hroot
  have hfirst (k : ℕ) (hk : u < log (↑(p^(k+3):ℕ):ℝ)) :
      1/√(↑(p^(k+3):ℕ):ℝ) ≤ 10000/base p := by
    have hh := hp.pos
    rw [div_le_div_iff₀ (by positivity) hb,one_mul,base,Nat.cast_max,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    exact max_le (by linarith only [first_le hu k hk])
      (by linarith only [mul_le_mul_of_nonneg_left hroot hp₀.le,power_le hp k])
  apply le_trans (cube_geom hp (by positivity) ((div_lt_one hy₀).mpr hy₁)
    hratio (by positivity) hfirst)
  rw [fee,ite_eq_left hf,le_div_iff₀ (by positivity)]
  apply le_trans _ (Grid.up_le _ _ (Nat.mul_pos (by exact_mod_cast hb) (by omega)))
  rw [Nat.cast_mul (base p),Nat.cast_sub (by omega)]
  push_cast
  have h₁ : 0 < (Y p:ℝ)-10000 := by linarith
  have h₂ : 0 < 1-10000/(Y p:ℝ) := sub_pos.mpr ((div_lt_one hy₀).mpr hy₁)
  field_simp
  exact le_of_eq (by ring)

lemma big_cube (hp : p.Prime) (hl : 1024 < p) (u : ℝ) :
    (∑ k ∈ range m, cube u p k) ≤ 2.08/√(↑(p-1:ℕ):ℝ) - 2.08/√(↑(p+1-1:ℕ):ℝ) := by
  have h : (1024:ℝ) < p := by exact_mod_cast hl
  have hp₀ : (0:ℝ) < p := by linarith
  have hr : 1/√(p:ℝ) ≤ 1/32 := one_div_le_one_div_of_le (by norm_num)
    ((Real.le_sqrt (by norm_num) hp₀.le).mpr (by linarith))
  have he (k : ℕ) (_ : u < log (↑(p^(k+3):ℕ):ℝ)) :=
    one_div_le_one_div_of_le (by positivity : 0 < (p:ℝ)*√p) (power_le hp k)
  refine (cube_geom hp (by norm_num) (by norm_num) hr (by positivity) he).trans ?_
  have hh := telescope (show 0 < (p:ℝ)-1 by linarith)
  rw [sub_add_cancel] at hh
  rw [Nat.add_sub_cancel,Nat.cast_sub (by omega),Nat.cast_one]
  have hn : 0 ≤ 1/((p:ℝ)*√p) := by positivity
  simp only [div_eq_mul_inv] at hh hn ⊢
  norm_num at *
  linarith only [hh,hn]

end SpectralChen.Intervals.Rows.Ordered.Micro
