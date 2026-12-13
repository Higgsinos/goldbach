import SpectralChen.CubatureInteger

/-!
# Exact rational parameters for the two supporting lines

All clearing of denominators takes place before directed rounding. The
integer division formula is valid even for a signed numerator.
-/

noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Wave Shape

def param (k : ℕ) := (k:ℝ)/K

theorem param_pos {k : ℕ} (hk : 0 < k) : 0 < param k :=
  div_pos (by exact_mod_cast hk) (by norm_num [K])

theorem u_param {k : ℕ} (hk : 0 < k) :
    U (param k) = (uTop k : ℝ) / uBot k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  norm_num [U,param,tangentU,uTop,uBot,K,limitRatio,c]
  field_simp
  ring

theorem h_param {k : ℕ} (hk : 0 < k) :
    H (param k) = (hTop k : ℝ) / hBot k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  norm_num [H,param,tangentH,hTop,hBot,K,limitRatio,c]
  field_simp
  ring

theorem up_bound (n d : ℤ) (h : 0 < (d:ℝ)) : (n:ℝ)/d ≤ up n d := by
  rw [div_le_iff₀ h,up]
  have hd : 0 < d := by exact_mod_cast h
  have hr := Int.emod_nonneg (-n) hd.ne'
  have he := Int.emod_add_mul_ediv (-n) d
  exact_mod_cast (show n ≤ -(-n/d) * d by rw [neg_mul,mul_comm]; omega)

theorem ratio_eq (r t x y z d e s f g : ℝ)
    (hd : 0 < d) (he : 0 < e) (hs : 0 < s) (hf : 0 < f) (hg : 0 < g) :
    e / 20 * (r / f * ((t/g)^2 * (5*x/(s*d*e)) + 2*(t/g)*(5*y/(s*d*e)) + 5*z/(s*d*e))) =
    (r * (t*t*x + 2*t*g*y + g*g*z)) / (f*g*g*4*s*d) := by
  field_simp
  ring

theorem support_bound {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    {s : ℤ} (hs : 0 < (s:ℝ)) (q : ℕ → ℕ → ℤ) (Q : ℝ → ℝ → ℝ)
    (haa : Q a a = 5 * (q lo lo:ℝ) / (s*D*e))
    (hab : Q a b₀ = 5 * (q lo hi:ℝ) / (s*D*e))
    (hbb : Q b₀ b₀ = 5 * (q hi hi:ℝ) / (s*D*e)) :
    e / 20 * supportAt limitRatio b₀ (param k) Q ≤
      (up (numer k q) (denom k s):ℝ) := by
  have h₁ : 0 < (hBot k:ℝ) := by
    norm_num [hBot,K]
    positivity
  have h₂ : 0 < (uBot k:ℝ) := by
    norm_num [uBot,K]
    positivity
  have hd : 0 < (denom k s:ℝ) := by
    simp only [denom,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    have := Dpos
    positivity
  apply le_trans _ (up_bound _ _ hd)
  unfold supportAt
  rw [show tangentH limitRatio _ = _ from h_param hk,
    show tangentU limitRatio _ = _ from u_param hk,haa,hab,hbb]
  simp only [numer,denom,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
  exact (ratio_eq _ _ _ _ _ _ _ _ _ _ Dpos he hs h₁ h₂).le

end SpectralChen.Endpoint.Mesh
