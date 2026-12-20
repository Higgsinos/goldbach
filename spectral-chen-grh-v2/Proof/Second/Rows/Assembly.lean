import Second.Rows.CommonTransfer
import Second.Frequencies.Coordinates
import Second.Frequencies.Measurement

/-! Combining the actual scalar measurements with their common starred
moment bounds. The diagonal pair is restored jointly. -/
noncomputable section
namespace Second.Rows

open Finset Real
open scoped Classical

theorem factor_dim_all {N t d : ℕ} {Z M Y : ℝ}
    (ht : t < N) (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y) (hs : log N < (d+1)*Z) :
    ellC (N-t) Z M+ellB (N-t) M Y+ellH (N-t) Y ≤ d := by
  by_cases hm : N-t = 1
  · simp [hm,ellC,ellB,ellH,bandC,bandB,bandH]
  · have hm' : 2 ≤ N-t := by omega
    have hm0 : (0:ℝ) < ((N-t:ℕ):ℝ) := by exact_mod_cast (show 0 < N-t by omega)
    have hlog := (log_le_log hm0 (by exact_mod_cast (Nat.sub_le N t))).trans_lt hs
    exact upper_factor_dimension hm' hZ hZM hMY hlog le_rfl

namespace Cell
variable {N : ℕ} (c : Cell N)

def restoringCost : ℝ := (log N/4)*((Nat.sqrt N:ℝ)+exp c.Z+1)/c.Bstar

theorem Jraw_cell (t : ℕ) :
    c.J t = Jraw (N-t) c.θ c.Z c.M c.Y := rfl

theorem J_bound_all {d : ℕ} (hs : log N < (d+1)*c.Z) {t : ℕ} (ht : t ∈ range N) :
    0 ≤ c.J t ∧ c.J t ≤ d := by
  have hJ := Jraw_bound (m:=N-t) c.theta_nonneg c.theta_max c.Z_le_M c.M_le_Y
  have hd := factor_dim_all (mem_range.mp ht) c.Z_nonneg c.Z_le_M c.M_le_Y hs
  have hd' : (ellC (N-t) c.Z c.M:ℝ)+ellB (N-t) c.M c.Y+ellH (N-t) c.Y ≤ d := by exact_mod_cast hd
  rw [Jraw_cell]
  exact ⟨hJ.1,hJ.2.trans hd'⟩

/-- The two ordinary terms are restored together, with one dimension
factor rather than one separate endpoint loss per modulus. -/
theorem diagonal_restore {d : ℕ} (hN : 0 < N) (h53 : log 53 ≤ c.Z)
    (hs : log N < (d+1)*c.Z) :
    c.starAverage c.FF - c.starAverage (fun t => c.J t*c.VV t) -
      (1+d)*c.restoringCost ≤ c.average c.FF - c.average (fun t => c.J t*c.VV t) := by
  let f : ℕ → ℝ := fun t => c.FF t-c.J t*c.VV t
  have hf (t : ℕ) (ht : t ∈ range N) : |f t| ≤ 1+d := by
    have hF := F_abs_le_one (k:=K (N-t) c.Z) c.height_bound
    have hV := V_abs_le_one (k:=K (N-t) c.Z) c.height_bound
    have hJ := c.J_bound_all hs ht
    calc
      |f t| ≤ |c.FF t|+|c.J t*c.VV t| := abs_sub _ _
      _ ≤ 1+d := by
        rw [abs_mul,abs_of_nonneg hJ.1]
        exact add_le_add hF ((mul_le_mul_of_nonneg_left hV hJ.1).trans (by simpa using hJ.2))
  have he := true_star_error c hN h53 (A:=1+(d:ℝ)) (by positivity) f hf
  have hstar : c.starAverage f =
      c.starAverage c.FF-c.starAverage (fun t => c.J t*c.VV t) := by
    unfold starAverage f
    simp only [mul_sub,sum_sub_distrib,sub_div]
  have hphys : c.average f = c.average c.FF-c.average (fun t => c.J t*c.VV t) := by
    exact c.average_sub _ _
  rw [hstar,hphys] at he
  have hcost : (1+(d:ℝ))*(log N/4)*((Nat.sqrt N:ℝ)+exp c.Z+1)/c.Bstar =
      (1+d)*c.restoringCost := by unfold restoringCost; ring
  rw [hcost] at he
  linarith [(abs_le.mp he).1]

theorem pair_restore_lower (hN : 0 < N) (h53 : log 53 ≤ c.Z) {A : ℝ}
    (hA : 0 ≤ A) (hDC : ∀ t ∈ range N, 0 ≤ c.Cmass t ∧ c.Cmass t ≤ A) :
    c.starAverage (fun t => c.Cmass t*c.FF t)-A*c.restoringCost ≤
      c.average (fun t => c.Cmass t*c.FF t) := by
  have hf : ∀ t ∈ range N, |c.Cmass t*c.FF t| ≤ A := by
    intro t ht
    rw [abs_mul,abs_of_nonneg (hDC t ht).1]
    exact (mul_le_of_le_one_right (hDC t ht).1
      (F_abs_le_one (k:=K (N-t) c.Z) c.height_bound)).trans (hDC t ht).2
  have he := true_star_error c hN h53 hA _ hf
  have hcost : A*(log N/4)*((Nat.sqrt N:ℝ)+exp c.Z+1)/c.Bstar = A*c.restoringCost := by
    unfold restoringCost; ring
  rw [hcost] at he
  linarith [(abs_le.mp he).1]

theorem pair_restore_upper (hN : 0 < N) (h53 : log 53 ≤ c.Z) {A : ℝ}
    (hA : 0 ≤ A) (hDB : ∀ t ∈ range N, 0 ≤ c.Bmass t ∧ c.Bmass t ≤ A) :
    c.average (fun t => c.Bmass t*c.VV t) ≤
      c.starAverage (fun t => c.Bmass t*c.VV t)+A*c.restoringCost := by
  have hf : ∀ t ∈ range N, |c.Bmass t*c.VV t| ≤ A := by
    intro t ht
    rw [abs_mul,abs_of_nonneg (hDB t ht).1]
    exact (mul_le_of_le_one_right (hDB t ht).1
      (V_abs_le_one (k:=K (N-t) c.Z) c.height_bound)).trans (hDB t ht).2
  have he := true_star_error c hN h53 hA _ hf
  have hcost : A*(log N/4)*((Nat.sqrt N:ℝ)+exp c.Z+1)/c.Bstar = A*c.restoringCost := by
    unfold restoringCost; ring
  rw [hcost] at he
  linarith [(abs_le.mp he).2]

theorem mode_prices_positive {f j pairC pairB mb f₃ g₃ : ℝ}
    (hb : 0 < c.b)
    (hf : f ≤ c.average c.FF)
    (hj : c.average (fun t => c.J t*c.VV t) ≤ j)
    (hc : pairC ≤ c.average (fun t => c.Cmass t*c.FF t))
    (hpairB : c.average (fun t => c.Bmass t*c.VV t) ≤ pairB)
    (hmb : c.average c.Bmass ≤ mb)
    (hF₃ : c.F₃ ≤ f₃) (hG₃ : c.G₃ ≤ g₃)
    (hpos : 0 < f-j+kappa c.θ*pairC-(503/500)*c.θ*pairB-
        (503/500)*c.θ*eh c.h*mb-(1+2*c.θ)*f₃-6*c.θ*g₃) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  apply c.positive_count_real_weight hb
  have hk : 0 ≤ kappa c.θ := (parameter_bounds c.theta_nonneg c.theta_max).2.2.2.2
  have hθ := c.theta_nonneg
  have heh : 0 ≤ eh c.h := by unfold eh; positivity
  have h1 := mul_le_mul_of_nonneg_left hc hk
  have h2 := mul_le_mul_of_nonneg_left hpairB (show 0 ≤ (503/500:ℝ)*c.θ by positivity)
  have h3 := mul_le_mul_of_nonneg_left hmb (show 0 ≤ (503/500:ℝ)*c.θ*eh c.h by positivity)
  have h4 := mul_le_mul_of_nonneg_left hF₃ (show 0 ≤ 1+2*c.θ by positivity)
  have h5 := mul_le_mul_of_nonneg_left hG₃ (show 0 ≤ 6*c.θ by positivity)
  have h6 := c.lower_observed
  linarith only [hf,hj,h1,h2,h3,h4,h5,h6,hpos]

end Cell

namespace HighRows
open Second.Frequencies

def mode (N : ℕ) (Z M Y T θ : ℝ) (hZ : 0 ≤ Z) (hZT : Z ≤ T)
    (hTM : T ≤ M) (hsize : log N < 13*Z) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) :
    ∀ t, ModeRow (N-t) Z M Y θ := fun t =>
  highMode (Nat.sub_le N t) hZ hZT hTM Y hsize ht hu

theorem mode_C (N : ℕ) (Z M Y T θ : ℝ) (hZ : 0 ≤ Z) (hZT : Z ≤ T)
    (hTM : T ≤ M) (hsize : log N < 13*Z) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    (mode N Z M Y T θ hZ hZT hTM hsize ht hu t).DC = activeSignal N Z T (N-t) := by
  simp [mode]

theorem mode_B (N : ℕ) (Z M Y T θ : ℝ) (hZ : 0 ≤ Z) (hZT : Z ≤ T)
    (hTM : T ≤ M) (hsize : log N < 13*Z) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (t : ℕ) :
    (mode N Z M Y T θ hZ hZT hTM hsize ht hu t).DB = 0 := rfl

theorem actual_high_pair {N : ℕ} (G : SignedReflection.Targets.GRH) (c : Cell N) {T a b : ℝ}
    (hN : 2 ≤ N) (h53 : log 53 ≤ c.Z) (hZ : 9.875 ≤ c.Z) (hZT : c.Z < T)
    (hsize : log N < 13*c.Z)
    (hC : ∀ t, c.Cmass t = activeSignal N c.Z T (N-t))
    (ha : 0 ≤ a) (ha' : a ≤ log (T/c.Z)-0.019) (hb : 0 ≤ b)
    (hp : ∀ q ∈ trueWindow N c.Z T, ∀ r ∈ trueWindow N c.Z T, q ≠ r →
      b / (Nat.totient (q*r):ℝ) ≤ c.starNormProgression c.FF (q*r)) :
    b*threePrice a-50*c.restoringCost ≤ c.average (fun t => c.Cmass t*c.FF t) := by
  let f : ℕ → ℝ := fun t => starWeight N c.Z t*c.FF t/c.Bstar
  have hprice : ∀ q ∈ trueWindow N c.Z T, ∀ r ∈ trueWindow N c.Z T, q ≠ r →
      b/(Nat.totient (q*r):ℝ) ≤ Second.Frequencies.progression (range N) f N (q*r) := by
    intro q hq r hr hne
    have h := hp q hq r hr hne
    unfold Cell.starNormProgression starProgression at h
    unfold Second.Frequencies.progression f
    rw [show (∑ t ∈ range N, if q*r ∣ N-t then starWeight N c.Z t*c.FF t/c.Bstar else 0)
        = (∑ t ∈ range N, if q*r ∣ N-t then starWeight N c.Z t*c.FF t else 0)/c.Bstar by
      rw [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro t ht
      split <;> simp [div_eq_mul_inv]]
    exact h
  have hmeasure := three_measurement G hN hZ hZT hsize (range N) f ha ha' hb hprice
  have he : Second.Frequencies.measure N c.Z T (range N) f =
      c.starAverage (fun t => c.Cmass t*c.FF t) := by
    unfold Second.Frequencies.measure f Cell.starAverage
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro t ht
    have hn : 0 < N-t := by have := mem_range.mp ht; omega
    simp only [hC t,activeSignal,ite_eq_left hn]
    ring
  rw [he] at hmeasure
  have hrow : ∀ t ∈ range N, 0 ≤ c.Cmass t ∧ c.Cmass t ≤ 50 := by
    intro t ht
    rw [hC t]
    exact ⟨activeSignal_nonneg _ _ _ _,(activeSignal_dim (Nat.sub_le N t) (by linarith) hZT.le hsize).trans (by norm_num)⟩
  have hrest := c.pair_restore_lower (by omega : 0 < N) h53 (A:=50) (by norm_num) hrow
  linarith

end HighRows
end Second.Rows


