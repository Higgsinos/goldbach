import SpectralChen.Reflection.GlobalOrderedFar
import SpectralChen.Reflection.GlobalOrderedTicks

/-! Rounded bin costs at scale 2^52. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset

def up (n d : ℕ) := (n+(d-1))/d
def err (K j : ℕ) := up (2^52*(13*K)^5) (1000*j^5)
def cubic (m : ℕ) := up (2^52*(6*m^2 - 3*m + 2)) (6*m^3)

def finer (K j : ℕ) :=
  ∑ k ∈ Ioc (max 153 ((j-1)*(32/K))) (j*(32/K)), Ticks.table k
def tick (K j : ℕ) :=
  if j ≤ 13*K then up (2^52*finer K j) (10^14)
  else cubic (j-1) + err K (j-1) - err K j
def extra (K j : ℕ) := if j > 13*K then 2*err K j else 0

theorem up_le (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ (up n d:ℝ) := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  have := Nat.div_add_mod (n+(d-1)) d
  have := Nat.mod_lt (n+(d-1)) hd
  exact_mod_cast (show n ≤ d * up n d by unfold up; omega)

theorem epsilon_decay {a : ℝ} (ha : 13 ≤ a) :
    epsilon a ≤ (13/a)^5/1000 := by
  have ha₀ : 0 < a := by linarith
  have hb : 660 ≤ exp (13/2) := by
    rw [← SignedReflection.Reciprocal.sqrt_exp,Real.le_sqrt (by norm_num) (by positivity)]
    have h := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 439999)).mp stop_bounds.2
    linarith
  have h₆ : (a/13)^6 ≤ exp ((a-13)/2) := by
    refine (pow_le_pow_left₀ (by positivity)
      (show a/13 ≤ exp ((a-13)/13) by linarith [add_one_le_exp ((a-13)/13)]) 6).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  have h₅ : (a/13)^5 ≤ (a/13)^6 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have h₄ := mul_le_mul hb h₆ (by positivity) (exp_pos _).le
  rw [← exp_add,show (13:ℝ)/2+(a-13)/2=a/2 by ring] at h₄
  have h₃ : 660 ≤ exp (a/2) := hb.trans (exp_le_exp.mpr (by linarith))
  have h₂ : 660 * exp (a/2) ≤ exp a := by
    nth_rw 2 [show a = a/2+a/2 by ring]
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
  have h₁ : 0 < exp a - 2 := by linarith
  have e₁ : (a/13)^5*((0.04*a+0.12)*exp (-a/2)) ≤ 0.64/660 := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [h₄,h₅]
  have e₂ : (a/13)^5*(1/exp a) ≤ 1/435600 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [h₄,h₅,h₂]
  have e₃ : (a/13)^5*(2/(exp a-2)) ≤ 2/435598 := by
    rw [← mul_div_assoc,div_le_div_iff₀ h₁ (by norm_num)]
    linarith only [h₄,h₅,h₂,one_le_pow₀ (show 1 ≤ a/13 by linarith) (n:=5)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (a/13)^5)
  rw [← mul_div_assoc,← mul_pow,show a/13*(13/a)=1 by field_simp,one_pow,epsilon]
  linarith only [e₁,e₂,e₃]

theorem err_bound {K j : ℕ} (hK : 0 < K) (hj : 13*K ≤ j) :
    epsilon ((j:ℝ)/K) ≤ (err K j:ℝ)/2^52 := by
  have h : 13 ≤ (j:ℝ)/K := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hj)
  have hj' : 0 < j := by omega
  refine (epsilon_decay h).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  refine le_trans ?_ (up_le _ _ (by positivity : 0 < 1000*j^5))
  push_cast
  field_simp
  <;> ring_nf <;> exact le_rfl

theorem log_cubic {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) ≤ x-x^2/2+x^3/3 := by
  let f (t : ℝ) := t-t^2/2+t^3/3-log (1+t)
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · unfold f
      fun_prop (disch := intro x hx; have := Set.mem_Ici.mp hx; linarith)
    · intro t ht
      have h := Set.mem_Ici.mp (interior_subset ht)
      unfold f
      fun_prop (disch := linarith)
    intro t ht
    have h := Set.mem_Ici.mp (interior_subset ht)
    have he : HasDerivAt f (1-2*t/2+3*t^2/3-1/(1+t)) t := by
      unfold f
      convert ((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add
        (((hasDerivAt_id' t).pow 3).div_const 3)).sub
        (((hasDerivAt_id' t).const_add 1).log (by linarith))) using 1 <;> norm_num
    rw [he.deriv]
    field_simp
    nlinarith [show 0 ≤ t^3 by positivity]
  have he := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  unfold f at he
  norm_num at he
  linarith

theorem cubic_bound {m : ℕ} (hm : 0 < m) :
    log (((m:ℝ)+1)/m) ≤ (cubic m:ℝ)/2^52 := by
  have h₁ : 3*m ≤ 6*m^2 := by nlinarith
  rw [show ((m:ℝ)+1)/m = 1+1/(m:ℝ) by field_simp]
  refine (log_cubic (by positivity)).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  refine le_trans ?_ (up_le _ _ (by positivity : 0 < 6*m^3))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h₁]
  push_cast
  field_simp
  <;> ring_nf <;> exact le_rfl

end SpectralChen.Intervals.Rows.Ordered.Grid
