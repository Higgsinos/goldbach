import SpectralChen.Transfer.GlobalResolventHead
import SpectralChen.Clocks.GlobalLanes

/-! An integer lower bound for exp by repeated squaring, and a single
packed upper table for both e^(-k/K) and e^(-k/(2K)). -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real Lanes

def prec : ℕ := 2^160
def expUnit : ℕ := 2^60

def squares : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => squares n (x*x/prec)

def lower (a b : ℕ) := squares 72 (prec + a*prec / (b*2^72))

variable {n a b K x y k r : ℕ}

theorem prec_pos : 0 < (prec:ℝ) := by unfold prec; positivity
theorem expUnit_pos : 0 < (expUnit:ℝ) := by unfold expUnit; positivity

theorem floor_le {a b : ℕ} (hb : 0 < b) : (↑(a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem squares_le {z : ℝ} (hn : ℕ) (hx : (x:ℝ) ≤ prec * exp z) :
    (squares hn x:ℝ) ≤ prec * exp (z*2^hn) := by
  induction hn generalizing x z with
  | zero => simpa [squares] using hx
  | succ n ih =>
    have hp := prec_pos
    have h : ((↑(x*x/prec:ℕ)):ℝ) ≤ prec * exp (z+z) := by
      apply (floor_le (by exact_mod_cast hp)).trans
      rw [exp_add,Nat.cast_mul,div_le_iff₀ hp]
      exact (mul_le_mul hx hx (by positivity) (by positivity)).trans_eq (by ring)
    rw [squares,show z*2^(n+1) = (z+z)*2^n by ring]
    exact ih h

theorem lower_le (a : ℕ) (hb : 0 < b) :
    (lower a b : ℝ) ≤ prec * exp ((a:ℝ)/b) := by
  let z : ℝ := (a:ℝ)/(b*2^72)
  have h : (↑(prec + a*prec / (b*2^72):ℕ):ℝ) ≤ prec * exp z := by
    have hp := prec_pos
    rw [Nat.cast_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp z) hp.le)
    have h₀ := floor_le (a:=a*prec) (b:=b*2^72) (by positivity)
    apply (add_le_add le_rfl h₀).trans
    simp only [z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  have he := squares_le 72 h
  rwa [show z*2^72 = (a:ℝ)/b by unfold z; field_simp] at he

theorem log_bound (hp : 0 < x) (hb : 0 < b) (h : x*prec ≤ lower a b) :
    log x ≤ (a:ℝ)/b := by
  have ht : (x:ℝ)*prec ≤ prec * exp ((a:ℝ)/b) :=
    (show (x:ℝ)*prec ≤ (lower a b:ℝ) by exact_mod_cast h).trans (lower_le _ hb)
  rw [mul_comm (x:ℝ)] at ht
  exact (log_le_iff_le_exp (by positivity)).mpr (le_of_mul_le_mul_left ht prec_pos)

theorem inverse_bound (hb : 0 < b) (h : y*prec ≤ x*lower a b) :
    y * exp (-((a:ℝ)/b)) ≤ (x:ℝ) := by
  have ht : (y:ℝ)*prec ≤ (x:ℝ)*(prec * exp ((a:ℝ)/b)) :=
    (show (y:ℝ)*prec ≤ (x:ℝ)*(lower a b:ℝ) by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (lower_le _ hb) (by positivity))
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_right _ prec_pos
  exact ht.trans_eq (by ring)

structure ExpTable (K n r x : ℕ) : Prop where
  pos : 0 < K
  rate : expUnit*prec ≤ r*lower 1 (2*K)
  start : expUnit ≤ lane x 0
  step : ∀ i : ℕ, i+1 < n → lane x i * r ≤ lane x (i+1) * expUnit

theorem ExpTable.half (h : ExpTable K n r x) (hk : k < n) :
    exp (-(k*(1/(K:ℝ)))/2) ≤ lane x k / (expUnit:ℝ) := by
  have hp := h.pos
  have hs := expUnit_pos
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,neg_zero,zero_div,exp_zero]
    exact (one_le_div hs).mpr (by exact_mod_cast h.start)
  | succ k ih =>
    have hr : exp (-(1/(2*(K:ℝ)))) ≤ r / (expUnit:ℝ) := by
      rw [le_div_iff₀ hs,mul_comm]
      simpa only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
        inverse_bound (b:=2*K) (by positivity) h.rate
    rw [show -((↑(k+1:ℕ):ℝ)*(1/(K:ℝ)))/2 =
      -(k*(1/(K:ℝ)))/2 + -(1/(2*(K:ℝ))) by push_cast; ring,exp_add]
    apply (mul_le_mul (ih (by omega)) hr (exp_pos _).le (by positivity)).trans
    have ht : (lane x k:ℝ)*r ≤ (lane x (k+1):ℝ)*expUnit := by exact_mod_cast h.step k hk
    field_simp
    simpa only [mul_comm (expUnit:ℝ)] using ht

theorem ExpTable.full (h : ExpTable K n r x) (hk : 2*k < n) :
    exp (-(k*(1/(K:ℝ)))) ≤ lane x (2*k) / (expUnit:ℝ) := by
  have hh := h.half hk
  rwa [show -((↑(2*k:ℕ):ℝ)*(1/(K:ℝ)))/2 =
    -(k*(1/(K:ℝ))) by push_cast; ring] at hh

set_option maxRecDepth 4096 in
theorem table_rates :
    expUnit*prec ≤ 699282240786072832*lower 1 2 ∧
    expUnit*prec ≤ 897896170607674741*lower 1 4 ∧
    expUnit*prec ≤ 1017449656738713796*lower 1 8 ∧
    expUnit*prec ≤ 1083069521826238952*lower 1 16 ∧
    expUnit*prec ≤ 1117449839007427529*lower 1 32 ∧
    expUnit*prec ≤ 1135047113432355402*lower 1 64 ∧
    expUnit*prec ≤ 1143949398276903549*lower 1 128 := by decide +kernel

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.ExpTable.full
