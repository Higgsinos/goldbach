import SpectralChen.Transfer.GlobalResolventMicroRateData

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Lanes Real

def gentle (p : ℕ) := 0 < p ∧ p*prec ≤ lower (pair p).1 Million ∧
  Million^2 ≤ (pair p).2^2*p

def eval3 (a b c : ℕ) (x : ℝ) := (a:ℝ)+b*x+c*x^2

def Fee.eval (F : Fee) (x z y : ℝ) :=
  eval3 F.a F.c F.e x / S * exp (-y) + eval3 F.b F.d F.f x / S * z * exp (-y/2)

variable {a b c p l r : ℕ} {x y z : ℝ}

theorem eval3_pos (a b c : ℕ) (hx : 0 ≤ x) : 0 ≤ eval3 a b c x := by
  unfold eval3; positivity

theorem eval3_mono (a b c : ℕ) (hx : 0 ≤ x) (h : x ≤ y) :
    eval3 a b c x ≤ eval3 a b c y :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) (Nat.cast_nonneg _))

theorem shift_bound (a b c l r : ℕ) (hx : 0 ≤ x) :
    eval3 a b c (x+l/(Grid:ℝ))*(r/(Million:ℝ)) ≤
      eval3 (shift0 a b c l r) (shift1 b c l r) (shift2 c r) x := by
  have h₀ := rounded ((a*Grid^2+b*l*Grid+c*l^2)*r) (by decide : 0 < Grid^2*Million)
  have h₁ := rounded ((b*Grid+2*c*l)*r) (by decide : 0 < Grid*Million)
  have h₂ := rounded (c*r) (by decide : 0 < Million)
  apply le_trans _ (add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_right h₁ hx))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
  unfold eval3 Grid Million
  push_cast
  exact le_of_eq (by ring)

theorem Fee.eval_add (F G : Fee) (x z y : ℝ) :
    (F.add G).eval x z y = F.eval x z y + G.eval x z y := by
  simp only [Fee.eval,Fee.add,eval3,Nat.cast_add]
  ring

theorem Fee.eval_shift (F : Fee) (hp : gentle p) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    F.eval (x+log p/32) (z/√p) y ≤ (F.shift p).eval x z y := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hm : (0:ℝ) < Million := by norm_num [Million]
  have hl : x + log p/32 ≤ x + (pair p).1/(Grid:ℝ) := by
    have hh := log_bound h₁ (by decide : 0 < Million) h₂
    unfold Grid
    norm_num [Million] at hh ⊢
    linarith only [hh]
  have hq : 1/√p ≤ (pair p).2/(Million:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm,one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast h₃
  have hx' := add_nonneg hx (div_nonneg (log_natCast_nonneg p) (by norm_num : (0:ℝ) ≤ 32))
  have h₄ := shift_bound F.a F.c F.e (pair p).1 Million hx
  rw [div_self hm.ne',mul_one] at h₄
  have h₅ := shift_bound F.b F.d F.f (pair p).1 (pair p).2 hx
  have h₆ := mul_le_mul (eval3_mono F.b F.d F.f hx' hl) hq
    (by positivity) (eval3_pos _ _ _ (hx'.trans hl))
  have hS := scale_pos
  unfold Fee.eval Fee.shift
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((eval3_mono _ _ _ hx' hl).trans h₄) hS.le) (exp_pos _).le
  · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (h₆.trans h₅) hS.le) hz)

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Fee.eval_shift
