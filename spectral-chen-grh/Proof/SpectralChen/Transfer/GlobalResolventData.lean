import SpectralChen.Transfer.GlobalResolventCheck

/-! The arithmetic certificate gives an upper solution to both integral
inequalities on the entire half-line, including scales larger than the table. -/
noncomputable section
namespace SpectralChen.Resolvent

def cumulative (b : Bool) (i : ℕ) : ℝ :=
  coeff b i * r ^ i / 1000000000

private theorem step_cast {i u v w d j : ℕ} (hi : 0 < i)
    (h : (10000000*i*33 + 32*i*v)*32^i*33^j +
      (1000000000*d*33^j + w*32^j)*33^i*33 ≤ 33*i*u*32^i*33^j) :
    r ^ i / 100 + ((d : ℝ) + w*r^j/1000000000) / i ≤
      u*r^i/1000000000 - v*r^(i+1)/1000000000 := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have h' : (10000000*(i:ℝ)*33 + 32*i*v)*32^i*33^j +
      (1000000000*(d:ℝ)*33^j + w*32^j)*33^i*33 ≤ 33*(i:ℝ)*u*32^i*33^j := by
    exact_mod_cast h
  unfold r
  rw [pow_succ,div_pow,div_pow]
  field_simp
  linarith only [h']

private theorem point_cast {i u v p : ℕ}
    (h : 33*u*32^i ≤ p*33^i*33 + 32*v*32^i) :
    u*r^i/1000000000 - v*r^(i+1)/1000000000 ≤ (p:ℝ)/1000000000 := by
  have h' : 33*(u:ℝ)*32^i ≤ (p:ℝ)*33^i*33 + 32*(v:ℝ)*32^i := by
    exact_mod_cast h
  unfold r
  rw [pow_succ,div_pow]
  field_simp
  linarith only [h']

private theorem geometric_tail (b : Bool) (i : ℕ) (hi : 288 ≤ i) :
    r ^ i / 100 + ((lead b i : ℝ) + cumulative (!b) (shift b i)) / i ≤
      weight cumulative b i := by
  have hj : shift b i = i-32 := by
    unfold shift
    cases b <;> simp [start] <;> omega
  have hd : lead b i = 0 := by cases b <;> simp [lead]; omega
  have ht (c : Bool) (k : ℕ) (hk : 256 ≤ k) :
      cumulative c k = 0.64 * r ^ k := by
    unfold cumulative
    rw [show coeff c k = 640000000 from ite_eq_left hk]
    push_cast
    ring
  have hratio : r ^ (i-32) ≤ 3 * r ^ i := by
    have hr : 1 ≤ 3 * r ^ 32 := by norm_num [r]
    have hr' := mul_le_mul_of_nonneg_left hr (pow_nonneg r_pos.le (i-32))
    rw [mul_one,mul_left_comm,←pow_add,Nat.sub_add_cancel (show 32 ≤ i by omega)] at hr'
    exact hr'
  rw [weight,hd,hj,ht _ i (by omega),ht _ (i+1) (by omega),ht _ (i-32) (by omega),
    Nat.cast_zero,zero_add,pow_succ]
  have hr : 0 ≤ r ^ i := pow_nonneg r_pos.le _
  have hi' : (288:ℝ) ≤ i := by exact_mod_cast hi
  have hdiv : 0.64 * r ^ (i-32) / (i:ℝ) ≤ 0.64 * (3 * r ^ i) / 288 :=
    div_le_div₀ (by positivity) (by linarith only [hratio]) (by norm_num) hi'
  rw [show r ^ i * r = r ^ i * (32 / 33) from rfl]
  linarith only [hr,hdiv]

theorem cumulative_majorant : Majorant cumulative where
  nonneg := by
    intro b i
    have := r_pos
    unfold cumulative
    positivity
  step := by
    intro b i hi
    by_cases h : i < 288
    · have hc := checked b i h
      simp only [check,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true] at hc
      exact step_cast (by cases b <;> simp [start] at hi <;> omega)
        ((hc.resolve_left (not_lt_of_ge hi)).1)
    · exact geometric_tail _ _ (not_lt.mp h)

/-- Bound the true readings at any scale above the indicated grid point. -/
theorem Readings.at_grid {F : Bool → ℝ → ℝ} (h : Readings F) {b : Bool} {i : ℕ}
    (hi : start b ≤ i) (hi' : i ≤ 180) {s : ℝ} (hs : x i ≤ s) :
    F b s ≤ (points b i : ℝ)/1000000000 := by
  have hc := checked b i (by omega)
  simp only [check,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true] at hc
  refine (h.decreasing b (x_mono hi) ((x_mono hi).trans hs) hs).trans
    ((h.bound cumulative_majorant hi).trans ?_)
  exact point_cast (((hc.resolve_left (not_lt_of_ge hi)).2).resolve_left (not_lt_of_ge hi'))

end SpectralChen.Resolvent

#print axioms SpectralChen.Resolvent.cumulative_majorant
#print axioms SpectralChen.Resolvent.Readings.at_grid
