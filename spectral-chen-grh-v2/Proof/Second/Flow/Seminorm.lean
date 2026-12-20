import Second.Flow.DifferenceNorm

namespace Second.Flow

open scoped BigOperators
noncomputable section

/-- Either of the two finite-difference seminorms, with the bound for multiplying
by a reciprocal amplitude. -/
structure DifferenceSeminorm (h α : ℝ) where
  value : (ℕ → ℝ) → ℝ
  nonneg : ∀ f, 0 ≤ value f
  add_le : ∀ f g, value (fun k => f k+g k) ≤ value f+value g
  scale_le : ∀ c f, value (fun k => c*f k) ≤ |c| *value f
  inv_le : ∀ f, value (invAmplitude h f) ≤ α*value f
  one_le : value (fun _ => 1) ≤ 1

lemma point_add_le (n k : ℕ) (f g : ℕ → ℝ) :
    pointNorm n k (fun j => f j+g j) ≤ pointNorm n k f+pointNorm n k g := by
  apply pointNorm_bound
  intro j hj
  rw [forwardDiff_add]
  exact (abs_add_le _ _).trans (add_le_add (pointNorm_ge n k j f hj) (pointNorm_ge n k j g hj))

lemma point_scale_le (n k : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    pointNorm n k (fun j => c*f j) ≤ |c| *pointNorm n k f := by
  apply pointNorm_bound
  intro j hj
  rw [forwardDiff_scale,abs_mul]
  exact mul_le_mul_of_nonneg_left (pointNorm_ge n k j f hj) (abs_nonneg _)

lemma point_one_le (n k : ℕ) : pointNorm n k (fun _ => 1) ≤ 1 := by
  apply pointNorm_bound
  intro j hj
  cases j
  · simp [forwardDiff]
  · rw [forwardDiff_const_succ]; norm_num

lemma tail_add_le (n : ℕ) (f g : ℕ → ℝ) :
    tailNorm n (fun j => f j+g j) ≤ tailNorm n f+tailNorm n g := by
  unfold tailNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [forwardDiff_add]
  exact abs_add_le _ _

lemma tail_scale_le (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    tailNorm n (fun j => c*f j) ≤ |c| *tailNorm n f := by
  unfold tailNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [forwardDiff_scale,abs_mul]

lemma tail_one_le (n : ℕ) : tailNorm n (fun _ => 1) ≤ 1 := by
  cases n with
  | zero => simp [tailNorm]
  | succ n =>
    unfold tailNorm
    rw [Finset.sum_eq_single 0]
    · simp [forwardDiff]
    · intro j _ hj
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [forwardDiff_const_succ,abs_zero]
    · simp

def pointLaw (n k : ℕ) (h : ℝ) (hh : 0 < h) : DifferenceSeminorm h (1/h) where
  value := pointNorm n k
  nonneg := pointNorm_nonneg n k
  add_le := point_add_le n k
  scale_le := point_scale_le n k
  inv_le := pointNorm_inv n k h hh
  one_le := point_one_le n k

def tailLaw (n : ℕ) (h : ℝ) (hh : 0 < h) : DifferenceSeminorm h (harmonicSum n/h) where
  value := tailNorm n
  nonneg := tailNorm_nonneg n
  add_le := tail_add_le n
  scale_le := tail_scale_le n
  inv_le := tailNorm_inv n h hh
  one_le := tail_one_le n

/-- Enlarge the reciprocal-amplitude bound when a simpler analytic ceiling is known. -/
def DifferenceSeminorm.widen {h α β : ℝ} (W : DifferenceSeminorm h α) (hα : α ≤ β) :
    DifferenceSeminorm h β where
  value := W.value
  nonneg := W.nonneg
  add_le := W.add_le
  scale_le := W.scale_le
  inv_le := fun f => (W.inv_le f).trans (mul_le_mul_of_nonneg_right hα (W.nonneg f))
  one_le := W.one_le

def invPower (h : ℝ) (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ := f k/(h*(k+1))^n

lemma invPower_bound {h α : ℝ} (W : DifferenceSeminorm h α) (hα : 0 ≤ α) (n : ℕ) (f : ℕ → ℝ) :
    W.value (invPower h n f) ≤ α^n*W.value f := by
  induction n with
  | zero =>
    rw [show invPower h 0 f = f by funext k; simp [invPower]]
    simp
  | succ n ih =>
    have heq : invPower h (n+1) f = invAmplitude h (invPower h n f) := by
      funext k
      simp [invPower, invAmplitude,pow_succ,div_div]
    rw [heq]
    exact (W.inv_le _).trans (by rw [pow_succ,mul_comm (α^n) α,mul_assoc]; exact mul_le_mul_of_nonneg_left ih hα)

/-- A shifted geometric factor is absorbed directly in the seminorm. -/
def divideShift (h c : ℝ) (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  f k/(1-c/(h*(k+1))^n)

lemma divideShift_identity {h c : ℝ} (hh : 64 ≤ h) (hc : |c| ≤ 1) {n : ℕ} (hn : 0 < n)
    (f : ℕ → ℝ) : divideShift h c n f = fun k => f k+c*invPower h n (divideShift h c n f) k := by
  funext k
  have hk : (1:ℝ) ≤ (k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs : 64 ≤ h*((k:ℝ)+1) := hh.trans (le_mul_of_one_le_right (by linarith) hk)
  have hs' : 1 < (h*((k:ℝ)+1))^n := one_lt_pow₀ (by linarith) hn.ne'
  have h0 : (h*((k:ℝ)+1))^n ≠ 0 := by positivity
  have h1 : 1-c/(h*((k:ℝ)+1))^n ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact ((le_abs_self c).trans hc).trans_lt hs'
  have h2 : (h*((k:ℝ)+1))^n-c ≠ 0 := ne_of_gt (sub_pos.mpr (((le_abs_self c).trans hc).trans_lt hs'))
  unfold divideShift invPower
  field_simp [h0,h1,h2]
  <;> ring

lemma divideShift_bound {h α c : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h) (hα : 0 ≤ α)
    (hc : |c| ≤ 1) {n : ℕ} (hn : 0 < n) (hsmall : |c| *α^n < 1) (f : ℕ → ℝ) :
    W.value (divideShift h c n f) ≤ W.value f/(1-|c| *α^n) := by
  let g := divideShift h c n f
  have heq : g = fun k => f k+c*invPower h n g k := divideShift_identity hh hc hn f
  have hle : W.value g ≤ W.value f+|c| *α^n*W.value g := by
    calc
      _ = W.value (fun k => f k+c*invPower h n g k) := congrArg W.value heq
      _ ≤ W.value f+W.value (fun k => c*invPower h n g k) := W.add_le _ _
      _ ≤ W.value f+|c| *W.value (invPower h n g) := add_le_add le_rfl (W.scale_le c _)
      _ ≤ _ := by rw [mul_assoc]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (invPower_bound W hα n g) (abs_nonneg _))
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).2
  linarith only [hle]

end
end Second.Flow

