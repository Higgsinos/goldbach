import Chen.Estimates.Middle.ReciprocalSmallState

noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real SpectralChen.Intervals.Rows.Ordered.Grid
open Window.Fast
set_option maxHeartbeats 1300000
variable {a b k n : ℕ}

def stepLog (a b : ℕ) := up (scale * p a b) (q a b)
def hiLog (n k : ℕ) := k*6931471810 + stepLog (2^k) n
def loLog (n k : ℕ) := k*6931471800 - stepLog n (2^k)

lemma stepLog_ge (ha : 0 < a) (hab : a ≤ b) :
    log ((b:ℝ)/a) ≤ (stepLog a b:ℝ)/scale := by
  obtain ⟨hq,h⟩ := pq_log ha hab
  apply h.trans
  rw [stepLog,le_div_iff₀ scale_pos]
  apply le_trans _ (up_bound hq)
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

lemma log_hi (hn : 2^k ≤ n) : log n ≤ (hiLog n k:ℝ)/scale := by
  have h := stepLog_ge (by positivity) hn
  have hp : 0 < n := by have := Nat.two_pow_pos k; omega
  rw [Nat.cast_pow,Nat.cast_ofNat,log_div (by positivity) (by positivity),log_pow] at h
  rw [hiLog,Nat.cast_add,Nat.cast_mul,add_div]
  have hu : (k:ℝ)*log 2 ≤ k*((6931471810:ℕ):ℝ)/scale := by
    unfold scale
    push_cast
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg k)]
  linarith only [hu,h]

lemma log_lo (hp : 0 < n) (hn : n ≤ 2^k) : (loLog n k:ℝ)/scale ≤ log n := by
  have h := stepLog_ge hp hn
  rw [Nat.cast_pow,Nat.cast_ofNat,log_div (by positivity) (by positivity),log_pow] at h
  by_cases hq : stepLog n (2^k) ≤ k*6931471800
  · rw [loLog,Nat.cast_sub hq,Nat.cast_mul,sub_div]
    have hu : (k:ℝ)*((6931471800:ℕ):ℝ)/scale ≤ k*log 2 := by
      unfold scale
      push_cast
      linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg k)]
    linarith only [hu,h]
  rw [loLog,Nat.sub_eq_zero_of_le (le_of_not_ge hq),Nat.cast_zero,zero_div]
  exact log_natCast_nonneg _

def debitMid (n k : ℕ) := debit (n-1) (hiLog (n-1) k)
lemma debitMid_le (hn : 3 < n) (hk : 2^k ≤ n-1) :
    (debitMid n k:ℝ)/scale ≤ log (log n)-log (log (↑(n-2:ℕ):ℝ)) := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hl : log ((n:ℝ)-1) ≤ (hiLog (n-1) k:ℝ)/scale := by
    rw [←show (↑(n-1:ℕ):ℝ) = (n:ℝ)-1 by rw [Nat.cast_sub (by omega : 1 ≤ n)];norm_num]
    exact log_hi hk
  have hp : 0 < (n:ℝ)-1 := by linarith
  have ht := log_pos (show 1 < (n:ℝ)-1 by linarith)
  have hs := scale_pos
  rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
  apply le_trans _ (mid_debit hn')
  rw [le_div_iff₀ (by positivity : 0 < ((n:ℝ)-1)*log ((n:ℝ)-1))]
  have he : (debitMid n k:ℝ)*((↑(n-1:ℕ):ℝ)*(hiLog (n-1) k:ℝ)) ≤ 2*scale*(scale:ℝ) := by
    unfold debitMid debit
    exact_mod_cast Nat.div_mul_le_self (2*scale*scale) ((n-1)*hiLog (n-1) k)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at he
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp.le)
    (by positivity : 0 ≤ (debitMid n k:ℝ)/scale))
  field_simp
  linarith only [he]

end SignedReflection.Reciprocal.Small
