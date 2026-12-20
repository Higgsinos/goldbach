import Chen.Estimates.Upper.ReciprocalFastNat

noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real
set_option maxHeartbeats 1800000

def Ulog (z : ℝ) := 2*(z+z^3/3+z^5/5+z^7/(7*(1-z^2)))
def gap (z : ℝ) := Ulog z - (log (1+z)-log (1-z))

lemma gap_d {z : ℝ} (h : z ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt gap (4*z^8/(7*(1-z^2)^2)) z := by
  have h₁ : 0 < 1+z := by linarith [h.1]
  have h₂ : 0 < 1-z := by linarith [h.2]
  have h₃ : 0 < 1-z^2 := by nlinarith only [mul_pos h₁ h₂]
  have hi := hasDerivAt_id' z
  have hc := hasDerivAt_const z (1:ℝ)
  have hq := (hi.pow 7).div (((hc.sub (hi.pow 2)).const_mul 7))
    (by simpa using (show (7:ℝ)*(1-z^2) ≠ 0 by positivity))
  have hp := (((hi.add ((hi.pow 3).div_const 3)).add
    ((hi.pow 5).div_const 5)).add hq).const_mul 2
  have hl := ((hc.add hi).log h₁.ne').sub ((hc.sub hi).log h₂.ne')
  unfold gap Ulog
  convert hp.sub hl using 1
  simp
  field_simp
  ring

lemma Ulog_bound {z : ℝ} (h : z ∈ Set.Ico (0:ℝ) 1) :
    log (1+z)-log (1-z) ≤ Ulog z := by
  have hm : MonotoneOn gap (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun t ht => (gap_d ht).continuousAt.continuousWithinAt)
      (fun t ht => (gap_d (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(gap_d (interior_subset ht)).deriv]
    positivity
  have hh := hm (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) h h.1
  rw [gap,gap] at hh
  norm_num [Ulog] at hh
  unfold Ulog
  linarith only [hh]

lemma ratio_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log (b/a) ≤ Ulog ((b-a)/(b+a)) := by
  have hb := ha.trans_le hab
  have hh : (b-a)/(b+a) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hab) (by positivity),
     (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hp : 0 < 1+(b-a)/(b+a) := by linarith [hh.1]
  have hq : 0 < 1-(b-a)/(b+a) := by linarith [hh.2]
  have h := Ulog_bound hh
  rw [←log_div hp.ne' hq.ne',
    show (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a by rw [div_eq_div_iff hq.ne' ha.ne']; field_simp; ring] at h
  exact h

lemma numden {n d : ℕ} (h : n < d) : 0 < den n d ∧
    Ulog ((n:ℝ)/d) = (num n d:ℝ)/den n d := by
  have hd : 0 < d := by omega
  have hn : n^2 < d^2 := Nat.pow_lt_pow_left h (by decide)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh : (n:ℝ) < d := by exact_mod_cast h
  have h₂ : 0 < (d:ℝ)^2 - n^2 := sub_pos.mpr (by exact_mod_cast hn)
  have h₁ : 0 < 1-((n:ℝ)/d)^2 := by
    rw [div_pow,sub_pos,div_lt_one (by positivity)]
    exact sub_pos.mp h₂
  constructor
  · unfold den
    exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hn)
  · unfold num den Ulog
    rw [Nat.cast_mul,Nat.cast_mul (105*d^5) (d^2-n^2)]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hn.le,Nat.cast_pow]
    push_cast
    field_simp
    ring

lemma pq_log {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    0 < (q a b:ℝ) ∧ log ((b:ℝ)/a) ≤ (p a b:ℝ)/q a b := by
  have h := numden (show b-a < b+a by omega)
  refine ⟨by exact_mod_cast h.1,?_⟩
  unfold p q
  rw [←h.2,Nat.cast_sub hab,Nat.cast_add]
  exact ratio_log (by exact_mod_cast ha) (by exact_mod_cast hab)

lemma Ulog_upper {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) : Ulog z ≤ 2*z/(1-z^2) := by
  have h : 0 < 1-z^2 := sub_pos.mpr (pow_lt_one₀ hz hz' (by decide))
  unfold Ulog
  field_simp
  linarith only [pow_nonneg hz 3,pow_nonneg hz 5,pow_nonneg hz 7]

lemma pq_upper {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (p a b:ℝ)/q a b ≤ ((b:ℝ)-a)/a := by
  have h := numden (show b-a < b+a by omega)
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb := hp.trans_le hab'
  have hz : 0 ≤ ((b:ℝ)-a)/(b+a) := div_nonneg (sub_nonneg.mpr hab') (by positivity)
  have hz' : ((b:ℝ)-a)/(b+a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  unfold p q
  rw [←h.2,Nat.cast_sub hab,Nat.cast_add]
  apply (Ulog_upper hz hz').trans
  have h₁ : 0 < 1-(((b:ℝ)-a)/(b+a))^2 := sub_pos.mpr (pow_lt_one₀ hz hz' (by decide))
  rw [div_le_div_iff₀ h₁ hp]
  field_simp
  linarith only [mul_nonneg hp.le (sq_nonneg ((b:ℝ)-a))]

lemma up_bound {a b : ℕ} (hb : 0 < (b:ℝ)) : (a:ℝ)/b ≤ up a b := by
  rw [div_le_iff₀ hb]
  have h : 0 < b := by exact_mod_cast hb
  have hh : a < (a/b+1)*b := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
  exact_mod_cast hh.le

lemma D_pos : 0 < (D:ℝ) := by norm_num [D]
lemma logval_bound {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    log ((b:ℝ)/a) ≤ (logval a b:ℝ)/D := by
  obtain ⟨hq,h⟩ := pq_log ha hab
  apply h.trans
  rw [logval,le_div_iff₀ D_pos]
  apply le_trans _ (up_bound hq)
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

end SignedReflection.Reciprocal.Window.Fast
