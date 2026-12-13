import SpectralChen.ShapeBoxStable

/-!
# The five compact tests as stable length profiles
-/

noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix
open scoped Classical

def Regular (f : ℝ → ℝ) (c : ℝ) : Prop :=
  (∀ t ≤ 1, |f t| ≤ c) ∧ ∀ x y, x ≤ 1 → y ≤ 1 → |f x - f y| ≤ c * |x-y|

theorem regular_diff {f : ℝ → ℝ} (hf : Regular f 2)
    (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) :
    Regular (diff f l) (2^(l.length+1)) := by
  induction l with
  | nil => simpa [diff] using hf
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hb,hl⟩ := ih h.2
    simp only [List.length_cons,pow_succ _ (l.length+1),diff]
    constructor
    · intro t ht
      refine (abs_sub _ _).trans ?_
      linarith only [hb t ht,hb (t-x) (by linarith [h.1])]
    intro t u ht hu
    rw [show diff f l t - diff f l (t-x) - (diff f l u - diff f l (u-x)) =
      diff f l t - diff f l u - (diff f l (t-x) - diff f l (u-x)) by ring]
    refine (abs_sub _ _).trans ?_
    have hs := hl (t-x) (u-x) (by linarith [h.1]) (by linarith [h.1])
    rw [sub_sub_sub_cancel_right] at hs
    linarith only [hs,hl t u ht hu]

theorem stable_diff {f : ℝ → ℝ} (hf : Regular f 2) (hz : ∀ x ≤ 0, f x = 0)
    {t : ℝ} (ht : t ≤ 4/5) : Stable (fun l => diff f l t) := by
  refine ⟨fun h => diff_perm _ h _,fun x hx => ?_,fun n => ?_⟩
  · simp only [diff,hz (t-x) (by linarith),hz (t-1) (by linarith)]
  refine ⟨2^(n+1),one_le_pow₀ (by norm_num),fun l hl hp => ?_,fun l hl hp x y hx hy => ?_⟩
  · exact ((regular_diff hf l hp).1 t (by linarith)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  simp only [diff,sub_sub_sub_cancel_left]
  have he := (regular_diff hf l hp).2 (t-y) (t-x) (by linarith) (by linarith)
  rw [sub_sub_sub_cancel_left] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _))

theorem small_ramp (x : ℝ) (hx : x ≤ 1) : |ramp x| ≤ 1 := by
  rw [abs_of_nonneg (ramp_nonneg _)]
  exact max_le hx zero_le_one

theorem stable_X {t : ℝ} (ht : t ≤ 4/5) : Stable (fun l => X l t) := by
  apply stable_diff (f:=ramp) _ (fun _ h => ramp_neg h) ht
  constructor
  · exact fun x hx => (small_ramp x hx).trans (by norm_num)
  intro x y _ _
  exact (abs_max_sub_max_le_abs x y 0).trans (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))

theorem stable_Y {t : ℝ} (ht : t ≤ 4/5) : Stable (fun l => Y l t) := by
  apply stable_diff (f:=fun x => ramp x ^ 2) _ (fun _ h => by simp [ramp_neg h]) ht
  constructor
  · intro x hx
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (small_ramp x hx) 2).trans (by norm_num)
  intro x y hx hy
  rw [sq_sub_sq,abs_mul]
  apply mul_le_mul _ (abs_max_sub_max_le_abs x y 0) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans (by linarith only [small_ramp x hx,small_ramp y hy])

theorem stable_A : Stable A := by
  simp only [show A = fun l => (Real.sqrt a)⁻¹ * X l a by ext; rw [A,div_eq_inv_mul]]
  exact (stable_X (by norm_num [a])).scale _

theorem stable_B : Stable B := by
  simp only [show B = fun l => (Real.sqrt a)⁻¹ * X l b by ext; rw [B,div_eq_inv_mul]]
  exact (stable_X (by norm_num [b,gap])).scale _

theorem stable_V : Stable V := by
  have h : e ≤ 4/5 := by norm_num [e,gap]
  have h' : c ≤ 4/5 := by norm_num [c]
  rw [show V = fun l => (Real.sqrt c)⁻¹ * ((alpha-beta*e)*X l e +
    beta/2 * Y l e + (-j)*X l c) by ext; rw [V,rawV,div_eq_inv_mul]; ring]
  exact ((((stable_X h).scale _).add ((stable_Y h).scale _)).add
    ((stable_X h').scale _)).scale _

def linear (l : List ℝ) := if 3 ≤ l.length then gain (A l) (B l) else 0
def paid (l : List ℝ) :=
  (if 3 ≤ l.length then max (A l * B l) 0 else 0) + (1-ratio) * linear l
def high (l : List ℝ) := if 4 ≤ l.length then V l ^ 2 else 0

theorem stable_linear : Stable linear := (stable_A.gain stable_B).cut 3
theorem stable_paid : Stable paid :=
  (((stable_A.mul stable_B).part).cut 3).add (stable_linear.scale _)
theorem stable_high : Stable high := stable_V.square.cut 4

def sample (i : ℕ) (f : Form) := restrictTo i (fun N m => f (lengths N m))

theorem sample_linear (i : ℕ) : sample i linear = gTest i := by
  funext N m
  simp only [sample,gTest,restrictTo]
  split
  next h =>
    simp only [linear,lengths,List.length_map,h.1.dedup,reflectedWaves,WaveData.G,WaveData.h,
      WaveData.ratio,gain,root]
    split <;> simp [response]
  rfl

theorem sample_high (i : ℕ) : sample i high = highTest i := by
  funext N m
  simp only [sample,highTest,restrictTo]
  split
  next h => simp only [high,lengths,List.length_map,h.1.dedup,reflectedWaves]
  rfl

theorem sample_paid (i : ℕ) : sample i paid = costTest i := by
  funext N m
  have he := congrFun (congrFun (sample_linear i) N) m
  simp only [sample,costTest,gTest,restrictTo] at he ⊢
  split
  next h =>
    simp only [h,ite_true] at he
    have hs : 1 ≤ (reflectedWaves N).s := ratio_ge
    have hc := (reflectedWaves N).calibrated m hs
    rw [paid,he]
    have hex : (if 3 ≤ (lengths N m).length then max (A (lengths N m)*B (lengths N m)) 0
      else 0) = (reflectedWaves N).excess m := by
      simp only [WaveData.excess,WaveData.F,reflectedWaves,lengths,List.length_map,h.1.dedup]
    rw [hex,← hc]
    change ratio * _ + _ + (1-ratio) * _ = _
    ring
  rfl

end SpectralChen.ShapeBox
