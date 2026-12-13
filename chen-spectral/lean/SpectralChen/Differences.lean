import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation differences on one to three factors

The same list of logarithmic lengths acts on the linear and quadratic ramps.
No approximation of the lengths by points on the unit simplex is made.
-/

namespace SpectralChen
namespace Wave

/-- Application of the commuting operators `1 - τᵤ` to a function on the log axis. -/
def diff (φ : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], t => φ t
  | x :: l, t => diff φ l t - diff φ l (t - x)

def ramp (t : ℝ) : ℝ := max t 0
def X (l : List ℝ) (t : ℝ) : ℝ := diff ramp l t
def Y (l : List ℝ) (t : ℝ) : ℝ := diff (fun u => ramp u ^ 2) l t

lemma ramp_nonneg (t : ℝ) : 0 ≤ ramp t := le_max_right _ _
lemma ramp_pos {t : ℝ} (h : 0 ≤ t) : ramp t = t := max_eq_left h
lemma ramp_neg {t : ℝ} (h : t ≤ 0) : ramp t = 0 := max_eq_right h

theorem diff_perm (φ : ℝ → ℝ) {l l' : List ℝ} (h : l.Perm l') (t : ℝ) :
    diff φ l t = diff φ l' t := by
  induction h generalizing t with
  | nil => rfl
  | cons a _ ih => simp only [diff, ih]
  | swap a b l =>
    simp only [diff]
    rw [show t - b - a = t - a - b by ring]
    ring
  | trans _ _ h₁ h₂ => exact (h₁ t).trans (h₂ t)

theorem diff_add (φ ψ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    diff (fun s => φ s + ψ s) l t = diff φ l t + diff ψ l t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [diff, ih]; ring

theorem diff_smul (r : ℝ) (φ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    diff (fun s => r * φ s) l t = r * diff φ l t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [diff, ih]; ring

theorem diff_shift (φ : ℝ → ℝ) (l : List ℝ) (u t : ℝ) :
    diff (fun s => φ (s + u)) l t = diff φ l (t + u) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [diff, ih]
    rw [show t - a + u = t + u - a by ring]

theorem diff_of_nonpos (φ : ℝ → ℝ) (hφ : ∀ t ≤ 0, φ t = 0)
    {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {t : ℝ} (ht : t ≤ 0) : diff φ l t = 0 := by
  induction l generalizing t with
  | nil => exact hφ t ht
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have hb : ∀ u ∈ l, 0 ≤ u := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [diff, ih hb ht, ih hb (show t - a ≤ 0 by linarith), sub_zero]

lemma X_inert {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {x t : ℝ} (h : t ≤ x) :
    X (x :: l) t = X l t := by
  unfold X
  rw [diff, diff_of_nonpos ramp (fun _ h => ramp_neg h) hl (sub_nonpos.mpr h), sub_zero]

lemma Y_inert {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {x t : ℝ} (h : t ≤ x) :
    Y (x :: l) t = Y l t := by
  unfold Y
  rw [diff, diff_of_nonpos (fun u => ramp u ^ 2)
    (by intro v hv; simp [ramp_neg hv]) hl (sub_nonpos.mpr h), sub_zero]

lemma X_one {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ X [x] t ∧ X [x] t ≤ t ∧ X [x] t ≤ x := by
  simp only [X, diff, ramp_pos ht]
  unfold ramp
  constructor
  · exact sub_nonneg.mpr (max_le (by linarith) ht)
  exact ⟨sub_le_self _ (le_max_right _ _), by linarith [le_max_left (t-x) (0:ℝ)]⟩

lemma X_two {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ X [x,y] t ∧ X [x,y] t ≤ x ∧ X [x,y] t ≤ y ∧ X [x,y] t ≤ t := by
  simp only [X, diff, ramp]
  simp only [max_def]
  split_ifs <;> constructor <;> first | linarith | exact ⟨by linarith, by linarith, by linarith⟩

lemma pair_done {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ t) :
    X [x,y] t = 0 ∧ Y [x,y] t = 2*x*y := by
  simp only [X, Y, diff, ramp_pos (show 0 ≤ t by linarith),
    ramp_pos (show 0 ≤ t - x by linarith), ramp_pos (show 0 ≤ t - y by linarith),
    ramp_pos (show 0 ≤ t - x - y by linarith)]
  constructor <;> ring

/-- The two inequalities used at the low column projection. -/
def Low (l : List ℝ) (c e : ℝ) : Prop :=
  0 ≤ X l c ∧ 0 ≤ X l e ∧ c * X l c ≤ Y l e

lemma low_perm {l l' : List ℝ} (h : l.Perm l') {c e : ℝ} (h' : Low l' c e) :
    Low l c e := by
  unfold Low X Y
  rw [diff_perm _ h, diff_perm _ h, diff_perm _ h]
  exact h'

lemma low_pair {x y z c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (hce : c ≤ e) (hp : x + y ≤ e) (hz : e ≤ z) :
    Low [z,x,y] c e := by
  have hxy : ∀ u ∈ [x,y], 0 ≤ u := by simp [hx, hy]
  have hr := X_two hc hx hy
  unfold Low
  rw [X_inert hxy (hce.trans hz), X_inert hxy hz, Y_inert hxy hz,
    (pair_done hx hy hp).1, (pair_done hx hy hp).2]
  refine ⟨hr.1, le_rfl, ?_⟩
  rcases le_total (x+y) c with h | h
  · rw [(pair_done hx hy h).1, mul_zero]
    exact mul_nonneg (by linarith) hy
  calc
    c * X [x,y] c ≤ (x+y) * X [x,y] c := mul_le_mul_of_nonneg_right h hr.1
    _ ≤ 2*x*y := by nlinarith [mul_le_mul_of_nonneg_left hr.2.1 hy,
                              mul_le_mul_of_nonneg_left hr.2.2.1 hx]

lemma no_pair {x y z t : ℝ} (ht : 0 ≤ t) (hxy : t ≤ x+y) (hxz : t ≤ x+z)
    (hyz : t ≤ y+z) (_hs : 2*t ≤ x+y+z) :
    X [x,y,z] t = t - ramp (t-x) - ramp (t-y) - ramp (t-z) ∧
    Y [x,y,z] t = t^2 - ramp (t-x)^2 - ramp (t-y)^2 - ramp (t-z)^2 := by
  simp only [X, Y, diff, ramp_pos ht,
    ramp_neg (show t - x - y ≤ 0 by linarith),
    ramp_neg (show t - x - z ≤ 0 by linarith),
    ramp_neg (show t - y - z ≤ 0 by linarith),
    ramp_neg (show t - x - y - z ≤ 0 by linarith)]
  constructor <;> ring

lemma ramp_sq {x c e : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hce : c ≤ e) :
    ramp (e-x)^2 ≤ (e-c) * ramp (e-x) + e * ramp (c-x) := by
  have h₁ : ramp (e-x) ≤ e-c + ramp (c-x) := by
    exact max_le (by linarith [show c-x ≤ ramp (c-x) from le_max_left _ _])
      (by linarith [ramp_nonneg (c-x)])
  have h₂ : ramp (e-x) ≤ e := max_le (by linarith) (hc.trans hce)
  nlinarith [mul_le_mul_of_nonneg_right h₁ (ramp_nonneg (e-x)),
    mul_le_mul_of_nonneg_right h₂ (ramp_nonneg (c-x))]

lemma X_nonneg_open {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (hxy : t ≤ x+y) (hxz : t ≤ x+z) (hyz : t ≤ y+z)
    (hs : 2*t ≤ x+y+z) : 0 ≤ X [x,y,z] t := by
  rw [(no_pair ht hxy hxz hyz hs).1]
  simp only [ramp, max_def]
  split_ifs <;> linarith

theorem low_three {x y z c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : 0 ≤ c) (hce : c ≤ e) (hs : 2*e ≤ x+y+z) :
    Low [x,y,z] c e := by
  by_cases hyz : y+z ≤ e
  · exact low_pair hy hz hc hce hyz (by linarith)
  by_cases hxz : x+z ≤ e
  · exact low_perm (List.Perm.swap y x [z]) (low_pair hx hz hc hce hxz (by linarith))
  by_cases hxy : x+y ≤ e
  · have hperm : [x,y,z].Perm [z,x,y] :=
      (List.Perm.cons x (List.Perm.swap z y [])).trans (List.Perm.swap z x [y])
    exact low_perm hperm (low_pair hx hy hc hce hxy (by linarith))
  have h₁ := X_nonneg_open hx hy hz hc (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := X_nonneg_open hx hy hz (hc.trans hce) (by linarith) (by linarith) (by linarith) hs
  refine ⟨h₁, h₂, ?_⟩
  have hc' := (no_pair (x:=x) (y:=y) (z:=z) hc (by linarith)
    (by linarith) (by linarith) (by linarith)).1
  have he' := no_pair (x:=x) (y:=y) (z:=z) (hc.trans hce)
    (by linarith) (by linarith) (by linarith) hs
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hce)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hce)
  rw [hc'] at h₄ ⊢
  rw [he'.1] at h₃
  rw [he'.2]
  nlinarith [ramp_sq hx hc hce, ramp_sq hy hc hce, ramp_sq hz hc hce]

theorem low_two {x y c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hce : c ≤ e) :
    Low [x,y] c e := by
  have hh : ∀ u ∈ [x,y], 0 ≤ u := by simp [hx, hy]
  have he := hc.trans hce
  have h := low_three (show 0 ≤ 2*e by linarith) hx hy hc hce (by linarith)
  unfold Low at h
  rw [X_inert hh (show c ≤ 2*e by linarith), X_inert hh (show e ≤ 2*e by linarith),
    Y_inert hh (show e ≤ 2*e by linarith)] at h
  exact h

theorem low_one {x c e : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hce : c ≤ e) :
    Low [x] c e := by
  have hh : ∀ u ∈ [x], 0 ≤ u := by simp [hx]
  have h := low_two (hc.trans hce) hx hc hce
  unfold Low at h
  rw [X_inert hh hce, X_inert hh (le_refl e), Y_inert hh (le_refl e)] at h
  exact h

end Wave
end SpectralChen
