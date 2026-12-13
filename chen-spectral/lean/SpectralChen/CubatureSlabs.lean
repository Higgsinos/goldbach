import SpectralChen.CubatureInteger

/-!
# The thirteen plane directions suffice

Each signed sum of the three coordinates stays between consecutive
multiples of one tenth. Differences of cuts use coefficients i-j.
For the reflected cuts the coefficients are 1-i-j. Clipping both
arguments at the two common endpoints preserves their ordering.
-/

noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Shape Wave

variable {v : T}

def Fixed (v : T) (x y z : ℤ) :=
  ∀ n : ℤ, Uncut v.real (fun p => x*p.1 + y*p.2.1 + z*p.2.2) (fun _ => n*a)

theorem fixed_neg {x y z : ℤ} (h : Fixed v x y z) : Fixed v (-x) (-y) (-z) := by
  intro n
  rcases h (-n) with h|h
  · right; intro i; specialize h i; push_cast at *; linarith only [h]
  · left; intro i; specialize h i; push_cast at *; linarith only [h]

theorem slab_fixed {x y z : ℤ} (h : v.slab x y z = true) : Fixed v x y z := by
  let f : Plane := ⟨x,y,z,0⟩
  let b := v.sum f.eval / (4 * (lo:ℤ))
  have hr (i) : b * lo ≤ f.eval (v.atV i) ∧ f.eval (v.atV i) ≤ b * lo + lo :=
    of_decide_eq_true (T.at_all v (fun p => decide (b * lo ≤ f.eval p ∧ f.eval p ≤ b * lo + lo)) h i)
  have he (i) : x * (v.real i).1 + y * (v.real i).2.1 + z * (v.real i).2.2 =
      (f.eval (v.atV i) : ℝ) / D := by
    simp only [T.real,P.real,f,Plane.eval,add_zero]
    push_cast
    ring
  intro n
  rcases le_or_gt n b with hn|hn
  · right
    intro i
    dsimp only
    rw [he,← lo_eq,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ Dpos.le
    exact_mod_cast (mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg lo)).trans (hr i).1
  · left
    intro i
    dsimp only
    rw [he,← lo_eq,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ Dpos.le
    have hp := mul_le_mul_of_nonneg_right (show b+1 ≤ n by omega) (Int.natCast_nonneg lo)
    rw [add_mul,one_mul] at hp
    exact_mod_cast (hr i).2.trans hp

def Digit (x : ℤ) := x = -1 ∨ x = 0 ∨ x = 1

private theorem classify (F : ℤ → ℤ → ℤ → Prop)
    (inv : ∀ x y z, F x y z → F (-x) (-y) (-z)) (h₀ : F 0 0 0)
    (h₁ : F 1 0 0)
    (h₂ : F 0 1 0)
    (h₃ : F 0 0 1)
    (h₄ : F 1 1 0)
    (h₅ : F 1 (-1) 0)
    (h₆ : F 1 0 1)
    (h₇ : F 1 0 (-1))
    (h₈ : F 0 1 1)
    (h₉ : F 0 1 (-1))
    (ha : F 1 1 1)
    (hb : F 1 1 (-1))
    (hc : F 1 (-1) 1)
    (hd : F 1 (-1) (-1))
    {x y z : ℤ} (hx : Digit x) (hy : Digit y) (hz : Digit z) : F x y z := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  · simpa only [neg_zero, neg_neg] using inv _ _ _ ha
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₄
  · simpa only [neg_zero, neg_neg] using inv _ _ _ hb
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₆
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₁
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₇
  · simpa only [neg_zero, neg_neg] using inv _ _ _ hc
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₅
  · simpa only [neg_zero, neg_neg] using inv _ _ _ hd
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₈
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₂
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₉
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₃
  · exact h₀
  · exact h₃
  · exact h₉
  · exact h₂
  · exact h₈
  · exact hd
  · exact h₅
  · exact hc
  · exact h₇
  · exact h₁
  · exact h₆
  · exact hb
  · exact h₄
  · exact ha

theorem aligned_fixed (h : v.aligned = true) {x y z : ℤ}
    (hx : Digit x) (hy : Digit y) (hz : Digit z) : Fixed v x y z := by
  simp only [T.aligned,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,ha⟩,hb⟩,hc⟩,hd⟩ := h
  have h₀ : Fixed v 0 0 0 := by
    intro n
    simp only [Uncut,Int.cast_zero,zero_mul,add_zero]
    exact (le_total 0 ((n:ℝ)*a)).imp (fun h _ => h) (fun h _ => h)
  exact classify (Fixed v) (fun _ _ _ => fixed_neg) h₀
    (@slab_fixed v 1 0 0 h₁)
    (@slab_fixed v 0 1 0 h₂)
    (@slab_fixed v 0 0 1 h₃)
    (@slab_fixed v 1 1 0 h₄)
    (@slab_fixed v 1 (-1) 0 h₅)
    (@slab_fixed v 1 0 1 h₆)
    (@slab_fixed v 1 0 (-1) h₇)
    (@slab_fixed v 0 1 1 h₈)
    (@slab_fixed v 0 1 (-1) h₉)
    (@slab_fixed v 1 1 1 ha)
    (@slab_fixed v 1 1 (-1) hb)
    (@slab_fixed v 1 (-1) 1 hc)
    (@slab_fixed v 1 (-1) (-1) hd) hx hy hz

def digit (x : Bool) : ℤ := if x then 1 else 0

theorem digit_sub (x y : Bool) : Digit (digit x - digit y) := by
  unfold Digit
  cases x <;> cases y <;> decide

theorem threshold_eq (x : Mask) (p : Triple) (t : ℝ) :
    threshold t x p = t - (digit x.1 * p.1 + digit x.2.1 * p.2.1 + digit x.2.2 * p.2.2) := by
  have he (b : Bool) (u : ℝ) : (if b then u else 0) = digit b * u := by
    cases b <;> simp [digit]
  simp only [threshold,shifted,he]
  ring

theorem cmp (h : v.aligned = true) (x y : Mask) (t u : ℤ) :
    Uncut v.real (threshold (t*a) x) (threshold (u*a) y) := by
  obtain h₁|h₁ := aligned_fixed h (digit_sub x.1 y.1) (digit_sub x.2.1 y.2.1)
    (digit_sub x.2.2 y.2.2) (t-u)
  · right; intro i; specialize h₁ i; rw [threshold_eq,threshold_eq]; push_cast at h₁; linarith only [h₁]
  · left; intro i; specialize h₁ i; rw [threshold_eq,threshold_eq]; push_cast at h₁; linarith only [h₁]

theorem empty_eq : threshold ((0:ℤ)*a) (false,false,false) = fun _ => 0 := by
  ext; simp [threshold,shifted]

theorem full_eq : threshold ((10:ℤ)*a) (true,true,true) = len := by
  ext; norm_num [threshold,shifted,a,len,Cubature.residual]

theorem cuts (h : v.aligned = true) (hv : Domain v) (t : ℤ) :
    cutsChecked v.real (t*a) := by
  intro i
  have h₁ := cmp h i (false,false,false) t 0
  have h₂ := cmp h (true,true,true) i 10 t
  rw [empty_eq] at h₁
  rw [full_eq] at h₂
  refine ⟨h₁,?_⟩
  rcases h₂ with h₂|h₂
  · left; exact fun j => le_max_of_le_left (h₂ j)
  · right; exact fun j => max_le (h₂ j) (hv.lengths j)

theorem compare_clip (h : v.aligned = true) (t u : ℤ) (i j : Mask) :
    Uncut v.real (clipped (t*a) i) (clipped (u*a) j) := by
  rcases cmp h i j t u with e|e
  · left; exact fun l => min_le_min le_rfl (max_le_max (e l) le_rfl)
  · right; exact fun l => min_le_min le_rfl (max_le_max (e l) le_rfl)

def flip (i : Mask) : Mask := (!i.1,!i.2.1,!i.2.2)

theorem flipped (t : ℤ) (i : Mask) (p : Triple) :
    threshold ((↑(10-t:ℤ):ℝ)*a) (flip i) p = len p - threshold (t*a) i p := by
  rcases i with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp [threshold,flip,shifted,len,Cubature.residual,a] <;> ring

theorem mirror {s t : ℝ} (hs : 0 ≤ s) :
    min s (max (s-t) 0) = s - min s (max t 0) := by
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht,min_eq_right hs,min_eq_left (le_max_of_le_left (by linarith)),sub_zero]
  rw [max_eq_left ht]
  rcases le_total s t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_right hs,min_eq_left h,sub_self]
  rw [max_eq_left (sub_nonneg.mpr h),min_eq_right (by linarith),min_eq_right h]

theorem pairs (h : v.aligned = true) (hv : Domain v) (t u : ℤ) :
    pairChecked v.real (t*a) (u*a) := by
  intro i j
  refine ⟨compare_clip h t u i j,?_⟩
  have he (l) : clipped ((↑(10-u:ℤ):ℝ)*a) (flip j) (v.real l) =
      len (v.real l) - clipped (u*a) j (v.real l) := by
    change min _ (max (threshold _ _ _) _) = _
    rw [flipped,mirror (hv.lengths l)]
    rfl
  rcases compare_clip h t (10-u) i (flip j) with c|c
  · left; intro l; specialize c l; rw [he] at c; linarith only [c]
  · right; intro l; specialize c l; rw [he] at c; linarith only [c]

theorem affinity (h : v.aligned = true) (hv : Domain v) : AffineData v.real := by
  have ha : (↑(1:ℤ):ℝ)*a = a := by simp
  have hb : (↑(4:ℤ):ℝ)*a = b₀ := by norm_num [a,b₀]
  apply VertexChecks.affine
  exact ⟨by simpa only [ha] using cuts h hv 1,by simpa only [hb] using cuts h hv 4,
    by simpa only [ha] using pairs h hv 1 1,by simpa only [ha,hb] using pairs h hv 1 4,
    by simpa only [hb] using pairs h hv 4 4⟩

end SpectralChen.Endpoint.Mesh
