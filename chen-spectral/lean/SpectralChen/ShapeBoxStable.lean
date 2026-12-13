import SpectralChen.ShapeBoxGain

/-!
# Symmetric length weights with quantitative control

Only one marked prime will be put into a short interval. Consequently
all estimates below concern one varying coordinate. The other lengths
are arbitrary nonnegative numbers.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open Wave

abbrev Form := List ℝ → ℝ

structure Control (F : Form) (M : ℕ) (C : ℝ) : Prop where
  pos : 1 ≤ C
  size : ∀ l, l.length ≤ M → (∀ x ∈ l, 0 ≤ x) → |F l| ≤ C
  change : ∀ l, l.length < M → (∀ x ∈ l, 0 ≤ x) →
    ∀ x y, 0 ≤ x → 0 ≤ y → |F (x::l) - F (y::l)| ≤ C * |x-y|

structure Stable (F : Form) : Prop where
  perm : ∀ {l r : List ℝ}, l.Perm r → F l = F r
  prime : ∀ x, 4/5 ≤ x → F [x] = F [1]
  bound : ∀ M, ∃ C, Control F M C

variable {F G : Form} {M : ℕ} {C : ℝ}

theorem Control.weaken (h : Control F M C) {B : ℝ} (hb : C ≤ B) : Control F M B :=
  ⟨h.pos.trans hb,fun l hl hp => (h.size l hl hp).trans hb,
    fun l hl hp x y hx hy => (h.change l hl hp x y hx hy).trans
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))⟩

theorem Stable.const (a : ℝ) : Stable (fun _ => a) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun _ =>
    ⟨1+|a|,by have := abs_nonneg a; linarith,fun _ _ _ => by linarith,?_⟩⟩
  intro l hl hp x y hx hy
  simp only [sub_self,abs_zero]
  positivity

theorem Stable.combine (hf : Stable F) (hg : Stable G) (u : ℝ → ℝ → ℝ)
    (hu : ∀ c : ℝ, 1 ≤ c → ∃ b : ℝ, 1 ≤ b ∧
      (∀ x y, |x| ≤ c → |y| ≤ c → |u x y| ≤ b) ∧
      ∀ x y z t, |x| ≤ c → |y| ≤ c → |z| ≤ c → |t| ≤ c →
        |u x y - u z t| ≤ b * (|x-z| + |y-t|)) :
    Stable (fun l => u (F l) (G l)) := by
  refine ⟨fun h => by rw [hf.perm h,hg.perm h],
    fun x hx => by rw [hf.prime x hx,hg.prime x hx],?_⟩
  intro n
  obtain ⟨c,hc⟩ := hf.bound n
  obtain ⟨d,hd⟩ := hg.bound n
  let s := max c d
  have h₁ := hc.weaken (le_max_left c d)
  have h₂ := hd.weaken (le_max_right c d)
  have hs : 1 ≤ s := h₁.pos
  obtain ⟨b,hb,hval,hsub⟩ := hu s hs
  have hb' : 0 ≤ b := by linarith
  have he : b ≤ b*(s+s) := le_mul_of_one_le_right hb' (by linarith)
  refine ⟨_,hb.trans he,fun l hl hp =>
    (hval _ _ (h₁.size l hl hp) (h₂.size l hl hp)).trans he,?_⟩
  intro l hl hp x y hx hy
  have hx' : ∀ t ∈ x::l, 0 ≤ t := by simpa using And.intro hx hp
  have hy' : ∀ t ∈ y::l, 0 ≤ t := by simpa using And.intro hy hp
  have hax : (x::l).length ≤ n := hl
  have hay : (y::l).length ≤ n := hl
  refine (hsub _ _ _ _ (h₁.size _ hax hx') (h₂.size _ hax hx')
    (h₁.size _ hay hy') (h₂.size _ hay hy')).trans ?_
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (h₁.change l hl hp x y hx hy) (h₂.change l hl hp x y hx hy)) hb'

theorem Stable.add (hf : Stable F) (hg : Stable G) :
    Stable (fun l => F l + G l) := by
  apply hf.combine hg (·+·)
  intro c hc
  refine ⟨c+c,by linarith,fun x y hx hy => (abs_add_le _ _).trans (add_le_add hx hy),?_⟩
  intro x y z t _ _ _ _
  rw [show x+y-(z+t) = (x-z)+(y-t) by ring]
  exact (abs_add_le _ _).trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem Stable.mul (hf : Stable F) (hg : Stable G) :
    Stable (fun l => F l * G l) := by
  apply hf.combine hg (·*·)
  intro c hc
  have hn : 0 ≤ c := by linarith
  have hp : c ≤ c*c := le_mul_of_one_le_left hn hc
  refine ⟨c*c,hc.trans hp,fun x y hx hy => ?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hn
  intro x y z t _ hy hz _
  rw [show x*y-z*t = y*(x-z)+z*(y-t) by ring,mul_add (c*c)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hy.trans hp) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hz.trans hp) (abs_nonneg _))

theorem Stable.square (hf : Stable F) : Stable (fun l => F l ^ 2) := by
  simp only [sq]
  exact hf.mul hf

theorem Stable.scale (hf : Stable F) (b : ℝ) : Stable (fun l => b * F l) :=
  (Stable.const b).mul hf

theorem Stable.gain (hf : Stable F) (hg : Stable G) :
    Stable (fun l => ShapeBox.gain (F l) (G l)) := by
  apply hf.combine hg ShapeBox.gain
  intro c hc
  have hn : 0 ≤ c := by linarith
  refine ⟨2*c+c*c,by nlinarith,fun x y hx hy => ?_,?_⟩
  · rw [abs_of_nonneg (gain_pos _ _)]
    exact (gain_upper _ _).trans ((mul_le_mul hx hy (abs_nonneg _) hn).trans (by linarith))
  intro x y z t hx hy hz ht
  exact (gain_lip hx hy hz ht).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

theorem Stable.part (hf : Stable F) : Stable (fun l => max (F l) 0) := by
  apply hf.combine (Stable.const 0) (fun x _ => max x 0)
  intro c hc
  refine ⟨c,hc,fun x y hx _ => ?_,?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hx) (by linarith)
  intro x y z t _ _ _ _
  exact (abs_max_sub_max_le_abs _ _ _).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_mul_of_one_le_left (by positivity) hc))

theorem Stable.cut (hf : Stable F) (k : ℕ) :
    Stable (fun l => if k ≤ l.length then F l else 0) := by
  refine ⟨fun h => by rw [h.length_eq,hf.perm h],
    fun x hx => by rw [hf.prime x hx]; rfl,?_⟩
  intro n
  obtain ⟨c,hc⟩ := hf.bound n
  have hp := zero_le_one.trans hc.pos
  refine ⟨c,hc.pos,fun l hl h => ?_,fun l hl h x y hx hy => ?_⟩
  · split
    · exact hc.size _ hl h
    · simpa
  simp only [List.length_cons]
  split
  · exact hc.change _ hl h _ _ hx hy
  · simp only [sub_self,abs_zero]; positivity

end SpectralChen.ShapeBox
