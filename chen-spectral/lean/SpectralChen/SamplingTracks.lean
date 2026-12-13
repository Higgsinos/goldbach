import SpectralChen.SamplingSections

/-!
# Continuity along finite lists of fixed length

Freezing a first coordinate preserves the bounds for a shorter list.
For the second coordinate one first interchanges it with the frozen
coordinate. No assertion about the value at a singleton is needed in
this induction.
-/

noncomputable section
namespace SpectralChen.Sampling
open Filter ShapeBox
open scoped Topology

inductive Tracks : (ℕ → List ℝ) → List ℝ → Prop
  | nil : Tracks (fun _ => []) []
  | cons {x : ℕ → ℝ} {y : ℝ} {l : ℕ → List ℝ} {k : List ℝ}
      (hx : Tendsto x atTop (𝓝 y)) (hl : Tracks l k) :
      Tracks (fun N => x N :: l N) (y::k)

namespace Tracks

variable {l : ℕ → List ℝ} {k : List ℝ}

theorem length (h : Tracks l k) (N : ℕ) : (l N).length = k.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem sum (h : Tracks l k) :
    Tendsto (fun N => (l N).sum) atTop (𝓝 k.sum) := by
  induction h with
  | nil => exact tendsto_const_nhds
  | cons hx _ ih => exact hx.add ih

theorem good (h : Tracks l k) {a : ℝ} (ha : a ∉ k) :
    ∀ᶠ N in atTop, (∀ x ∈ l N, a ≤ x) ↔ (∀ x ∈ k, a ≤ x) := by
  induction h with
  | nil => exact Eventually.of_forall fun _ => Iff.rfl
  | @cons x y l k hx _ ih =>
    simp only [List.mem_cons,not_or] at ha
    have he : ∀ᶠ N in atTop, a ≤ x N ↔ a ≤ y := by
      rcases lt_or_gt_of_ne ha.1 with ht|ht
      · filter_upwards [hx.eventually (lt_mem_nhds ht)] with N hN
        exact iff_of_true hN.le ht.le
      · filter_upwards [hx.eventually (gt_mem_nhds ht)] with N hN
        exact iff_of_false hN.not_ge ht.not_ge
    filter_upwards [he,ih ha.2] with N h₁ h₂
    simp only [List.forall_mem_cons,h₁,h₂]

private theorem test_control (h : Tracks l k) {F : Form} {C : ℝ}
    (hc : Control F k.length C) (hf : ∀ {l r : List ℝ}, l.Perm r → F l = F r)
    (hpos : ∀ N, ∀ x ∈ l N, 0 ≤ x) :
    Tendsto (fun N => F (l N)) atTop (𝓝 (F k)) := by
  induction h generalizing F with
  | nil => exact tendsto_const_nhds
  | @cons x y l k hx hl ih =>
    have hx₀ (N) := hpos N _ List.mem_cons_self
    have hy : 0 ≤ y := ge_of_tendsto hx (Eventually.of_forall hx₀)
    have hl₀ (N) : ∀ t ∈ l N, 0 ≤ t :=
      fun _ ht => hpos N _ (List.mem_cons_of_mem _ ht)
    have hs : Control (fun r => F (y::r)) k.length C := by
      refine ⟨hc.pos,fun r hr hp => ?_,fun r hr hp u v hu hv => ?_⟩
      · exact hc.size _ (Nat.succ_le_succ hr) (List.forall_mem_cons.mpr ⟨hy,hp⟩)
      rw [hf (List.Perm.swap u y r),hf (List.Perm.swap v y r)]
      exact hc.change (y::r) (Nat.succ_lt_succ hr) (List.forall_mem_cons.mpr ⟨hy,hp⟩) _ _ hu hv
    have ht := ih hs (fun he => hf (he.cons _)) hl₀
    have hd : Tendsto (fun N => C * |x N - y|) atTop (𝓝 0) := by
      simpa using ((hx.sub (tendsto_const_nhds (x:=y))).abs.const_mul C)
    have he : Tendsto (fun N => F (x N :: l N) - F (y :: l N)) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ hd
      intro N
      rw [Real.norm_eq_abs]
      exact hc.change _ (by rw [hl.length,List.length_cons]; omega) (hl₀ N)
        _ _ (hx₀ N) hy
    simpa only [sub_add_cancel,zero_add] using he.add ht

theorem test (h : Tracks l k) {F : ShapeBox.Form} (hf : ShapeBox.Stable F)
    (hpos : ∀ N, ∀ x ∈ l N, 0 ≤ x) :
    Tendsto (fun N => F (l N)) atTop (𝓝 (F k)) := by
  obtain ⟨C,hc⟩ := hf.bound k.length
  exact h.test_control hc hf.perm hpos

end Tracks
end SpectralChen.Sampling
