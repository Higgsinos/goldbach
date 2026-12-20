import SpectralChen.Transfer.GlobalResolventFinite

/-! Products of single-prime updates and the directed exponential
update for a bin. The proof handles an arbitrary split of every mass. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedStep Real

def block (cap x : ℝ) (j : ℕ) (P Q : Bounds) : Bounds := fun k =>
  if j ≤ k then
    (bump x (P k).1 (Q (k-j)).2, min cap (bump x (P k).2 (Q (k-j)).1))
  else (bump x (P k).1 cap,cap)

variable {cap x y M : ℝ} {P Q S : Bounds} {j : ℕ} {L : List ℝ}

private theorem bump_le {a b c d : ℝ} (hx : 0 ≤ x) (hac : a ≤ c) (hbd : b ≤ d) :
    bump x a b ≤ bump x c d :=
  add_le_add hac (mul_le_mul_of_nonneg_left (add_le_add hac hbd) hx)

private theorem bump_add {a b c : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hc : c ≤ bump (exp y-1) a b) :
    bump x c b ≤ bump (exp (x+y)-1) a b := by
  have h := bump_le (b:=b) hx hc le_rfl
  have hmul := mul_le_mul_of_nonneg_right (add_one_le_exp x)
    (mul_nonneg (exp_pos y).le (add_nonneg ha hb))
  rw [exp_add]
  unfold bump at *
  linarith only [h,hmul]

private theorem block_mono (hp : Valid cap P) (hq : Valid cap Q) (hle : x ≤ y) :
    block cap x j P Q ≤ block cap y j P Q := by
  have hc : 0 ≤ cap := (hp 0).2.1.trans (hp 0).2.2
  intro k
  have h₁ := hp k
  have h₂ := hq (k-j)
  unfold block bump
  split
  · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (add_nonneg h₁.1 h₂.2.1)),
      min_le_min le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hle (add_nonneg h₁.2.1 h₂.1)))⟩
  · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (add_nonneg h₁.1 hc)),le_rfl⟩

theorem step_block (hp : Valid cap P) (hq : Valid cap Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : S ≤ block cap (exp y-1) j P Q)
    (hs' : S ≤ Q) :
    step cap x j S ≤ block cap (exp (x+y)-1) j P Q := by
  intro k
  have h := hs k
  have hu := hs' (k-j)
  have h₁ := hp k
  have h₂ := hq (k-j)
  unfold step block at *
  split
  · rename_i hle
    rw [ite_eq_left hle] at h
    exact ⟨(bump_le hx le_rfl hu.2).trans (bump_add hx h₁.1 h₂.2.1 hy h.1),
      min_le_min le_rfl ((bump_le hx le_rfl hu.1).trans
        (bump_add hx h₁.2.1 h₂.1 hy (h.2.trans (min_le_right _ _))))⟩
  · rename_i hlt
    rw [ite_eq_right hlt] at h
    exact ⟨bump_add hx h₁.1 (h₁.2.1.trans h₁.2.2) hy h.1,le_rfl⟩

theorem advance_block (hp : Valid cap P) (hq : Valid cap Q)
    (hL : ∀ x ∈ L, 0 ≤ x) (hM : L.sum ≤ M)
    (hb : block cap (exp M-1) j P Q ≤ Q) :
    advanceAll cap j L P ≤ block cap (exp L.sum-1) j P Q := by
  induction L with
  | nil =>
    intro k
    simp only [advanceAll,List.foldr_nil,List.sum_nil,exp_zero,sub_self,block,bump,
      zero_mul,add_zero]
    split
    · exact ⟨le_rfl,le_min (hp k).2.2 le_rfl⟩
    · exact ⟨le_rfl,(hp k).2.2⟩
  | cons x L ih =>
    have hx := hL x List.mem_cons_self
    have hy : ∀ y ∈ L, 0 ≤ y := fun y h => hL y (List.mem_cons_of_mem _ h)
    rw [List.sum_cons] at hM ⊢
    have ht : L.sum ≤ M := by linarith
    have h := ih hy ht
    exact step_block hp hq hx (List.sum_nonneg hy) h
      (h.trans ((block_mono hp hq (sub_le_sub (exp_le_exp.mpr ht) le_rfl)).trans hb))

theorem block_bound (hp : Valid cap P) (hq : Valid cap Q)
    (hL : ∀ x ∈ L, 0 ≤ x) (hM : L.sum ≤ M)
    (hb : block cap (exp M-1) j P Q ≤ Q) :
    advanceAll cap j L P ≤ Q :=
  (advance_block hp hq hL hM hb).trans ((block_mono hp hq
    (sub_le_sub (exp_le_exp.mpr hM) le_rfl)).trans hb)

theorem Covers.bin {D : Sample} {s t h : ℝ} {R J I B : List ℕ}
    (hc : Covers D s t h (J ++ B) I P) (hs : 0 < s)
    (hr : R = J ++ (B ++ I)) (ho : ∀ a ∈ R, 3 ≤ a)
    (hc₀ : Cap D s cap R) (hp : Valid cap P) (hq : Valid cap Q)
    (hj : ∀ p ∈ B, log p ≤ j*h) (hM : (B.map mass).sum ≤ M)
    (hb : block cap (exp M-1) j P Q ≤ Q) :
    Covers D s t h J (B ++ I) Q := by
  apply (hc.many hs hr ho hc₀ hp hj).mono
  apply block_bound hp hq _ hM hb
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact mass_nonneg (ho p (by simp [hr,hp]))

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Covers.bin
