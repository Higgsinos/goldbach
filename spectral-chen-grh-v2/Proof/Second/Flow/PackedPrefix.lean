import Second.Flow.PackedBlockSound

namespace Second.Flow.Compact.BlockGrid

open Second.Early SpectralChen.Lanes
open scoped Classical

def zeroPair : AffineNat := ⟨0,0⟩

def prefixStepPack (n j : ℕ) (p : Pack) : Pack :=
  Pack.splice j p (Pack.choose n p (p.slide j zeroPair))

def prefixStep (n j : ℕ) (g : BlockGrid) : BlockGrid :=
  ⟨prefixStepPack n j g.up,prefixStepPack n j g.down⟩

lemma prefixStepPack_choice {n j : ℕ} {p : Pack} (hp : p.fit n) {i : ℕ} (hi : i < n) :
    (prefixStepPack n j p).read i=p.read i ∨
      (j ≤ i ∧ (prefixStepPack n j p).read i=p.read (i-j)) := by
  unfold prefixStepPack
  rw [Pack.splice_read]
  by_cases hij : j ≤ i
  · rw [if_pos hij,Pack.choose_read (Pack.fit_wide hp)
      (Pack.fit_wide (Pack.slide_fit hp (by decide : zeroPair.c0 < lim) (by decide : zeroPair.c1 < lim))) hi,
      Pack.slide_read _ (by decide : zeroPair.c0 < B) (by decide : zeroPair.c1 < B),if_neg (not_lt.mpr hij)]
    split
    · exact Or.inr ⟨hij,rfl⟩
    · exact Or.inl rfl
  · simp [hij]

lemma prefixStepPack_fit {n j : ℕ} {p : Pack} (hp : p.fit n) :
    (prefixStepPack n j p).fit n := by
  constructor <;> intro i hi
  · obtain h|⟨_,h⟩ := prefixStepPack_choice hp hi
    · change ((prefixStepPack n j p).read i).c0 < lim
      rw [h]; exact hp.1 i hi
    · change ((prefixStepPack n j p).read i).c0 < lim
      rw [h]; exact hp.1 (i-j) (by omega)
  · obtain h|⟨_,h⟩ := prefixStepPack_choice hp hi
    · change ((prefixStepPack n j p).read i).c1 < lim
      rw [h]; exact hp.2 i hi
    · change ((prefixStepPack n j p).read i).c1 < lim
      rw [h]; exact hp.2 (i-j) (by omega)

lemma prefixStep_fit {n j : ℕ} {g : BlockGrid} (hg : g.fit n) : (prefixStep n j g).fit n :=
  ⟨prefixStepPack_fit hg.1,prefixStepPack_fit hg.2⟩

def prefixSteps (n : ℕ) (g : BlockGrid) : ℕ → BlockGrid
  | 0 => g
  | t+1 => prefixStep n (2^t) (prefixSteps n g t)

def lowerEnvelope (n : ℕ) (g : BlockGrid) : BlockGrid := prefixSteps n g (Nat.log2 n+1)

lemma prefixSteps_fit {n : ℕ} {g : BlockGrid} (hg : g.fit n) (t : ℕ) :
    (prefixSteps n g t).fit n := by
  induction t with
  | zero => exact hg
  | succ t ih => exact prefixStep_fit ih

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma prefixStep_valid {n j : ℕ} {g : BlockGrid} (hg : g.fit n) (r : ι→ℝ)
    (H η c D : ℝ) (C : Finset ι→ℝ) (a : ι→ℝ) {k : ℕ} (hk : 0 < k) (hη : 0 ≤ η)
    (h : g.Valid n r H η c D C a k) :
    (prefixStep n j g).Valid n r H η c D C a k := by
  intro b i hi
  have hside : (if b then g.down else g.up).fit n := by cases b <;> simp [hg.1,hg.2]
  have hread : (prefixStep n j g).read b i =
      (prefixStepPack n j (if b then g.down else g.up)).read i := by cases b <;> rfl
  rw [hread]
  rcases prefixStepPack_choice (j:=j) hside hi with h'|⟨hj,h'⟩
  · rw [h']; exact h b i hi
  · rw [h']
    exact affine_height_mono r H η c D C a hk (Nat.sub_le _ _) hη b _ (h b (i-j) (by omega))

lemma prefixSteps_valid {n : ℕ} {g : BlockGrid} (hg : g.fit n) (r : ι→ℝ)
    (H η c D : ℝ) (C : Finset ι→ℝ) (a : ι→ℝ) {k : ℕ} (hk : 0 < k) (hη : 0 ≤ η)
    (h : g.Valid n r H η c D C a k) (t : ℕ) :
    (prefixSteps n g t).Valid n r H η c D C a k := by
  induction t with
  | zero => exact h
  | succ t ih => exact prefixStep_valid (prefixSteps_fit hg t) r H η c D C a hk hη ih

lemma prefix_valid {n : ℕ} {g : BlockGrid} (hg : g.fit n) (r : ι→ℝ)
    (H η c D : ℝ) (C : Finset ι→ℝ) (a : ι→ℝ) {k : ℕ} (hk : 0 < k) (hη : 0 ≤ η)
    (h : g.Valid n r H η c D C a k) :
    (lowerEnvelope n g).Valid n r H η c D C a k :=
  prefixSteps_valid hg r H η c D C a hk hη h _

end
end Second.Flow.Compact.BlockGrid
