import Second.Flow.PackedPrefix
import Mathlib.Data.Nat.Log

namespace Second.Flow.Compact.BlockGrid

open Second.Early SpectralChen.Lanes

lemma prefixStepPack_le_self {n j : ℕ} {p : Pack} (hp : p.fit n) {i : ℕ} (hi : i < n) :
    ((prefixStepPack n j p).read i).total ≤ (p.read i).total := by
  unfold prefixStepPack
  rw [Pack.splice_read]
  by_cases h : j ≤ i
  · rw [if_pos h,Pack.choose_read (Pack.fit_wide hp)
      (Pack.fit_wide (Pack.slide_fit hp (by decide : zeroPair.c0 < lim) (by decide : zeroPair.c1 < lim))) hi]
    split <;> simp_all
  · simp [h]

lemma prefixStepPack_le_shift {n j : ℕ} {p : Pack} (hp : p.fit n) {i : ℕ} (hi : i < n) (hj : j ≤ i) :
    ((prefixStepPack n j p).read i).total ≤ (p.read (i-j)).total := by
  unfold prefixStepPack
  rw [Pack.splice_read,if_pos hj,Pack.choose_read (Pack.fit_wide hp)
      (Pack.fit_wide (Pack.slide_fit hp (by decide : zeroPair.c0 < lim) (by decide : zeroPair.c1 < lim))) hi,
      Pack.slide_read _ (by decide : zeroPair.c0 < B) (by decide : zeroPair.c1 < B),if_neg (not_lt.mpr hj)]
  split
  · rfl
  · omega

lemma prefixStep_le_self {n j : ℕ} {g : BlockGrid} (hg : g.fit n) (b : Bool) {i : ℕ} (hi : i < n) :
    ((prefixStep n j g).read b i).total ≤ (g.read b i).total := by
  cases b
  · exact prefixStepPack_le_self hg.1 hi
  · exact prefixStepPack_le_self hg.2 hi

lemma prefixStep_le_shift {n j : ℕ} {g : BlockGrid} (hg : g.fit n) (b : Bool) {i : ℕ} (hi : i < n) (hj : j ≤ i) :
    ((prefixStep n j g).read b i).total ≤ (g.read b (i-j)).total := by
  cases b
  · exact prefixStepPack_le_shift hg.1 hi hj
  · exact prefixStepPack_le_shift hg.2 hi hj

lemma prefixStep_exists {n j : ℕ} {g : BlockGrid} (hg : g.fit n) (b : Bool) {i : ℕ} (hi : i < n) :
    ∃ z ≤ i, (prefixStep n j g).read b i=g.read b z := by
  have hh : (if b then g.down else g.up).fit n := by cases b <;> simp [hg.1,hg.2]
  have he : (prefixStep n j g).read b i=(prefixStepPack n j (if b then g.down else g.up)).read i := by cases b <;> rfl
  rw [he]
  rcases prefixStepPack_choice (j:=j) hh hi with h|⟨hj,h⟩
  · exact ⟨i,le_rfl,h⟩
  · exact ⟨i-j,Nat.sub_le _ _,h⟩

lemma prefixSteps_exists {n : ℕ} {g : BlockGrid} (hg : g.fit n) (t : ℕ) (b : Bool) {i : ℕ} (hi : i < n) :
    ∃ z ≤ i,(prefixSteps n g t).read b i=g.read b z := by
  induction t generalizing i with
  | zero => exact ⟨i,le_rfl,rfl⟩
  | succ t ih =>
    obtain ⟨j,hj,he⟩ := prefixStep_exists (j:=2^t) (prefixSteps_fit hg t) b hi
    obtain ⟨z,hz,he'⟩ := ih (hj.trans_lt hi)
    exact ⟨z,hz.trans hj,he.trans he'⟩

lemma prefixSteps_major {n : ℕ} {g : BlockGrid} (hg : g.fit n) (t : ℕ) (b : Bool)
    {i z : ℕ} (hi : i < n) (hz : z ≤ i) (ht : i-z < 2^t) :
    ((prefixSteps n g t).read b i).total ≤ (g.read b z).total := by
  induction t generalizing i z with
  | zero =>
    simp at ht
    have he : i=z := by omega
    subst z
    rfl
  | succ t ih =>
    have hfit := prefixSteps_fit hg t
    by_cases hd : i-z < 2^t
    · exact (prefixStep_le_self (j:=2^t) hfit b hi).trans (ih hi hz hd)
    · have hge : 2^t ≤ i := by omega
      have hz' : z ≤ i-2^t := by omega
      have hi' : i-2^t < n := by omega
      rw [pow_succ] at ht
      have ht' : i-2^t-z < 2^t := by omega
      exact (prefixStep_le_shift (j:=2^t) hfit b hi hge).trans (ih hi' hz' ht')

lemma lowerEnvelope_antitone {n : ℕ} {g : BlockGrid} (hg : g.fit n) (b : Bool)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    ((lowerEnvelope n g).read b j).total ≤ ((lowerEnvelope n g).read b i).total := by
  have hi := hij.trans_lt hj
  obtain ⟨z,hz,he⟩ := prefixSteps_exists hg (Nat.log2 n+1) b hi
  unfold lowerEnvelope
  rw [he]
  have hn : n < 2^(Nat.log2 n+1) := (Nat.log2_lt (show n≠0 by omega)).mp (Nat.lt_succ_self _)
  exact prefixSteps_major hg _ b hj (hz.trans hij) (by omega)

end Second.Flow.Compact.BlockGrid
