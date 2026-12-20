import Second.Early.PackedGrid

/-! The running minimum of integer prices via doubling offsets.
Replacing a price by an earlier height preserves the whole budget box. -/
set_option maxRecDepth 32768
namespace Second.Early
open SpectralChen.Lanes Second.Flow

def envelopeStep (n j x : ℕ) : ℕ := meet n x (slide j (2*lim) x)
def envelopeLoop (n : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => envelopeStep n (2^k) (envelopeLoop n k x)

def PackedGrid.envelope (n : ℕ) (g : PackedGrid) (b : Bool) : ℕ :=
  envelopeLoop n (n.log2+1) (if b then g.down.total else g.up.total)

theorem envelopeStep_spec {n j x : ℕ} (hx : ∀ i<n,lane x i<2*lim) {i : ℕ} (hi : i<n) :
    lane (envelopeStep n j x) i =
      if j ≤ i then min (lane x i) (lane x (i-j)) else lane x i := by
  have hl : 2*lim < guard := by decide
  have hB : 2*lim < B := hl.trans guard_lt
  have hxs : Small n x := fun k hk => (hx k hk).trans hl
  have hys : Small n (slide j (2*lim) x) := by
    intro k hk
    rw [lane_slide hB]
    split
    · exact (hx _ (by omega)).trans hl
    · exact hl
  unfold envelopeStep
  rw [lane_meet hxs hys hi,lane_slide hB]
  split
  · rfl
  · exact min_eq_left (hx i hi).le

theorem envelopeLoop_witness {n x : ℕ} (hx : ∀ i<n,lane x i<2*lim) (k i : ℕ) (hi : i<n) :
    ∃ a ≤ i,lane (envelopeLoop n k x) i = lane x a := by
  induction k generalizing i with
  | zero => exact ⟨i,le_rfl,rfl⟩
  | succ k ih =>
    have hh : ∀ a<n,lane (envelopeLoop n k x) a<2*lim := by
      intro a ha
      obtain ⟨v,hv,he⟩ := ih a ha
      rw [he]
      exact hx v (hv.trans_lt ha)
    rw [envelopeLoop,envelopeStep_spec hh hi]
    by_cases h : 2^k ≤ i
    · rw [ite_eq_left h]
      by_cases hm : lane (envelopeLoop n k x) i ≤ lane (envelopeLoop n k x) (i-2^k)
      · rw [min_eq_left hm]
        exact ih i hi
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hm))]
        obtain ⟨a,ha,he⟩ := ih (i-2^k) ((Nat.sub_le _ _).trans_lt hi)
        exact ⟨a,ha.trans (Nat.sub_le _ _),he⟩
    · rw [ite_eq_right h]
      exact ih i hi

theorem PackedGrid.envelope_witness {n : ℕ} (g : PackedGrid) (hg : g.fit n) (b : Bool)
    {i : ℕ} (hi : i<n) :
    ∃ a ≤ i,lane (g.envelope n b) i = (g.read b a).total := by
  let p := if b then g.down else g.up
  have hp : p.fit n := by
    cases b
    · exact hg.1
    · exact hg.2
  have hsmall : ∀ j<n,lane p.total j<2*lim := by
    intro j hj
    rw [Pack.total_read (Pack.fit_wide hp) hj]
    have h0 := hp.1 j hj
    have h1 := hp.2 j hj
    change lane p.c₀ j+lane p.c₁ j<2*lim
    omega
  obtain ⟨a,ha,he⟩ := envelopeLoop_witness hsmall (n.log2+1) i hi
  refine ⟨a,ha,?_⟩
  unfold PackedGrid.envelope PackedGrid.read
  have htotal : (if b then g.down.total else g.up.total) = p.total := by cases b <;> rfl
  rw [htotal]
  rw [he,Pack.total_read (Pack.fit_wide hp) (ha.trans_lt hi)]

noncomputable section
open Finset

theorem AffineNat.eval_total_major (p : AffineNat) {β : ℝ} (hβ : β ≤ 1) :
    p.eval β ≤ p.total/(priceScale:ℝ) := by
  have h := mul_le_mul_of_nonneg_right hβ (show 0 ≤ (p.c1:ℝ)/priceScale by positivity)
  unfold AffineNat.eval AffineNat.total
  push_cast
  rw [add_div]
  linarith only [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem PackedGrid.envelope_support {n : ℕ} (g : PackedGrid) (hg : g.fit n)
    {r : ι → ℝ} {L η c D : ℝ} {C : Finset ι → ℝ} {a : ι → ℝ} {k : ℕ}
    (hk : 0<k) (hη : 0 ≤ η) (hv : g.Valid n r L η c D C a k) (b : Bool) {i : ℕ} (hi : i<n)
    {β : ℝ} (hβ : 0<β) (hβ' : β ≤ 1) :
    SupportBound r L η c D ((i:ℝ)/k) β (signValue b) C a (lane (g.envelope n b) i/(priceScale:ℝ)) := by
  obtain ⟨j,hj,he⟩ := g.envelope_witness hg b hi
  rw [he]
  have ht := affine_height_mono r L η c D C a hk hj hη b _ (hv b j (hj.trans_lt hi))
  intro T hT R a' ha'
  exact (ht β hβ hβ' T hT R a' ha').trans (AffineNat.eval_total_major _ hβ')

end
end Second.Early





