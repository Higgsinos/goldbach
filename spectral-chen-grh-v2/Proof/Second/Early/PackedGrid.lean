import Second.Early.PackedBuild
import Second.Early.ProfileSound

/-! The two signs of the primitive support clock. Both opposite
coordinates are read from the old box for a singleton activation. -/
namespace Second.Early
open Second.Flow SpectralChen.Lanes
open scoped Classical

structure PackedGrid where
  up : Pack
  down : Pack

namespace PackedGrid

def read (g : PackedGrid) (b : Bool) (i : ℕ) : AffineNat :=
  (if b then g.down else g.up).read i
def fit (n : ℕ) (g : PackedGrid) : Prop := g.up.fit n ∧ g.down.fit n
def ok (n : ℕ) (g : PackedGrid) : Bool := g.up.ok n && g.down.ok n

theorem fit_of_ok {n : ℕ} {g : PackedGrid} (h : g.ok n = true) : g.fit n := by
  simp only [ok,Bool.and_eq_true] at h
  exact ⟨Pack.fit_of_ok h.1,Pack.fit_of_ok h.2⟩

def advance (n j m b : ℕ) (cap : AffineNat) (g : PackedGrid) : PackedGrid :=
  let capP := Pack.const n cap
  let u := Pack.move n m b g.up (g.down.slide j cap)
  let d := Pack.move n m b g.down (g.up.slide j cap)
  ⟨u,Pack.splice j capP (Pack.choose n d capP)⟩

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Valid (n : ℕ) (g : PackedGrid) (r : ι → ℝ) (H η c D : ℝ)
    (C : Finset ι → ℝ) (a : ι → ℝ) (k : ℕ) : Prop :=
  ∀ b i,i<n → AffineValid r H η c D C a k b i (g.read b i)

theorem advance_valid (n j m b : ℕ) (cap : AffineNat) (g : PackedGrid)
    (hg : g.fit n) (hm : m ≤ 2*S) (hb : b ≤ S)
    (hc0 : cap.c0 < lim) (hc1 : cap.c1 < lim)
    (r : ι → ℝ) (H η c D : ℝ) (C : Finset ι → ℝ)
    (a : ι → ℝ) (p : ι) {k : ℕ} {u δ : ℝ}
    (hk : 0 < k) (hr : 0 < r p) (hu : 0 < u) (hu' : u < 1)
    (hη : 0 ≤ η) (ha : ∀ q,0 ≤ a q) (hδ : 0 ≤ δ)
    (hshift : Real.log (r p+2) ≤ (j:ℝ)/k)
    (hα : δ*((r p)⁻¹/u) ≤ m/(priceScale:ℝ))
    (hatt : attenuation r p u ((j:ℝ)/k) ≤ b/(priceScale:ℝ))
    (hold : g.Valid n r H η c D C a k)
    (hcapOld : ∀ x β,0 < β → β ≤ 1 → SupportBound r H η c D x β (-1) C a (cap.eval β))
    (hcapNew : ∀ x β,0 < β → β ≤ 1 →
      SupportBound r H η c D x β (-1) C (Function.update a p (a p+δ)) (cap.eval β)) :
    (g.advance n j m b cap).Valid n r H η c D C (Function.update a p (a p+δ)) k := by
  have hb' : b ≤ priceScale := hb
  have hbpos : 0 < b/(priceScale:ℝ) :=
    (attenuation_pos r p hr hu.le (d := (j:ℝ)/k)).trans_le hatt
  have hble : b/(priceScale:ℝ) ≤ 1 := (div_le_one priceScale_real_pos).2 (by exact_mod_cast hb')
  have hcapfit := Pack.const_fit (n:=n) hc0 hc1
  have hc0B := hc0.trans lB
  have hc1B := hc1.trans lB
  have hcapread (i : ℕ) (hi : i<n) := Pack.const_read (n:=n) (a:=cap) hi hc0B hc1B
  have hu'fit := Pack.slide_fit (j:=j) hg.2 hc0 hc1
  have hd'fit := Pack.slide_fit (j:=j) hg.1 hc0 hc1
  have hmoved (s : Bool) (i : ℕ) (hi : i<n) (β : ℝ) (hβ : 0<β) (hβ' : β≤1)
      (hopp : SupportBound r H η c D ((i:ℝ)/k-(j:ℝ)/k) (β*(b/(priceScale:ℝ)))
        (-signValue s) C a ((if i<j then cap else g.read (!s) (i-j)).eval (β*(b/(priceScale:ℝ))))) :
      SupportBound r H η c D ((i:ℝ)/k) β (signValue s) C (Function.update a p (a p+δ))
        ((Pack.roundedMove (g.read s i) (if i<j then cap else g.read (!s) (i-j)) m b).eval β) := by
    have h := affine_single_move_support r H η c D _ β (signValue s) C a p _ _ m b
      hr hu hu' hη hβ ha hδ hshift hα hatt (hold s i hi β hβ hβ') hopp
    intro T hT R a' ha'
    exact (h T hT R a' ha').trans (Pack.roundedMove_eval _ _ _ _ hβ.le)
  have hread (s : Bool) (i : ℕ) (hi : i<n) (hij : j ≤ i) (β : ℝ) (hβ : 0<β) (hβ' : β≤1) :
      SupportBound r H η c D ((i:ℝ)/k) β (signValue s) C (Function.update a p (a p+δ))
        ((Pack.roundedMove (g.read s i) (g.read (!s) (i-j)) m b).eval β) := by
    have hh : (i:ℝ)/k-(j:ℝ)/k = ((i-j:ℕ):ℝ)/k := by rw [Nat.cast_sub hij]; ring
    have hβb := mul_pos hβ hbpos
    have hβb' := mul_le_one₀ hβ' hbpos.le hble
    have h := hmoved s i hi β hβ hβ'
    simp only [not_lt.mpr hij,ite_false] at h
    apply h
    rw [hh,← signValue_flip]
    exact hold (!s) (i-j) (by omega) _ hβb hβb'
  intro s i hi β hβ hβ'
  cases s
  · change SupportBound r H η c D ((i:ℝ)/k) β (signValue false) C _ _
    have hmove := hmoved false i hi β hβ hβ'
    unfold advance read at *
    simp only [Bool.false_eq_true,ite_false,Bool.not_false] at *
    rw [Pack.move_read hg.1 hu'fit hm hb hi,Pack.slide_read _ hc0B hc1B]
    by_cases hh : i<j
    · simp only [hh,ite_true] at hmove ⊢
      apply hmove
      exact hcapOld _ _ (mul_pos hβ hbpos) (mul_le_one₀ hβ' hbpos.le hble)
    · rw [ite_eq_right hh]
      exact hread false i hi (Nat.le_of_not_gt hh) β hβ hβ'
  · unfold advance read
    simp only [ite_true]
    rw [Pack.splice_read]
    by_cases hh : j ≤ i
    · rw [if_pos hh,Pack.choose_read (Pack.move_wide hg.2 hd'fit hm hb) (Pack.fit_wide hcapfit) hi,
        hcapread i hi,Pack.move_read hg.2 hd'fit hm hb hi,Pack.slide_read _ hc0B hc1B,if_neg (not_lt.mpr hh)]
      split
      · exact hcapNew _ _ hβ hβ'
      · exact hread true i hi hh β hβ hβ'
    · rw [if_neg hh,hcapread i hi]
      exact hcapNew _ _ hβ hβ'

end
end PackedGrid
end Second.Early


