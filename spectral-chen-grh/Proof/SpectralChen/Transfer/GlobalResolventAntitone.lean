import SpectralChen.Clocks.GlobalLaneView

/-! The last output of a head, or any marked table, can certify
antitonicity by a comparison of neighbouring lanes. -/
namespace SpectralChen.Lanes

def desc (n x : ℕ) := below (n-1) (x / B) x

def antiCheck (n : ℕ) (X : Pair) := X.check n && desc n X.u && desc n X.d

variable {n x i : ℕ} {X : Pair} {cap : ℝ}

theorem desc_spec (hx : Fits n x) (h : desc n x = true) (hi : i+1 < n) :
    lane x (i+1) ≤ lane x i := by
  have h₁ : Small (n-1) (x / B) := by
    intro j hj
    rw [←lane_succ]
    exact hx.small _ (by omega)
  have h₂ : Small (n-1) x := fun j hj => hx.small j (by omega)
  rw [lane_succ]
  exact below_spec h₁ h₂ h (by omega)

theorem anti_spec (hc : 0 ≤ cap) (h : antiCheck n X = true) :
    Antitone (view n cap X) := by
  simp only [antiCheck,Bool.and_eq_true] at h
  obtain ⟨⟨hx,hu⟩,hd⟩ := h
  have hs := Pair.check_spec hx
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i+1 < n
  · rw [view_at _ _ hi,view_at _ _ (by omega : i < n)]
    exact ⟨val_mono (desc_spec hs.1 hu hi),min_le_min le_rfl (val_mono (desc_spec hs.2 hd hi))⟩
  · have hv := view_valid n hc X i
    rw [view,ite_eq_right hi]
    exact ⟨hv.1,hv.2.1⟩

end SpectralChen.Lanes
#print axioms SpectralChen.Lanes.anti_spec
