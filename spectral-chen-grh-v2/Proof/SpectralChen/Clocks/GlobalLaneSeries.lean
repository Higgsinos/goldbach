import SpectralChen.Clocks.GlobalLaneQuote

/-! Balanced generation of the two exponent tables. Only the verified
local comparisons, not the generating recursion, are needed. -/
namespace SpectralChen.Lanes

def series (r : Nat) : Nat → Nat → Nat × Nat
  | 0,a => (a, (a*r + (E-1)) >>> 60)
  | h+1,a =>
    let p := series r h a
    let q := series r h p.2
    (p.1 + (q.1 <<< (width * 2^h)),q.2)

def power (r n : Nat) := clip n (series r (Nat.log2 n + 1) E).1

def testPower (n r x : Nat) :=
  ok n x && decide (r ≤ E ∧ E ≤ lane x 0) &&
  below n x (fill n E) && below n (slide 1 0 (x*r)) (x*E)

variable {n r x : Nat}

theorem test_power_ok (h : testPower n r x = true) :
    E ≤ lane x 0 ∧ (∀ i < n, lane x i ≤ E) ∧
      ∀ i : Nat, i+1 < n → lane x i * r ≤ lane x (i+1) * E := by
  simp only [testPower,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hr,hl⟩,h₁⟩,h₂⟩ := h
  have hs := ok_spec hx
  have hm : ∀ i < n, lane x i ≤ E := by
    intro i hi
    have hh := below_spec hs.small (fits_fill n (by decide : E < lim)).small h₁ hi
    rwa [lane_fill hi (by decide : E < B)] at hh
  refine ⟨hl,hm,?_⟩
  have hg : ∀ j < n, lane x j * E < B := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (hm j hj)) (by decide)
  have hg' : ∀ j < n, lane x j * r < B := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (hm j hj) hr) (by decide)
  have hy : Small n (x*E) := by
    intro j hj
    rw [lane_mul hj hg]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (hm j hj)) (by decide)
  have hz : Small n (slide 1 0 (x*r)) := by
    intro j hj
    rw [lane_slide bp]
    split
    · have hlj : j-1 < n := by omega
      rw [lane_mul hlj hg']
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (hm _ hlj) hr) (by decide)
    · decide
  intro i hi
  have hh := below_spec hz hy h₂ hi
  rw [lane_slide_high (by omega : 1 ≤ i+1) bp,Nat.add_sub_cancel,lane_mul hi hg,
      lane_mul (by omega : i < n) hg'] at hh
  exact hh

end SpectralChen.Lanes
