import SpectralChen.Prime.GlobalMiddleCredit
import Chen.Estimates.Middle.ReciprocalSmallShiftLow

/-! Charge the exact square marks at two different modulus budgets.
The second interval begins at the first cutoff, and the last tail begins
at the second. All three intervals include their upper endpoint. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset Corrections SignedReflection.Targets
variable {N : ℕ} {t u b Z Y X U V₀ W A D : ℝ}

theorem initial_lower (g : GRH) {i : ℕ} (hi : 156 ≤ i) (he : t = (i:ℝ)/32) :
    Initial t 0.021 := by
  by_cases h : i < 316
  · rw [he]
    exact fun _ hx => SignedReflection.Reciprocal.Small.shifted_low g hi h hx
  have hi' : (316:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt h)
  have ht : 9.875 ≤ t := by linarith
  exact fun _ hv s hs => (initial_high g ht _ hv s hs).trans (by linarith)

theorem early_price (g : GRH) {i : ℕ} (hi : 156 ≤ i) (he : Z = (i:ℝ)/32)
    (hb : Z ≤ b) : SquareTail (b:=b) Z (0.23*exp (-Z)) := by
  have hh : (156:ℝ) ≤ i := by exact_mod_cast hi
  have hz : 4.875 ≤ Z := by linarith
  intro s hs
  apply ((initial_lower g hi he).square (by linarith) hb s hs).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4.875) hz]) (exp_pos _).le

theorem second_price (g : GRH) {i : ℕ} (hi : 232 ≤ i) (he : t = (i:ℝ)/32)
    (hb : t ≤ b) : SquareTail (b:=b) t (0.16*exp (-t)) := by
  have hh : (232:ℝ) ≤ i := by exact_mod_cast hi
  have hz : 7.25 ≤ t := by linarith
  intro s hs
  apply ((initial_lower g (show 156 ≤ i by omega) he).square (by linarith) hb s hs).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7.25) hz]) (exp_pos _).le

theorem slice (hN : 4 ≤ N) (hb : log N ≤ b) (ht : SquareTail (b:=b) t A)
    (hU : 0 ≤ U) {F : Finset ℕ} (hf : F ⊆ outer N (exp t))
    (hs : ∀ q ∈ F, starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+U) / (q^2 : ℕ).totient) :
    (∑ q ∈ F, starred N (exp Z) (q^2)) ≤ B .first N (exp Z) * (1+U) * A := by
  have hpr : (N:ℝ) ≤ exp b :=
    (log_le_iff_le_exp (by exact_mod_cast (show 0 < N by omega))).mp hb
  have hu := ht F (fun q hq => by
    obtain ⟨hh,hp,hl⟩ := mem_filter.mp (hf hq)
    exact ⟨hp,hl,(Nat.cast_le.mpr (mem_range.mp hh).le).trans hpr⟩)
  have hpos := B_pos hN .first (exp Z)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [←inverse_totient (mem_filter.mp (hf hq)).2.1,← div_eq_mul_one_div]
  exact hs q hq

theorem two_slices (hN : 4 ≤ N) (hb : log N ≤ b) (htu : t ≤ u)
    (hz : SquareTail (b:=b) Z A) (ht : SquareTail (b:=b) t D)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (h1 : ∀ q ∈ activeBand N (exp Z) (exp t),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+U) / (q^2 : ℕ).totient)
    (h2 : ∀ q ∈ activeBand N (exp Z) (exp u),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+W) / (q^2 : ℕ).totient) :
    ∑ q ∈ band N (exp Z) (exp u), S .first N (exp Z) (q^2) ≤
      B .first N (exp Z) * ((1+U)*A + (1+W)*D) + (exp u+1)*((exp Z+1)*(log N/4)) := by
  apply (marked_squares N (exp_pos _).le (exp_pos _).le).trans
  apply add_le_add _ le_rfl
  let F := activeBand N (exp Z) (exp u)
  have he : F.filter (fun q : ℕ => (q:ℝ) ≤ exp t) = activeBand N (exp Z) (exp t) := by
    ext p
    simp only [F,activeBand,SpectralChen.Intervals.Rows.band,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.trans (exp_le_exp.mpr htu)⟩,h.2⟩,h.1.2⟩⟩
  rw [←sum_filter_add_sum_filter_not F (fun q : ℕ => (q:ℝ) ≤ exp t),he,
    mul_add,←mul_assoc,←mul_assoc]
  apply add_le_add
  · exact slice hN hb hz hU (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) h1
  refine slice hN hb ht hW ?_ (fun q h => h2 q (mem_filter.mp h).1)
  intro q hq
  obtain ⟨hq,hh⟩ := mem_filter.mp hq
  obtain ⟨h,hp,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1
  exact mem_filter.mpr ⟨h,hp,not_le.mp hh⟩

theorem Shape.lower_book (h : Shape N Z Y) (g : GRH) {i j : ℕ}
    (hi : 156 ≤ i) (he : Z = (i:ℝ)/32) (hj : 232 ≤ j) (hp : t = (j:ℝ)/32)
    (hb : log N ≤ b) (hv : 0 < V₀) (hv' : V₀ ≤ V N (exp Z))
    (hz : Z ≤ t) (htu : t ≤ u) (hu : 11 ≤ u) (hy : u ≤ Y) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (h0 : (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) +
      B .first N (exp Z) * rebate N Z Y ≤ B .first N (exp Z) * X)
    (h1 : ∀ q ∈ activeBand N (exp Z) (exp t),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+U) / (q^2 : ℕ).totient)
    (h2 : ∀ q ∈ activeBand N (exp Z) (exp u),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+W) / (q^2 : ℕ).totient) :
    SpectralChen.Intervals.Rows.debit .first N (exp Z) (exp Y) +
      B .first N (exp Z) * (rebate N Z Y / 2) ≤
      B .first N (exp Z) * (X/2 + (1+U)*(0.23*exp (-Z)) + (1+W)*(0.16*exp (-t)) +
        1.5*b/V₀*(0.1*exp (-u)) + 0.0000001) := by
  have hub : u ≤ b := by linarith only [h.sum,h.zmin,h.low,hb,hy]
  have htb := htu.trans hub
  have hvu := exp_le_exp.mpr hy
  have hs := split_debit N (exp_le_exp.mpr ((hz.trans htu).trans hy))
    (exp_le_exp.mpr (hz.trans htu))
  have hm := marked_total N (exp_pos Z).le (exp_pos Y).le
  have hsmall := two_slices h.hn hb htu (early_price g hi he (hz.trans htb))
    (second_price g hj hp htb) hU hW h1 h2
  have ht : SquareTail (b:=b) u (0.1*exp (-u)) := outer_charge g hu hub
  have hlarge := outside h.hn hb ht (by positivity) hv hv'
  have hc := h.sizes.2.2.2.2
  have hcard := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)
  have hcard' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (add_le_add hvu (le_refl 1))
      (by positivity : 0 ≤ exp Z + 1)).trans hc) (log_natCast_nonneg N)
  linarith only [hs,hm,hsmall,hlarge,hcard,hcard',h.endpoint,h0,
    B_pos h.hn .first (exp Z)]

end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.Shape.lower_book
