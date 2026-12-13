import SpectralChen.ShapeBoxTail

/-!
# Uniform boxes imply the progression estimate for stable compact tests

The single choice of a primitive character is used for the prime
term and every short interval. No exceptional amplitude is selected
after an interval or a modulus is fixed.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes LargeSieve Finset Real Filter
open scoped Classical Topology

variable {N Q i L : ℕ} {Z W C : ℝ} {F : Form}

def allowance (i : ℕ) (C : ℝ) (F : Form) :=
  |F [1]| + 1 + 3*(C+budget i C)

theorem allowance_pos (hf : Control F (i+1) C) : 0 < allowance i C F := by
  have hn := zero_le_one.trans hf.pos
  have := hn.trans (budget_ge i hf.pos)
  unfold allowance
  positivity

theorem box_sum (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hf : Stable F) (hc : Control F (i+1) C) (S : Star N Q)
    (he : ∀ f, IsBox N (δ i) (budget i C) f → weightedError S f 2 ≤ (N:ℝ) / Z^5) :
    weightedError S (sample i F N) 2 ≤ allowance i C F * N / Z := by
  let L := ⌊Z^3⌋₊ + 1
  have hz := h.zpos
  have hl : Z^3 ≤ (L:ℝ) := by
    rw [show L = _ + 1 from rfl,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hl' : ((L+1:ℕ):ℝ) ≤ Z^4 := by
    simp only [L,Nat.cast_add,Nat.cast_one]
    have hb : 1 ≤ Z^3 := one_le_pow₀ h.zone
    have ha := mul_le_mul_of_nonneg_left h.hz (pow_pos hz 3).le
    linarith only [Nat.floor_le (pow_pos hz 3).le,hb,ha]
  have h₁ : weightedError S (total i N L F) 2 ≤ (N:ℝ) / Z := by
    refine (weighted_family S _ (range (L+1)) (fun k => piece i N L k F)
      (fun m hm => total_eq i L F (by omega) hm) 2).trans ?_
    refine (sum_le_sum fun k _ => he _ (piece_shape (by omega) hc k L)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    refine (mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (N:ℝ)/Z^5)).trans_eq ?_
    field_simp
  have h₂ := he _ (prime_box hN i (hc.pos.trans (budget_ge _ hc.pos)))
  have h₃ := h₂.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hz
    (le_self_pow₀ h.zone (by decide : (5:ℕ) ≠ 0)))
  have h₄ := remainder_bound hN h hr hl hf hc S
  have h₅ := weighted_add S (fun m => F [1] * single 0 N m) (total i N L F)
  rw [weighted_smul] at h₅
  have h₆ := h₅.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)) h₁)
  have h₇ := weighted_add S (approximation i N L F) (remainder i N L F)
  have hid : (fun m => approximation i N L F m + remainder i N L F m) = sample i F N := by
    funext m
    rw [remainder,add_sub_cancel]
  rw [hid] at h₇
  exact h₇.trans ((add_le_add h₆ h₄).trans_eq (by unfold allowance; ring))

theorem estimate (h : Uniform) (i : ℕ) (hf : Stable F) {c : ℝ}
    (hm : ∀ᶠ N in evenInfinity, size N (sample i F N) ≤ c * volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ c) ∧
      Tendsto (normError (error (sample i F) r E)) evenInfinity (𝓝 0) := by
  obtain ⟨b,hb⟩ := hf.bound (i+1)
  obtain ⟨D,S,ht,he⟩ := h 50 2 (δ i) (budget i b) (δ_pos i) (hb.pos.trans (budget_ge _ hb.pos))
  have hi : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left
  refine ⟨fun N => (S N).r,fun N => amplitude (S N) (sample i F N),ht.mono_left hi,?_,?_⟩
  · filter_upwards [hm,eventually_even_ge 2] with N hN hn
    exact amplitude_bound _ _ hn hN
  have hl := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left hi
  have hpow := (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp hl
  apply bounded_zero ((tendsto_const_nhds (x:=2 * allowance i b F)).div_atTop hpow)
  filter_upwards [he.filter_mono hi,(frame_eventually (δ_pos i) 10 (by decide)).filter_mono hi,
    eventually_even_ge 1024] with N hN hh hn
  have hs := box_sum hn hh (frame_square i hh) hf hb (S N)
    (by rw [← pow_mul]; exact hN)
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast (show 1 < N by omega))
  have hu : (N:ℝ)/(2*log N^2) ≤ H N :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (singularSeries_lower N)) (by positivity)
  change |weightedError (S N) (sample i F N) 2 / H N| ≤ 2 * allowance i b F / log N^8
  have hv := H_pos (show 2 ≤ N by omega)
  rw [abs_of_nonneg (by unfold weightedError; positivity)]
  refine (div_le_div₀ (by have := allowance_pos hb; positivity) hs (by positivity) hu).trans_eq ?_
  field_simp

end SpectralChen.ShapeBox
