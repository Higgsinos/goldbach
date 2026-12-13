import SpectralChen.DispersionScale

/-!
# High conductors for a fixed complementary divisor
-/

noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical

def shortSet (b : Band) (N : ℕ) (Z : ℝ) := (b.mods N).filter fun d : ℕ => (d:ℝ) < Z^80
def longSet (b : Band) (N : ℕ) (Z : ℝ) := (b.mods N).filter fun d : ℕ => ¬(d:ℝ) < Z^80

def cutLeft (b : Band) (N h d : ℕ) : ℂ := if d.Coprime h then b.cf N d else 0
def cutRight (N h u : ℕ) : ℂ := if u.Coprime (N*h) then 1 else 0
def primitiveBand (b : Band) (N h : ℕ) (S : Finset ℕ) : Spectrum :=
  productWindow S (cutLeft b N h) (cutRight N h) (lo N) (hi N)

variable {b : Band} {N h : ℕ} {Z : ℝ}

theorem short_sub (b : Band) (N : ℕ) (Z : ℝ) : shortSet b N Z ⊆ b.mods N :=
  filter_subset _ _
theorem long_sub (b : Band) (N : ℕ) (Z : ℝ) : longSet b N Z ⊆ b.mods N :=
  filter_subset _ _

theorem cutLeft_bound (p : Prepared b N Z) (h : ℕ) {d : ℕ} (hd : d ∈ b.mods N) :
    ‖cutLeft b N h d‖ ≤ Z := by
  unfold cutLeft
  split
  · simpa using p.hA d hd
  · simpa using p.pos.le

theorem cutRight_bound (N h u : ℕ) : ‖cutRight N h u‖ ≤ 1 := by
  unfold cutRight; split <;> simp

theorem band_block (p : Prepared b N Z) (hh : 0 < h)
    {T : Finset ℕ+} {R : ℕ} (hr : 0 < R)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ (r:ℕ) ≤ 2*R)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    {S : Finset ℕ} (hs : S ⊆ longSet b N Z) {L : ℕ} (hl : 0 < L)
    (hS : ∀ d ∈ S, L ≤ d ∧ d ≤ 2*L) :
    blockCost T h (primitiveBand b N h S) ≤ 1/(h.totient:ℝ) * (320*Z^2*N/Z^40) := by
  have hz := p.pos
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he, blockCost, primitiveBand, productWindow]
    positivity
  obtain ⟨d,hd⟩ := he
  have h₁ := long_sub b N Z (hs hd)
  have h₂ := (hS _ hd).1
  have h₃ := (hS _ hd).2
  have h₄ := h₂.trans (Band.mem.mp h₁).1.2
  have h₅ := (not_lt.mp (mem_filter.mp (hs hd)).2)
  have h₆ := p.hL d h₁
  let K := N/L
  have hK : 0 < K := Nat.div_pos h₄ hl
  have hkn : K ≤ N := Nat.div_le_self _ _
  have hprod : (L:ℝ)*K ≤ N := by exact_mod_cast Nat.mul_div_le N L
  have hM : Z^80*((2*L:ℕ):ℝ) ≤ 2*N := by
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul
      (pow_le_pow_right₀ p.one (by decide : 80 ≤ 400)) (Nat.cast_le.mpr h₂)
      (by positivity) (by positivity)).trans h₆) (by positivity)
  have hu : Z^80*K ≤ 2*N := by
    have hau : Z^80 ≤ 2*(L:ℝ) := h₅.trans (by exact_mod_cast h₃)
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_right hau (Nat.cast_nonneg K)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2))
  have hm : ∀ d ∈ S, lo N d ≤ hi N d ∧ hi N d ≤ K := by
    intro j hj
    have hj' := (hS j hj).1
    refine ⟨Nat.div_le_div_right (by omega),?_⟩
    apply (Nat.le_div_iff_mul_le hl).mpr
    have ht := Nat.div_mul_le_self (3*N) (4*j)
    unfold hi
    nlinarith only [ht,Nat.mul_le_mul_left (3*N/(4*j)) hj', Nat.zero_le N]
  refine product_power hr hh hT S _ _ (show 0 < 2*L by omega) hK
    (fun j hj => mem_Icc.mpr ⟨hl.trans_le (hS j hj).1,(hS j hj).2⟩) hz
    (fun j hj => cutLeft_bound p h (long_sub b N Z (hs hj))) (cutRight_bound N h)
    _ _ hm (by positivity) ?_ hM hu hR hL ?_
  · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  · exact (add_le_add_left (Nat.cast_le.mpr (Nat.log_mono_right (b:=2) hkn)) 2).trans p.hlog

theorem blockCost_sum {α : Type*} (T : Finset ℕ+) (h : ℕ) (s : Finset α) (f : α → Spectrum) :
    blockCost T h (∑ i ∈ s, f i) ≤ ∑ i ∈ s, blockCost T h (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [blockCost]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (blockCost_add _ _ _ _).trans (add_le_add le_rfl ih)

def logs (N : ℕ) := range (Nat.log 2 N + 1)

theorem logs_size (p : Prepared b N Z) : ((logs N).card:ℝ) ≤ Z := by
  simp only [logs, card_range, Nat.cast_add, Nat.cast_one]
  linarith [p.hlog]

theorem log_point {i j : ℕ} (hi : 0 < i) (hj : Nat.log 2 i = j) :
    2^j ≤ i ∧ i ≤ 2*2^j := by
  subst j
  exact ⟨Nat.pow_log_le_self _ hi.ne',by rw [← pow_succ']; exact
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le⟩

theorem spectrum_apply {α : Type*} (s : Finset α) (f : α → Spectrum) (r : ℕ)
    (χ : DirichletCharacter ℂ r) :
    (∑ i ∈ s, f i) r χ = ∑ i ∈ s, f i r χ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi _ => simp [hi]

theorem band_range (p : Prepared b N Z) (hh : 0 < h)
    {T : Finset ℕ+} {R : ℕ} (hr : 0 < R)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ (r:ℕ) ≤ 2*R)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R) :
    blockCost T h (primitiveBand b N h (longSet b N Z)) ≤
      Z * (1/(h.totient:ℝ) * (320*Z^2*N/Z^40)) := by
  let S j := (longSet b N Z).filter (fun i => Nat.log 2 i = j)
  have hs : ∀ i ∈ longSet b N Z, Nat.log 2 i ∈ logs N := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Band.mem.mp (long_sub b N Z hi)).1.2))
  have he : primitiveBand b N h (longSet b N Z) =
      ∑ j ∈ logs N, primitiveBand b N h (S j) := by
    funext r χ
    rw [spectrum_apply]
    unfold primitiveBand productWindow
    rw [← sum_fiberwise_of_maps_to (g:=Nat.log 2) hs]
  rw [he]
  refine (blockCost_sum _ _ _ _).trans ?_
  have hv (j : ℕ) (_ : j ∈ logs N) := band_block p hh hr hT hR hL
    (S:=S j) (filter_subset _ _) (L:=2^j) (by positivity) (fun i hi =>
      log_point (Band.mem.mp (long_sub b N Z (mem_filter.mp hi).1)).1.1 (mem_filter.mp hi).2)
  refine (sum_le_sum hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (logs_size p) (by positivity)

theorem high_cost (p : Prepared b N Z) (hh : 0 < h)
    {T : Finset ℕ+} (ht : ∀ r ∈ T, (r:ℕ) ≤ N ∧ Z^40 ≤ (r:ℕ) ∧
      Z^80*((r:ℕ):ℝ)^2 ≤ N) :
    blockCost T h (primitiveBand b N h (longSet b N Z)) ≤
      (1/(h.totient:ℝ)) * (320*Z^4*N/Z^40) := by
  have hz := p.pos
  let f (r : ℕ+) := Nat.log 2 (r:ℕ)
  let S j := T.filter (fun r => f r = j)
  have hs : ∀ r ∈ T, f r ∈ logs N := fun r hr =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (ht r hr).1))
  have hv (j : ℕ) (_ : j ∈ logs N) :
      blockCost (S j) h (primitiveBand b N h (longSet b N Z)) ≤
        Z * (1/(h.totient:ℝ) * (320*Z^2*N/Z^40)) := by
    rcases (S j).eq_empty_or_nonempty with he|⟨r,hr⟩
    · simp only [he,blockCost,sum_empty]; positivity
    have hi (d : ℕ+) (hd : d ∈ S j) := log_point d.pos (mem_filter.mp hd).2
    have hh' := ht r (mem_filter.mp hr).1
    exact band_range p hh (R:=2^j) (by positivity) hi
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (hi r hr).1) 2) (by positivity)).trans hh'.2.2)
      (hh'.2.1.trans (by exact_mod_cast (hi r hr).2))
  unfold blockCost
  rw [← sum_fiberwise_of_maps_to (g:=f) hs]
  refine (sum_le_sum hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (logs_size p) (by positivity : 0 ≤
    Z * (1/(h.totient:ℝ) * (320*Z^2*N/Z^40)))).trans_eq (by ring)

end SpectralChen.Mixed