import SpectralChen.FixedWindow

/-!
# Summing the separated cells over intermediate conductors
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real DirichletCharacter Filter
open scoped ComplexConjugate Classical
variable {N K : ℕ}

theorem cell_sizes {b : Band} (hb : b.size ≤ 1/2) (hN : 2 ≤ N) (hk : 4 ≤ K)
    {i : ℕ × ℕ} (hi' : i ∈ cells (b.mods N) K) :
    ∃ D X : ℕ, 1 ≤ D ∧ D^2 ≤ N ∧ 0 < X ∧ D*X ≤ 2*N ∧
      lo N (anchor (b.mods N) K i) ≤ hi N (anchor (b.mods N) K i) ∧
      hi N (anchor (b.mods N) K i) ≤ X ∧ cell (b.mods N) K i ⊆ Icc 1 D := by
  let s := cell (b.mods N) K i
  let e := anchor (b.mods N) K i
  let D := s.max' (cell_occupied hi')
  have hd : D ∈ s := max'_mem _ _
  have hd' := (mem_filter.mp hd).1
  have h₁ := (Band.mem.mp hd').1
  have he := mem_filter.mp (anchor_mem hi')
  have hp : 0 < e := (Band.mem.mp he.1).1.1
  have hc := cell_close hp ((mem_filter.mp hd).2.trans he.2.symm)
  have h₂ : D ≤ 2*e := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < K)
    exact hc.trans (by nlinarith)
  have hm : D*hi N e ≤ 2*N := by
    have h₃ := Nat.mul_div_le (3*N) (4*e)
    unfold hi
    nlinarith [Nat.mul_le_mul_right (3*N/(4*e)) h₂]
  refine ⟨D,max 1 (hi N e),h₁.1,band_square hb hN hd',by omega,?_,
    Nat.div_le_div_right (by omega),le_max_right _ _,?_⟩
  · rcases max_choice 1 (hi N e) with h|h
    · rw [h, mul_one]; omega
    · rw [h]; exact hm
  · intro d hd
    exact mem_Icc.mpr ⟨(Band.mem.mp (mem_filter.mp hd).1).1.1,le_max' _ d hd⟩

theorem cf_subpower (b : Band) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ b.mods N, |b.cf N d| ≤ (N:ℝ)^ε := by
  obtain ⟨C,hC,hb⟩ := b.cf_bound
  have hl := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop C),
    tau_subpower (show 0 < ε/4 by positivity), eventually_ge_atTop 1] with N hN ht h₁
  intro d hd
  have hm := (Band.mem.mp hd).1
  refine (hb N d).trans ((mul_le_mul hN (pow_le_pow_left₀ (tau_nonneg d)
    (ht d hm.1 hm.2) 2) (sq_nonneg _) (hC.trans hN)).trans_eq ?_)
  change (N:ℝ)^(ε/2)*((N:ℝ)^(ε/4))^2 = _
  rw [← rpow_natCast _ 2, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  congr 1
  push_cast
  ring

theorem cell_primitive_bound (b : Band) (hb : b.size ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, 4 ≤ K → ∀ i ∈ cells (b.mods N) K,
      ∀ (r : ℕ) [NeZero r] (δ : ℝ), 1 < r → r ≤ N → (r:ℝ) ≤ (N:ℝ)^(1-δ) →
      (∑ χ ∈ primitiveChars r, ‖component b N K i χ‖^2) ≤
        64*(N:ℝ)^(2-δ/2+ε) := by
  filter_upwards [separated_subpower (show 0 < 2*ε by positivity),
    cf_subpower b (show 0 < 2*ε/16 by positivity), eventually_ge_atTop 2] with N h ha hN
  intro K hk i hi' r _ δ hr hrN hδ
  obtain ⟨D,X,hD,hD₂,hX,hDX,hmn,hn,hs⟩ := cell_sizes hb hN hk hi'
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  refine (h δ r D X _ _ _ (fun d => (b.cf N d:ℂ)) hr hrN hδ hD hD₂ hX hDX hmn hn hs ?_).trans ?_
  · intro d hd
    simpa using ha d (mem_filter.mp hd).1
  · rw [mul_pow, ← rpow_natCast ((N:ℝ)^(2-δ/2+ε)) 2, ← rpow_mul (by positivity),
      show (2-δ/2+ε)*(↑(2:ℕ):ℝ) = 4-δ+2*ε by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem cell_middle_bound (b : Band) (hb : b.size ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ K : ℕ, 4 ≤ K → ∀ i ∈ cells (b.mods N) K,
      ∀ δ : ℝ, (∑ χ ∈ middleChars N δ, ‖component b N K i χ‖^2) ≤
        tau N * (64*(N:ℝ)^(2-δ/2+ε)) := by
  filter_upwards [cell_primitive_bound b hb he] with N h
  intro _ K hk i hi' δ
  rw [middleChars, sum_filter, conductor_sum]
  calc
    _ ≤ ∑ _ ∈ N.divisors.attach, 64*(N:ℝ)^(2-δ/2+ε) := by
      refine sum_le_sum fun r _ => ?_
      have hd := Nat.dvd_of_mem_divisors r.property
      let _ : NeZero r.val := ⟨(Nat.pos_of_mem_divisors r.property).ne'⟩
      by_cases hq : 1 < r.val ∧ (r.val:ℝ) ≤ (N:ℝ)^(1-δ)
      · refine le_trans ?_ (h K hk i hi' r.val δ hq.1
          (Nat.le_of_dvd (NeZero.pos _) hd) hq.2)
        refine sum_le_sum fun χ hχ => ?_
        rw [induced_conductor χ (mem_filter.mp hχ).2 hd, ite_eq_left hq, component_induced]
      · refine le_trans (b:=0) (le_of_eq ?_) (by positivity)
        refine sum_eq_zero fun χ hχ => ?_
        rw [induced_conductor χ (mem_filter.mp hχ).2 hd, ite_eq_right hq]
    _ = _ := by rw [sum_const, card_attach, nsmul_eq_mul]; rfl

theorem moved_middle_bound (b : Band) (hb : b.size ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ K : ℕ, 4 ≤ K → ∀ δ : ℝ,
      (∑ χ ∈ middleChars N δ,
        ‖unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ‖^2) ≤
        ((cells (b.mods N) K).card:ℝ)^2 * (tau N * (64*(N:ℝ)^(2-δ/2+ε))) := by
  filter_upwards [cell_middle_bound b hb he] with N h
  intro _ K hk δ
  let s := cells (b.mods N) K
  calc
    _ ≤ ∑ χ ∈ middleChars N δ, (s.card:ℝ) * ∑ i ∈ s, ‖component b N K i χ‖^2 := by
      refine sum_le_sum fun χ _ => ?_
      rw [← RCLike.norm_conj, moved_transform b hk]
      exact finite_cauchy s _
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum fun i hi => h K hk i hi δ).trans_eq (by rw [sum_const, nsmul_eq_mul]))
        (by positivity)

end SpectralChen.LargeSieve