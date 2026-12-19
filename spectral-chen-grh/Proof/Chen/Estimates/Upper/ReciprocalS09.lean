import Chen.Estimates.Common.ReciprocalGrid
import Chen.Estimates.Upper.ReciprocalS09Price

/-! The 1024-panel S09 principal price with the T15 estimate as explicit input. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets SpectralChen.Intervals.Rows.Ordered Finset
set_option maxHeartbeats 1300000
variable (d : Cell) {A w t Z : ℝ} {N m : ℕ} {x : ℕ → ℝ}

def w₀ := d.b-2*d.Y
def envelope (A t : ℝ) := K A (k (d.b-t-2*A))
def Θ (A : ℝ) (x : ℕ → ℝ) (m : ℕ) := cost 0.002 x m (envelope d A)
def S := log (w₀ d / d.Z) + 0.002
def panels (j : ℕ) := d.Z + (j:ℝ)*(w₀ d-d.Z)/1024
def s09cost (A : ℝ) := 3*d.b/2 *
  ((1+delta)^2 * factor d * Θ d A (panels d) 1024 + deltaCost A*S d)

lemma mesh1024 (hz : d.Z ≤ w₀ d) : Mesh (panels d) 1024 d.Z (w₀ d) := by
  refine ⟨by simp [panels],?_,?_⟩
  · unfold panels
    push_cast
    ring
  intro i j hij
  have h := sub_nonneg.mpr hz
  unfold panels
  gcongr

lemma short_log {q : ℕ} (hq : q ∈ d.short N) :
    q.Prime ∧ exp d.Z < (q:ℝ) ∧ log q ∈ Set.Ioc d.Z (w₀ d) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := mem_filter.mp hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast h₁.pos
  refine ⟨h₁,h₂,(lt_log_iff_exp_lt hp).mpr h₂,(log_le_iff_le_exp hp).mpr ?_⟩
  exact (Nat.le_floor_iff (exp_pos _).le).mp (Nat.lt_succ_iff.mp (mem_range.mp h₀))

lemma short_cumulative (hz : 0 < d.Z)
    (h : ∀ t ∈ Set.Icc d.Z (w₀ d), ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ exp d.Z < (p:ℝ) ∧ (p:ℝ) ≤ exp t) →
      (∑ p ∈ s, 1/(p:ℝ)) ≤ log (t/d.Z)+0.002) :
    Cumulative (d.short N) d.Z (w₀ d) 0.002 := by
  refine ⟨hz,fun _ hq => (short_log d hq).2.2.1,fun _ hq => (short_log d hq).2.2.2,?_⟩
  intro t ht
  apply h t ht
  intro q hq
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hq
  obtain ⟨hp,hp',_⟩ := short_log d h₀
  exact ⟨hp,hp',(log_le_iff_le_exp (by exact_mod_cast hp.pos : 0 < (q:ℝ))).mp h₁⟩

lemma env_anti (ha : A = d.Y-d.h) (hA : 0 < A) (hu : d.b-d.Z-2*A ≤ A) :
    AntitoneOn (envelope d A) (Set.Icc d.Z (w₀ d)) := by
  intro a h₁ b h₂ h
  have hp : 0 ≤ d.b-b-2*A := by
    have hh := h₂.2
    unfold w₀ at hh
    linarith only [hh,ha,d.hpos]
  have hq : d.b-b-2*A ≤ d.b-a-2*A := by linarith
  exact K_mono hA (k_bounds hp).1 (k_mono hq)
    ((k_bounds (hp.trans hq)).2.trans (by linarith only [h₁.1,hu]))

theorem s09sum (ha : A = d.Y-d.h) (hA : 35.8 ≤ A) (hb : 106 ≤ d.b)
    (hu : d.b-d.Z-2*A ≤ A) (hl : log N ≤ d.b)
    (hc : Cumulative (d.short N) d.Z (w₀ d) 0.002)
    (hx : Mesh x m d.Z (w₀ d)) :
    (∑ q ∈ d.short N, price d A (log N-log q-2*A)/q) ≤
      (1+delta)^2 * factor d * Θ d A x m + deltaCost A*S d := by
  have h : 0 < A := by linarith
  have hm := env_anti d ha h hu
  have hF : ∀ t ∈ Set.Icc d.Z (w₀ d), 0 ≤ envelope d A t := fun _ _ => K_pos h _
  have hp := grid_price hc hx hm hF
  have hz : d.Z ≤ w₀ d := hx.start.symm.trans_le (hx.mem 0 (Nat.zero_le m)).2
  have hΘ : 0 ≤ Θ d A x m :=
    le_trans (sum_nonneg fun q hq =>
      div_nonneg (hF _ (Set.Ioc_subset_Icc_self (short_log d hq).2.2)) (Nat.cast_nonneg _)) hp
  calc
    _ ≤ ∑ q ∈ d.short N, (factor d * (envelope d A (log q)/q) + deltaCost A * (1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      have hq' := (short_log d hq).2.2
      have h₁ := price35 d hb hA (by linarith : log N-log q-2*A ≤ d.b-log q-2*A)
        (by linarith only [hu,hq'.1])
      apply (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg q)).trans
      unfold envelope
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      apply add_le_add
      · apply (mul_le_mul_of_nonneg_left hp (factor_pos d)).trans
        apply mul_le_mul_of_nonneg_right _ hΘ
        exact le_mul_of_one_le_left (factor_pos d) (by norm_num [delta])
      exact mul_le_mul_of_nonneg_left (hc.total hz) (deltaCost_pos h)

theorem s09_grid (g : GRH) (hh : d.h = 1/64) (ha : A = d.Y-d.h)
    (hA : 35.8 ≤ A) (hb : 106 ≤ d.b) (hz : d.Z ≤ w₀ d)
    (hu : d.b-d.Z-2*A ≤ A) (hn : 0 < N) (hl : log N ≤ d.b)
    (hc : Cumulative (d.short N) d.Z (w₀ d) 0.002) :
    d.L N (fun _ => 1) ≤ N/6 * s09cost d A := by
  have := d.bpos
  apply (finite_main d g hh ha (by linarith) (by linarith) hn).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (s09sum d ha hA hb hu hl hc (mesh1024 d hz)) (by positivity)) (by positivity)

end SignedReflection.Reciprocal.Window
