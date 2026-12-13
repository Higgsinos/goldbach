import SpectralChen.SamplingQuantile
import SpectralChen.SamplingPool

/-!
# Conditioning on one prime

The first coordinate selects the marked factor. The remaining coordinates
are retained in their original order.
-/

noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Shape Real
open scoped Classical

def rest (r : Stream) : Stream := fun i => r (i+1)

lemma measurable_rest : Measurable rest :=
  Measurable.of_eval (fun i => measurable_pi_apply (i+1))

lemma Positive.mixture {s : Finset ℕ} {w : ℕ → ℝ} (h : Positive s w)
    (n : ℕ) (F : ℕ → Stream → ℝ)
    (h₀ : ∀ r, F 0 r = 0) (hm : ∀ p, Measurable (F p))
    (hi : ∀ p ∈ s, Integrable (F p) (cube n)) :
    Measurable (fun r : Stream => F (pick s w (r 0)) (rest r)) ∧
    Integrable (fun r : Stream => F (pick s w (r 0)) (rest r)) (cube (n+1)) ∧
    (∫ r, F (pick s w (r 0)) (rest r) ∂cube (n+1)) =
      ∑ p ∈ s, w p / (∑ q ∈ s, w q) * ∫ r, F p r ∂cube n := by
  have hmf : Measurable (fun x : ℕ × Stream => F x.1 x.2) :=
    measurable_from_prod_countable_right hm
  have hme : Measurable (fun r : Stream => F (pick s w (r 0)) (rest r)) :=
    hmf.comp ((h.measurable_pick.comp (measurable_pi_apply 0)).prodMk measurable_rest)
  refine ⟨hme,?_⟩
  let Q (x : ℝ × Stream) := F (pick s w x.1) x.2
  have hQ : Integrable Q ((seg 1).prod (cube n)) := by
    let W p := (cell s w p).indicator (fun _ => (1:ℝ))
    have hv : Q = fun x : ℝ × Stream => ∑ p ∈ s, W p x.1 * F p x.2 := by
      funext x
      simp only [W,Set.indicator_apply,ite_mul,one_mul,zero_mul,Q]
      by_cases hx : pick s w x.1 ∈ s
      · rw [Finset.sum_eq_single_of_mem _ hx]
        · exact (ite_eq_left ((h.picked hx).mp rfl)).symm
        exact fun p hp hne => ite_eq_right (mt (h.picked hp).mpr hne.symm)
      · have hz := (pick_cases s w x.1).resolve_right (fun z => hx z.1)
        rw [hz,h₀]
        exact (Finset.sum_eq_zero fun p hp =>
          ite_eq_right (mt (h.picked hp).mpr (fun he => hx (he.symm ▸ hp)))).symm
    rw [hv]
    refine integrable_finsetSum _ fun p hp => ?_
    have hb : Integrable (W p) (seg 1) := (integrable_const _).indicator measurableSet_Ioc
    exact hb.mul_prod (hi p hp)
  rw [cube,integrable_map_measure hme.aestronglyMeasurable measurable_push.aemeasurable,
    integral_map measurable_push.aemeasurable hme.aestronglyMeasurable]
  refine ⟨hQ,?_⟩
  change (∫ x, Q x ∂(seg 1).prod (cube n)) = _
  rw [integral_prod Q hQ]
  exact h.integral_pick (fun p => ∫ r, F p r ∂cube n) (by simp [h₀])

lemma option_mem {N d p : ℕ} :
    p ∈ options N d ↔ p.Prime ∧ p.Coprime (N*d) ∧ (p:ℝ) ≤ height N d := by
  simp only [options,primesTo,Finset.mem_filter,Finset.mem_Icc,
    Nat.le_floor_iff (show 0 ≤ height N d by unfold height; positivity)]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩, fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

lemma positive_bias (N d : ℕ) : Positive (options N d) bias := by
  refine ⟨fun _ hp => (option_mem.mp hp).1.pos,fun p hp => ?_⟩
  have h := (option_mem.mp hp).1
  exact div_pos (log_pos (by exact_mod_cast h.one_lt)) (by exact_mod_cast h.pos)

lemma positive_last (N d : ℕ) : Positive (lastPrimes N d) (fun _ => 1) :=
  ⟨fun _ hp => (Finset.mem_filter.mp hp).2.1.pos,fun _ _ => one_pos⟩

lemma option_size {N d p : ℕ} (hd : 0 < d) (hp : p ∈ options N d) : d*p ≤ N := by
  have hv : (0:ℝ) < d := by exact_mod_cast hd
  have h := (le_div_iff₀ hv).mp (option_mem.mp hp).2.2
  rw [mul_comm]
  exact_mod_cast h

end SpectralChen.Sampling
