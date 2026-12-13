import SpectralChen.SamplingFactor
import SpectralChen.SamplingDraw
import SpectralChen.SamplingSections

/-!
# Exactness of the ordered-prime sampler

On every nonzero branch the chosen list is a permutation of the complete
factorization. The exceptional inputs to an empty interval carry zero mass.
-/

noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Classical Topology

def Good : ℕ → ℕ → ℕ → Stream → Prop
  | 0,N,d,r => finalPrime N d (r 0) ∈ lastPrimes N d
  | n+1,N,d,r =>
      nextPrime N d (r 0) ∈ options N d ∧ Good n N (d*nextPrime N d (r 0)) (rest r)

def marks (n N d : ℕ) (r : Stream) := (draws n N d r).map (Wave.len N)

variable {n N d : ℕ} {r : Stream}

lemma marks_nonneg (n N d : ℕ) (r : Stream) : ∀ x ∈ marks n N d r, 0 ≤ x := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact Wave.len_nonneg _ _

theorem good_of_score (h : score n N d r ≠ 0) : Good n N d r := by
  induction n generalizing d r with
  | zero =>
    rw [Good]
    rcases pick_cases (lastPrimes N d) (fun _ => 1) (r 0) with hp|hp
    · exact (h (by rw [score,finalPrime,ite_eq_left hp])).elim
    exact hp.1
  | succ n ih =>
    rw [Good]
    rcases pick_cases (options N d) bias (r 0) with hp|hp
    · exact (h (by simp only [score,draws,nextPrime,hp,List.prod_cons,zero_mul,
        Nat.cast_zero,log_zero,div_zero])).elim
    exact ⟨hp.1,ih fun h₀ => h (by rw [score,h₀,mul_zero,zero_div])⟩

theorem Good.factor (h : Good n N d r) :
    (draws n N d r).prod ∈ pool n N d ∧
    ((draws n N d r).prod).primeFactorsList.Perm (draws n N d r) := by
  induction n generalizing d r with
  | zero =>
    rw [Good] at h
    simp only [draws,List.prod_singleton,pool_zero]
    exact ⟨h,by rw [Nat.primeFactorsList_prime (Finset.mem_filter.mp h).2.1]⟩
  | succ n ih =>
    rw [Good] at h
    obtain ⟨hm,he⟩ := ih h.2
    obtain ⟨hx,hp⟩ := pool_perm h.1 hm
    simp only [draws,List.prod_cons]
    exact ⟨hp,hx.trans (he.cons _)⟩

theorem Good.log_length (h : Good n N d r) :
    (marks n N d r).sum = Wave.len N (draws n N d r).prod := by
  apply Wave.sum_len_prod
  exact fun _ hp => Nat.pos_of_mem_primeFactorsList (h.factor.2.mem_iff.mpr hp)

theorem Good.sample_eq (h : Good n N d r) {F : Form} (hf : Stable F) {j : ℕ} (hj : n ≤ j) :
    sample j F N (draws n N d r).prod =
      if ∀ x ∈ marks n N d r, 1/((j:ℝ)+2) ≤ x then F (marks n N d r) else 0 := by
  obtain ⟨hm,hp⟩ := h.factor
  obtain ⟨_,hnd,hc,_⟩ := Finset.mem_filter.mp hm
  have ht : compactRow j N (draws n N d r).prod ↔
      ∀ x ∈ marks n N d r, 1/((j:ℝ)+2) ≤ x := by
    refine ⟨fun h x hx => ?_,fun hh => ⟨hnd,by omega,fun p hh' => ?_⟩⟩
    · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
      exact h.2.2 _ (hp.mem_iff.mpr hp')
    · exact hh _ (List.mem_map.mpr ⟨_,hp.mem_iff.mp hh',rfl⟩)
  simp only [sample,Matrix.restrictTo,ht,Wave.lengths,hnd.dedup]
  exact if_congr Iff.rfl (hf.perm (hp.map _)) rfl

theorem exact_mean (n : ℕ) {N d : ℕ} (hN : 1 < N) (hd : 0 < d) (F : ℕ → ℝ) :
    (∫ r, readout n N d F r ∂cube (n+1)) = normFactor N d * ∑ m ∈ pool n N d, F m := by
  induction n generalizing d F with
  | zero => rw [pool_zero,draw_terminal]
  | succ n ih =>
    rw [draw_step,← pool_rec n hN hd F]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ih (Nat.mul_pos hd ((option_mem.mp hp).1.pos))]
    rfl

end SpectralChen.Sampling
