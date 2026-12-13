import SpectralChen.PrimeSampling
import SpectralChen.IsometrySimplex

/-!
# A finite prime distribution on the unit interval

The interval belonging to a prime is open at the left and closed at the
right. Zero records an empty draw. The hitting intervals are kept explicit
so that both the expectation and convergence of each draw can be used.
-/

noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Shape
open scoped Classical

structure Positive (s : Finset ℕ) (w : ℕ → ℝ) : Prop where
  index : ∀ p ∈ s, 0 < p
  weight : ∀ p ∈ s, 0 < w p

def distFn (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  (∑ p ∈ s with p ≤ n, w p) / (∑ p ∈ s, w p)

def cell (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  Set.Ioc (distFn s w (n-1)) (distFn s w n)

def pick (s : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) : ℕ :=
  if h : ∃ p ∈ s, u ∈ cell s w p then h.choose else 0

variable {s : Finset ℕ} {w : ℕ → ℝ} {p n : ℕ} {u : ℝ}

theorem Positive.total (h : Positive s w) (hs : s.Nonempty) : 0 < ∑ q ∈ s, w q :=
  Finset.sum_pos h.weight hs

theorem Positive.dist_mono (h : Positive s w) : Monotone (distFn s w) := by
  intro i j hij
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    (Finset.sum_nonneg fun p hp => (h.weight p hp).le)
  · exact fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.trans hij⟩
  · exact fun p hp _ => (h.weight p (Finset.mem_filter.mp hp).1).le

theorem Positive.dist_zero (h : Positive s w) : distFn s w 0 = 0 := by
  have h₁ : s.filter (· ≤ 0) = ∅ := Finset.filter_eq_empty_iff.mpr
    (fun p hp => not_le.mpr (h.index p hp))
  rw [distFn,h₁,Finset.sum_empty,zero_div]

theorem Positive.dist_one (h : Positive s w) (hs : s.Nonempty)
    (hn : ∀ p ∈ s, p ≤ n) : distFn s w n = 1 := by
  rw [distFn,Finset.filter_true_of_mem hn,div_self (h.total hs).ne']

theorem Positive.cell_sub (h : Positive s w) (hp : p ∈ s) :
    cell s w p ⊆ Set.Ioc 0 1 := by
  have hx : p ≤ s.sup id := Finset.le_sup (f:=id) hp
  have hr := h.dist_one ⟨p,hp⟩ (n := s.sup id)
    (fun q hq => Finset.le_sup (f:=id) hq)
  exact Set.Ioc_subset_Ioc (h.dist_zero ▸ h.dist_mono (Nat.zero_le (p-1)))
    ((h.dist_mono hx).trans_eq hr)

theorem Positive.difference (h : Positive s w) (hp : p ∈ s) :
    distFn s w p - distFn s w (p-1) = w p / (∑ q ∈ s, w q) := by
  have hp' := h.index p hp
  have hc : s.filter (· ≤ p) = insert p (s.filter (· ≤ p-1)) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_insert]
    by_cases hh : q = p
    · simp [hh,hp]
    · simp only [hh,false_or]
      exact and_congr_right' (by omega)
  have hn : p ∉ s.filter (· ≤ p-1) := fun hh => by
    have := (Finset.mem_filter.mp hh).2
    omega
  rw [distFn,distFn,← sub_div,hc,Finset.sum_insert hn,add_sub_cancel_right]

theorem Positive.unique (h : Positive s w) {p q : ℕ}
    (hp : u ∈ cell s w p) (hq : u ∈ cell s w q) : p = q := by
  rcases lt_trichotomy p q with hl|hl|hl
  · exact False.elim (not_lt.mpr (hp.2.trans (h.dist_mono (by omega : p ≤ q-1))) hq.1)
  · exact hl
  · exact False.elim (not_lt.mpr (hq.2.trans (h.dist_mono (by omega : q ≤ p-1))) hp.1)

theorem Positive.exists_cell (h : Positive s w) (hs : s.Nonempty) (hu : u ∈ Set.Ioc 0 1) :
    ∃ p ∈ s, u ∈ cell s w p := by
  have ht : ∃ p : ℕ, u ≤ distFn s w p := by
    exact ⟨s.sup id,hu.2.trans_eq (h.dist_one hs fun q hq => Finset.le_sup (f:=id) hq).symm⟩
  let i := Nat.find ht
  have hi : u ≤ distFn s w i := Nat.find_spec ht
  have hi' : 0 < i := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,h.dist_zero] at hi
    exact hu.1.not_ge hi
  have hh : distFn s w (i-1) < u := lt_of_not_ge (Nat.find_min ht (by change i-1 < i; omega))
  refine ⟨i,?_,hh,hi⟩
  by_contra hm
  have he : s.filter (· ≤ i-1) = s.filter (· ≤ i) := by
    ext q
    simp only [Finset.mem_filter]
    by_cases hq : q ∈ s
    · have hn : i ≠ q := fun he => hm (he ▸ hq)
      simp only [hq,true_and]
      omega
    · simp [hq]
  have he' : distFn s w (i-1) = distFn s w i := by rw [distFn,distFn,he]
  exact not_lt_of_ge (hi.trans_eq he'.symm) hh

theorem Positive.chosen (h : Positive s w) (hs : s.Nonempty) (hu : u ∈ Set.Ioc 0 1) :
    pick s w u ∈ s ∧ u ∈ cell s w (pick s w u) := by
  have ht := h.exists_cell hs hu
  rw [pick,dite_eq_left ht]
  exact ht.choose_spec

theorem pick_cases (s : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) :
    pick s w u = 0 ∨ (pick s w u ∈ s ∧ u ∈ cell s w (pick s w u)) := by
  unfold pick
  split
  · next h => exact Or.inr h.choose_spec
  · exact Or.inl rfl

theorem Positive.picked (h : Positive s w) (hp : p ∈ s) :
    pick s w u = p ↔ u ∈ cell s w p := by
  constructor
  · intro he
    rcases pick_cases s w u with h₀|⟨_,hh⟩
    · exact False.elim ((h.index p hp).ne' (he.symm.trans h₀))
    · exact he ▸ hh
  · intro hu
    exact h.unique (h.chosen ⟨p,hp⟩ (h.cell_sub hp hu)).2 hu

theorem Positive.picked_le (h : Positive s w) (hs : s.Nonempty) (hu : u ∈ Set.Ioc 0 1) :
    pick s w u ≤ n ↔ u ≤ distFn s w n := by
  obtain ⟨h₁,h₂⟩ := (h.chosen hs hu).2
  exact ⟨fun hn => h₂.trans (h.dist_mono hn), fun hn => by
    by_contra! hh
    exact h₁.not_ge (hn.trans (h.dist_mono (by omega)))⟩

theorem Positive.measurable_pick (h : Positive s w) : Measurable (pick s w) := by
  apply measurable_to_countable'
  intro p
  by_cases hp : p ∈ s
  · have he : pick s w ⁻¹' {p} = cell s w p := Set.ext fun _ => h.picked hp
    rw [he]
    exact measurableSet_Ioc
  by_cases hz : p = 0
  · subst p
    have he : pick s w ⁻¹' {0} = (⋃ i ∈ s, cell s w i)ᶜ := by
      ext u
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_compl_iff,
        Set.mem_iUnion]
      constructor
      · rintro hv ⟨i,hi,hu⟩
        exact (h.index i hi).ne' (((h.picked hi).mpr hu).symm.trans hv)
      intro hn
      exact (pick_cases s w u).resolve_right fun hs => hn ⟨_,hs.1,hs.2⟩
    rw [he]
    exact (MeasurableSet.biUnion s.countable_toSet (fun _ _ => measurableSet_Ioc)).compl
  have he : pick s w ⁻¹' {p} = ∅ := Set.eq_empty_of_forall_notMem fun u hu => by
    change pick s w u = p at hu
    rcases pick_cases s w u with h₀|h₀
    · exact hz (hu.symm.trans h₀)
    exact hp (hu ▸ h₀.1)
  rw [he]
  exact MeasurableSet.empty

theorem Positive.integral_pick (h : Positive s w) (f : ℕ → ℝ) (h₀ : f 0 = 0) :
    (∫ u, f (pick s w u) ∂seg 1) = ∑ p ∈ s, w p / (∑ q ∈ s, w q) * f p := by
  have he : (fun u => f (pick s w u)) =
      fun u => ∑ p ∈ s, (cell s w p).indicator (fun _ => f p) u := by
    funext u
    simp only [Set.indicator_apply]
    by_cases hu : pick s w u ∈ s
    · rw [Finset.sum_eq_single_of_mem _ hu]
      · exact (ite_eq_left ((h.picked hu).mp rfl)).symm
      · exact fun p hp hne => ite_eq_right (mt (h.picked hp).mpr hne.symm)
    · have hz := (pick_cases s w u).resolve_right (fun z => hu z.1)
      rw [hz,h₀]
      exact (Finset.sum_eq_zero fun p hp =>
        ite_eq_right (mt (h.picked hp).mpr (fun he => hu (he.symm ▸ hp)))).symm
  rw [he,integral_finsetSum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [seg,setIntegral_indicator (show MeasurableSet (cell s w p) from measurableSet_Ioc),
      Set.inter_eq_self_of_subset_right (h.cell_sub hp),cell,setIntegral_const,
      Real.volume_real_Ioc,h.difference hp,max_eq_left
        (div_nonneg (h.weight p hp).le (h.total ⟨p,hp⟩).le), smul_eq_mul]
  · exact fun p _ => (integrable_const _).indicator measurableSet_Ioc

end SpectralChen.Sampling
