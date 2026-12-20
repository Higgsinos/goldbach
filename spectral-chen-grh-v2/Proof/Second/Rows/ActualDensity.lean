import Second.Rows.CharacterModes
import Second.Flow.Damping

/-! The actual progression density on the complete low-prime tensor.
The nonprincipal packets are paid at their product conductor. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical
namespace ActualDensity

open Second.Flow
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local

def lowPrimes (Z : ℝ) : Finset ℕ :=
  (range (⌊Real.exp Z⌋₊+1)).filter fun p => p.Prime ∧ 3 ≤ p

abbrev I (Z : ℝ) := {p // p ∈ lowPrimes Z}

def r (Z : ℝ) (p : I Z) : ℝ := (p.val:ℝ)-2

def active (N : ℕ) (Z : ℝ) (p : I Z) : Prop := ¬ p.val ∣ N

def hit (N t : ℕ) (Z : ℝ) (p : I Z) : Bool := decide (p.val ∣ N-t)

def normWeight (N : ℕ) (Z : ℝ) (Q t : ℕ) : ℝ :=
  if Q ∣ N-t then ((Q.totient:ℝ)/((N:ℝ)/6))*starWeightQ N Z Q t else 0

def actual (N : ℕ) (Z : ℝ) (Q : ℕ) : State (I Z) → ℝ :=
  Density.measure (r Z) (active N Z) (range N) (normWeight N Z Q) (fun t => hit N t Z)

def modeList {Z : ℝ} (A : Finset (I Z)) : List ℕ := A.toList.map Subtype.val

theorem lowPrime_spec {Z : ℝ} {p : ℕ} (hp : p ∈ lowPrimes Z) :
    p.Prime ∧ 3 ≤ p ∧ Real.log p ≤ Z := by
  obtain ⟨hp,hpr,hthree⟩ := mem_filter.mp hp
  have hle : (p:ℝ) ≤ Real.exp Z := (Nat.le_floor_iff (Real.exp_pos Z).le).mp
    (Nat.lt_succ_iff.mp (mem_range.mp hp))
  exact ⟨hpr,hthree,(Real.log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mpr hle⟩

theorem r_pos (Z : ℝ) (p : I Z) : 0 < r Z p := by
  have h : (3:ℝ) ≤ p.val := by exact_mod_cast (lowPrime_spec p.property).2.1
  unfold r
  linarith

theorem star_nonneg {N t Q : ℕ} {Z : ℝ} (ht : t < N) :
    0 ≤ normWeight N Z Q t := by
  unfold normWeight
  split_ifs
  · apply mul_nonneg (by positivity)
    unfold starWeightQ
    split
    · exact le_rfl
    · exact (star_bounds ht).1
  · exact le_rfl

theorem actual_nonneg (N : ℕ) (Z : ℝ) (Q : ℕ) (s : State (I Z)) :
    0 ≤ actual N Z Q s :=
  Density.measure_nonneg (r Z) (r_pos Z) _ _ _ (fun _ ht => star_nonneg (mem_range.mp ht)) _ s

theorem modeList_nodup {Z : ℝ} (A : Finset (I Z)) : (modeList A).Nodup :=
  A.nodup_toList.map Subtype.val_injective

theorem modeList_mem {Z : ℝ} {A : Finset (I Z)} {p : ℕ} (hp : p ∈ modeList A) :
    ∃ q ∈ A, q.val = p := by
  obtain ⟨q,hq,hval⟩ := List.mem_map.mp hp
  exact ⟨q,Finset.mem_toList.mp hq,hval⟩

theorem modeList_empty {Z : ℝ} (A : Finset (I Z)) : modeList A = [] ↔ A = ∅ := by
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [modeList,List.length_map,length_toList,List.length_nil] at hl
    exact card_eq_zero.mp hl
  · rintro rfl
    simp [modeList]

theorem local_eig (N t : ℕ) (Z : ℝ) (p : I Z) :
    eig (r Z) p (hit N t Z p) = arithmeticEig N p.val t := by
  by_cases h : p.val ∣ N-t
  · simp [eig,hit,arithmeticEig,h]
  · simp [eig,hit,arithmeticEig,h,r]

theorem mode_eig (N t : ℕ) (Z : ℝ) (A : Finset (I Z)) :
    mode (r Z) A (hit N t Z) = ((modeList A).map (fun p => arithmeticEig N p t)).prod := by
  unfold modeList mode
  rw [List.map_map,prod_map_toList]
  refine prod_congr rfl fun p hp => local_eig _ _ _ _

theorem cost_log (Z : ℝ) (A : Finset (I Z)) :
    cost (r Z) A = Real.log ((modeList A).prod:ℕ) := by
  unfold modeList cost
  rw [prod_map_toList,Nat.cast_prod,Real.log_prod (fun p hp => by
    exact_mod_cast (lowPrime_spec p.property).1.ne_zero)]
  apply sum_congr rfl
  intro p hp
  unfold r
  ring_nf

/-- Any actual joint product-conductor character bound for the
normalized progression supplies exactly the corresponding density
coefficient bound. Inactive blocks vanish. -/
theorem coeff_price {N : ℕ} {Z : ℝ} {Q : ℕ} (A : Finset (I Z)) {e : ℝ}
    (he : 0 ≤ e)
    (hB : (∀ p ∈ A, active N Z p) → Band N (modeList A).prod (normWeight N Z Q) 1 e)
    (hS : Support N (modeList A).prod (normWeight N Z Q)) :
    |coeff (r Z) (actual N Z Q) A| ≤ e := by
  unfold actual
  rw [Density.coeff_measure _ (r_pos Z),trace_mode _ (r_pos Z)]
  by_cases hact : ∀ p ∈ A, active N Z p
  · have hp : ∀ p ∈ modeList A, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := modeList_mem hp
      exact ⟨(lowPrime_spec q.property).1,(lowPrime_spec q.property).2.1,hact q hq⟩
    have h := list_eig_band hp (modeList_nodup A) hS (hB hact)
    simp only [Density.expectedMode,ite_eq_left hact,mode_eig]
    simpa only [modeList_empty] using h
  · have hA : A ≠ ∅ := by
      intro h
      subst A
      simp at hact
    simp only [Density.expectedMode,ite_eq_right hact,mul_zero,sum_const_zero,ite_eq_right hA,sub_zero,abs_zero]
    exact he

theorem feasible_of_bands {N : ℕ} {Z : ℝ} {Q : ℕ} {H η c D x β : ℝ}
    (hcap : ∀ s, actual N Z Q s ≤ D)
    (hnon : ∀ A : Finset (I Z), cost (r Z) A ≤ x →
      0 ≤ β*freqPrice (r Z) H η c x A)
    (hband : ∀ A : Finset (I Z), cost (r Z) A ≤ x →
      (∀ p ∈ A, active N Z p) →
      Band N (modeList A).prod (normWeight N Z Q) 1 (β*freqPrice (r Z) H η c x A))
    (hsup : ∀ A : Finset (I Z), Support N (modeList A).prod (normWeight N Z Q)) :
    Feasible (r Z) H η c D x β (actual N Z Q) := by
  refine ⟨fun s => ⟨actual_nonneg N Z Q s,hcap s⟩,?_⟩
  intro A hA
  exact coeff_price A (hnon A hA) (hband A hA) (hsup A)

def activeCount (N : ℕ) (Z : ℝ) (s : State (I Z)) : ℕ :=
  (univ.filter fun p => active N Z p ∧ s p = true).card

theorem activeCount_dep (N : ℕ) (Z : ℝ) (a s : State (I Z))
    (h : ∀ p, active N Z p → s p = a p) : activeCount N Z s = activeCount N Z a := by
  unfold activeCount
  congr 1
  ext p
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun hp => ⟨hp.1,(h p hp.1).symm ▸ hp.2⟩,
    fun hp => ⟨hp.1,(h p hp.1) ▸ hp.2⟩⟩

theorem active_observable_trace (N : ℕ) (Z : ℝ) (Q : ℕ) (u : ℕ → ℝ) :
    trace (r Z) (fun s => actual N Z Q s * u (activeCount N Z s)) =
      ∑ t ∈ range N, normWeight N Z Q t * u (activeCount N Z (hit N t Z)) := by
  unfold actual
  exact Density.trace_measure_observable _ (r_pos Z) _ _ _ _ _ (fun a s h => by
    rw [activeCount_dep N Z a s h])

end ActualDensity
end Second.Rows

