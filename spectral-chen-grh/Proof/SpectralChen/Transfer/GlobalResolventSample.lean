import SpectralChen.Transfer.GlobalResolventStates
import SpectralChen.Samples.GlobalSignedStep
import Mathlib.Data.Nat.Totient

/-! Signed samples at the infinite-range scales. Lists are in descending
prime order. Both the unmarked and marked prime sample and the reflected
sample use the same transition. The reference average acts on coordinate
configurations, so it can also describe a mixture conditional on q. -/
noncomputable section
namespace SpectralChen.Resolvent
open Real
open SpectralChen.SignedStep

abbrev Outcome := ℕ → ℝ
abbrev Average := (Outcome → ℝ) →ₗ[ℝ] ℝ

/-- The arithmetic row may be a prime power or a reflected product. -/
def residue (N n p : ℕ) : ℝ := if n % p = N % p then 1 else 0

def weightedRows {α : Type*} (N : ℕ) (rows : Finset α) (n : α → ℕ)
    (w : α → ℝ) : Average where
  toFun f := ∑ a ∈ rows, w a * f (residue N (n a))
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

def g (p : ℕ) : ℝ := 1 / (p - 1 : ℝ)

def hit (N p : ℕ) (ω : Outcome) : ℝ := if p ∣ N then 0 else ω p

def prefixMask (N : ℕ) : List ℕ → Outcome → ℝ
  | [] => fun _ => 1
  | p::I => extend (hit N) (prefixMask N I) p

def v : List ℕ → ℝ
  | [] => 1
  | p::I => (1-g p)*v I

def seven : List ℕ := [19,17,13,11,7,5,3]

theorem v_seven : v seven = 935/4096 := by norm_num [seven,v,g]

theorem g_pos {p : ℕ} (hp : 3 ≤ p) : 0 < g p ∧ g p < 1 := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold g
  exact ⟨div_pos one_pos (by linarith),(div_lt_one (by linarith : (0:ℝ) < p-1)).mpr
    (by linarith)⟩

theorem v_pos {I : List ℕ} (hi : ∀ p ∈ I, 3 ≤ p) : 0 < v (I ++ seven) := by
  induction I with
  | nil => rw [List.nil_append,v_seven]; norm_num
  | cons p I ih =>
    rw [List.cons_append,v]
    exact mul_pos (sub_pos.mpr (g_pos (hi p (List.mem_cons_self ..))).2)
      (ih fun q hq => hi q (List.mem_cons_of_mem _ hq))

structure Sample where
  N : ℕ
  Q : ℕ
  reflected : Bool
  key : ℝ
  C : ℝ
  μ : Average
  μ₀ : Average
  primes : List ℕ

namespace Sample
variable (D : Sample)

def L := log D.N

def M : ℝ := if D.reflected then 0.2814 else 1

def lam (j : ℕ) : ℝ := 1 / (2^j * 1000 * D.L^2)

def radius : ℝ := (if D.reflected then 0.19 else 0.089) * D.L

def horizon : ℝ := (if D.reflected then 0.485 else 0.496) * D.L

def logProduct (A : List ℕ) := log D.Q + (A.map (fun p => log p)).sum

def time (A : List ℕ) := D.horizon - D.logProduct A

def factor (A : List ℕ) : ℝ :=
  (D.Q.totient : ℝ) / (D.C * D.M) * (A.map (fun p => (p:ℝ)-1)).prod

def E (I A : List ℕ) :=
  SignedStep.measure (hit D.N) g D.lam (D.μ - D.μ₀) (D.factor A)
    (prefixMask D.N (I ++ seven)) A

def node (I A : List ℕ) := state D.key (D.time A) (v (I ++ seven)) (D.E I A)

theorem time_append (A : List ℕ) (p : ℕ) :
    D.time (A ++ [p]) = D.time A - log p := by simp [time,logProduct]; ring

theorem factor_append (A : List ℕ) (p : ℕ) :
    D.factor (A ++ [p]) = D.factor A / g p := by
  simp [factor,g,mul_assoc]

theorem transition (I A : List ℕ) (p : ℕ) (hp : 3 ≤ p) :
    (1+g p * D.lam (1+A.length)) * D.E (p::I) A =
      D.E I A - g p * D.E I (A ++ [p]) := by
  simp only [E,List.cons_append,prefixMask,factor_append]
  exact recurrence _ _ _ _ _ _ _ _ (g_pos hp).1.ne'

theorem forced (I A : List ℕ) (p : ℕ) (hp : p ∣ D.N) :
    D.E (p::I) A = D.E I A := by
  simp only [E,List.cons_append,prefixMask]
  exact inactive _ _ _ _ _ _ _ _ (fun _ => ite_eq_left hp)

/-- A1 is only needed for the coordinates actually expanded. -/
structure Estimates : Prop where
  positive : 0 < D.key
  odd : ∀ p ∈ D.primes, 3 ≤ p
  scale : ∀ (J : List ℕ) (p : ℕ) (I : List ℕ), D.primes = J ++ p :: I →
    log p ≤ D.key / v (I ++ seven) ∧ log p ≤ D.radius
  lattice : ∀ J I A, D.primes = J ++ I → A.Sublist J → (∀ p ∈ A, ¬ p ∣ D.N) →
    D.logProduct A ≤ D.horizon + D.radius → -D.E I A ≤ 1.005 * v (I ++ seven)
  spectrum : ∀ A, A.Sublist D.primes → (∀ p ∈ A, ¬ p ∣ D.N) →
    1 ≤ (D.node [] A).1 → |(D.node [] A).2| ≤ base (D.node [] A).1

def tree (D : Sample) : List ℕ → List ℕ → States
  | [], A => {D.node [] A}
  | p::I, A => insert (D.node (p::I) A) (tree D I A ∪
      if p ∣ D.N then ∅ else tree D I (A ++ [p]))

theorem node_mem (I A : List ℕ) : D.node I A ∈ D.tree I A := by
  cases I <;> simp only [tree] <;> simp

end Sample

theorem Coordinates.inherit_step {S T : States} {key : ℝ} (h : Coordinates key S) (hst : S ⊆ T)
    {s e : ℝ} (he : (s,e) ∈ S) (hs : 1 ≤ s) :
    |e| ≤ base s ∨
    ∃ t v g ρ p E A C : ℝ, 0 < v ∧ 0 < g ∧ g < 1 ∧ 0 ≤ ρ ∧
      (s,e) = state key t ((1-g)*v) E ∧ state key t v A ∈ T ∧
      (C = 0 ∨ state key (t-log p) v C ∈ T) ∧
      log p ≤ key / v ∧ -C ≤ 1.005*v ∧ (1+ρ)*E = A - g*C := by
  rcases h.2 s e he hs with hb | ⟨t,v,g,ρ,p,E,A,C,hv,hg,hg',hρ,h1,h2,h3,h4⟩
  · exact Or.inl hb
  exact Or.inr ⟨t,v,g,ρ,p,E,A,C,hv,hg,hg',hρ,h1,hst h2,h3.imp id (fun h => hst h),h4⟩

namespace Sample
variable {D : Sample}

/-- Every state in the tree of selected active primes satisfies either
the base estimate or the normalized signed recurrence. Below scale one
there is no further transition to verify. -/
theorem Estimates.coordinates (h : Estimates D) (I J A : List ℕ)
    (hIJ : D.primes = J ++ I) (hA : A.Sublist J) (ha : ∀ p ∈ A, ¬ p ∣ D.N) :
    Coordinates D.key (D.tree I A) := by
  induction I generalizing J A with
  | nil =>
    refine ⟨h.positive, ?_⟩
    intro s e he hs
    have hn : (s,e) = D.node [] A := by simpa [tree] using he
    have hsub : A.Sublist D.primes := by simpa [hIJ] using hA
    have hspec := h.spectrum A hsub ha
    rw [← hn] at hspec
    exact Or.inl (hspec hs)
  | cons p I ih =>
    have hij : D.primes = (J ++ [p]) ++ I := by simp [hIJ]
    have hp := h.odd p (by simp [hIJ])
    have hv : 0 < v (I ++ seven) := v_pos fun q hq => h.odd q
      (by simp [hij,hq])
    have hg := g_pos hp
    have hf := h.scale J p I hIJ
    have hA' := hA.append_right [p]
    have hi : D.tree I A ⊆ D.tree (p::I) A := by
      intro w hw
      rw [tree]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)
    have hc (hnd : ¬p ∣ D.N) : D.tree I (A ++ [p]) ⊆ D.tree (p::I) A := by
      intro w hw
      rw [tree,ite_eq_right hnd]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)
    have ha' (hnd : ¬p ∣ D.N) : ∀ q ∈ A ++ [p], ¬ q ∣ D.N := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ha q hq
      · simpa only [List.mem_singleton.mp hq] using hnd
    refine ⟨h.positive, ?_⟩
    intro s e he hs
    rw [tree,Finset.mem_insert,Finset.mem_union] at he
    rcases he with hn | ho | hu
    · have hm := hi (D.node_mem I A)
      have hstate : (s,e) = state D.key (D.time A) ((1-g p)*v (I ++ seven))
          (D.E (p::I) A) := hn
      right
      by_cases hd : p ∣ D.N
      · refine ⟨D.time A,v (I ++ seven),g p,0,p,D.E (p::I) A,D.E I A,0,hv,hg.1,hg.2,
          le_rfl,hstate,hm,Or.inl rfl,hf.1,?_,?_⟩
        · rw [neg_zero]; positivity
        · simp [D.forced I A p hd]
      have htime : 0 < D.time A := by
        have hst := congrArg Prod.fst hstate
        change s = D.time A / (D.key / ((1-g p)*v (I ++ seven))) at hst
        rw [hst] at hs
        have hk := h.positive
        have hV := sub_pos.mpr hg.2
        exact (div_pos_iff_of_pos_right (by positivity)).mp (lt_of_lt_of_le zero_lt_one hs)
      have hl : D.logProduct (A ++ [p]) ≤ D.horizon + D.radius := by
        have ht := D.time_append A p
        unfold time at *
        linarith only [ht,htime,hf.2]
      have hcap := h.lattice _ _ _ hij hA' (ha' hd) hl
      have hρ : 0 ≤ g p * D.lam (1 + A.length) := by
        apply mul_nonneg hg.1.le
        unfold lam
        positivity
      refine ⟨D.time A,v (I ++ seven),g p,g p * D.lam (1+A.length),p,
        D.E (p::I) A,D.E I A,D.E I (A ++ [p]),hv,hg.1,hg.2,hρ,hstate,hm,
        Or.inr ?_,hf.1,hcap,D.transition I A p hp⟩
      rw [← D.time_append]
      exact hc hd (D.node_mem I (A ++ [p]))
    · have hsub := hA.trans (List.sublist_append_left J [p])
      exact (ih _ _ hij hsub ha).inherit_step hi ho hs
    · split at hu
      · simp at hu
      · rename_i hd
        exact (ih _ _ hij hA' (ha' hd)).inherit_step (hc hd) hu hs

theorem Estimates.readings (h : Estimates D) :
    Readings (envelope (D.tree D.primes [])) :=
  (h.coordinates D.primes [] [] (by simp) (by simp) (by simp)).readings

theorem Estimates.root (h : Estimates D) {b : Bool} {i : ℕ}
    (hi : start b ≤ i) (hi' : i ≤ 180) (hs : x i ≤ (D.node D.primes []).1) :
    signed b (D.node D.primes []).2 ≤ (points b i : ℝ) / 1000000000 :=
  (le_envelope (D.node_mem D.primes []) le_rfl).trans (h.readings.at_grid hi hi' hs)

end Sample
end SpectralChen.Resolvent

#print axioms SpectralChen.Resolvent.Sample.Estimates.root
