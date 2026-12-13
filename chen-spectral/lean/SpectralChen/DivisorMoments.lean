import SpectralChen.DivisorExpansion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FunProp

/-!
# A pair of logarithmic differences grouped by least common multiple

All coefficients below are attached to the actual integer graph. The length
of the product is bounded by the sum of the two primitive support lengths.
-/

noncomputable section

namespace SpectralChen.Wave
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- A continuous primitive with a specified right endpoint. -/
structure Cut where
  phi : ℝ → ℝ
  stop : ℝ
  pos : 0 ≤ stop
  cont : Continuous phi
  vanish : ∀ x, stop ≤ x → phi x = 0

namespace Cut

def term (f : Cut) (N d : ℕ) : ℝ := (μ d : ℝ) * f.phi (len N d)
def read (f : Cut) (N m : ℕ) : ℝ := ∑ d ∈ m.divisors, f.term N d

def coeff (f g : Cut) (N q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
    if Nat.lcm d e = q then f.term N d * g.term N e else 0

def linear (t h : ℝ) (ht : 0 ≤ t) : Cut where
  phi x := max (t-x) 0 / h
  stop := t
  pos := ht
  cont := by fun_prop
  vanish x hx := by simp [max_eq_right (sub_nonpos.mpr hx)]

def pA : Cut := linear a (Real.sqrt a) a_pos.le
def pB : Cut := linear b (Real.sqrt a) b_pos.le
def pU : Cut := linear c (Real.sqrt c) c_pos.le
def pV : Cut where
  phi x := ((alpha-beta*e) * max (e-x) 0 + beta/2 * max (e-x) 0 ^ 2 -
    j * max (c-x) 0) / Real.sqrt c
  stop := e
  pos := c_pos.le.trans c_le_e
  cont := by fun_prop
  vanish x hx := by
    simp [max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr (c_le_e.trans hx))]

lemma linear_read (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t h : ℝ) (ht : 0 ≤ t) :
    (linear t h ht).read N m = X (lengths N m) t / h := by
  simp only [read,term,linear,X_divisors N hm,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem readA (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pA.read N m = A (lengths N m) := linear_read N hm _ _ _

theorem readB (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pB.read N m = B (lengths N m) := linear_read N hm _ _ _

theorem readU (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pU.read N m = U (lengths N m) := linear_read N hm _ _ _

theorem readV (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pV.read N m = V (lengths N m) := by
  simp only [V,rawV,X_divisors N hm,Y_divisors N hm,read,term,pV,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma term_nonzero {f : Cut} {N d : ℕ} (h : f.term N d ≠ 0) :
    Squarefree d ∧ len N d < f.stop := by
  constructor
  · by_contra hn
    apply h
    simp [term,moebius_eq_zero_of_not_squarefree hn]
  · by_contra! hn
    apply h
    simp [term,f.vanish _ hn]

lemma lcm_squarefree {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hd.ne_zero he.ne_zero)]
  intro p
  rw [Nat.factorization_lcm hd.ne_zero he.ne_zero,Finsupp.sup_apply]
  exact sup_le (hd.natFactorization_le_one _) (he.natFactorization_le_one _)

lemma len_lcm (N : ℕ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    len N (Nat.lcm d e) ≤ len N d + len N e := by
  rw [← len_mul N hd he]
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg _)
  apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd he))
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd)
    (Nat.pos_of_ne_zero he)) (Nat.lcm_dvd_mul _ _)

theorem coeff_support {f g : Cut} {N q : ℕ} (h : f.coeff g N q ≠ 0) :
    Squarefree q ∧ len N q < f.stop + g.stop := by
  unfold coeff at h
  obtain ⟨d,_,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  split at hu
  · subst q
    obtain ⟨hs,hx⟩ := term_nonzero (left_ne_zero_of_mul hu)
    obtain ⟨ht,hy⟩ := term_nonzero (right_ne_zero_of_mul hu)
    exact ⟨lcm_squarefree hs ht,
      lt_of_le_of_lt (len_lcm N hs.ne_zero ht.ne_zero) (add_lt_add hx hy)⟩
  · contradiction

lemma term_bound (f : Cut) : ∃ B : ℝ, 0 ≤ B ∧ ∀ N d : ℕ, |f.term N d| ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := f.stop)).exists_bound_of_continuousOn
      f.cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun N d => ?_⟩
  have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [term,abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hm)
  rcases le_total (len N d) f.stop with hx|hx
  · rw [← Real.norm_eq_abs]
    exact (hC _ ⟨len_nonneg N d,hx⟩).trans (le_max_left _ _)
  · rw [f.vanish _ hx,abs_zero]
    exact le_max_right _ _

theorem coeff_bound (f g : Cut) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N q : ℕ,
    |f.coeff g N q| ≤ C * (q.divisors.card : ℝ)^2 := by
  obtain ⟨B,hB,hf⟩ := f.term_bound
  obtain ⟨D,hD,hg⟩ := g.term_bound
  refine ⟨B*D,mul_nonneg hB hD,fun N q => ?_⟩
  unfold coeff
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ q.divisors, ∑ _u ∈ q.divisors, B * D := by
      refine Finset.sum_le_sum fun d _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro u _
      split
      · rw [abs_mul]
        exact mul_le_mul (hf N d) (hg N u) (abs_nonneg _) hB
      · rw [abs_zero]
        exact mul_nonneg hB hD
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

lemma collect_aux (f g : Cut) (N : ℕ) {q m : ℕ} (hq : q ∈ m.divisors) :
    f.coeff g N q = ∑ d ∈ m.divisors, ∑ u ∈ m.divisors,
      if Nat.lcm d u = q then f.term N d * g.term N u else 0 := by
  have hn := Nat.pos_of_mem_divisors hq
  have hsub : q.divisors ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors hq),
      (Nat.mem_divisors.mp hq).2⟩
  unfold coeff
  trans ∑ d ∈ q.divisors, ∑ u ∈ m.divisors,
    if Nat.lcm d u = q then f.term N d * g.term N u else 0
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_subset hsub ?_
    intro u _ hu
    rw [ite_eq_right]
    intro h
    exact hu (Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_right d u,hn.ne'⟩)
  · apply Finset.sum_subset hsub
    intro d _ hd
    refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
    intro h
    exact hd (Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_left d u,hn.ne'⟩)

theorem read_mul (f g : Cut) (N m : ℕ) :
    f.read N m * g.read N m = ∑ q ∈ m.divisors, f.coeff g N q := by
  rw [Finset.sum_congr rfl (fun q (hq : q ∈ m.divisors) => collect_aux f g N hq),
    Finset.sum_comm (s := m.divisors) (t := m.divisors)]
  unfold read
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hmem : Nat.lcm d u ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd)
      (Nat.dvd_of_mem_divisors hu), (Nat.mem_divisors.mp hd).2⟩
  simp [hmem]

end Cut
end SpectralChen.Wave
