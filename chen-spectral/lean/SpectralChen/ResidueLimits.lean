import SpectralChen.Progressions
import Mathlib.Topology.Algebra.Order.Field

/-!
# From progression errors and Mellin kernels to matrix elements

The exceptional amplitude is a single real number at each N. It is
kept inside the signed divisor sum and is never estimated separately
for the different multiples of its conductor.
-/

noncomputable section
namespace SpectralChen.Matrix
open Filter Wave
open scoped Topology Classical

def density (N : ℕ) : ℝ := singularSeries N / Real.log N
def volume (N : ℕ) : ℝ := (N : ℝ) / (2 * Real.log N)

lemma normal (N : ℕ) : H N = volume N * density N := by
  unfold H scale volume density
  rw [div_mul_div_comm]
  ring_nf

def moduli (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => Nat.Coprime q N ∧ len N q < 1/2 - gap)

theorem sub_moduli {b : Band} (hb : b.size ≤ 1/2 - gap) (N : ℕ) :
    b.mods N ⊆ moduli N := by
  intro q hq
  obtain ⟨hq',_,hc,hx⟩ := Band.mem.mp hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hq', hc, hx.trans_le hb⟩

def response (b : Band) (E : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, b.cf N q * E N q) / H N

def normError (E : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ q ∈ moduli N, (q.divisors.card : ℝ)^2 * |E N q|) / H N

theorem bounded_zero {u v : ℕ → ℝ}
    (hv : Tendsto v evenInfinity (𝓝 0))
    (h : ∀ᶠ N in evenInfinity, |u N| ≤ v N) : Tendsto u evenInfinity (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hv.eventually (gt_mem_nhds hε)] with N hN hlt
  rw [Real.dist_eq, sub_zero]
  exact hN.trans_lt hlt

theorem response_zero {b : Band} (hb : b.size ≤ 1/2 - gap) {E : ℕ → ℕ → ℝ}
    (he : Tendsto (normError E) evenInfinity (𝓝 0)) :
    Tendsto (response b E) evenInfinity (𝓝 0) := by
  obtain ⟨C,hC,hb'⟩ := b.cf_bound
  refine bounded_zero (v := fun N => C * normError E N)
    (by simpa using he.const_mul C) ?_
  filter_upwards [eventually_even_ge 2] with N hN
  have hp := H_pos hN
  rw [response,normError,abs_div,abs_of_pos hp,← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hp.le
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (sub_moduli hb N)
    (fun q _ _ => mul_nonneg hC (mul_nonneg (sq_nonneg _) (abs_nonneg (E N q)))))
  refine Finset.sum_le_sum fun q _ => ?_
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb' N q) (abs_nonneg _)

def mass (f : Sample) (N : ℕ) : ℝ := (∑ m ∈ center N, f N m) / volume N

def kernel (b : Band) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, b.cf N q / (q.totient : ℝ)) / density N

def slice (b : Band) (r : ℕ → ℕ) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, if r N ∣ q then b.cf N q / (q.totient : ℝ) else 0) / density N

/-- The normalized scalar and its multiples-of-conductor restriction. -/
structure Mellin (b : Band) (z : ℝ) : Prop where
  main : Tendsto (kernel b) evenInfinity (𝓝 z)
  multiples : ∀ r, Tendsto r evenInfinity atTop →
    Tendsto (slice b r) evenInfinity (𝓝 0)

/-- The real exceptional coefficient has already absorbed its value at N. -/
def error (f : Sample) (r : ℕ → ℕ) (E : ℕ → ℝ) (N q : ℕ) : ℝ :=
  progression f N q -
    ((∑ m ∈ center N, f N m) + if r N ∣ q then volume N * E N else 0) /
      (q.totient : ℝ)

/-- The main coefficient, one bounded amplitude and a weighted error
over all progression moduli below the common threshold. A missing
exception can be represented by conductor N+1 and zero amplitude. -/
structure Distribution (f : Sample) (x : ℝ) : Prop where
  principal : Tendsto (mass f) evenInfinity (𝓝 x)
  estimate : ∃ (r : ℕ → ℕ) (E : ℕ → ℝ) (C : ℝ),
    Tendsto r evenInfinity atTop ∧ (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
    Tendsto (normError (error f r E)) evenInfinity (𝓝 0)

theorem decompose (f : Sample) (b : Band) (r : ℕ → ℕ) (E : ℕ → ℝ)
    {N : ℕ} (hN : 1 < N) :
    bracket f b.weight N =
      mass f N * kernel b N + E N * slice b r N + response b (error f r E) N := by
  have hv : volume N ≠ 0 := by
    intro h
    have hh := H_pos hN
    rw [normal,h,zero_mul] at hh
    exact lt_irrefl _ hh
  have eq : ∀ q : ℕ, b.cf N q * progression f N q =
      (∑ m ∈ center N, f N m) * (b.cf N q / q.totient) +
      volume N * E N * (if r N ∣ q then b.cf N q / (q.totient : ℝ) else 0) +
      b.cf N q * error f r E N q := by
    intro q
    unfold error
    split <;> ring
  rw [by_modulus]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    add_div,add_div, response, kernel, slice, mass, normal,div_mul_div_comm]
  congr 2
  rw [mul_assoc, mul_div_mul_left _ _ hv, mul_div_assoc]

theorem Distribution.pair {f : Sample} {x : ℝ} (hf : Distribution f x)
    {b : Band} {z : ℝ} (hb : b.size ≤ 1/2 - gap) (hz : Mellin b z) :
    Tendsto (bracket f b.weight) evenInfinity (𝓝 (x*z)) := by
  obtain ⟨r,E,C,hr,he,ht⟩ := hf.estimate
  have hx : Tendsto (fun N => E N * slice b r N) evenInfinity (𝓝 0) := by
    refine bounded_zero (v := fun N => C * |slice b r N|)
      (by simpa using (hz.multiples r hr).abs.const_mul C) ?_
    filter_upwards [he] with N hN
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)
  have h := ((hf.principal.mul hz.main).add hx).add (response_zero hb ht)
  rw [add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_even_ge 2] with N hN
  exact (decompose f b r E hN).symm

end SpectralChen.Matrix
