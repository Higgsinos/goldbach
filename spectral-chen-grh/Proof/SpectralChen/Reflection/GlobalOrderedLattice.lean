import SpectralChen.Reflection.GlobalOrderedMultiplicity
import SpectralChen.Reflection.GlobalOrderedTest

/-! The support and lattice bound used for the negative part of (T1). -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real
variable (c : Cell) {N p k : ℕ} {D : ℝ} {F : ℕ → ℝ}

def P (D : ℝ) := ∏ p ∈ primes D, p

theorem prime_unit (hD : 2 ≤ D) (hp : p.Prime) (hl : D < p) :
    p.Coprime (2 * P D) := by
  rw [Nat.coprime_mul_iff_right,P,Nat.coprime_prod_right_iff]
  have h : ∀ r : ℕ, r.Prime → (r:ℝ) ≤ D → p.Coprime r := by
    intro r hr hle
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hl.not_ge ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd ▸ hle)
  refine ⟨h 2 Nat.prime_two (by simpa),fun r hr => ?_⟩
  obtain ⟨hm,hr',_⟩ := mem_filter.mp hr
  exact h r hr' ((Nat.le_floor_iff (by linarith : 0 ≤ D)).mp
    (Nat.lt_succ_iff.mp (mem_range.mp hm)))

theorem long_gt (hp : p ∈ c.long) : exp (c.Y-c.h) < p := by
  obtain ⟨_,hpr,hl,_⟩ := mem_filter.mp hp
  exact (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : 0 < (p:ℝ))).mp hl

theorem sample_unit (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    {i : Triple} (hi : i ∈ c.sample N) : 0 < prod i ∧ (prod i).Coprime (2 * P c.z) := by
  obtain ⟨hq,hm⟩ := mem_product.mp hi
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨_,hq',hz',_⟩ := mem_filter.mp hq
  have h (r : ℕ) (h : r ∈ c.long) := prime_unit hz (mem_filter.mp h).2.1
    ((exp_le_exp.mpr ha).trans_lt (c.long_gt h))
  refine ⟨Nat.mul_pos (Nat.mul_pos hq'.pos (mem_filter.mp hr).2.1.pos)
    (mem_filter.mp hs).2.1.pos,?_⟩
  rw [prod,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
  exact ⟨⟨prime_unit hz hq' hz',h _ hr⟩,h _ hs⟩

def lattice (N : ℕ) (D : ℝ) := (range N).filter fun u : ℕ =>
  0 < u ∧ u.Coprime (2 * P D)

def latticeSum (N : ℕ) (D : ℝ) (F : ℕ → ℝ) :=
  ∑ u ∈ lattice N D, w ((u:ℝ)/N) * F u

theorem density_zero (hn : 0 < N) {i : Triple} (hi : N ≤ prod i) :
    c.density N i = 0 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hu : 1 ≤ (prod i:ℝ)/N := (one_le_div hn').mpr (by exact_mod_cast hi)
  have hw : w ((prod i:ℝ)/N) = 0 := by
    unfold w
    split
    · rename_i h
      rw [le_antisymm h.2 hu]
      norm_num
    rfl
  exact le_antisymm (by simpa [hw] using c.density_le N i) (c.density_nonneg N i)

theorem lattice_bound (hn : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hk : ∀ u, (c.fiber N u).card ≤ k) (hF : ∀ u, 0 ≤ F u) :
    c.L N F ≤ (k:ℝ) * (c.b/4) * latticeSum N c.z F := by
  let A := (c.sample N).filter fun i => prod i < N
  have hs : A ⊆ c.sample N := filter_subset _ _
  have hm : ∀ i ∈ A, prod i ∈ lattice N c.z := fun i hi =>
    mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hi).2,c.sample_unit hz ha (hs hi)⟩
  unfold L latticeSum
  rw [← sum_subset hs (by
    intro i hi h
    have hle : N ≤ prod i := le_of_not_gt (fun ht => h (mem_filter.mpr ⟨hi,ht⟩))
    rw [c.density_zero hn hle,zero_mul]),← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun u _ => ?_
  let T := A.filter (fun i => prod i = u)
  have hc : T.card ≤ k := (card_le_card (show T ⊆ c.fiber N u from fun _ h =>
    mem_filter.mpr ⟨hs (mem_filter.mp h).1,(mem_filter.mp h).2⟩)).trans (hk u)
  have hw := (c.W_bounds ((u:ℝ)/N)).1.trans (c.W_bounds _).2
  have hb : 0 ≤ c.b/4 := by have := c.bpos; positivity
  calc
    _ ≤ ∑ _i ∈ T, c.b/4 * w ((u:ℝ)/N) * F u := by
      refine sum_le_sum fun i hi => ?_
      have hd := c.density_le N i
      rw [(mem_filter.mp hi).2] at hd ⊢
      exact mul_le_mul_of_nonneg_right hd (hF u)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb) hw) (hF u)

theorem separated_test (hn : 0 < N) (hl : log N ≤ c.b) (hz : 2 ≤ c.z)
    (ha : c.Z ≤ c.Y-c.h) (hs : c.b - 2*c.Y ≤ c.Y-c.h)
    (hD : 0 ≤ D) (ht : c.Target N D F) :
    tripleWeight .first N c.z c.y ≤ c.b * D + c.L N F +
      c.b/2 * latticeSum N c.z (negative F) := by
  refine (c.T1 hl hD ht).trans (add_le_add le_rfl ?_)
  have h := c.lattice_bound hn hz ha (c.fiber_two hs N)
    (show ∀ u, 0 ≤ negative F u from fun u => le_max_right _ _)
  convert h using 1
  push_cast
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
