import SpectralChen.Reflection.GlobalOrderedMarked
import Chen.Estimates.Early.ReciprocalMicroMask
import SpectralChen.Transfer.GlobalResolventMicroTable

/-! The first portion is charged from the actual logarithmic boxes.
Beyond the tabulation endpoint a single Abel charge pays the transform. -/
noncomputable section
namespace SpectralChen.Lanes
open SignedReflection.Targets Real Finset
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra up up_le)
variable {K i j l : ℕ}

theorem marked_far (G : GRH) (hK : 13*K ≤ i) (hk : 0 < K)
    (hL : 4.875 ≤ (i:ℝ)/K) (hij : i < j) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/K))
    (W : ℕ → ℝ) (hW : ∀ l, 0 ≤ W l) (hm : Monotone W) :
    (∑ p ∈ s, W (shift K p)/((p:ℝ)-1)) ≤
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j := by
  have hshift (p : ℕ) (hp : p ∈ s) : i < shift K p ∧ shift K p ≤ j := by
    obtain ⟨hp,h₁,h₂⟩ := hs p hp
    rw [← not_le,shift_le hk hp.pos,shift_le hk hp.pos]
    exact ⟨h₁.not_ge,h₂⟩
  have hratio (p : ℕ) (hp : p ∈ s) : W (shift K p)/((p:ℝ)-1) ≤
      1/((p:ℝ)-2) * W (shift K p) := by
    have h : 2 < (p:ℝ) := by linarith only [hL,(hs p hp).2.1,add_one_le_exp ((i:ℝ)/K)]
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (hW _) (by linarith) (by linarith)
  let a := fun k => val (tick K k) + if k = j then val (extra K j) else 0
  have he : (∑ k ∈ Ioc i j, a k * W k) =
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j := by
    simp only [a,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      ite_eq_left (mem_Ioc.mpr ⟨hij,le_rfl⟩)]
  refine (sum_le_sum hratio).trans ?_
  rw [← he,shift_abel _ _ _ _ hshift,shift_abel (Ioc i j) (fun x => x) a W
    (fun _ h => mem_Ioc.mp h)]
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ ?_
  · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
    change _ ≤ ∑ k ∈ (Ioc i j).filter (fun k => r ≤ k), a k
    unfold a
    rw [tick_tail K h₁ h₂]
    have hf := SpectralChen.Intervals.Rows.Ordered.Grid.far_interval G hk (show 13*K ≤ r-1 by omega)
      (show r-1 ≤ j by omega) (by omega) (s.filter (fun p => r ≤ shift K p)) (by
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        obtain ⟨hp,hl,hu⟩ := hs p hp
        have ht : r-1 < shift K p := by omega
        rw [← not_le,shift_le hk hp.pos,not_le] at ht
        exact ⟨hp,(exp_lt_exp.mpr (by linarith)).trans hl,ht,hu⟩)
    simpa only [val,S,Nat.cast_pow,Nat.cast_ofNat] using hf
  apply sub_nonneg.mpr
  split
  · exact hW _
  exact hm (Nat.sub_le _ _)


namespace Fine
open SignedReflection.Reciprocal.Micro (raw raw_bound)
open SpectralChen.Resolvent.Finite (lower prec lower_le prec_pos)
set_option maxHeartbeats 1300000

def bottom (i : ℕ) := max 1 (lower i 64 / prec)
def square (i : ℕ) := SpectralChen.Intervals.Rows.Ordered.Grid.up (S * raw i) (10000000000 * bottom i)
def prime (i : ℕ) := SpectralChen.Intervals.Rows.Ordered.Grid.up (S * raw i * (bottom i+1)) (10000000000 * bottom i)

theorem bottom_pos (i : ℕ) : 0 < (bottom i:ℝ) :=
  Nat.cast_pos.mpr (Nat.succ_le_iff.mp (le_max_left 1 _))

theorem lower_edge (i : ℕ) : (bottom i:ℝ) ≤ exp ((i:ℝ)/64) := by
  rw [bottom,Nat.cast_max,Nat.cast_one]
  refine max_le (one_le_exp (by positivity)) ?_
  apply (Nat.cast_div_le).trans
  have hh := lower_le i (by decide : 0 < 64)
  rw [Nat.cast_ofNat] at hh
  rw [div_le_iff₀ prec_pos,mul_comm]
  exact hh

theorem square_le (i : ℕ) :
    (raw i:ℝ)/10000000000 / bottom i ≤ val (square i) := by
  have hb := bottom_pos i
  have hs := positive
  have h := SpectralChen.Intervals.Rows.Ordered.Grid.up_le (S * raw i) (10000000000 * bottom i)
    (Nat.mul_pos (by decide) (Nat.cast_pos.mp hb))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [val,square,le_div_iff₀ hs]
  exact le_trans (le_of_eq (by ring)) h

theorem prime_le (i : ℕ) :
    (raw i:ℝ)/10000000000 * (1+1/(bottom i:ℝ)) ≤ val (prime i) := by
  have hb := bottom_pos i
  have hs := positive
  have h := SpectralChen.Intervals.Rows.Ordered.Grid.up_le (S * raw i * (bottom i+1)) (10000000000 * bottom i)
    (Nat.mul_pos (by decide) (Nat.cast_pos.mp hb))
  push_cast at h
  rw [val,prime,le_div_iff₀ hs]
  apply le_trans _ h
  field_simp
  exact le_of_eq (by ring)

theorem box (h : 96 ≤ i) (hu : i < 834) (s : Finset ℕ)
    (hp : ∀ q ∈ s, q.Prime ∧ shift 64 q = i+1) :
    (∑ q ∈ s, 1/((q:ℝ)-1)) ≤ val (prime i) ∧
    (∑ q ∈ s, 1/((q:ℝ)*((q:ℝ)-1))) ≤ val (square i) := by
  have hf : ∀ q ∈ s, q.Prime ∧ exp (i/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp (((i:ℝ)+1)/64) := by
    intro q hq
    obtain ⟨hpr,hj⟩ := hp q hq
    have hi := shift_le (r:=i) (by decide : 0 < 64) hpr.pos
    have hj' := shift_le (r:=i+1) (by decide : 0 < 64) hpr.pos
    rw [Nat.cast_ofNat] at hi
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hj'
    exact ⟨hpr,lt_of_not_ge (mt hi.mpr (by omega)),hj'.mp hj.le⟩
  have hr := raw_bound h hu s hf
  have hb (q : ℕ) (hq : q ∈ s) : (bottom i:ℝ) ≤ (q:ℝ)-1 := by
    have ht : bottom i < q := by exact_mod_cast (lower_edge _).trans_lt (hf q hq).2.1
    have hu : (bottom i:ℝ)+1 ≤ q := by exact_mod_cast ht
    linarith
  have hb' := bottom_pos i
  constructor
  · apply le_trans _ ((mul_le_mul_of_nonneg_right hr
      (show 0 ≤ 1+1/(bottom i:ℝ) by positivity)).trans (prime_le i))
    rw [sum_mul]
    refine sum_le_sum fun q hq => ?_
    have h' := hb q hq
    have hq₁ : 0 < (q:ℝ)-1 := hb'.trans_le h'
    have hq₂ : 0 < (q:ℝ) := by linarith
    field_simp
    linarith
  · apply le_trans _ ((div_le_div_of_nonneg_right hr hb'.le).trans (square_le i))
    rw [sum_div]
    refine sum_le_sum fun q hq => ?_
    have h' := hb q hq
    have hq₁ : 0 < (q:ℝ)-1 := hb'.trans_le h'
    have hq₂ : 0 < (q:ℝ) := by linarith
    field_simp
    linarith

#print axioms box
#print axioms marked_far
end Fine
end SpectralChen.Lanes
