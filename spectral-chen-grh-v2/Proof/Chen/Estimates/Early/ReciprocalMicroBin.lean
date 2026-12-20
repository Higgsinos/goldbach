import Chen.Estimates.Early.ReciprocalMicroAudit

noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset Real
open SpectralChen.Intervals.Rows.Ordered.Grid (scale charge charge_le scale_pos)
open SignedReflection.Reciprocal.Small (factorOK hiLog loLog log_hi log_lo)
set_option maxHeartbeats 1400000
variable {i n m b z w k t : ℕ}

def valid (i n m b w : ℕ) : Bool :=
  let a := Nat.log2 n
  let c := Nat.log2 (m+2)+1
  decide (2 ≤ n ∧ n%2=1 ∧ m%2=1 ∧ 2^a ≤ n ∧ m+2 ≤ 2^c ∧
    64*hiLog n a ≤ i*scale ∧ (i+1)*scale < 64*loLog (m+2) c) &&
    audit m b n 0 0 w ((m-n)/2)

def Band (i b : ℕ) : Prop := ∀ j : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ cls p = j ∧
    exp (i/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((i:ℝ)+1)/64)) →
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (lane b j:ℝ)/10000000000

lemma certified (h : valid i n m b w = true) : Band i b := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hn,ho,ho',hl,hu,h₁,h₂⟩,ha⟩ := h
  have hn' : (n:ℝ) ≤ exp ((i:ℝ)/64) := by
    rw [← log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]
    apply (log_hi hl).trans
    rw [div_le_div_iff₀ scale_pos (by norm_num),mul_comm]
    exact_mod_cast h₁
  have hm' : exp (((i:ℝ)+1)/64) < (↑(m+2:ℕ):ℝ) := by
    rw [← lt_log_iff_exp_lt (by positivity : 0 < (↑(m+2:ℕ):ℝ))]
    apply lt_of_lt_of_le _ (log_lo (by omega) hu)
    rw [div_lt_div_iff₀ (by norm_num) scale_pos,mul_comm _ (64:ℝ)]
    exact_mod_cast h₂
  obtain ⟨r,_,hr,hb,ht⟩ := supply ho (show Supply n 0 0 ∅ by simp [Supply]) ha
  intro j s hs
  have hsub : s ⊆ r.filter (fun p => cls p = j) := by
    intro p hp
    obtain ⟨hp,he,h₃,h₄⟩ := hs p hp
    have hl' : n < p := by exact_mod_cast hn'.trans_lt h₃
    have hu' : p < m+2 := by exact_mod_cast h₄.trans_lt hm'
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact mem_filter.mpr ⟨hr p hp (by omega) hl' (by omega),he⟩
  have he : lane b j = ∑ p ∈ r.filter (fun p => cls p = j), fee p := by
    rw [lane,←hb,read_any (by decide : 0 < chunk) fee cls j ht,sum_filter]
  rw [he,Nat.cast_sum,sum_div]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun p => (fee p:ℝ)/10000000000) (fun _ _ _ => by positivity))
  exact sum_le_sum (fun p hp => by
    have hpr := (hs p hp).1
    simpa only [fee,scale,Nat.cast_ofNat] using charge_le hpr.pos hpr (Or.inl rfl : (0:ℕ)=0 ∨
      1 < 0 ∧ 0 < p ∧ p%0=0))

end SignedReflection.Reciprocal.Micro
