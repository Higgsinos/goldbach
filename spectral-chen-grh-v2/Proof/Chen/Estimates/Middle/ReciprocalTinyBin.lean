import Chen.Estimates.Middle.ReciprocalSmallDebit

/-! Validating the reciprocal mass on each logarithmic bin of width 1/32. -/
noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Intervals.Rows.Ordered.Grid
set_option maxHeartbeats 1500000
variable {n m b d i : ℕ}

def audit (n m b : ℕ) : List ℕ → Bool
  | [] => decide (m=n)
  | d::ds => decide (factorOK m d ∧ n+2 ≤ m ∧ charge m d ≤ b) &&
      audit n (m-2) (b-charge m d) ds

lemma audit_bound (ds : List ℕ) (h : audit n m b ds = true)
    (hn : 2 ≤ n) (ho : m%2=1) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ n < p ∧ p ≤ m) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (b:ℝ)/scale := by
  induction ds generalizing m b s with
  | nil =>
    have he : m=n := of_decide_eq_true h
    have hz : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by have := hs p hp;omega)
    rw [hz,sum_empty]
    positivity
  | cons d ds ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hd,hm,hb⟩,h⟩ := h
    have hh := ih h (by omega) (s.erase m) (by
      intro p hp
      obtain ⟨h₀,hp⟩ := mem_erase.mp hp
      obtain ⟨h₁,h₂,h₃⟩ := hs p hp
      have := Nat.odd_iff.mp (h₁.odd_of_ne_two (by omega))
      exact ⟨h₁,h₂,by omega⟩)
    rw [Nat.cast_sub hb,sub_div] at hh
    by_cases hm' : m ∈ s
    · rw [←sum_erase_add _ _ hm']
      linarith only [hh,charge_le (by omega) (hs m hm').1 hd]
    rw [erase_eq_of_notMem hm'] at hh
    linarith only [hh,show 0 ≤ (charge m d:ℝ)/scale by positivity]

def fitBin (i n m : ℕ) : Bool :=
  let a := Nat.log2 n
  let c := Nat.log2 (m+2)+1
  decide (2 ≤ n ∧ m%2=1 ∧ 2^a ≤ n ∧ m+2 ≤ 2^c ∧
    32*hiLog n a ≤ i*scale ∧ (i+1)*scale < 32*loLog (m+2) c)

def Band (i b : ℕ) : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
    exp (i/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((i:ℝ)+1)/32)) →
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (b:ℝ)/10000000000

lemma band_ok (ds : List ℕ) (h : fitBin i n m = true) (ha : audit n m b ds = true) :
    Band i b := by
  unfold fitBin at h
  obtain ⟨hn,ho,hl,hu,h₁,h₂⟩ := of_decide_eq_true h
  have hn' : (n:ℝ) ≤ exp ((i:ℝ)/32) := by
    rw [← log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]
    apply (log_hi hl).trans
    rw [div_le_div_iff₀ scale_pos (by norm_num),mul_comm]
    exact_mod_cast h₁
  have hm' : exp (((i:ℝ)+1)/32) < (↑(m+2:ℕ):ℝ) := by
    rw [← lt_log_iff_exp_lt (by positivity : 0 < (↑(m+2:ℕ):ℝ))]
    apply lt_of_lt_of_le _ (log_lo (by omega) hu)
    rw [div_lt_div_iff₀ (by norm_num) scale_pos,mul_comm _ (32:ℝ)]
    exact_mod_cast h₂
  intro s hs
  have hr : ∀ p ∈ s, p.Prime ∧ n < p ∧ p ≤ m := by
    intro p hp
    obtain ⟨hp,h₃,h₄⟩ := hs p hp
    have hl' : n < p := by exact_mod_cast hn'.trans_lt h₃
    have hu' : p < m+2 := by exact_mod_cast h₄.trans_lt hm'
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact ⟨hp,hl',by omega⟩
  simpa only [scale,Nat.cast_ofNat] using audit_bound ds ha hn ho s hr

end SignedReflection.Reciprocal.Small
