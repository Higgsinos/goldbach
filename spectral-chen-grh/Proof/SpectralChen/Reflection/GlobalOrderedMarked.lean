import SpectralChen.Clocks.GlobalLaneSplit

/-! One genuine marked prime, for a monotone price depending on its rounded shift. -/
noncomputable section
namespace SpectralChen.Lanes
open SignedReflection.Targets Real Finset
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra grid_bound)

variable {K i j l : ℕ}

theorem shift_decompose (W : ℕ → ℝ) (hi : i < l) (hj : l ≤ j) :
    W l = ∑ r ∈ Ioc i j,
      if r ≤ l then W r - (if r = i+1 then 0 else W (r-1)) else 0 := by
  rw [← sum_filter,show (Ioc i j).filter (fun r => r ≤ l) = Ioc i l by
    ext r; simp only [mem_filter,mem_Ioc]; omega]
  have h : i+1 ≤ l := hi
  clear hj hi
  induction l,h using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    rw [sum_Ioc_succ_top (by omega),← ih,ite_eq_right (by omega),Nat.add_sub_cancel]
    ring

theorem shift_abel (s : Finset ℕ) (f : ℕ → ℕ) (a W : ℕ → ℝ)
    (hs : ∀ p ∈ s, i < f p ∧ f p ≤ j) :
    (∑ p ∈ s, a p * W (f p)) = ∑ r ∈ Ioc i j,
      (W r - (if r = i+1 then 0 else W (r-1))) *
      ∑ p ∈ s.filter (fun p => r ≤ f p), a p := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=Ioc i j)]
  refine sum_congr rfl fun p hp => ?_
  rw [shift_decompose W (hs p hp).1 (hs p hp).2,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split <;> ring

theorem tick_tail (K : ℕ) (hi : i < l) (hj : l ≤ j) :
    (∑ k ∈ (Ioc i j).filter (fun k => l ≤ k),
      (val (tick K k) + if k = j then val (extra K j) else 0)) =
      val ((∑ k ∈ Ioc (l-1) j, tick K k) + extra K j) := by
  rw [show (Ioc i j).filter (fun k => l ≤ k) = Ioc (l-1) j by
    ext k; simp only [mem_filter,mem_Ioc];omega]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_Ioc.mpr ⟨by omega,le_rfl⟩)]
  unfold val
  rw [Nat.cast_add,add_div,Nat.cast_sum,sum_div]

theorem marked_bound_base (G : GRH) (hK : K ∣ 32) (hk : 0 < K)
    (hL : 4.875 ≤ (i:ℝ)/K) (hij : i < j) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/K))
    (W : ℕ → ℝ) (hW : ∀ l, 0 ≤ W l) (hm : Monotone W) :
    (∑ p ∈ s, W (shift K p)/((p:ℝ)-1)) ≤
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j := by
  have hbase : K*153/32 ≤ i := by
    have hh : (153:ℝ)/32 ≤ (i:ℝ)/K := by linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hh
    have he : K*153 ≤ i*32 := by rw [Nat.mul_comm K]; exact_mod_cast hh
    exact (Nat.div_le_div_right (c:=32) he).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])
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
    have hf := grid_bound G hK hk (show K*153/32 ≤ r-1 by omega)
      (show r-1 ≤ j by omega) (s.filter (fun p => r ≤ shift K p)) (by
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

theorem marked_bound (G : GRH) (hK : K ∣ 32) (hk : 0 < K)
    (hL : 9.875 ≤ (i:ℝ)/K) (hij : i < j) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/K))
    (W : ℕ → ℝ) (hW : ∀ l, 0 ≤ W l) (hm : Monotone W) :
    (∑ p ∈ s, W (shift K p)/((p:ℝ)-1)) ≤
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j :=
  marked_bound_base G hK hk (by linarith) hij s hs W hW hm

end SpectralChen.Lanes
