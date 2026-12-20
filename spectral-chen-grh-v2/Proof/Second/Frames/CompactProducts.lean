import Second.Frames.CompactTail
import Second.Frames.CompactTrace

/-! The three Euler constants used in the finite column price. The finite
prime contribution and the odd telescoping tail are independently proved. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem compact_sum_split (P : Finset ℕ) {U : ℕ}
    (hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U) (hU : 149≤U)
    (w f : ℕ → ℝ) (hw₀ : ∀ p≥7,0≤w p)
    (hsmall : ∑ p∈compactPrimes,w p≤A)
    (htail : ∀ n≥150,w (2*n+1)≤f (n-1)-f n) (hf : 0≤f U) :
    (∑ p∈P,w p)≤A+f 149 := by
  let S:=P.filter (fun p=>p<300)
  let T:=P.filter (fun p=>¬p<300)
  have hs : S⊆compactPrimes := by
    intro p hp
    exact compact_coverage (hP p (mem_filter.mp hp).1).2.1 (mem_filter.mp hp).2 (hP p (mem_filter.mp hp).1).1
  have h₁ : (∑ p∈S,w p)≤A := (sum_le_sum_of_subset_of_nonneg hs (fun p hp _=>hw₀ p (compact_coords hp).1)).trans hsmall
  have h₂ : (∑ p∈T,w p)≤f 149 := by
    apply odd_tail T hU _ w f htail _ hf
    · intro p hp
      have hh:=hP p (mem_filter.mp hp).1
      have hp300:=Nat.le_of_not_gt (mem_filter.mp hp).2
      have ho:=hh.1.odd_of_ne_two (by omega)
      exact ⟨ho,by obtain ⟨n,hn⟩:=ho; omega,by omega⟩
    · intro n hn
      exact hw₀ _ (by omega)
  have he := sum_filter_add_sum_filter_not P (fun p=>p<300) w
  change (∑ p∈S,w p)+(∑ p∈T,w p)=∑ p∈P,w p at he
  linarith only [he,h₁,h₂]

theorem compact_euler_nonneg {p : ℕ} (hp : 7≤p) : 0≤2/((p:ℝ)*((p:ℝ)-2)) := by
  have hh : (7:ℝ)≤p := by exact_mod_cast hp
  exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))

theorem compact_root_nonneg {p : ℕ} (hp : 7≤p) : 0≤2/(√(p:ℝ)*((p:ℝ)-2)) := by
  have hh : (7:ℝ)≤p := by exact_mod_cast hp
  exact div_nonneg (by norm_num) (mul_nonneg (sqrt_nonneg _) (by linarith))
theorem compact_euler_total {P : Finset ℕ} {U : ℕ} (hU : 149≤U)
    (hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U) :
    (∑ p∈P,2/((p:ℝ)*((p:ℝ)-2)))≤0.13 := by
  refine (compact_sum_split P hP hU (fun p=>2/((p:ℝ)*((p:ℝ)-2))) eulerTail
    (fun p hp=>compact_euler_nonneg hp)
    compact_euler_sum (fun n hn=>by push_cast; exact euler_tail_local n hn) (by unfold eulerTail; positivity)).trans ?_
  norm_num [eulerTail]

theorem compact_root_total {P : Finset ℕ} {U : ℕ} (hU : 149≤U)
    (hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U) :
    (∑ p∈P,2/(√(p:ℝ)*((p:ℝ)-2)))≤0.68 := by
  refine (compact_sum_split P hP hU (fun p=>2/(√(p:ℝ)*((p:ℝ)-2))) rootTail
    (fun p hp=>compact_root_nonneg hp)
    compact_root_sum (fun n hn=>by push_cast; exact root_tail_local n hn) (by unfold rootTail; positivity)).trans ?_
  have hs : (17:ℝ)≤√299 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2.01) (by norm_num : (0:ℝ)<17) hs
  unfold rootTail
  norm_num only [Nat.cast_ofNat] at ⊢
  norm_num at ⊢
  linarith

theorem compact_loss_total {P : Finset ℕ} {U : ℕ} (hU : 149≤U)
    (hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U) :
    (∑ p∈P,lossTerm p)≤0.17 := by
  refine (compact_sum_split P hP hU lossTerm logTail
    (fun p _=>div_nonneg (log_natCast_nonneg p) (sq_nonneg _))
    compact_log_sum (fun n hn=>by unfold lossTerm; push_cast; rw [show 2*(n:ℝ)+1-1=2*n by ring]; exact log_tail_local n hn) ?_).trans ?_
  · unfold logTail
    have hu : (149:ℝ)≤U := by exact_mod_cast hU
    have h : (1:ℝ)≤2*(U:ℝ) := by linarith
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith [log_nonneg h])) (by positivity)
  · unfold logTail
    norm_num only [Nat.cast_ofNat] at ⊢
    have h:=log_le_log (by norm_num : (0:ℝ)<298) (by norm_num : (298:ℝ)≤512)
    rw [show (512:ℝ)=2^9 by norm_num,log_pow] at h
    have hlog : log (298:ℝ)≤6.24 := by norm_num at h; linarith [log_two_lt_d9]
    norm_num
    linarith

theorem prod_exp_bound (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p∈P,0≤f p) :
    (∏ p∈P,(1+f p))≤exp (∑ p∈P,f p) := by
  rw [exp_sum]
  exact prod_le_prod₀ (fun p hp=>by linarith [hf p hp]) (fun p hp=>by linarith [add_one_le_exp (f p)])

theorem compact_euler_product {P : Finset ℕ} {U : ℕ} (hU : 149≤U)
    (hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U) :
    (∏ p∈P,(1+2/((p:ℝ)*((p:ℝ)-2))))≤1.14 := by
  refine (prod_exp_bound P _ (fun p hp=>compact_euler_nonneg (hP p hp).2.1)).trans ?_
  refine (exp_le_exp.mpr (compact_euler_total hU hP)).trans ?_
  have h:=Real.exp_bound' (x:=0.13) (by norm_num) (by norm_num) (n:=4) (by decide)
  refine h.trans ?_
  norm_num [sum_range_succ]

theorem compact_root_product {P : Finset ℕ} {U : ℕ} (hU : 149≤U)
    (hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U) :
    (∏ p∈P,(1+2/(√(p:ℝ)*((p:ℝ)-2))))≤2 := by
  refine (prod_exp_bound P _ (fun p hp=>compact_root_nonneg (hP p hp).2.1)).trans ?_
  refine (exp_le_exp.mpr (compact_root_total hU hP)).trans ?_
  have h : (0.68:ℝ)≤log 2 := by linarith [log_two_gt_d9]
  simpa only [exp_log (by norm_num : (0:ℝ)<2)] using exp_le_exp.mpr h

theorem traceRootWeight_prod {P r : Finset ℕ} (hr : r⊆P) (hP : ∀ p∈P,3≤p) :
    traceRootWeight r=∏ p∈r,1/(√(p:ℝ)*((p:ℝ)-2)) := by
  unfold traceRootWeight traceWeight traceLocal level
  rw [Nat.cast_prod,Real.sqrt_prod r (fun p _=>by positivity),←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hh : (3:ℝ)≤p := by exact_mod_cast hP p (hr hp)
  have hs : 0<√(p:ℝ) := sqrt_pos.2 (by linarith)
  field_simp [hs.ne',show (p:ℝ)-2≠0 by linarith]
  nlinarith only [sq_sqrt (show (0:ℝ)≤p by positivity)]

theorem traceRoot_total {P : Finset ℕ} {U : ℕ} (hU : 149≤U)
    (hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U) :
    (∑ r∈P.powerset,traceRootWeight r)≤2 := by
  have h3 : ∀ p∈P,3≤p := fun p hp=>by have h:=(hP p hp).2.1; omega
  rw [sum_congr rfl (fun r hr=>traceRootWeight_prod (mem_powerset.mp hr) h3)]
  rw [←show (∏ p∈P,(1+1/(√(p:ℝ)*((p:ℝ)-2))))=∑ r∈P.powerset,∏ p∈r,1/(√(p:ℝ)*((p:ℝ)-2)) by
    simp only [add_comm (1:ℝ),prod_add,prod_const_one,mul_one]]
  have hden (p : ℕ) (hp : p∈P) : 0≤√(p:ℝ)*((p:ℝ)-2) := by
    have hh : (7:ℝ)≤p := by exact_mod_cast (hP p hp).2.1
    exact mul_nonneg (sqrt_nonneg _) (by linarith)
  refine (prod_le_prod₀ (fun p hp=>add_nonneg zero_le_one (div_nonneg zero_le_one (hden p hp))) ?_).trans (compact_root_product hU hP)
  intro p hp
  exact add_le_add_right (div_le_div_of_nonneg_right (show (1:ℝ)≤2 by norm_num) (hden p hp)) 1
end
end Second.Frames




