import SpectralChen.Prime.GlobalMarkPrefix

/-! Exact initial prices and the subsequent spectral bins use the
same monotone profile. The split at exp 7 is shared by both orders. -/
noncomputable section
namespace SpectralChen.Lanes.Short
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open SignedReflection.Targets (GRH)
open Finset Real
set_option maxHeartbeats 1200000

variable {X k b y j J q : ℕ} {Z : ℝ} {F : Finset ℕ} {W : ℕ → ℝ}

def order (sq : Bool) (a : ℕ) := if sq then 2*a else a
def den (sq : Bool) (p : ℕ) : ℝ :=
  if sq then (p:ℝ)*((p:ℝ)-1) else (p:ℝ)-1

theorem roll (T : List ℕ) (hd : T.Nodup) (g : ℕ → ℕ) :
    units (T.map g).sum = ∑ q ∈ T.toFinset, units (g q) := by
  rw [List.sum_toFinset _ hd]
  induction T with
  | nil => simp [units]
  | cons p T ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,units_add,ih hd.of_cons]

theorem initial_rate (b X k : ℕ) (sq : Bool)
    (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) :
    units (initialCost b X k sq) =
      ∑ q ∈ (light b).toFinset, Lanes.val (fee q sq) * W (jumpBy q sq) := by
  rw [initialCost,roll (light b) (nodup.filter _)]
  exact sum_congr rfl fun q _ => by rw [units_mul,hw]

theorem first_part (sq : Bool) (hb : 2 ≤ b) (hz : (b:ℝ) ≤ exp Z)
    (hs : ∀ p ∈ F, Nat.Prime p ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp 7)
    (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) (hm : Monotone W) :
    (∑ p ∈ F, W (order sq (shift 32 p)) / den sq p) ≤ units (initialCost b X k sq) := by
  have hsub : F ⊆ (light b).toFinset := by
    intro p hp
    obtain ⟨hpr,hl,hu⟩ := hs p hp
    exact List.mem_toFinset.mpr (present hpr hb (Nat.cast_lt.mp (hz.trans_lt hl)) hu)
  have hW : ∀ i, 0 ≤ W i := by
    intro i
    rw [hw]
    exact add_nonneg zero_le_one (val_nonneg _)
  rw [initial_rate _ _ _ _ hw]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (val_nonneg _) (hW _)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,_,hf,hg⟩ := scale (List.mem_toFinset.mp (hsub hp))
  have ht : shift 32 p ≤ jump p := by
    rw [shift,Nat.ceil_le,Nat.cast_ofNat]
    exact (le_div_iff₀ (by norm_num)).mp hl
  have h' : 1/den sq p ≤ Lanes.val (fee p sq) := by cases sq <;> first | exact hf | exact hg
  have hs' : order sq (shift 32 p) ≤ jumpBy p sq := by
    cases sq
    · exact ht
    · exact Nat.mul_le_mul_left _ ht
  exact (show W (order sq (shift 32 p)) / den sq p =
      1/den sq p * W (order sq (shift 32 p)) by ring).trans_le
    (mul_le_mul h' (hm hs') (hW _) (val_nonneg _))

theorem ordinary_bound (G : GRH) (hb : 2 ≤ b) (hz : (b:ℝ) ≤ exp Z)
    (hy : 224 < y)
    (hs : ∀ p ∈ F, p.Prime ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp ((y:ℝ)/32))
    (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) (hm : Monotone W) :
    (∑ p ∈ F, W (shift 32 p)/((p:ℝ)-1)) ≤ units (markedCost b X k y) := by
  rw [markedCost,units_add,←sum_filter_add_sum_filter_not F (fun p => (p:ℝ) ≤ exp 7)]
  apply add_le_add
  · exact first_part false hb hz (fun p hp => by
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      exact ⟨(hs p hp).1,(hs p hp).2.1,hu⟩) hw hm
  have hw' : ∀ i, 0 ≤ W i := by
    intro i
    rw [hw]
    exact add_nonneg zero_le_one (val_nonneg _)
  have H := marked_bound_base G (K:=32) (by decide) (by decide) (i:=224) (by norm_num)
    hy (F.filter (fun p => ¬ (p:ℝ) ≤ exp 7)) (by
      intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      norm_num only [Nat.cast_ofNat,show (224:ℝ)/32=7 by norm_num]
      exact ⟨(hs p hp).1,not_le.mp hu,(hs p hp).2.2⟩) W hw' hm
  apply H.trans
  simp_rw [hw,fetch_lane]
  exact (charge_cost _ _ _ _ _ hy.le).le

theorem extra_cost (X k n : ℕ) (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) :
    units (extraCost X k n) =
     ∑ j ∈ Ioc 224 (224+n), Lanes.val (squareFee j) * W (2*j) := by
  induction n with
  | zero => simp [extraCost,units]
  | succ n ih =>
    rw [← Nat.add_assoc,sum_Ioc_succ_top (Nat.le_add_right _ _)]
    simp only [extraCost,units_add,units_mul,ih,hw,Nat.add_assoc]


theorem square_bin (G : GRH) (hj : 224 < j) (hj' : j ≤ 416)
    (hf : ∀ p ∈ F, p.Prime ∧ exp 7 < (p:ℝ) ∧ shift 32 p = j) (hW : 0 ≤ W (2*j)) :
    (∑ p ∈ F, W (2*shift 32 p)/((p:ℝ)*((p:ℝ)-1))) ≤ Lanes.val (squareFee j)*W (2*j) := by
  let t := ((↑(j-1:ℕ):ℝ)/32)
  have hprime : ∀ p ∈ F, Nat.Prime p ∧ exp (153/32) < (p:ℝ) ∧
      exp ((↑(j-1:ℕ):ℝ)/↑(32:ℕ)) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/↑(32:ℕ)) := by
    intro p hp
    obtain ⟨hh,hl,he⟩ := hf p hp
    have hs := shift_le (r:=j-1) (by decide : 0 < 32) hh.pos
    refine ⟨hh,lt_trans (exp_lt_exp.mpr (by norm_num)) hl,?_,?_⟩
    · rw [←not_le,←hs,he]
      omega
    · rw [←shift_le (by decide : 0 < 32) hh.pos,he]
  have hq := SpectralChen.Intervals.Rows.Ordered.Grid.grid_bound G
    (by decide : 32 ∣ 32) (by decide) (show 32*153/32 ≤ j-1 by omega)
    (Nat.sub_le j 1) F hprime
  have hi : Ioc (j-1) j = {j} := by
    ext m
    simp only [mem_Ioc,mem_singleton]
    omega
  rw [hi,sum_singleton,extra,ite_eq_right (by omega),add_zero] at hq
  have hq' : (∑ p ∈ F, 1/((p:ℝ)-2)) ≤ Lanes.val (tick 32 j) := by
    simpa only [Lanes.val,S,Nat.cast_pow,Nat.cast_ofNat] using hq
  have hpos := (exp_pos (-t)).le
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hq' hpos).trans (square_fee hj hj')) hW)
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpr,hl,he⟩ := hf p hp
  have hin : exp t < (p:ℝ) := by simpa [t] using (hprime p hp).2.2.1
  have hp' : (2:ℝ) < p := by linarith only [add_one_le_exp 7,hl]
  have hu : 1/(p:ℝ) ≤ exp (-t) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hin.le
  rw [he,show W (2*j) / ((p:ℝ)*((p:ℝ)-1)) =
    (1/((p:ℝ)-1)*(1/(p:ℝ)))*W (2*j) by rw [div_mul_eq_div_div]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (one_div_le_one_div_of_le (by linarith) (by linarith)) hu
      (by positivity) (div_nonneg zero_le_one (by linarith))) hW

theorem square_bound (G : GRH) (hb : 2 ≤ b) (hz : (b:ℝ) ≤ exp Z)
    (hj : 224 ≤ J) (hj' : J ≤ 416)
    (hs : ∀ p ∈ F, p.Prime ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp ((J:ℝ)/32))
    (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) (hm : Monotone W) :
    (∑ p ∈ F, W (2*shift 32 p)/((p:ℝ)*((p:ℝ)-1))) ≤ units (squaredCost b X k J) := by
  rw [squaredCost,units_add,←sum_filter_add_sum_filter_not F (fun p => (p:ℝ) ≤ exp 7)]
  apply add_le_add
  · exact first_part true hb hz (fun p hp => by
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      exact ⟨(hs p hp).1,(hs p hp).2.1,hu⟩) hw hm
  let T := F.filter (fun p : ℕ => ¬ (p:ℝ) ≤ exp 7)
  have ht : ∀ p ∈ T, shift 32 p ∈ Ioc 224 J := by
    intro p hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,hv⟩ := hs p hp
    rw [mem_Ioc,←not_le,shift_le (by decide) hpr.pos,shift_le (by decide) hpr.pos]
    norm_num
    exact ⟨not_le.mp hu,hv⟩
  rw [extra_cost _ _ _ hw,Nat.add_sub_of_le hj,←sum_fiberwise_of_maps_to ht]
  refine sum_le_sum fun j h => square_bin G (mem_Ioc.mp h).1
    ((mem_Ioc.mp h).2.trans hj') ?_ ?_
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1,not_le.mp hl,he⟩
  · rw [hw]
    exact add_nonneg zero_le_one (val_nonneg _)

#print axioms square_bound
#print axioms first_part
#print axioms ordinary_bound
end SpectralChen.Lanes.Short
