import Second.Flow.ActualInterface
import Mathlib.Data.Finset.Sort

namespace Second.Flow

open Finset Real
open Second.Rows.ActualDensity
open SignedReflection.Targets
open scoped Classical
noncomputable section

def headPrimes (Z : ℝ) : Finset (I Z) := univ.filter fun p => p.val ≤ 19

def tailPrimes (Z : ℝ) : List (I Z) := (univ.filter fun p : I Z => 19 < p.val).sort (· ≥ ·)

def headNat : Finset ℕ := {3,5,7,11,13,17,19}

lemma lowPrime_mem {p : ℕ} {Z : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpZ : (p:ℝ) ≤ exp Z) : p ∈ lowPrimes Z := by
  unfold lowPrimes
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_floor_iff (exp_pos Z).le).mpr hpZ)),hp,hp3⟩

lemma headPrimes_image {Z : ℝ} (hZ : 3 ≤ Z) : (headPrimes Z).image Subtype.val = headNat := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have h19 := (mem_filter.mp hq).2
    have hp := lowPrime_spec q.property
    have htab : ∀ n ≤ 19, n.Prime → 3 ≤ n → n ∈ headNat := by
      intro n hn hp h3; interval_cases n <;> norm_num [headNat] at *
    exact htab _ h19 hp.1 hp.2.1
  · intro hp
    have htab : ∀ n ∈ headNat, n.Prime ∧ 3 ≤ n ∧ n ≤ 19 := by
      intro n hn; simp [headNat] at hn; rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨hprime,h3,h19⟩ := htab p hp
    have hpz : (p:ℝ) ≤ exp Z := by
      have h0 : (27/10:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      have h1 := pow_le_pow_left₀ (by norm_num : 0 ≤ (27/10:ℝ)) h0 3
      rw [← exp_nat_mul] at h1
      push_cast at h1
      exact (by exact_mod_cast h19 : (p:ℝ) ≤ 19).trans
        ((show (19:ℝ) ≤ exp 3 by linarith).trans (exp_le_exp.mpr hZ))
    exact mem_image.mpr ⟨⟨p,lowPrime_mem hprime h3 hpz⟩,mem_filter.mpr ⟨mem_univ _,h19⟩,rfl⟩

lemma headPrimes_card {Z : ℝ} (hZ : 3 ≤ Z) : (headPrimes Z).card = 7 := by
  rw [←card_image_of_injective (headPrimes Z) Subtype.val_injective,headPrimes_image hZ]
  decide

lemma headPrimes_product {Z : ℝ} (hZ : 3 ≤ Z) :
    (∏ p ∈ headPrimes Z, weight (r Z) p false) = 935/4096 := by
  rw [actual_weight_product,headPrimes_image hZ]
  norm_num [SignedReflection.Reciprocal.Clock.W,headNat]

lemma headPrimes_cost {Z : ℝ} (hZ : 3 ≤ Z) : cost (r Z) (headPrimes Z) ≤ 18 := by
  have he : cost (r Z) (headPrimes Z) = ∑ p ∈ headNat, log (p:ℝ) := by
    rw [←headPrimes_image hZ,Finset.sum_image (fun x _ y _ h => Subtype.val_injective h)]
    unfold cost
    apply sum_congr rfl
    intro p hp
    congr 1
    unfold r
    ring
  have h0 : (27/10:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (27/10:ℝ)) h0 2
  have h3 := pow_le_pow_left₀ (by norm_num : 0 ≤ (27/10:ℝ)) h0 3
  rw [←exp_nat_mul] at h2 h3
  push_cast at h2 h3
  rw [he]
  calc
    _ ≤ ∑ p ∈ headNat, if p ≤ 7 then (2:ℝ) else 3 := by
      apply sum_le_sum
      intro p hp
      have htab : ∀ n ∈ headNat, 3 ≤ n ∧ n ≤ 19 := by
        intro n hn; simp [headNat] at hn; rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      obtain ⟨hp3,hp19⟩ := htab p hp
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
      split_ifs with h
      · apply (log_le_iff_le_exp hp0).mpr
        exact (by exact_mod_cast h : (p:ℝ) ≤ 7).trans (by linarith)
      · apply (log_le_iff_le_exp hp0).mpr
        exact (by exact_mod_cast hp19 : (p:ℝ) ≤ 19).trans (by linarith)
    _ = _ := by norm_num [headNat]

lemma tailPrimes_mem {Z : ℝ} {p : I Z} : p ∈ tailPrimes Z ↔ 19 < p.val := by
  simp [tailPrimes]

lemma tailPrimes_sorted (Z : ℝ) : (tailPrimes Z).Pairwise (fun a b => b.val < a.val) := by
  have h := (List.sortedGT_iff_pairwise.mp (Finset.sortedGT_sort (univ.filter fun p : I Z => 19 < p.val)))
  exact h

lemma tailPrimes_nodup (Z : ℝ) : (tailPrimes Z).Nodup := Finset.sort_nodup _ _

lemma head_tail_union (Z : ℝ) : headPrimes Z ∪ (tailPrimes Z).toFinset = univ := by
  ext p
  simp only [mem_union,headPrimes,mem_filter,mem_univ,true_and,List.mem_toFinset,tailPrimes_mem,iff_true]
  omega

lemma head_tail_disjoint (Z : ℝ) : Disjoint (headPrimes Z) (tailPrimes Z).toFinset := by
  apply disjoint_left.mpr
  intro p hp hq
  have h1 := (mem_filter.mp hp).2
  have h2 := tailPrimes_mem.mp (List.mem_toFinset.mp hq)
  omega

lemma dimension_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (v7 : ℝ) (J : List ι) (hJ : J.Nodup) :
    dimension r v7 J = v7*(∏ p ∈ J.toFinset, weight r p false) := by
  induction J with
  | nil => simp [dimension]
  | cons p J ih =>
    obtain ⟨hp,hJ⟩ := List.nodup_cons.mp hJ
    rw [dimension,ih hJ,List.toFinset_cons,prod_insert (by simpa using hp)]
    ring

lemma tailPrimes_dimension {Z : ℝ} (hZ : 3 ≤ Z) :
    dimension (r Z) (935/4096) (tailPrimes Z) = vacant (r Z) ∅ := by
  rw [dimension_eq_prod _ _ _ (tailPrimes_nodup Z),←headPrimes_product hZ,←prod_union (head_tail_disjoint Z),head_tail_union]
  simp [vacant]

lemma toFinset_map_val {Z : ℝ} (J : List (I Z)) :
    J.toFinset.image Subtype.val = (J.map Subtype.val).toFinset := by
  ext p
  simp

lemma tailPrimes_partition {Z : ℝ} (hZ : 3 ≤ Z) (p : I Z) (J K : List (I Z))
    (he : tailPrimes Z = J++p::K) :
    vacant (r Z) ∅ = dimension (r Z) (935/4096) K *
      SignedReflection.Reciprocal.Clock.W (((p::J).map Subtype.val).toFinset) := by
  have hn := tailPrimes_nodup Z
  rw [he,List.nodup_append,List.nodup_cons] at hn
  obtain ⟨hJ,⟨hpK,hK⟩,hdis⟩ := hn
  have hd : Disjoint K.toFinset (p::J).toFinset := by
    apply disjoint_left.mpr
    intro a ha hb
    have ha' := List.mem_toFinset.mp ha
    rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl|hb'
    · exact hpK ha'
    · exact hdis a hb' a (List.mem_cons_of_mem p ha') rfl
  have hu : (tailPrimes Z).toFinset = K.toFinset ∪ (p::J).toFinset := by
    ext a
    simp [he,or_left_comm,or_comm]
  rw [←tailPrimes_dimension hZ,dimension_eq_prod _ _ _ (tailPrimes_nodup Z),
      hu,prod_union hd,dimension_eq_prod _ _ _ hK,←toFinset_map_val,←actual_weight_product]
  ring

lemma tailPrimes_clock (G : GRH) {Z : ℝ} (hZ : 200 ≤ Z) :
    ClockOK (r Z) (935/4096) ((10051/10000:ℝ)*Z*vacant (r Z) ∅) (tailPrimes Z) := by
  apply clock_from_dimension (r Z) (actual_r_ge_one Z) (v := vacant (r Z) ∅) G hZ
    (vacant_pos _ (r_pos Z) _) (by norm_num) rfl (tailPrimes Z) Subtype.val
  · intro p hp
    have hpr := lowPrime_spec p.property
    have h20 := tailPrimes_mem.mp hp
    have hne : p.val ≠ 20 := by
      intro he
      rw [he] at hpr
      norm_num at hpr
    exact ⟨hpr.1,by omega,(log_le_iff_le_exp (by exact_mod_cast hpr.1.pos)).mp hpr.2.2⟩
  · intro p _
    unfold r
    ring
  · exact tailPrimes_sorted Z
  · exact tailPrimes_partition (by linarith)

lemma tailPrimes_debit (Z : ℝ) : unitDebit (r Z) (tailPrimes Z) ≤ 1/1900 := by
  apply prime_debit_sum (r Z) (tailPrimes Z) Subtype.val ((tailPrimes_nodup Z).map Subtype.val_injective)
  · intro p hp
    have h := tailPrimes_mem.mp hp
    omega
  · intro p hp
    unfold r
    ring

lemma tailPrimes_Bkey (G : GRH) {Z : ℝ} (hZ : 200 ≤ Z) :
    324/100*(935/4096:ℝ) ≤ (10051/10000:ℝ)*Z*vacant (r Z) ∅ := by
  have hv := actual_v_lower G (Z := Z) (by linarith)
  have hv' := (div_le_iff₀ (by linarith : 0 < Z)).mp hv
  linarith only [hv']

lemma tailPrimes_amplitude (Z : ℝ) : prefixAmplitude (headPrimes Z) (tailPrimes Z) = fun _ => 1 := by
  funext p
  rw [prefixAmplitude,head_tail_union,maskAmplitude,if_pos (mem_univ p)]

end
end Second.Flow
