import Second.Rows.ActualArithmetic

/-! Pointwise density control from positive integer multiples. Only the
occupied modulus is used, with every coordinate left in the tensor. -/
noncomputable section
namespace Second.Rows.ActualDensity

open Finset Real
open scoped Classical
open Second.Flow
open SpectralChen.Intervals.Rows.Quadratic

def hitSet (N : ℕ) (Z : ℝ) (s : State (I Z)) : Finset (I Z) :=
  univ.filter fun p => active N Z p ∧ s p = true

def hitMod (N : ℕ) (Z : ℝ) (s : State (I Z)) : ℕ :=
  (modeList (hitSet N Z s)).prod

def rowInv (N : ℕ) (Z : ℝ) (s : State (I Z)) : ℝ :=
  ∏ p : I Z, if active N Z p then (Second.Flow.weight (r Z) p (s p))⁻¹ else 1

def activeSurvival (N : ℕ) (Z : ℝ) : ℝ :=
  ∏ p : I Z, if active N Z p then Second.Flow.weight (r Z) p false else 1

theorem activeSurvival_pos (N : ℕ) (Z : ℝ) : 0 < activeSurvival N Z :=
  prod_pos fun p _ => by
    split
    · exact local_weight_pos _ p (r_pos Z p) false
    · norm_num

theorem rowInv_nonneg (N : ℕ) (Z : ℝ) (s : State (I Z)) : 0 ≤ rowInv N Z s :=
  prod_nonneg fun p _ => by
    split
    · exact (inv_pos.mpr (local_weight_pos _ _ (r_pos Z p) (s p))).le
    · norm_num

theorem hitMod_pos (N : ℕ) (Z : ℝ) (s : State (I Z)) : 0 < hitMod N Z s :=
  SpectralChen.Resolvent.list_primes_pos fun p hp => by
    obtain ⟨q,hq,rfl⟩ := modeList_mem hp
    exact (lowPrime_spec q.property).1

theorem hitMod_dvd {N t : ℕ} {Z : ℝ} {s : State (I Z)}
    (h : ∀ p, active N Z p → s p = hit N t Z p) : hitMod N Z s ∣ N-t := by
  let P := modeList (hitSet N Z s)
  have hp : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := modeList_mem hp
    exact (lowPrime_spec q.property).1
  have hd : ∀ p ∈ P, p ∣ N-t := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := modeList_mem hp
    obtain ⟨_,ha,hs⟩ := mem_filter.mp hq
    rw [h q ha] at hs
    exact decide_eq_true_eq.mp hs
  have hnd : P.Nodup := modeList_nodup (hitSet N Z s)
  change P.prod ∣ N-t
  clear_value P
  induction P with
  | nil => simp
  | cons p P ih =>
    obtain ⟨hnot,hnd'⟩ := List.nodup_cons.mp hnd
    have hp' := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hd' := fun q hq => hd q (List.mem_cons_of_mem p hq)
    exact (SpectralChen.Resolvent.head_coprime (hp p List.mem_cons_self) hnot hp').mul_dvd_of_dvd_of_dvd
      (hd p List.mem_cons_self) (ih hp' hd' hnd')

theorem row_le_hitMod (N t : ℕ) (Z : ℝ) (s : State (I Z)) :
    Density.row (r Z) (active N Z) (hit N t Z) s ≤
      if hitMod N Z s ∣ N-t then rowInv N Z s else 0 := by
  by_cases h : ∀ p, active N Z p → s p = hit N t Z p
  · rw [ite_eq_left (hitMod_dvd h)]
    apply le_of_eq
    unfold Density.row rowInv
    apply prod_congr rfl
    intro p hp
    by_cases ha : active N Z p
    · simp [Density.localDensity,ha,h p ha]
    · simp [Density.localDensity,ha]
  · push Not at h
    obtain ⟨p,ha,hn⟩ := h
    have hz : Density.row (r Z) (active N Z) (hit N t Z) s = 0 := by
      unfold Density.row
      exact prod_eq_zero (mem_univ p) (by simp [Density.localDensity,ha,hn])
    rw [hz]
    split
    · exact rowInv_nonneg N Z s
    · rfl

theorem inv_over_modulus (N : ℕ) (Z : ℝ) (s : State (I Z)) :
    rowInv N Z s/(hitMod N Z s:ℝ) ≤ (activeSurvival N Z)⁻¹ := by
  have hmod : (hitMod N Z s:ℝ) =
      ∏ p : I Z, if active N Z p ∧ s p = true then (p.val:ℝ) else 1 := by
    unfold hitMod modeList hitSet
    rw [prod_map_toList,Nat.cast_prod,prod_ite,prod_const_one,mul_one]
  rw [hmod]
  unfold rowInv activeSurvival
  rw [← prod_div_distrib, ← prod_inv_distrib]
  apply prod_le_prod₀
  · intro p hp
    apply div_nonneg
    · split
      · exact (inv_pos.mpr (local_weight_pos _ _ (r_pos Z p) (s p))).le
      · norm_num
    · split <;> positivity
  · intro p hp
    by_cases h : active N Z p
    · simp only [h,ite_true,true_and]
      cases hs : s p
      · simp [hs]
      · simp only [hs,ite_true]
        unfold Second.Flow.weight
        simp only [ite_true,ite_false,Bool.false_eq_true]
        have hr := r_pos Z p
        have hR : (1:ℝ) ≤ r Z p := by
          have h3 : (3:ℝ) ≤ p.val := by exact_mod_cast (lowPrime_spec p.property).2.1
          unfold r
          linarith
        rw [one_div,inv_inv, inv_div]
        have hp0 : (0:ℝ) < p.val := by exact_mod_cast (lowPrime_spec p.property).1.pos
        apply (div_le_div_iff₀ hp0 hr).2
        have hh : (r Z p)* (1+r Z p) ≤ (1+r Z p)*p.val := by
          have he : r Z p ≤ p.val := by unfold r; linarith
          nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1+r Z p by linarith)]
        nlinarith only [hh]
    · simp [h]

theorem actual_cap {N Q : ℕ} {Z : ℝ} (hN : 0 < N) (hQ : 0 < Q)
    (s : State (I Z)) (hc : Q.Coprime (hitMod N Z s)) :
    actual N Z Q s ≤ (3/2)*log N/(activeSurvival N Z) := by
  let d := hitMod N Z s
  let a : ℝ := Q.totient/((N:ℝ)/6)
  let E := deletedBases N Z Q
  have hd : 0 < d := hitMod_pos N Z s
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ha : 0 ≤ a := by unfold a; positivity
  have hi := rowInv_nonneg N Z s
  have hv := activeSurvival_pos N Z
  have hrow (t : ℕ) (ht : t ∈ range N) :
      normWeight N Z Q t * Density.row (r Z) (active N Z) (hit N t Z) s ≤
        if Q*d ∣ N-t then a*rowInv N Z s*
          SpectralChen.Intervals.Rows.Quadratic.starWeight N E t else 0 := by
    have hle := row_le_hitMod N t Z s
    have hnorm := star_nonneg (Z:=Z) (Q:=Q) (mem_range.mp ht)
    apply (mul_le_mul_of_nonneg_left hle hnorm).trans
    have he : Q*d ∣ N-t ↔ Q ∣ N-t ∧ d ∣ N-t := by
      exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    unfold normWeight
    change (if Q ∣ N-t then a*starWeightQ N Z Q t else 0)*
      (if d ∣ N-t then rowInv N Z s else 0) ≤ _
    rw [starWeightQ_eq N Z Q hN hQ]
    by_cases hQ' : Q ∣ N-t <;> by_cases hd'' : d ∣ N-t <;> simp [he,hQ',hd'',E] <;> ring_nf <;> exact le_rfl
  have hsum := sum_le_sum (s:=range N) hrow
  change actual N Z Q s ≤ _ at hsum
  have hsum' : (∑ t ∈ range N, if Q*d ∣ N-t then a*rowInv N Z s*
        SpectralChen.Intervals.Rows.Quadratic.starWeight N E t else 0) =
      a*rowInv N Z s * ap N (Q*d) (SpectralChen.Intervals.Rows.Quadratic.starWeight N E) := by
    unfold ap
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    split <;> ring
  rw [hsum'] at hsum
  have hraw := SpectralChen.Resolvent.integer_ap_cap (Nat.mul_pos hQ hd) N E
  have h := hsum.trans (mul_le_mul_of_nonneg_left hraw (mul_nonneg ha hi))
  have hφ : (Q.totient:ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hφ' : (Q.totient:ℝ)/Q ≤ 1 := (div_le_one hq).2 hφ
  have hcalc : a*rowInv N Z s*((N:ℝ)/(Q*d:ℕ)*(log N/4)) =
      (3/2)*log N*(rowInv N Z s/d)*((Q.totient:ℝ)/Q) := by
    unfold a
    push_cast
    field_simp [hn.ne',hq.ne',hd'.ne']
    <;> ring
  rw [hcalc] at h
  have hR := inv_over_modulus N Z s
  change rowInv N Z s / (d:ℝ) ≤ (activeSurvival N Z)⁻¹ at hR
  refine h.trans ?_
  calc
    _ ≤ (3/2)*log N*(rowInv N Z s/d) := mul_le_of_le_one_right (by positivity) hφ'
    _ ≤ (3/2)*log N*(activeSurvival N Z)⁻¹ := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

end Second.Rows.ActualDensity




