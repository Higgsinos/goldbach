import Second.Flow.TransportFinite
import Second.Flow.FineSlots

namespace Second.Flow.Compact

open Finset Real
open SignedReflection.Targets
open Second.Rows.ActualDensity
open SpectralChen.Lanes (shift shift_le shift_time)
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra grid_bound)
open scoped Classical
noncomputable section

def highSet (Z : ℝ) : Finset (I Z) := univ.filter fun p => 13 < log p.val

def highSlots (K e : ℕ) : ℕ := e-13*K+1

def highSlotTime (e j : ℕ) : ℕ := min e (e+1-j)

def highSlotMass (K e j : ℕ) : ℕ := if j=0 then extra K e else tick K (highSlotTime e j)

lemma highSlotTime_antitone (e : ℕ) : Antitone (highSlotTime e) := by
  intro j k hjk
  unfold highSlotTime
  exact min_le_min_left _ (Nat.sub_le_sub_left hjk _)

lemma highSlot_time_regular (e j : ℕ) (hj : 0 < j) : highSlotTime e j=e+1-j := by
  unfold highSlotTime
  rw [min_eq_right (by omega)]

lemma highSlots_tail {K e : ℕ} (he : 13*K ≤ e) {u : ℕ} (hu : u ≤ e) :
    (∑ j∈(range (highSlots K e)).filter (fun j => u ≤ highSlotTime e j),(highSlotMass K e j:ℝ)/priceScale) =
      ((∑ j∈Ioc (max (13*K) (u-1)) e,tick K j):ℝ)/priceScale+(extra K e:ℝ)/priceScale := by
  let P := (range (highSlots K e)).filter (fun j => u ≤ highSlotTime e j)
  have h0 : 0∈P := by
    simp [P,highSlotTime,highSlots,hu] <;> omega
  rw [←sum_erase_add _ _ h0]
  have hmain : (∑ j∈P.erase 0,(highSlotMass K e j:ℝ)/priceScale) =
      ∑ l∈Ioc (max (13*K) (u-1)) e, (tick K l:ℝ)/priceScale := by
    apply sum_bij (fun j _ => e+1-j)
    · intro j hj
      obtain ⟨hj0,hj⟩ := mem_erase.mp hj
      obtain ⟨hjmax,ht⟩ := mem_filter.mp hj
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      rw [highSlot_time_regular e j hjpos] at ht
      have hj' := mem_range.mp hjmax
      unfold highSlots at hj'
      exact mem_Ioc.mpr ⟨max_lt (by omega) (by omega),by omega⟩
    · intro a ha b hb hab
      have h1 := mem_range.mp (mem_filter.mp (mem_erase.mp ha).2).1
      have h2 := mem_range.mp (mem_filter.mp (mem_erase.mp hb).2).1
      unfold highSlots at h1 h2
      omega
    · intro l hl
      obtain ⟨hl1,hl2⟩ := mem_Ioc.mp hl
      have hlk := (le_max_left (13*K) (u-1)).trans_lt hl1
      have hlu := (le_max_right (13*K) (u-1)).trans_lt hl1
      let j := e+1-l
      have hj : 0 < j := by unfold j; omega
      have heq : e+1-j=l := by unfold j; omega
      refine ⟨j,mem_erase.mpr ⟨hj.ne',mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩⟩,heq⟩
      · unfold highSlots j
        omega
      · rw [highSlot_time_regular e j hj,heq]
        omega
    · intro j hj
      have hp : 0 < j := Nat.pos_of_ne_zero (mem_erase.mp hj).1
      rw [highSlotMass,if_neg hp.ne',highSlot_time_regular e j hp]
  rw [hmain,←sum_div,←Nat.cast_sum]
  simp [highSlotMass]

lemma high_set_tail (G : GRH) {Z : ℝ} {K e : ℕ} (hK : K∣32) (hk : 0 < K) (he : 13*K ≤ e)
    (hZ : Z=(e:ℝ)/K) (u : ℕ) :
    (∑ p∈(highSet Z).filter (fun p => u ≤ shift K p.val),(r Z p)⁻¹) ≤ ∑ j∈(range (highSlots K e)).filter (fun j => u ≤ highSlotTime e j),(highSlotMass K e j:ℝ)/priceScale := by
  let A := (highSet Z).filter (fun p => u ≤ shift K p.val)
  have htop : ∀ p∈A, shift K p.val ≤ e := by
    intro p hp
    obtain ⟨hpr,hp3,hpZ⟩ := lowPrime_spec p.property
    exact (shift_le hk hpr.pos).mpr ((log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp (hZ ▸ hpZ))
  by_cases hu : u ≤ e
  · have hie : max (13*K) (u-1) ≤ e := by omega
    have hi : K*153/32 ≤ max (13*K) (u-1) := by
      apply le_trans _ (le_max_left _ _)
      rw [Nat.div_le_iff_le_mul (by decide : 0 < (32:ℕ))]
      omega
    have hs : ∀ p∈A.image Subtype.val, p.Prime ∧ exp (153/32) < (p:ℝ) ∧
        exp (((max (13*K) (u-1):ℕ):ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp (e/K) := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨hpr,hp3,hpZ⟩ := lowPrime_spec q.property
      obtain ⟨hqA,hqu⟩ := mem_filter.mp hq
      have hqlog := (mem_filter.mp hqA).2
      have hq0 : 0 < (q.val:ℝ) := by exact_mod_cast hpr.pos
      refine ⟨hpr,(lt_log_iff_exp_lt hq0).mp (by linarith),?_,
        (log_le_iff_le_exp hq0).mp (hZ ▸ hpZ)⟩
      rw [←not_le,←shift_le hk hpr.pos]
      have h13 : 13*K < shift K q.val := by
        rw [←not_le,shift_le hk hpr.pos]
        apply not_le.mpr
        rw [Nat.cast_mul]
        norm_num only [Nat.cast_ofNat]
        have he : (13*(K:ℝ))/K=13 := by field_simp
        rw [he]
        exact (lt_log_iff_exp_lt hq0).mp hqlog
      exact not_le.mpr (max_lt h13 (by omega))
    have hh := grid_bound G hK hk hi hie (A.image Subtype.val) hs
    rw [sum_image (fun x _ y _ h=>Subtype.val_injective h)] at hh
    have heq : (∑ p∈A,(r Z p)⁻¹) = ∑ p∈A, 1/((p.val:ℝ)-2) := by
      apply sum_congr rfl
      intro p hp
      rw [r,one_div]
    change (∑ p∈A,(r Z p)⁻¹) ≤ _
    rw [heq,highSlots_tail he hu]
    simpa only [Nat.cast_add,Nat.cast_sum,add_div,priceScale,Nat.cast_pow,Nat.cast_ofNat] using hh
  · have hA : A=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hu ((mem_filter.mp hp).2.trans (htop p hp))
    change (∑ p∈A,(r Z p)⁻¹) ≤ _
    rw [hA,sum_empty]
    exact sum_nonneg (fun _ _ => by positivity)

/-- Actual assignment of the primes above exp(13) into the regular and
terminal clock slots, with fractional occupation in those slots. -/
theorem high_slot_assignment (G : GRH) {Z : ℝ} {K e : ℕ}
    (hK : K∣32) (hk : 0 < K) (he : 13*K ≤ e) (hZ : Z=(e:ℝ)/K) :
    ∃ w : I Z→ℕ→ℝ,
      (∀ p j,0 ≤ w p j) ∧
      (∀ p∈highSet Z, ∑ j∈range (highSlots K e),w p j=1) ∧
      (∀ p∉highSet Z,∀ j,w p j=0) ∧
      (∀ j < highSlots K e,∑ p,w p j*(r Z p)⁻¹ ≤ (highSlotMass K e j:ℝ)/priceScale) ∧
      (∀ p j, j < highSlots K e → 0 < w p j → log (r Z p+2) ≤ (highSlotTime e j:ℝ)/K) := by
  let A := highSet Z
  let J := A.sort (· ≥ ·)
  have hJ : J.Nodup := Finset.sort_nodup _ _
  have hA : J.toFinset=A := Finset.sort_toFinset _ _
  have hsort : J.Pairwise (fun a b=>shift K b.val ≤ shift K a.val) := by
    apply (Finset.pairwise_sort A (· ≥ ·)).imp
    intro a b hab
    have hb := (lowPrime_spec b.property).1
    unfold shift
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
      (log_le_log (by exact_mod_cast hb.pos) (by exact_mod_cast hab)) (by positivity))
  obtain ⟨w,hw,hrow,hout,hcol,hshift⟩ := transport_finset A J hJ hA (fun p => (r Z p)⁻¹)
    (fun p => shift K p.val) (highSlotTime e) (fun j => (highSlotMass K e j:ℝ)/priceScale) (highSlots K e)
    (fun p _ => inv_pos.mpr (r_pos Z p)) (fun _ => by positivity) hsort (highSlotTime_antitone e)
    (high_set_tail G hK hk he hZ)
  refine ⟨w,hw,hrow,hout,?_,?_⟩
  · intro j hj
    simpa only [mul_comm] using hcol j hj
  · intro p j hj hp
    rw [show r Z p+2=(p.val:ℝ) by unfold r; ring]
    have hp0 := (lowPrime_spec p.property).1.pos
    exact (log_le_iff_le_exp (by exact_mod_cast hp0)).mpr ((shift_le hk hp0).mp (hshift p j hj hp))

end
end Second.Flow.Compact
