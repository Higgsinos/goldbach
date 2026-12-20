import Second.Flow.HighSlots
import Second.Flow.HeadGeometry
import Second.Flow.PackedReplay

namespace Second.Flow.Compact

open Finset Real
open Second.Rows.ActualDensity
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open SpectralChen.Lanes (shift shift_le firstBin)
open scoped Classical
noncomputable section

def regularData (K j : ℕ) : SlotData := ⟨j,tick K j,false⟩
def terminalData (K e : ℕ) : SlotData := ⟨e,extra K e,true⟩

def regularPlan (K e : ℕ) : List SlotData :=
  (List.range (e-firstBin K)).map (fun i => regularData K (firstBin K+i+1))

def fullPlan (K e : ℕ) : List SlotData := regularPlan K e ++ [terminalData K e]

lemma regularPlan_sum (K e : ℕ) (he : firstBin K ≤ e) (f : SlotData→ℝ) :
    ((regularPlan K e).map f).sum = ∑ j∈Ioc (firstBin K) e,f (regularData K j) := by
  let F := fun j => f (regularData K j)
  have h : ∀ t : ℕ, ((List.range t).map (fun i=>F (firstBin K+i+1))).sum =
      ∑ j∈Ioc (firstBin K) (firstBin K+t),F j := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton,
        show firstBin K+(t+1)=firstBin K+t+1 by omega,sum_Ioc_succ_top (by omega)]
  unfold regularPlan
  rw [List.map_map]
  simpa [Function.comp_def,F,Nat.add_sub_of_le he] using h (e-firstBin K)

lemma regularPlan_mem (K e : ℕ) (v : SlotData) (hv : v∈regularPlan K e) :
    v.terminal=false ∧ firstBin K < v.j ∧ v.j ≤ e ∧ v.mass=tick K v.j := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have h := List.mem_range.mp hi
  change false=false ∧ firstBin K < firstBin K+i+1 ∧ firstBin K+i+1 ≤ e ∧ tick K (firstBin K+i+1)=tick K (firstBin K+i+1)
  exact ⟨rfl,by omega,by omega,rfl⟩

lemma regularPlan_first_pos {K e : ℕ} {v : SlotData} (hv : v∈regularPlan K e) : 0 < v.j :=
  (Nat.zero_le _).trans_lt (regularPlan_mem K e v hv).2.1

lemma fine_shift_bounds {Z : ℝ} {K e : ℕ} (hk : 0 < K) (hZ : Z=(e:ℝ)/K)
    (p : I Z) (hp : exp (153/32) < (p.val:ℝ)) :
    firstBin K < shift K p.val ∧ shift K p.val ≤ e := by
  have hpr := (lowPrime_spec p.property).1
  exact ⟨SpectralChen.Lanes.first_lt hk hpr hp,
    (shift_le hk hpr.pos).mpr ((log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp
      (hZ ▸ (lowPrime_spec p.property).2.2))⟩

lemma fine_shift_le13 {Z : ℝ} {K : ℕ} (hk : 0 < K) (p : I Z) :
    shift K p.val ≤ 13*K ↔ log p.val ≤ 13 := by
  have hp0 := (lowPrime_spec p.property).1.pos
  rw [shift_le hk hp0]
  rw [Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (13*(K:ℝ))/K=13 by field_simp]
  exact (log_le_iff_le_exp (by exact_mod_cast hp0)).symm

lemma high_regular_sum {K e : ℕ} (he : 13*K ≤ e) (f : ℕ→ℝ) :
    (∑ j∈Ioc (13*K) e,f (e+1-j))+f 0 =
      ∑ j∈range (highSlots K e),f j := by
  let A := (range (highSlots K e)).erase 0
  have h0 : 0∈range (highSlots K e) := by simp [highSlots]
  rw [←sum_erase_add _ _ h0]
  congr 1
  apply sum_bij (fun j _=>e+1-j)
  · intro j hj
    have h := mem_Ioc.mp hj
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (by unfold highSlots; omega)⟩
  · intro a ha b hb h
    have h1 := mem_Ioc.mp ha
    have h2 := mem_Ioc.mp hb
    omega
  · intro j hj
    obtain ⟨h0',hr⟩ := mem_erase.mp hj
    have hr' := mem_range.mp hr
    unfold highSlots at hr'
    refine ⟨e+1-j,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro j hj
    rfl

theorem compact_plan_assignment (G : GRH) {Z : ℝ} {K e k : ℕ}
    (hK : K∣32) (hk : 0 < K) (hZ : Z=(e:ℝ)/K) (hZ' : 153/32 ≤ Z) :
    ∃ w : SlotData→I Z→ℝ,
      (∀ v∈fullPlan K e,SlotSpec (r Z) K v (w v)) ∧
      finalAmplitude (maskAmplitude (actualHead Z k 29)) (fullPlan K e) w=fun _=>1 := by
  have hE : firstBin K ≤ e := by
    unfold firstBin
    have h : (153:ℝ)*K ≤ 32*e := by rw [hZ] at hZ'; rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hZ'; linarith
    exact Nat.div_le_of_le_mul (by exact_mod_cast (show (K:ℝ)*153 ≤ 32*e by linarith))
  have h13 : firstBin K ≤ 13*K := by
    unfold firstBin
    apply Nat.div_le_of_le_mul
    omega
  have he0 : 0 < e := by
    have hZ0 : (0:ℝ) < Z := by linarith
    rw [hZ] at hZ0
    by_contra! h
    interval_cases e
    norm_num at hZ0
  have hout : ∃ W : I Z→ℕ→ℝ,
      (∀ p j,0 ≤ W p j) ∧
      (∀ p∈highSet Z,∑ j∈range (highSlots K e),W p j=1) ∧
      (∀ p∉highSet Z,∀ j,W p j=0) ∧
      (∀ j < highSlots K e,∑ p,W p j*(r Z p)⁻¹ ≤ (highSlotMass K e j:ℝ)/S) ∧
      (∀ p j,j < highSlots K e → 0 < W p j → log (r Z p+2) ≤ (highSlotTime e j:ℝ)/K) := by
    by_cases he : 13*K ≤ e
    · exact high_slot_assignment G hK hk he hZ
    · refine ⟨fun _ _=>0,by simp,?_,by simp,by simp; intro j hj; positivity,by simp⟩
      intro p hp
      have hpr := lowPrime_spec p.property
      have hZ13 : Z < 13 := by
        rw [hZ,div_lt_iff₀ (by positivity)]
        exact_mod_cast (show e < 13*K by omega)
      have hlog := (mem_filter.mp hp).2
      linarith [hpr.2.2]
  obtain ⟨W,hW,hrow,hout,hcol,hshift⟩ := hout
  let w := fun (v : SlotData) (p : I Z) => if v.terminal then W p 0 else if v.j ≤ 13*K then fineAmplitude Z K v.j p else W p (e+1-v.j)
  have hterm : ∀ p, w (terminalData K e) p=W p 0 := by simp [w,terminalData]
  have hreg : ∀ p j, w (regularData K j) p =
      if j ≤ 13*K then fineAmplitude Z K j p else W p (e+1-j) := by simp [w,regularData]
  refine ⟨w,?_,?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨hvt,hlo,hhi,hm⟩ := regularPlan_mem K e v hv
      have hpos : 0 < v.j := regularPlan_first_pos hv
      have hrv : v=regularData K v.j := by cases v; simp_all [regularData]
      rw [hrv]
      by_cases h13' : v.j ≤ 13*K
      · have hwEq : w (regularData K v.j)=fun p=>fineAmplitude Z K v.j p := by funext p; rw [hreg,if_pos h13']
        rw [hwEq]
        exact ⟨hpos,fun p=>fineAmplitude_nonneg Z K _ _,
          fun p=>fineAmplitude_shift hk (hpos) p,
          fineAmplitude_mass Z hK hk (hpos) h13',
          fun _ _=>fineAmplitude_weighted Z hK hk (hpos) h13'⟩
      · have hwEq : w (regularData K v.j)=fun p=>W p (e+1-v.j) := by funext p; rw [hreg,if_neg h13']
        rw [hwEq]
        have hi : e+1-v.j < highSlots K e := by unfold highSlots; omega
        have h0 : 0 < e+1-v.j := by omega
        have hh : highSlotTime e (e+1-v.j)=v.j := by rw [highSlot_time_regular _ _ h0]; omega
        exact ⟨hpos,fun p=>hW _ _,fun p hp=>hh ▸ hshift p _ hi hp,
          by simpa [highSlotMass,h0.ne',hh,regularData] using hcol _ hi,fun h _=>False.elim (h13' h)⟩
    · have heq : v=terminalData K e := List.mem_singleton.mp hv
      subst v
      have hwEq : w (terminalData K e)=fun p=>W p 0 := by funext p; exact hterm p
      rw [hwEq]
      exact ⟨he0,fun p=>hW p _,fun p hp=>by
          simpa [highSlotTime,terminalData] using hshift p 0 (by simp [highSlots]) hp,
        by simpa [highSlotMass,terminalData] using hcol 0 (by simp [highSlots]),
        fun _ h=>by simp [terminalData] at h⟩
  · funext p
    unfold finalAmplitude fullPlan
    rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,regularPlan_sum _ _ hE]
    simp_rw [hreg,hterm]
    by_cases hhead : (p.val:ℝ) ≤ exp (153/32)
    · have hp : p∉highSet Z := by
        intro hp
        have hlog := (mem_filter.mp hp).2
        have hp0 := (lowPrime_spec p.property).1.pos
        have hh := (log_le_iff_le_exp (by exact_mod_cast hp0)).mpr hhead
        linarith
      have hf : ∀ j,fineAmplitude Z K j p=0 := by intro j; simp [fineAmplitude,fineSet,not_lt.mpr hhead]
      simp [maskAmplitude,(actualHead_29_mem Z k p).mpr hhead,hout p hp,hf]
    · have hhead' : exp (153/32) < (p.val:ℝ) := lt_of_not_ge hhead
      have hmask : maskAmplitude (actualHead Z k 29) p=0 := by
        simp [maskAmplitude,actualHead_29_mem,hhead]
      rw [hmask,zero_add]
      by_cases hh : p∈highSet Z
      · have hlog := (mem_filter.mp hh).2
        have hnot : ¬shift K p.val ≤ 13*K := by
          rw [fine_shift_le13 hk p]
          exact not_le.mpr hlog
        have hfine : ∀ j ≤ 13*K,fineAmplitude Z K j p=0 := by
          intro j hj
          unfold fineAmplitude
          split
          · rename_i hp
            exact False.elim (hnot ((mem_filter.mp hp).2.2.trans_le hj))
          · rfl
        have he13 : 13*K ≤ e := by
          have h := (fine_shift_bounds hk hZ p hhead').2
          omega
        rw [←sum_Ioc_consecutive _ h13 he13]
        have hz1 : (∑ j∈Ioc (firstBin K) (13*K),
            if j ≤ 13*K then fineAmplitude Z K j p else W p (e+1-j))=0 := by
          apply sum_eq_zero
          intro j hj
          have h := (mem_Ioc.mp hj).2
          simp [h,hfine j h]
        have hz2 : (∑ j∈Ioc (13*K) e,
            if j ≤ 13*K then fineAmplitude Z K j p else W p (e+1-j)) =
            ∑ j∈Ioc (13*K) e,W p (e+1-j) := by
          apply sum_congr rfl
          intro j hj
          simp [not_le.mpr (mem_Ioc.mp hj).1]
        rw [hz1,hz2,zero_add,high_regular_sum he13]
        exact hrow p hh
      · have hlog : log p.val ≤ 13 := by simpa [highSet] using hh
        have hshift13 := (fine_shift_le13 hk p).mpr hlog
        have hzero := hout p hh
        have hsum : (∑ j∈Ioc (firstBin K) e, if j ≤ 13*K then fineAmplitude Z K j p else W p (e+1-j)) =
            ∑ j∈Ioc (firstBin K) e,if j=shift K p.val then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro j hj
          by_cases h : j ≤ 13*K
          · simp [h,fineAmplitude,fineSet,p.property,hhead',eq_comm]
          · have hne : j≠shift K p.val := by omega
            simp [h,hne,hzero]
        rw [hsum,hzero,add_zero,sum_ite_eq',if_pos]
        exact mem_Ioc.mpr (fine_shift_bounds hk hZ p hhead')

end
end Second.Flow.Compact
