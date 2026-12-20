import SpectralChen.Transfer.GlobalResolventPrime

/-! Independent local unit averages for the prime sample. Each active
prime p hits with probability 1/(p-1). A forced miss does not change the
mass, regardless of the value assigned at that coordinate. -/
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows (V)
open Finset

def fixBit (p : ℕ) (x : ℝ) (f : Outcome → ℝ) (ω : Outcome) :=
  f (Function.update ω p x)

def independent : List ℕ → Average
  | [] =>
    { toFun := fun f => f 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  | p::P =>
    { toFun := fun f => g p * independent P (fixBit p 1 f) +
        (1-g p) * independent P (fixBit p 0 f)
      map_add' := by
        intro f h
        have hadd (x : ℝ) : fixBit p x (f+h) = fixBit p x f + fixBit p x h := rfl
        rw [hadd,hadd,map_add,map_add]
        ring
      map_smul' := by
        intro c f
        have hsmul (x : ℝ) : fixBit p x (c • f) = c • fixBit p x f := rfl
        rw [hsmul,hsmul,map_smul,map_smul]
        simp only [RingHom.id_apply,smul_eq_mul]
        ring }

private theorem mask_update {p : ℕ} {P : List ℕ} (hn : p ∉ P)
    (N : ℕ) (x : ℝ) (ω : Outcome) :
    prefixMask N P (Function.update ω p x) = prefixMask N P ω := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    simp only [List.mem_cons,not_or] at hn
    obtain ⟨hne,hP⟩ := hn
    simp [prefixMask,SignedStep.extend,hit,Function.update_of_ne (Ne.symm hne),ih hP]

private theorem mask_bit {p : ℕ} {P : List ℕ} (hn : p ∉ P)
    (N : ℕ) (x : ℝ) :
    fixBit p x (prefixMask N (p::P)) =
      (1 - (if p ∣ N then 0 else x)) • prefixMask N P := by
  funext ω
  simp only [fixBit,prefixMask,SignedStep.extend,hit,mask_update hn,
    Function.update_self,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem independent_mask {P : List ℕ} (hP : P.Nodup) (N : ℕ) :
    independent P (prefixMask N P) =
    ∏ p ∈ P.toFinset.filter (fun p => ¬p ∣ N), (1-g p) := by
  induction P with
  | nil => simp [independent,prefixMask]
  | cons p P ih =>
    obtain ⟨hn,hP⟩ := List.nodup_cons.mp hP
    have hnm : p ∉ P.toFinset.filter (fun p => ¬p ∣ N) := by simp [hn]
    rw [independent]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,mask_bit hn,map_smul,smul_eq_mul,
      ih hP,List.toFinset_cons,filter_insert]
    by_cases hd : p ∣ N
    · simp [hd]; ring
    · simp [hd,prod_insert hnm]

def primeReference (P : List ℕ) (q : ℕ) : Average :=
  (1 / (q.totient:ℝ)) • independent (P ++ seven)

theorem reference_value {P : List ℕ} {N q : ℕ} {z : ℝ} (hP : (P ++ seven).Nodup)
    (hc : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    primeReference P q (prefixMask N (P ++ seven)) = V N z / q.totient := by
  have hfin : (P ++ seven).toFinset.filter (fun p => ¬ p ∣ N) =
      (range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) := by
    ext p
    simp only [mem_filter,List.mem_toFinset,hc,mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpr,h3,hz⟩,hd⟩
      exact ⟨Nat.le_floor hz,hpr,h3,hd⟩
    · rintro ⟨hp,hpr,h3,hd⟩
      have hz : 0 ≤ z := by
        by_contra! h
        rw [Nat.floor_of_nonpos h.le] at hp
        omega
      exact ⟨⟨hpr,h3,(Nat.cast_le.mpr hp).trans (Nat.floor_le hz)⟩,hd⟩
  rw [primeReference,LinearMap.smul_apply,smul_eq_mul,independent_mask hP,hfin,
      mul_comm,←div_eq_mul_one_div]
  rfl

theorem prime_input {P : List ℕ} {N q : ℕ} {z key : ℝ} (hP : (P ++ seven).Nodup)
    (hc : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hk : key / v (P ++ seven) ≤ 1.005 * (0.089 * Real.log N))
    (h : (primeSample N z q P key (primeReference P q)).Estimates) :
    PrimeInput N z q P key (primeReference P q) :=
  ⟨hc,reference_value hP hc,hk,h⟩

def bits (N : ℕ) (J : List ℕ) (ω : Outcome) := (J.map fun p => hit N p ω).prod

theorem bits_update {p N : ℕ} {J : List ℕ} (h : p ∉ J) (x : ℝ) (ω : Outcome) :
    bits N J (Function.update ω p x) = bits N J ω := by
  unfold bits
  congr 1
  apply List.map_congr_left
  intro a ha
  have hne : a ≠ p := by rintro rfl; contradiction
  simp [hit,Function.update_of_ne hne]

theorem independent_hits {P J : List ℕ} {N : ℕ} (hP : P.Nodup)
    (hnd : J.Nodup) (hJ : J ⊆ P) (ha : ∀ p ∈ J, ¬p ∣ N) :
    independent P (bits N J) = (J.map g).prod := by
  induction P generalizing J with
  | nil =>
    have h : J = [] := by
      cases J with
      | nil => rfl
      | cons p J => exact False.elim (by simpa using hJ (List.mem_cons_self ..))
    simp [h,bits,independent]
  | cons p P ih =>
    have hn := (List.nodup_cons.mp hP).2
    rw [independent]
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    by_cases hp : p ∈ J
    · have hsub : J.erase p ⊆ P := by
        intro a ha
        obtain ⟨hne,hm⟩ := hnd.mem_erase_iff.mp ha
        exact (List.mem_cons.mp (hJ hm)).resolve_left hne
      have he := ih hn (hnd.erase p) hsub (fun a h => ha a (List.mem_of_mem_erase h))
      have hfix (x : ℝ) : fixBit p x (bits N J) = x • bits N (J.erase p) := by
        funext ω
        have hperm := ((List.perm_cons_erase hp).map
          (fun a => hit N a (Function.update ω p x))).prod_eq
        change (J.map _).prod = _
        rw [hperm,List.map_cons,List.prod_cons]
        change hit N p (Function.update ω p x) * bits N (J.erase p)
            (Function.update ω p x) = _
        rw [bits_update hnd.not_mem_erase]
        simp [hit,ha p hp]
      rw [hfix,hfix,one_smul,zero_smul,map_zero,he,((List.perm_cons_erase hp).map g).prod_eq]
      simp
    · have hsub : J ⊆ P := by
        intro a ha
        exact (List.mem_cons.mp (hJ ha)).resolve_left (by rintro rfl; contradiction)
      have hfix (x : ℝ) : fixBit p x (bits N J) = bits N J := funext (bits_update hp x)
      rw [hfix,hfix,ih hn hnd hsub ha]
      ring

theorem reference_hits {P J : List ℕ} {N q : ℕ} (hP : (P ++ seven).Nodup)
    (hnd : J.Nodup) (hJ : J ⊆ P ++ seven) (ha : ∀ p ∈ J, ¬p ∣ N) :
    primeReference P q (fun ω => (J.map (fun p => hit N p ω)).prod) =
      (1/((q.totient):ℝ)) * (J.map g).prod := by
  rw [primeReference,LinearMap.smul_apply,smul_eq_mul]
  exact congrArg (fun z : ℝ => (1/(q.totient:ℝ))*z) (independent_hits hP hnd hJ ha)

end SpectralChen.Resolvent

#print axioms SpectralChen.Resolvent.prime_input
#print axioms SpectralChen.Resolvent.reference_hits
