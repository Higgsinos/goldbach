import Second.Flow.AtomBasis
import Second.Flow.AtomCertificate
import Second.Flow.ActualClock
import SpectralChen.Clocks.GlobalLaneMass

namespace Second.Flow.Compact

open Finset Real
open SpectralChen.Lanes (shift shift_le)
open SpectralChen.Intervals.Rows.Ordered.Grid (tick fine_bin)
open Second.Rows.ActualDensity
open scoped Classical
noncomputable section

def fineSet (Z : ℝ) (K j : ℕ) : Finset ℕ :=
  (lowPrimes Z).filter fun p => exp (153/32) < (p:ℝ) ∧ shift K p=j

lemma fineSet_mem {Z : ℝ} {K j p : ℕ} (hK : 0 < K) (hj : 0 < j) (hp : p∈fineSet Z K j) :
    p.Prime ∧ exp (153/32) < (p:ℝ) ∧ exp ((↑(j-1:ℕ):ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/K) := by
  obtain ⟨hs,hp153,hshift⟩ := mem_filter.mp hp
  have hpr := (lowPrime_spec hs).1
  refine ⟨hpr,hp153,?_,(shift_le hK hpr.pos).mp hshift.le⟩
  rw [←not_le,←shift_le hK hpr.pos,hshift]
  omega

lemma fineSet_mass (Z : ℝ) {K j : ℕ} (hK : K∣32) (hK0 : 0 < K) (hj : 0 < j) (hj' : j ≤ 13*K) :
    (∑ p∈fineSet Z K j,1/((p:ℝ)-2)) ≤ (tick K j:ℝ)/priceScale :=
  by simpa only [priceScale,Nat.cast_pow,Nat.cast_ofNat] using fine_bin hK hK0 hj' (fineSet Z K j) (fun p hp => fineSet_mem hK0 hj hp)

lemma fine_slot_count (Z : ℝ) {K j : ℕ} (hK : K∣32) (hK0 : 0 < K) (hj : 0 < j) (hj' : j ≤ 13*K) :
    (∑ p∈fineSet Z K j,((p:ℝ)-1)/((p:ℝ)-2)) ≤ (∑ l ∈ Ioc (max 153 ((j-1)*(32/K))) (j*(32/K)), Atoms.table l:ℕ)/(10^14:ℝ) := by
  let A := fineSet Z K j
  let slots := Ioc (max 153 ((j-1)*(32/K))) (j*(32/K))
  have he : K*(32/K)=32 := Nat.mul_div_cancel' hK
  have he' (n : ℕ) : ((↑(n*(32/K):ℕ):ℝ)/32)=(n:ℝ)/K := by
    have h : (K:ℝ)*(↑(32/K:ℕ):ℝ)=32 := by exact_mod_cast he
    rw [Nat.cast_mul,div_eq_div_iff (by norm_num) (by positivity)]
    linear_combination (n:ℝ)*h
  have hmap : ∀ p∈A,shift 32 p∈slots := by
    intro p hp
    obtain ⟨hpr,hp153,hlo,hhi⟩ := fineSet_mem hK0 hj hp
    apply mem_Ioc.mpr
    refine ⟨max_lt ?_ ?_,?_⟩
    · rw [←not_le,shift_le (by decide : 0 < (32:ℕ)) hpr.pos]
      exact not_le.mpr hp153
    · rw [←not_le,shift_le (by decide : 0 < (32:ℕ)) hpr.pos]
      norm_num only [Nat.cast_ofNat]
      rw [he']
      exact not_le.mpr hlo
    · rw [shift_le (by decide : 0 < (32:ℕ)) hpr.pos]
      norm_num only [Nat.cast_ofNat]
      rw [he']
      exact hhi
  have hpartition : (∑ p∈A,((p:ℝ)-1)/((p:ℝ)-2)) =
      ∑ l∈slots, ∑ p∈A.filter (fun p => shift 32 p=l), ((p:ℝ)-1)/((p:ℝ)-2) :=
    (sum_fiberwise_of_maps_to hmap _).symm
  rw [hpartition,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro l hl
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hl
  have h154 : 154 ≤ l := by have := (le_max_left 153 ((j-1)*(32/K))).trans_lt hlo; omega
  have h416 : l ≤ 416 := hhi.trans ((Nat.mul_le_mul_right _ hj').trans_eq (by rw [Nat.mul_assoc,he]))
  have hvalid := Atoms.weighted_certificate l h154 h416
  apply Atoms.atom_valid_bound h154 hvalid
  intro p hp
  obtain ⟨hp,hshift⟩ := mem_filter.mp hp
  have hpr := (fineSet_mem hK0 hj hp).1
  refine ⟨hpr,?_,(shift_le (by decide : 0 < (32:ℕ)) hpr.pos).mp hshift.le⟩
  rw [show ((l:ℝ)-1)/32=(↑(l-1:ℕ):ℝ)/((32:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num,←not_le,←shift_le (by decide : 0 < (32:ℕ)) hpr.pos,hshift]
  omega

def fineAmplitude (Z : ℝ) (K j : ℕ) (p : I Z) : ℝ := if p.val∈fineSet Z K j then 1 else 0

lemma fineAmplitude_nonneg (Z : ℝ) (K j : ℕ) (p : I Z) : 0 ≤ fineAmplitude Z K j p := by
  unfold fineAmplitude; split <;> norm_num

lemma fineAmplitude_shift {Z : ℝ} {K j : ℕ} (hK : 0 < K) (hj : 0 < j) (p : I Z) :
    0 < fineAmplitude Z K j p → log (r Z p+2) ≤ (j:ℝ)/K := by
  intro hp
  unfold fineAmplitude at hp
  split at hp
  · rename_i h
    have he := (fineSet_mem hK hj h).2.2.2
    rw [show r Z p+2=(p.val:ℝ) by unfold r; ring]
    exact (log_le_iff_le_exp (by exact_mod_cast (lowPrime_spec p.property).1.pos)).mpr he
  · norm_num at hp

lemma fineAmplitude_image (Z : ℝ) (K j : ℕ) :
    ((univ : Finset (I Z)).filter (fun p => p.val∈fineSet Z K j)).image Subtype.val = fineSet Z K j := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hq).2
  · intro hp
    let q : I Z := ⟨p,(mem_filter.mp hp).1⟩
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

lemma fineAmplitude_mass (Z : ℝ) {K j : ℕ} (hK : K∣32) (hK0 : 0 < K) (hj : 0 < j) (hj' : j ≤ 13*K) :
    (∑ p,fineAmplitude Z K j p*(r Z p)⁻¹) ≤ (tick K j:ℝ)/priceScale := by
  have he : (∑ p,fineAmplitude Z K j p*(r Z p)⁻¹) = ∑ p∈fineSet Z K j,1/((p:ℝ)-2) := by
    rw [←fineAmplitude_image Z K j,sum_image (fun x _ y _ h => Subtype.val_injective h),sum_filter]
    apply sum_congr rfl
    intro p _
    unfold fineAmplitude r
    split <;> simp [one_div]
  rw [he]
  exact fineSet_mass Z hK hK0 hj hj'

lemma fineAmplitude_weighted (Z : ℝ) {K j : ℕ} (hK : K∣32) (hK0 : 0 < K) (hj : 0 < j) (hj' : j ≤ 13*K) :
    (∑ p,fineAmplitude Z K j p*(r Z p)⁻¹*(r Z p+1)) ≤ (∑ l ∈ Ioc (max 153 ((j-1)*(32/K))) (j*(32/K)), Atoms.table l:ℕ)/(10^14:ℝ) := by
  have he : (∑ p,fineAmplitude Z K j p*(r Z p)⁻¹*(r Z p+1)) =
      ∑ p∈fineSet Z K j,((p:ℝ)-1)/((p:ℝ)-2) := by
    rw [←fineAmplitude_image Z K j,sum_image (fun x _ y _ h => Subtype.val_injective h),sum_filter]
    apply sum_congr rfl
    intro p _
    unfold fineAmplitude r
    split
    · simp only [one_mul]
      ring
    · simp
  rw [he]
  exact fine_slot_count Z hK hK0 hj hj'

end
end Second.Flow.Compact
