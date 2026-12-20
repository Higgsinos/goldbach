import Second.Rows.Assembly
import Second.Rows.StarMarks

/-! Directional restoration on the short cells. The complete signed
diagonal has upper bound one, so deleted positive Mangoldt rows use
one common correction. -/
noncomputable section
namespace Second.Rows
open Finset Real
open scoped Classical

def extraStar (N : ℕ) (Z : ℝ) (t : ℕ) : ℝ := max 0 (starWeight N Z t-physicalWeight N t)
def omittedPhys (N : ℕ) (Z : ℝ) (t : ℕ) : ℝ := max 0 (physicalWeight N t-starWeight N Z t)
def baseCount (N : ℕ) : ℕ := ((Icc 1 (Nat.sqrt N)).filter Nat.Prime).card

theorem higherMass_prime_bound {N : ℕ} (hN : 0<N) :
    higherMass N ≤ (baseCount N:ℝ)*(log N/4) := by
  let P := (Icc 1 (Nat.sqrt N)).filter Nat.Prime
  calc
    higherMass N ≤ ∑ p ∈ P,baseMass N p := by
      unfold higherMass baseMass
      rw [sum_comm]
      apply sum_le_sum
      intro t ht
      by_cases hp : t.Prime
      · rw [ite_eq_left hp]
        exact sum_nonneg fun p hq => by split <;> linarith [(vonWeighted_bounds (mem_range.mp ht)).1]
      · rw [ite_eq_right hp]
        by_cases hp' : IsPrimePow t
        · obtain ⟨hpr,hlo,hhi⟩ := higher_base (mem_range.mp ht) hp' hp
          have hm : t.minFac ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,hhi⟩,hpr⟩
          simp [hm]
        · simp [vonWeighted,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp']
    _ ≤ ∑ p ∈ P,log N/4 := sum_le_sum fun p hp => baseMass_log hN (mem_filter.mp hp).2
    _ = _ := by simp [baseCount,P]

theorem extraStar_point {N t : ℕ} {Z : ℝ} (ht : t<N) :
    extraStar N Z t ≤ (if t.Prime then 0 else vonWeighted N t) +
      (if t ≤ 53 then log N/4 else 0) +
      (if t=N-1 then log N/4 else 0) := by
  have hstar := star_bounds (Z:=Z) ht
  have hvon := vonWeighted_bounds ht
  have hA : 0 ≤ (if t ≤ 53 then log N/4 else 0) := by split <;> positivity
  have hB : 0 ≤ (if t=N-1 then log N/4 else 0) := by split <;> positivity
  unfold extraStar
  apply max_le
  · split <;> linarith
  · by_cases hp : t.Prime
    · rw [ite_eq_left hp]
      by_cases hrow : t ∈ sample N
      · unfold physicalWeight
        rw [ite_eq_left hrow,← vonWeighted_prime hp]
        linarith only [hstar.2,hA,hB]
      · unfold physicalWeight
        rw [ite_eq_right hrow,sub_zero]
        by_cases hsmall : t ≤ 53
        · rw [ite_eq_left hsmall]
          linarith only [hstar.2,hvon.2,hB]
        · by_cases hd : t ∣ N
          · simp [starWeight,hp.minFac_eq,hd]
            linarith
          · have hh : t=N-1 := by
              by_contra! hn
              exact hrow (mem_sample.mpr ⟨ht,hp,by omega,hd,by omega⟩)
            rw [ite_eq_left hh]
            linarith only [hstar.2,hvon.2,hA]
    · have hrow : t∉sample N := fun hm => hp (mem_sample.mp hm).2.1
      simp only [physicalWeight,ite_eq_right hrow,sub_zero,ite_eq_right hp]
      linarith only [hstar.2,hA,hB]

theorem omittedPhys_point {N t : ℕ} {Z : ℝ} (ht : t<N) :
    omittedPhys N Z t ≤ if 53<t ∧ (t:ℝ) ≤ exp Z then log N/4 else 0 := by
  have hstar := star_bounds (Z:=Z) ht
  unfold omittedPhys physicalWeight
  by_cases hrow : t ∈ sample N
  · rw [ite_eq_left hrow]
    obtain ⟨_,hp,hlarge,hnd,_⟩ := mem_sample.mp hrow
    have hprim := vonWeighted_prime (N:=N) hp
    have hvon := vonWeighted_bounds ht
    by_cases hsmall : log t ≤ Z
    · have hexp := (log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hsmall
      rw [ite_eq_left ⟨hlarge,hexp⟩]
      exact max_le (by positivity) (by linarith only [hstar.1,hprim ▸ hvon.2])
    · rw [starWeight,hp.minFac_eq,ite_eq_right (not_or.mpr ⟨hsmall,hnd⟩),hprim,
        sub_self,max_self]
      split <;> positivity
  · rw [ite_eq_right hrow]
    have h := max_eq_left (show 0-starWeight N Z t ≤ 0 by linarith only [hstar.1])
    rw [h]
    split <;> positivity

theorem extraStar_mass {N : ℕ} {Z : ℝ} (hN : 0<N) :
    ∑ t ∈ range N,extraStar N Z t ≤ ((baseCount N:ℝ)+55)*(log N/4) := by
  have h := sum_le_sum (s:=range N) fun t ht => extraStar_point (Z:=Z) (mem_range.mp ht)
  simp only [sum_add_distrib] at h
  have hsmall : ∑ t ∈ range N,(if t ≤ 53 then log N/4 else 0) ≤ 54*(log N/4) := by
    rw [← sum_filter]
    have hc : ((range N).filter (fun t => t ≤ 53)).card ≤ 54 := by
      have hh : (range N).filter (fun t => t ≤ 53) ⊆ range 54 := fun t ht =>
        mem_range.mpr (by have := (mem_filter.mp ht).2; omega)
      simpa using card_le_card hh
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hend : ∑ t ∈ range N,(if t=N-1 then log N/4 else 0) ≤ log N/4 := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  have hm := higherMass_prime_bound hN
  unfold higherMass at hm
  linarith only [h,hsmall,hend,hm]

theorem omittedPhys_mass {N : ℕ} {Z : ℝ} :
    ∑ t ∈ range N,omittedPhys N Z t ≤ (if exp Z ≤ 53 then 0 else exp Z)*(log N/4) := by
  have h := sum_le_sum (s:=range N) fun t ht => omittedPhys_point (Z:=Z) (mem_range.mp ht)
  apply h.trans
  by_cases hz : exp Z ≤ 53
  · rw [ite_eq_left hz,zero_mul]
    apply sum_nonpos
    intro t ht
    have ht' : ¬(53<t ∧ (t:ℝ) ≤ exp Z) := by
      intro hp
      have : (53:ℝ)<t := by exact_mod_cast hp.1
      linarith only [this,hp.2,hz]
    rw [ite_eq_right ht']
  · rw [ite_eq_right hz,← sum_filter]
    have hsub : (range N).filter (fun t : ℕ => 53<t ∧ (t:ℝ) ≤ exp Z) ⊆ Finset.Icc (1:ℕ) (Nat.floor (exp Z)) := by
      intro t ht
      obtain ⟨_,ha,hb⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨by omega,Nat.le_floor hb⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    simp at hc
    have hc' : (((range N).filter (fun t : ℕ => 53<t ∧ (t:ℝ) ≤ exp Z)).card:ℝ) ≤ exp Z :=
      (Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos _).le)
    simpa [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc' (show 0 ≤ log N/4 by positivity)

theorem signed_restore {N : ℕ} {Z D : ℝ} (hN : 0<N) (hD : 0 ≤ D)
    (f : ℕ→ℝ) (hf : ∀ t ∈ range N,-D ≤ f t ∧ f t ≤ 1) :
    (∑ t ∈ range N,starWeight N Z t*f t) -
      ((baseCount N:ℝ)+55+D*(if exp Z ≤ 53 then 0 else exp Z))*(log N/4) ≤ ∑ t ∈ sample N,weight N t*f t := by
  have hpoint (t : ℕ) (ht : t ∈ range N) :
      starWeight N Z t*f t-physicalWeight N t*f t ≤ extraStar N Z t+D*omittedPhys N Z t := by
    have h := hf t ht
    unfold extraStar omittedPhys
    by_cases hleft : starWeight N Z t ≤ physicalWeight N t
    · rw [max_eq_left (by linarith : starWeight N Z t-physicalWeight N t ≤ 0),
        max_eq_right (by linarith : 0 ≤ physicalWeight N t-starWeight N Z t),zero_add]
      have he := mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr hleft)
      nlinarith only [he]
    · have hleft' := le_of_lt (lt_of_not_ge hleft)
      rw [max_eq_right (sub_nonneg.mpr hleft'),max_eq_left (by linarith : physicalWeight N t-starWeight N Z t ≤ 0),
        mul_zero,add_zero]
      have he := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hleft')
      nlinarith only [he]
  have hsum := sum_le_sum hpoint
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hsum
  have he := extraStar_mass (Z:=Z) hN
  have ho := mul_le_mul_of_nonneg_left (omittedPhys_mass (N:=N) (Z:=Z)) hD
  have hphysical :
      (∑ t ∈ range N,physicalWeight N t*f t) = ∑ t ∈ sample N,weight N t*f t := by
    unfold sample physicalWeight
    rw [sum_filter]
    apply sum_congr rfl
    intro t ht
    simp only [mem_sample,mem_range.mp ht,true_and]
    split <;> simp
  rw [hphysical] at hsum
  linarith only [hsum,he,ho]

theorem Cell.signed_diagonal_restore {N d : ℕ} (c : Cell N) (hN : 0<N)
    (hs : log N<(d+1)*c.Z) (hd : d ≤ 40) :
    c.starAverage c.FF-c.starAverage (fun t => c.J t*c.VV t)-
      ((baseCount N:ℝ)+55+(d+1)*(if exp c.Z ≤ 53 then 0 else exp c.Z))*(log N/4)/c.Bstar ≤ c.average c.FF-c.average (fun t => c.J t*c.VV t) := by
  let f := fun t => c.FF t-c.J t*c.VV t
  have hf (t : ℕ) (ht : t ∈ range N) : -((d:ℝ)+1) ≤ f t ∧ f t ≤ 1 := by
    have hJ := c.J_bound_all hs ht
    have hF := F_abs_le_one (k:=K (N-t) c.Z) c.height_bound
    have hV := V_abs_le_one (k:=K (N-t) c.Z) c.height_bound
    have hcap := mul_le_mul_of_nonneg_left (abs_le.mp hV).2 hJ.1
    constructor
    · unfold f FF VV
      linarith only [(abs_le.mp hF).1,hcap,hJ.2]
    · have h := (response_bounds (h:=c.h) (K:=K (N-t) c.Z)
        (EC:=c.J t) (EB:=0) (Esq:=0) c.height_bound
        (by simpa using hJ.1) (by simpa using hJ.2.trans (show (d:ℝ) ≤ 40 by exact_mod_cast hd))).1
      simpa [f,Cell.FF,Cell.VV,response,mul_comm] using h
  have hh := signed_restore (Z:=c.Z) hN (D:=(d:ℝ)+1) (by positivity) f hf
  have h := div_le_div_of_nonneg_right hh c.positiveNorm.le
  unfold Cell.starAverage Cell.average
  unfold f at h
  simp only [mul_sub,sum_sub_distrib,sub_div] at h
  exact h

end Second.Rows




