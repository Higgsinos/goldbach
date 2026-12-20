import Second.Rows.SquareCap

/-! An elementary terminal square price. The admissible odd integers
are separated by at least two, and the reciprocal sum telescopes. -/
noncomputable section
namespace Second.Rows
open Finset Real Second.Flow Second.Rows.ActualDensity
open scoped Classical

theorem odd_reciprocal_square_tail (s : Finset ℕ) {u : ℝ} (hu : 2 < u)
    (hs : ∀ p ∈ s,Odd p ∧ u ≤ (p:ℝ)) :
    (∑ p ∈ s,1/((p:ℝ)*((p:ℝ)-1))) ≤ 1/(2*(u-2)) := by
  induction s using Finset.induction_on_min generalizing u with
  | empty =>
    rw [sum_empty]
    exact one_div_nonneg.mpr (by linarith)
  | insert p s hmin ih =>
    obtain ⟨hp,hup⟩ := hs p (mem_insert_self _ _)
    have hp0 : (2:ℝ) < p := hu.trans_le hup
    have hp' : (0:ℝ) < p := by linarith
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hp2 : 0 < (p:ℝ)-2 := by linarith
    have hpnot : p∉s := fun h => (hmin p h).false
    have hs' (q : ℕ) (hq : q ∈ s) : Odd q ∧ ((p:ℝ)+2) ≤ q := by
      obtain ⟨hqodd,_⟩ := hs q (mem_insert_of_mem hq)
      have hlt := hmin q hq
      have hstep : p+2 ≤ q := by
        obtain ⟨a,ha⟩ := hp
        obtain ⟨b,hb⟩ := hqodd
        omega
      exact ⟨hqodd,by exact_mod_cast hstep⟩
    rw [sum_insert hpnot]
    have h := ih (u:=(p:ℝ)+2) (by linarith) hs'
    have h0 : (1:ℝ)/((p:ℝ)*((p:ℝ)-1)) + 1/(2*((p:ℝ)+2-2)) ≤ 1/(2*((p:ℝ)-2)) := by
      have he : (1:ℝ)/((p:ℝ)*((p:ℝ)-1)) + 1/(2*((p:ℝ)+2-2)) =
          ((p:ℝ)+1)/(2*(p:ℝ)*((p:ℝ)-1)) := by
        rw [add_sub_cancel_right]
        field_simp [hp'.ne',hp1.ne']
        <;> ring
      rw [he]
      apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hp') hp1) (mul_pos (by norm_num) hp2)).mpr
      nlinarith
    exact ((add_le_add le_rfl h).trans h0).trans
      (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem prime_square_tail (s : Finset ℕ) {u : ℝ} (hu : 2 < u)
    (hs : ∀ p ∈ s,p.Prime ∧ u ≤ (p:ℝ)) :
    (∑ p ∈ s,1/((p:ℝ)*((p:ℝ)-1))) ≤ 1/(2*(u-2)) := by
  apply odd_reciprocal_square_tail s hu
  intro p hp
  obtain ⟨hpr,hle⟩ := hs p hp
  have hne : p ≠ 2 := by intro h; subst p; norm_num at hle; linarith
  exact ⟨hpr.odd_of_ne_two hne,hle⟩

theorem star_square_outside {N q : ℕ} {Z : ℝ} (hq : N < q^2) (f : ℕ→ℝ) :
    starProgression N Z (q^2) f=0 := by
  unfold starProgression
  apply sum_eq_zero
  intro t ht
  have hlt := mem_range.mp ht
  have hnot : ¬ q^2 ∣ N-t := fun hd =>
    hq.not_ge ((Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le _ _))
  simp [hnot]

theorem Cell.square_tail_cap {N : ℕ} (c : Cell N) (hN : Even N) (hNpos : 0 < N)
    (hZ : log 3 ≤ c.Z) {u : ℝ} (hu : 2 < u)
    (hB : c.Bstar=(N:ℝ)/6*activeSurvival N c.Z)
    (P : Finset ℕ) (hP : ∀ q ∈ P,q.Prime ∧ c.Z < log q ∧ u ≤ (q:ℝ)) :
    (∑ q ∈ P,c.starNormProgression c.VV (q^2)) ≤ (log N/4)/(vacant (r c.Z) ∅)*(1/(2*(u-2)))+
      (Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar) := by
  let S := P.filter fun q => q^2 ≤ N
  have hsum : (∑ q ∈ P,c.starNormProgression c.VV (q^2)) =
      ∑ q ∈ S,c.starNormProgression c.VV (q^2) := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hq' : q^2 ≤ N
    · simp [hq']
    · have h := star_square_outside (Z:=c.Z) (lt_of_not_ge hq') c.VV
      simp [hq',Cell.starNormProgression,h]
  rw [hsum]
  have hsub : S⊆Icc 1 (Nat.sqrt N) := by
    intro q hq
    obtain ⟨hq,hh⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(hP q hq).1.pos,Nat.le_sqrt'.mpr hh⟩
  have hc := card_le_card hsub
  have hc' : (S.card:ℝ) ≤ Nat.sqrt N := by
    rw [Nat.card_Icc] at hc
    simp at hc
    exact_mod_cast hc
  have hv : 0 < vacant (r c.Z) ∅ := by
    rw [survival_factor N c.Z]
    exact mul_pos (activeSurvival_pos N c.Z) (virtualSurvival_pos N c.Z)
  have htail := prime_square_tail S hu
    (fun q hq => ⟨(hP q (mem_filter.mp hq).1).1,(hP q (mem_filter.mp hq).1).2.2⟩)
  have hbound (q : ℕ) (hq : q ∈ S) :=
    c.square_star_cap hN hNpos hZ (hP q (mem_filter.mp hq).1).1
      (hP q (mem_filter.mp hq).1).2.1 hB
  calc
    _ ≤ ∑ q ∈ S, ((log N/4)/(vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1)))+
        2*(log N/4)/c.Bstar) := sum_le_sum hbound
    _ = (log N/4)/(vacant (r c.Z) ∅)*(∑ q ∈ S,1/((q:ℝ)*((q:ℝ)-1)))+
        S.card*(2*(log N/4)/c.Bstar) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum]
      congr 1
      apply sum_congr rfl
      intro q hq
      simp only [div_eq_mul_inv,mul_inv] <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left htail (by positivity))
      (mul_le_mul_of_nonneg_right hc' (by positivity [c.positiveNorm]))

theorem Cell.weighted_square_tail_cap {N : ℕ} (c : Cell N) (hN : Even N) (hNpos : 0 < N)
    (hZ : log 3 ≤ c.Z) {u : ℝ} (hu : 2 < u)
    (hB : c.Bstar=(N:ℝ)/6*activeSurvival N c.Z)
    (A : ℕ → ℝ) (hA : ∀ q, 0 ≤ A q ∧ A q ≤ 1)
    (P : Finset ℕ) (hP : ∀ q ∈ P,q.Prime ∧ c.Z < log q ∧ u ≤ (q:ℝ)) :
    (∑ q ∈ P,A q*c.starNormProgression c.VV (q^2)) ≤ (log N/4)/(vacant (r c.Z) ∅)*(1/(2*(u-2)))+
      (Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar) := by
  let S := P.filter fun q => q^2 ≤ N
  have hsum : (∑ q ∈ P,A q*c.starNormProgression c.VV (q^2)) =
      ∑ q ∈ S,A q*c.starNormProgression c.VV (q^2) := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hq' : q^2 ≤ N
    · simp [hq']
    · have h := star_square_outside (Z:=c.Z) (lt_of_not_ge hq') c.VV
      simp [hq',Cell.starNormProgression,h]
  rw [hsum]
  have hsub : S⊆Icc 1 (Nat.sqrt N) := by
    intro q hq
    obtain ⟨hq,hh⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(hP q hq).1.pos,Nat.le_sqrt'.mpr hh⟩
  have hc := card_le_card hsub
  have hc' : (S.card:ℝ) ≤ Nat.sqrt N := by
    rw [Nat.card_Icc] at hc
    simp at hc
    exact_mod_cast hc
  have hv : 0 < vacant (r c.Z) ∅ := by
    rw [survival_factor N c.Z]
    exact mul_pos (activeSurvival_pos N c.Z) (virtualSurvival_pos N c.Z)
  have htail := prime_square_tail S hu
    (fun q hq => ⟨(hP q (mem_filter.mp hq).1).1,(hP q (mem_filter.mp hq).1).2.2⟩)
  have hbound (q : ℕ) (hq : q ∈ S) : A q*c.starNormProgression c.VV (q^2) ≤
      (log N/4)/(vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1)))+2*(log N/4)/c.Bstar := by
    have hpr := (hP q (mem_filter.mp hq).1).1
    have hq' : (1:ℝ) < (q:ℝ) := by exact_mod_cast hpr.one_lt
    have hcap := c.square_star_cap hN hNpos hZ hpr (hP q (mem_filter.mp hq).1).2.1 hB
    have hp : 0 ≤ (log N/4)/(vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1)))+2*(log N/4)/c.Bstar := by positivity [c.positiveNorm]
    exact (mul_le_mul_of_nonneg_left hcap (hA q).1).trans (mul_le_of_le_one_left hp (hA q).2)
  calc
    _ ≤ ∑ q ∈ S, ((log N/4)/(vacant (r c.Z) ∅*((q:ℝ)*((q:ℝ)-1)))+
        2*(log N/4)/c.Bstar) := sum_le_sum hbound
    _ = (log N/4)/(vacant (r c.Z) ∅)*(∑ q ∈ S,1/((q:ℝ)*((q:ℝ)-1)))+
        S.card*(2*(log N/4)/c.Bstar) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum]
      congr 1
      apply sum_congr rfl
      intro q hq
      simp only [div_eq_mul_inv,mul_inv] <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left htail (by positivity))
      (mul_le_mul_of_nonneg_right hc' (by positivity [c.positiveNorm]))

end Second.Rows


