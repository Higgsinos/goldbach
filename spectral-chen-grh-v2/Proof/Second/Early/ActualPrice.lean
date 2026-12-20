import Second.Early.Bands
import Second.Early.PackedSource
import Second.Rows.ActivationRead

/-! Read actual primitive frequency boxes at any admissible height.
For a marked cell the coherent average over the external characters
supplies the coefficient bound before the tensor transfer. -/
noncomputable section
namespace Second.Early
open Finset Real
open scoped Classical
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open Second.Rows.ActualDensity
open Second.Flow

theorem actual_early_box {N Q : ℕ} {Z H x c β : ℝ}
    (hN : 0 < N) (hQ : 0 < Q) (hH : log Q ≤ H/2-x) (hX : log Q+x ≤ log N/2)
    (hL : log N ≤ 56) (hv : (1/1000:ℝ) ≤ activeSurvival N Z)
    (hbig : ∀ p ∈ Q.primeFactors,Z < log p)
    (hβ : (Q.totient:ℝ)/Q ≤ β)
    (hband : ∀ A : Finset (I Z),cost (r Z) A ≤ x →
      Band N (modeList A).prod (normWeight N Z Q) 1
        ((Q.totient:ℝ)/((N:ℝ)/6)*(√N*(eta*log ((Q*(modeList A).prod:ℕ):ℝ)+c)))) :
    Feasible (r Z) H eta c 10000000 x β (actual N Z Q) := by
  have hβ0 : 0 < (Q.totient:ℝ)/Q := by positivity [Nat.totient_pos.mpr hQ]
  have hβpos := hβ0.trans_le hβ
  apply feasible_of_bands
  · intro s
    have ha := actual_cap hN hQ s (outer_coprime_product hQ hbig (hitSet N Z s))
    have hL0 : 0 ≤ log N := log_natCast_nonneg N
    have h1 : (3/2)*log N/activeSurvival N Z ≤ 10000000 := by
      apply (div_le_iff₀ (activeSurvival_pos N Z)).mpr
      linarith
    exact ha.trans h1
  · intro A hA
    have hh := band_height hN hQ hH hX A (hband A hA)
    have hnon := (norm_nonneg _).trans (hh 1)
    have hprice := nonneg_of_mul_nonneg_right hnon hβ0
    exact mul_nonneg hβpos.le hprice
  · intro A hA _
    have hh := band_height hN hQ hH hX A (hband A hA)
    have hnon := (norm_nonneg _).trans (hh 1)
    exact hh.widen (mul_le_mul_of_nonneg_right hβ (nonneg_of_mul_nonneg_right hnon hβ0))
  · exact normWeight_support N Z Q

theorem root_level {N Q : ℕ} {Z x : ℝ} (hN : 0 < N) (hQ : 0 < Q)
    (hX : log Q+x ≤ log N/2) (A : Finset (I Z)) (hA : cost (r Z) A ≤ x) :
    ((Q*(modeList A).prod:ℕ):ℝ) ≤ √N := by
  have hd : 0 < (modeList A).prod := modeList_prod_pos A
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd' : (0:ℝ) < (modeList A).prod := by exact_mod_cast hd
  rw [← log_le_log_iff (by positivity) (sqrt_pos.mpr hn),log_sqrt hn.le,Nat.cast_mul,
    log_mul hq.ne' hd'.ne',← cost_log]
  linarith

/-- The low-root source on the 21--42.375 cells. -/
theorem micro_box (G : GRH) {N Q : ℕ} {Z H x β : ℝ}
    (hN : 16 ≤ (N:ℝ)) (hL : 21 ≤ log N) (hL' : log N ≤ 43)
    (hQ : 0 < Q) (hz : exp Z ≤ 240) (hH : log Q ≤ H/2-x) (hX : log Q+x ≤ log N/2)
    (hv : (1/1000:ℝ) ≤ activeSurvival N Z) (hβ : (Q.totient:ℝ)/Q ≤ β)
    (hbig : ∀ p ∈ Q.primeFactors,Z < log p) (hcN : N.Coprime Q)
    (hm : Q=1 ∨ (13 ≤ Q ∧ 12 ≤ Q.totient ∧ ∀ n ∈ Mark.small,n.Coprime Q)) :
    Feasible (r Z) H eta (if Q=1 then 0.542 else -0.207) 10000000 x β (actual N Z Q) := by
  have hN' : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  apply actual_early_box hN' hQ hH hX (by linarith) hv hbig hβ
  intro A hA
  let d := (modeList A).prod
  letI : NeZero d := ⟨(modeList_prod_pos A).ne'⟩
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hlev := root_level hN' hQ hX A hA
  have he := mode_support_deleted hN' hQ A
  by_cases h : Q=1
  · subst Q
    simp only [ite_true]
    have hl : (d:ℝ) ≤ √N := by simpa [d] using hlev
    have ht : CostSet N (deletedBases N Z 1) 0.004 := cost_micro hN' (by decide : 0 < (1:ℕ)) hL hL' hz (by simp; omega)
    have hh := plain_cost_band (d:=d) (Z:=Z) G hN' ht hl (by norm_num : (0.5375:ℝ)+0.004 ≤ 0.542)
      (fun p hp hd => he p hp (by simpa [d] using hd))
    simpa only [one_mul] using hh
  · rw [ite_eq_right h]
    obtain ⟨hm,hφ,hs⟩ := hm.resolve_left h
    exact micro_marked G hN hL hL' hz hm hφ hs hcN (outer_coprime_product hQ hbig A) hlev he

/-- The same early spectrum on the three-coordinate cells. -/
theorem very_short_box (G : GRH) {N Q : ℕ} {Z H x β : ℝ}
    (hN : 16 ≤ (N:ℝ)) (hL : 14 ≤ log N) (hL' : log N ≤ 21)
    (hQ : 0 < Q) (hz : exp Z < 11) (hH : log Q ≤ H/2-x) (hX : log Q+x ≤ log N/2)
    (hv : (1/1000:ℝ) ≤ activeSurvival N Z) (hβ : (Q.totient:ℝ)/Q ≤ β)
    (hbig : ∀ p ∈ Q.primeFactors,Z < log p) (hcN : N.Coprime Q)
    (hm : Q=1 ∨ (11 ≤ Q ∧ 10 ≤ Q.totient ∧ ∀ n ∈ Mark.Early.tiny,n.Coprime Q)) :
    Feasible (r Z) H eta (if Q=1 then 0.558 else -0.205) 10000000 x β (actual N Z Q) := by
  have hN' : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  apply actual_early_box hN' hQ hH hX (by linarith) hv hbig hβ
  intro A hA
  let d := (modeList A).prod
  letI : NeZero d := ⟨(modeList_prod_pos A).ne'⟩
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hlev := root_level hN' hQ hX A hA
  have he := mode_support_deleted hN' hQ A
  by_cases h : Q=1
  · subst Q
    simp only [ite_true]
    have hl : (d:ℝ) ≤ √N := by simpa [d] using hlev
    have ht : CostSet N (deletedBases N Z 1) 0.02 := cost_early hN' (by decide : 0 < (1:ℕ)) hL hL' hz (by simp; omega)
    have hh := plain_cost_band (d:=d) (Z:=Z) G hN' ht hl (by norm_num : (0.5375:ℝ)+0.02 ≤ 0.558)
      (fun p hp hd => he p hp (by simpa [d] using hd))
    simpa only [one_mul] using hh
  · rw [ite_eq_right h]
    obtain ⟨hm,hφ,hs⟩ := hm.resolve_left h
    exact early_marked G hN hL hL' hz hm hφ hs hcN (outer_coprime_product hQ hbig A) hlev he

theorem forty_box (G : GRH) {N Q : ℕ} {Z H x β : ℝ}
    (hN : 16 ≤ (N:ℝ)) (hL : 42 ≤ log N) (hL' : log N ≤ 56)
    (hQ : 0 < Q) (hz : Z ≤ log N/10) (hH : log Q ≤ H/2-x) (hX : log Q+x ≤ log N/2)
    (hv : (1/1000:ℝ) ≤ activeSurvival N Z) (hβ : (Q.totient:ℝ)/Q ≤ β)
    (hbig : ∀ p ∈ Q.primeFactors,Z < log p) (hcN : N.Coprime Q)
    (hQnum : Q.primeFactors.card ≤ 2)
    (hm : Q=1 ∨ (59 ≤ Q ∧ 58 ≤ Q.totient ∧ ∀ n ∈ Mark.small,n.Coprime Q)) :
    Feasible (r Z) H eta (if Q=1 then 0.601 else -0.061) 10000000 x β (actual N Z Q) := by
  have hN' : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  apply actual_early_box hN' hQ hH hX hL' hv hbig hβ
  intro A hA
  let d := (modeList A).prod
  letI : NeZero d := ⟨(modeList_prod_pos A).ne'⟩
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hlev := root_level hN' hQ hX A hA
  have he := mode_support_deleted hN' hQ A
  have hc := outer_coprime_product hQ hbig A
  by_cases h : Q=1
  · rw [ite_eq_left h]
    exact high_uniform_band G hN' hL hz hQnum hcN hc hlev he
  · rw [ite_eq_right h]
    obtain ⟨hm,hφ,hs⟩ := hm.resolve_left h
    have hh := high_short_marked G hN hL hz hm hφ hQnum hs hcN hc hlev he
    refine hh.widen (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith : eta*log ((Q*d:ℕ):ℝ)-0.265 ≤ eta*log ((Q*d:ℕ):ℝ)+(-0.061)) (by positivity)

end Second.Early








