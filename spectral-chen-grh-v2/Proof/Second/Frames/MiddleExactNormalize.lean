import Second.Frames.MiddleExactRead
import Second.Frames.MiddleRowPrice

/-! Normalization of the finite reflected row. The arithmetic area and
actual divisor cases are read only after the physical spectral estimate. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.ExactMiddleRow
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows
open SpectralChen.Resolvent.Finite (prec lower inverse_bound)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma V_one_le (N : ℕ) (z : ℝ) : V 1 z≤ V N z := by
  rw [V_reindex,V_reindex]
  apply prod_le_prod₀
  · intro p hp
    split_ifs with h
    · exact (vlocal_pos h.1).le
    · norm_num
  · intro p hp
    by_cases h : 3≤ p
    · have hp1 : ¬p∣1 := (mem_filter.mp hp).2.not_dvd_one
      simp only [h,hp1,and_self,ite_true]
      by_cases hn : p∣N
      · simp only [hn,not_true, and_false,ite_false]
        unfold vlocal
        have hp : (3:ℝ)≤ p := by exact_mod_cast h
        exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
      · simp [hn]
    · simp [h]

lemma cutFactor_read (r : ExactMiddleRow) {rs : Array PrefixTicket} (hr : r.good rs) :
    1/(exp (r.Z:ℝ)-1)≤(r.cutFactor:ℝ) := by
  obtain ⟨_,_,hZ,_,_,_,_,_,_,_,_,_,_,_,_,hEz,_,_,_,hE1,_,_,_,_,_,_⟩:=hr
  have hx:=E_read (a:=r.iz) (b:=128) (by decide) hEz
  have hX : exp (-(r.Z:ℝ))≤(E r.iz 128:ℝ) := by simpa [Z] using hx
  have h1 : (E r.iz 128:ℝ)<1 := by exact_mod_cast hE1
  have h2 : exp (-(r.Z:ℝ))<1 := hX.trans_lt h1
  have hz : 0<(r.Z:ℝ) := by unfold Z;push_cast;positivity
  have h3 : 0< exp (r.Z:ℝ)-1 := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  unfold cutFactor
  push_cast
  rw [div_le_div_iff₀ h3 (sub_pos.mpr h1)]
  rw [show (E r.iz 128:ℝ)*(exp (r.Z:ℝ)-1)=(E r.iz 128:ℝ)*exp (r.Z:ℝ)-(E r.iz 128:ℝ) by ring]
  have h:=mul_le_mul_of_nonneg_right hX (exp_pos (r.Z:ℝ)).le
  rw [exp_neg,inv_mul_cancel₀ (exp_pos _).ne'] at h
  linarith only [h]

lemma feeD_read (r : ExactMiddleRow) {rs : List PrefixTicket} (hp : ∀ t∈rs,t.valid)
    {N : ℕ} (hN : 0< N) (heven : 2∣N) (c : SpectralChen.Intervals.Rows.Ordered.Cell)
    (hb : c.b=(r.b:ℝ)) (hY : c.Y=(r.Y:ℝ)) (hL : log N≤(r.b:ℝ)) (hr : r.good rs.toArray) :
    middleDeltaBound c (r.a:ℝ) (middleConstantsAt r.band) (r.S:ℝ) N r.U/columnMass (labels 15 N r.U) colH ≤ (r.gramFee rs.toArray:ℝ) := by
  have hgood:=hr
  obtain ⟨_,_,_,_,_,_,_,htrace,hG,_,_,_,_,_,_,_,hcut0,hcut1,_,_,hD,_,_,_,_,_⟩:=hgood
  have hG0 : (r.G0 rs.toArray:ℝ)≤ columnMass (labels 15 1 r.U) colH := by
    have h :=PrefixTicket.trace_read (PrefixTicket.readAt_valid hp r.traceIndex)
    rw [htrace] at h
    unfold G0
    push_cast
    exact h
  have hGpos : 0<(r.G0 rs.toArray:ℝ) := by exact_mod_cast hG
  have hDpos : 0≤(r.gramFee rs.toArray:ℝ) := by exact_mod_cast hD
  apply middle_D_of_loss hN hGpos hDpos hG0
  have hCpos : 0≤ divisorLoss N := by
    unfold divisorLoss
    apply prod_nonneg
    intro p hp
    have hh : (5:ℝ)<p := by exact_mod_cast (middleDivisors_prime hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hΔpos : 0≤ middleDeltaBound c (r.a:ℝ) (middleConstantsAt r.band) (r.S:ℝ) N r.U := by
    unfold middleDeltaBound
    apply sum_nonneg
    intro g hg
    apply sum_nonneg
    intro j hj
    apply sum_nonneg
    intro k hk
    have hr:=(middleConstantsAt_checked r.band).1
    exact mul_nonneg (mul_nonneg (mul_nonneg (phiWeight_nonneg _) (phiWeight_nonneg _)) (phiWeight_nonneg _)) (splitMajor_nonneg c.bpos.le hr.2.1 hr.2.2.2.1 hr.2.2.2.2.2.1 _)
  have hL' : log (N:ℝ)≤(r.hi:ℝ)/128 := by unfold b at hL;push_cast at hL;exact hL
  have hmain : middleDeltaBound c (r.a:ℝ) (middleConstantsAt r.band) (r.S:ℝ) N r.U*divisorLoss N≤(r.deltaLoss rs.toArray:ℝ) := by
    unfold deltaLoss
    simp only [Rat.cast_max,Rat.cast_mul]
    by_cases h7 : 7∣N
    · obtain ⟨hc,hn,hcn,hcard,hprod⟩:=hcut1
      have hC:=divisorLoss_budget hN heven (a:=r.hi) (b:=128) (omit7:=false) (fun h=>by cases h) (by decide : 0<128) hL' hc hn hcn hcard hprod
      rw [←divisorRat_cast] at hC
      have hΔ:=delta_read (N:=N) r hp c hb hY hr true (fun _=>dvd_mul_of_dvd_right h7 _)
      exact (mul_le_mul hΔ hC hCpos (hΔpos.trans hΔ)).trans (le_max_right _ _)
    · obtain ⟨hc,hn,hcn,hcard,hprod⟩:=hcut0
      have hC:=divisorLoss_budget hN heven (a:=r.hi) (b:=128) (omit7:=true) (fun _=>h7) (by decide : 0<128) hL' hc hn hcn hcard hprod
      rw [←divisorRat_cast] at hC
      have hΔ:=delta_read (N:=N) r hp c hb hY hr false (fun h=>by cases h)
      exact (mul_le_mul hΔ hC hCpos (hΔpos.trans hΔ)).trans (le_max_left _ _)
  refine hmain.trans_eq ?_
  unfold gramFee
  push_cast
  field_simp [hGpos.ne']

end
end Second.Frames.ExactMiddleRow






