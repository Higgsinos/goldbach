import Second.Early.FortyBook

/-! The terminal square price and the shared restoration reserve in the
forty-two through fifty-six cells. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow
open SpectralChen.Resolvent.Finite (prec lower inverse_bound)
open scoped Classical

set_option maxRecDepth 32768

theorem forty_row_v {g : Group45} {row : Row45} (hg : g ∈ groups45) (hr : row ∈ g.rows) :
    (row.v:ℝ)/10^10 ≤ vacant (r ((row.Z:ℝ)/128)) ∅ := by
  have h : groups45.all (fun g => g.rows.all fun row => decide
      (row.Z=520 ∧ row.v=1803254365 ∨ row.Z=552 ∧ row.v=1668210840 ∨ row.Z=624 ∧ row.v=1505398419))=true := by
    decide +kernel
  have hh := of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) g hg)) row hr)
  rcases hh with ⟨hZ,hv⟩|⟨hZ,hv⟩|⟨hZ,hv⟩
  · rw [hZ,hv,vacant_lowPrimes]
    norm_num only [Nat.cast_ofNat]
    rw [show (65:ℝ)/16=520/128 by norm_num,low45_first]
    rw [show ((ticks45.take 15).map Tick.prime).toFinset = ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53}:Finset ℕ) by decide +kernel]
    norm_num [Finset.prod_insert]
  · rw [hZ,hv,vacant_lowPrimes]
    norm_num only [Nat.cast_ofNat]
    rw [show (69:ℝ)/16=552/128 by norm_num,low45_second]
    rw [show ((ticks45.take 20).map Tick.prime).toFinset = ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}:Finset ℕ) by decide +kernel]
    norm_num [Finset.prod_insert]
  · rw [hZ,hv,vacant_lowPrimes]
    norm_num only [Nat.cast_ofNat]
    rw [show (39:ℝ)/8=624/128 by norm_num,low45_third]
    rw [show ((ticks45.take 30).map Tick.prime).toFinset = ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127}:Finset ℕ) by decide +kernel]
    norm_num [Finset.prod_insert]

theorem forty_tail_exp {g : Group45} {row : Row45} (hg : g ∈ groups45) (hr : row ∈ g.rows) :
    exp (-((min 416 (row.lo/16):ℕ):ℝ)/32) ≤ (row.tail:ℝ)/10^10 := by
  have h : groups45.all (fun g => g.rows.all fun row => decide
      (10^10*prec ≤ row.tail*lower (min 416 (row.lo/16)) 32))=true := by decide +kernel
  have hh := of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) g hg)) row hr)
  have h' := inverse_bound (by decide : 0 < 32) hh
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at h'
  apply (le_div_iff₀ (by positivity : 0<(10:ℝ)^10)).mpr
  convert h' using 1 <;> ring

theorem forty_tail_price {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hl : (row.lo:ℝ)/128 ≤ log N)
    (hu : log N < (row.hi:ℝ)/128) :
    (log N/4)/(vacant (r ((row.Z:ℝ)/128)) ∅)*(1/(2*(exp (((min 416 (row.lo/16):ℕ):ℝ)/32)-2))) ≤
      15*(row.hi:ℝ)*row.tail/(100*128*row.v) := by
  let J := min 416 (row.lo/16)
  let v := vacant (r ((row.Z:ℝ)/128)) ∅
  let E := exp ((J:ℝ)/32)
  have hJ : 224 ≤ J := (forty_book_geometry hg hr).2.2.1
  have hJ' : (7:ℝ) ≤ (J:ℝ)/32 := by
    have h : (224:ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have hE : (12:ℝ) ≤ E := by
    have h := SpectralChen.Resolvent.Finite.log_bound (x:=12) (a:=7) (b:=1) (by decide) (by decide) (by decide +kernel)
    have h' := (log_le_iff_le_exp (by norm_num : (0:ℝ)<12)).mp (by norm_num at h; exact h)
    exact h'.trans (exp_le_exp.mpr hJ')
  have hterminal : 1/(2*(E-2)) ≤ (3/5:ℝ)*E⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by linarith) (exp_pos _)).mpr
    linarith
  have hE' : E⁻¹ ≤ (row.tail:ℝ)/10^10 := by
    rw [show E⁻¹=exp (-((J:ℝ)/32)) by rw [exp_neg]]
    simpa [J,neg_div] using forty_tail_exp hg hr
  have hv : 0 < v := (by norm_num : (0:ℝ)<0.15).trans_le (forty_vacant hg hr)
  have hvp : (0:ℝ)<row.v := by
    have h : groups45.all (fun g => g.rows.all fun row => decide (0<row.v))=true := by decide +kernel
    exact_mod_cast (of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) g hg)) row hr))
  have hL : 0 ≤ log N := by linarith [(forty_parameters hg hr hl hu).2.2.2.2.2.1]
  have hL' : 0 ≤ (row.hi:ℝ)/128 := by positivity
  have hv' : (row.v:ℝ)/10^10 ≤ v := forty_row_v hg hr
  calc
    _ ≤ ((log N/4)/v)*((3/5:ℝ)*E⁻¹) := mul_le_mul_of_nonneg_left hterminal (by positivity)
    _ ≤ (((row.hi:ℝ)/128/4)/((row.v:ℝ)/10^10))*((3/5:ℝ)*((row.tail:ℝ)/10^10)) := by
      apply mul_le_mul
      · apply div_le_div₀ (by positivity) (by linarith) (by positivity) hv'
      · exact mul_le_mul_of_nonneg_left hE' (by norm_num)
      · positivity
      · positivity
    _ = _ := by field_simp [hvp.ne'] <;> ring

theorem baseCount_le_sqrt (N : ℕ) : baseCount N ≤ Nat.sqrt N := by
  unfold baseCount
  have h := card_filter_le (Icc 1 (Nat.sqrt N)) Nat.Prime
  rw [Nat.card_Icc] at h
  simpa using h

theorem forty_restoration_end {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128) :
    let c := actualCell45 N g row hg hr hN hl hu
    ((baseCount N:ℝ)+55+19*(if exp c.Z≤53 then 0 else exp c.Z))*(log N/4)/c.Bstar+
      (Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar) ≤ 0.000036 := by
  dsimp only
  let c := actualCell45 N g row hg hr hN hl hu
  let v := activeSurvival N c.Z
  have hV : (0.15:ℝ) ≤ v := (forty_vacant hg hr).trans (active_ge_vacant N c.Z)
  have hv : 0 < v := by linarith
  have hB : c.Bstar=(N:ℝ)*v/6 := by change (N:ℝ)/6*v=(N:ℝ)*v/6; ring
  have ⟨_,_,_,_,_,hL,hL',hZ,_,_⟩ := forty_parameters hg hr hl hu
  have hNlarge := forty_Nlarge hN hL
  have hsq : 2 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by exact_mod_cast (show (4:ℝ) ≤ N by linarith))
  have hsq' : (2:ℝ) ≤ Nat.sqrt N := by exact_mod_cast hsq
  have hb : (baseCount N:ℝ) ≤ Nat.sqrt N := by exact_mod_cast baseCount_le_sqrt N
  have hE : (if exp c.Z≤53 then 0 else exp c.Z) ≤ exp c.Z := by split <;> first | positivity | exact le_rfl
  have hmass : (baseCount N:ℝ)+55+19*(if exp c.Z≤53 then 0 else exp c.Z)+2*Nat.sqrt N ≤
      21*((Nat.sqrt N:ℝ)+exp c.Z+1) := by linarith [exp_pos c.Z]
  have hpay := c.positiveNorm.le
  have hr' := normalized_restoration_bound (N:=N) (Z:=c.Z) (v:=v) (A:=21) hN hZ hv (by norm_num)
  have hcomparison : ((baseCount N:ℝ)+55+19*(if exp c.Z≤53 then 0 else exp c.Z))*(log N/4)/c.Bstar+
      (Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar) ≤ 21*(3*log N/(2*v))*(exp (-log N/2)+exp (-9*log N/10)+exp (-log N)) := by
    calc
      _ = ((baseCount N:ℝ)+55+19*(if exp c.Z≤53 then 0 else exp c.Z)+2*Nat.sqrt N)*(log N/4)/c.Bstar := by ring
      _ ≤ 21*((Nat.sqrt N:ℝ)+exp c.Z+1)*(log N/4)/c.Bstar :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmass (by positivity)) hpay
      _ ≤ _ := by rw [hB]; convert hr' using 1 <;> ring
  have he : exp (-21) ≤ (1/10^9:ℝ) := by
    have h := inverse_bound (a:=21) (b:=1) (x:=1) (y:=10^9) (by decide) (by decide +kernel)
    norm_num at h ⊢
    linarith
  have h₁ := (exp_le_exp.mpr (show -log N/2 ≤ -21 by linarith)).trans he
  have h₂ := (exp_le_exp.mpr (show -9*log N/10 ≤ -21 by linarith)).trans he
  have h₃ := (exp_le_exp.mpr (show -log N ≤ -21 by linarith)).trans he
  have hp : 3*log N/(2*v) ≤ 560 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine hcomparison.trans ?_
  have hh := mul_le_mul (show 21*(3*log N/(2*v)) ≤ 11760 by linarith)
    (show exp (-log N/2)+exp (-9*log N/10)+exp (-log N) ≤ 3/10^9 by linarith)
    (by positivity) (by norm_num : (0:ℝ) ≤ 11760)
  exact hh.trans (by norm_num)

end Second.Early
