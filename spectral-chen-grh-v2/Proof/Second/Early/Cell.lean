import Second.Rows.ShortCount
import Second.Rows.ResidueRows
import Second.Rows.StarMarks
import Second.Rows.EarlyRestore
import Second.Rows.ActualCap

/-! A short logarithmic cell with the actual residue-pair spectrum.
The two mark prices are combined on their genuine ranges. -/
noncomputable section
namespace Second.Early
open Finset Real
open Second.Rows Second.Rows.ActualDensity Second.Flow
open scoped Classical

theorem activeSurvival_le_one (N : ℕ) (Z : ℝ) : activeSurvival N Z ≤ 1 := by
  unfold activeSurvival
  apply le_trans (b:=∏ _p ∈ (univ : Finset (I Z)),(1:ℝ))
  swap
  · simp
  apply prod_le_prod₀
  · intro p hp
    split
    · exact (local_weight_pos _ _ (r_pos Z p) false).le
    · norm_num
  · intro p hp
    split
    · unfold Second.Flow.weight
      simp only [Bool.false_eq_true,ite_false]
      exact (div_le_one (by positivity [r_pos Z p])).mpr (by linarith)
    · exact le_rfl

def normalizer (N : ℕ) (Z : ℝ) : ℝ := (N:ℝ)/6*activeSurvival N Z

theorem normalizer_pos {N : ℕ} (hN : 0 < N) (Z : ℝ) : 0 < normalizer N Z := by
  unfold normalizer
  positivity [activeSurvival_pos N Z]

theorem normalizer_le (N : ℕ) (Z : ℝ) : normalizer N Z ≤ (N:ℝ)/6 :=
  mul_le_of_le_one_right (by positivity) (activeSurvival_le_one N Z)

theorem shortDim {N : ℕ} {Z Y b : ℝ} (hz : 0 ≤ Z) (hy : Z ≤ Y)
    (hb : log N ≤ b) (hsize : b ≤ 19*Z) (t : ℕ) (ht : t ∈ sample N) :
    ellC (N-t) Z Y+ellB (N-t) Y Y ≤ 18 := by
  have hlt := (mem_sample.mp ht).1
  have hpr := (mem_sample.mp ht).2.1
  have hN : 0 < N := by omega
  have hm := (mem_sample.mp ht).2.2.2.2
  have hlog : log (N-t:ℕ) < b := by
    have hlog' : log (N-t:ℕ) < log N := log_lt_log (by exact_mod_cast (show 0 < N-t by omega))
      (by exact_mod_cast (show N-t < N by have := hpr.pos; omega))
    exact hlog'.trans_le hb
  have h := upper_factor_dimension (d:=18) hm hz hy (le_rfl : Y ≤ Y) hlog (by norm_num; exact hsize)
  omega

def shortCell (N : ℕ) (Z Y b : ℝ) (hN : 0 < N) (hb0 : 14 ≤ b)
    (hz : 0 ≤ Z) (hy : Z ≤ Y) (hb : log N ≤ b)
    (hcut : b ≤ Z+3*Y) (hsize : b ≤ 19*Z) : Cell N where
  Z := Z
  M := Y
  Y := Y
  b := b
  θ := shortTheta (normalizer N Z) N b
  h := 16384
  Bstar := normalizer N Z
  positiveNorm := normalizer_pos hN Z
  theta_nonneg := (shortTheta_range hN hb0 (normalizer_pos hN Z) (normalizer_le N Z)).1.le
  theta_max := (shortTheta_range hN hb0 (normalizer_pos hN Z) (normalizer_le N Z)).2.trans (by norm_num)
  Z_nonneg := hz
  Z_le_M := hy
  M_le_Y := le_rfl
  log_le_b := hb
  cut₁ := hcut
  cut₂ := by linarith
  dim_bound := hsize
  height_bound := by norm_num
  mode := residueRows N Z Y Y _ (shortTheta_range hN hb0 (normalizer_pos hN Z) (normalizer_le N Z)).1.le
    (shortTheta_range hN hb0 (normalizer_pos hN Z) (normalizer_le N Z)).2
    (activeBand N Z Y) ∅ Subset.rfl (empty_subset _) (shortDim hz hy hb hsize)

theorem shortCell_Cmass {N : ℕ} {Z Y b : ℝ} (hN : 0 < N) (hb0 : 14 ≤ b)
    (hz : 0 ≤ Z) (hy : Z ≤ Y) (hb : log N ≤ b) (hcut : b ≤ Z+3*Y) (hsize : b ≤ 19*Z)
    (t : ℕ) (ht : t ∈ sample N) :
    0 ≤ (shortCell N Z Y b hN hb0 hz hy hb hcut hsize).Cmass t ∧
      (shortCell N Z Y b hN hb0 hz hy hb hcut hsize).Cmass t ≤ 81 := by
  have hm : (shortCell N Z Y b hN hb0 hz hy hb hcut hsize).Cmass t = crossSignal (activeBand N Z Y) (N-t) := by
    unfold shortCell Second.Rows.Cell.Cmass
    exact residueRows_C _ _ _ _ Subset.rfl (empty_subset _) _ ht
  rw [hm]
  unfold crossSignal
  have hsub := window_factor_subset ht (P:=activeBand N Z Y) Subset.rfl
  have hdim := shortDim hz hy hb hsize t ht
  have hcard := card_le_card hsub
  have hcard' : ((activeBand N Z Y).filter fun q => q ∣ N-t).card ≤ 18 := by unfold ellC at hdim; omega
  exact ⟨by unfold crossMass; positivity,(crossMass_bound _ hcard').trans (by norm_num)⟩

theorem shortCell_Bmass {N : ℕ} {Z Y b : ℝ} (hN : 0 < N) (hb0 : 14 ≤ b)
    (hz : 0 ≤ Z) (hy : Z ≤ Y) (hb : log N ≤ b) (hcut : b ≤ Z+3*Y) (hsize : b ≤ 19*Z)
    (t : ℕ) :
    0 ≤ (shortCell N Z Y b hN hb0 hz hy hb hcut hsize).Bmass t ∧
      (shortCell N Z Y b hN hb0 hz hy hb hcut hsize).Bmass t ≤ 81 := by
  let c := shortCell N Z Y b hN hb0 hz hy hb hcut hsize
  exact ⟨(c.mode t).massB_nonneg,(c.mode t).massB_bound⟩

theorem short_diagonal_debit {N : ℕ} (c : Cell N) (hM : c.M=c.Y) {P : ℕ→ℝ}
    (hP : ∀ q ∈ activeBand N c.Z c.Y,c.starNormProgression c.VV q ≤ P q ∧ 0 ≤ P q)
    (hP2 : ∀ q ∈ activePrimes N c.Z,c.starNormProgression c.VV (q^2) ≤ P (q^2) ∧ 0 ≤ P (q^2)) :
    c.starAverage (fun t => c.J t*c.VV t) ≤ (1+2*c.θ)*((∑ q ∈ activeBand N c.Z c.Y,P q)/2+
        (∑ q ∈ activeBand N c.Z c.Y,P (q^2))/2+
        ∑ q ∈ (activePrimes N c.Z).filter (fun q : ℕ => c.Y < log q),P (q^2)) := by
  have h := c.star_diagonal_upper (fun q hq => (hP q hq).1) (fun q hq => (hP2 q hq).1)
  have he (t : ℕ) : c.J t=Jraw (N-t) c.θ c.Z c.M c.Y := rfl
  simp_rw [← he] at h
  rw [hM] at h
  have hsum : ∑ q ∈ activePrimes N c.Z,(1-factorCost c.θ c.Y c.Y q)*P (q^2) =
      cMinus c.θ*(∑ q ∈ activeBand N c.Z c.Y,P (q^2))+
        ∑ q ∈ (activePrimes N c.Z).filter (fun q : ℕ => c.Y < log q),P (q^2) := by
    rw [← sum_filter_add_sum_filter_not (activePrimes N c.Z) (fun q : ℕ => log q ≤ c.Y)]
    change (∑ q ∈ activeBand N c.Z c.Y,(1-factorCost c.θ c.Y c.Y q)*P (q^2))+
      (∑ q ∈ (activePrimes N c.Z).filter (fun q : ℕ => ¬log q ≤ c.Y),(1-factorCost c.θ c.Y c.Y q)*P (q^2)) = _
    simp_rw [not_le]
    rw [mul_sum]
    congr 1
    · apply sum_congr rfl
      intro q hq
      have hh := (mem_filter.mp hq).2
      rw [factorCost,ite_eq_left hh]
      unfold cMinus cPlus
      ring
    · apply sum_congr rfl
      intro q hq
      have hh := (mem_filter.mp hq).2
      simp [factorCost,not_le.mpr hh]
  rw [hsum] at h
  have hq : 0 ≤ ∑ q ∈ activeBand N c.Z c.Y,P (q^2) :=
    sum_nonneg fun q hq => (hP2 q (mem_filter.mp hq).1).2
  have ht : 0 ≤ ∑ q ∈ (activePrimes N c.Z).filter (fun q : ℕ => c.Y < log q),P (q^2) :=
    sum_nonneg fun q hq => (hP2 q (mem_filter.mp hq).1).2
  have hθ := c.theta_nonneg
  have hq' := mul_nonneg hθ hq
  have ht' := mul_nonneg hθ ht
  unfold cMinus at h
  linarith only [h,hq',ht']

/-- The common short-cell reserve includes the additional pair responses
and the inflation of the ordinary and reflected bounds. -/
theorem shortCell_positive_of_prices {N : ℕ} {Z Y b : ℝ} (hN : 0 < N) (hb0 : 14 ≤ b)
    (hz : 0 ≤ Z) (hy : Z ≤ Y) (hb : log N < b)
    (hcut : b ≤ Z+3*Y) (hsize : b ≤ 19*Z)
    (fLoss book f₃ restore : ℝ)
    (hfLoss : 0 ≤ fLoss) (hbook : 0 ≤ book) (hF₃ : 0 ≤ f₃) (hr : 0 ≤ restore)
    (hf : 1-fLoss ≤ (shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize).starAverage
      (shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize).FF)
    (hj : (shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize).starAverage
        (fun t =>
          (shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize).J t *
            (shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize).VV t) ≤
      (1+2*(shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize).θ)*book)
    (hF : (shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize).F₃ ≤ f₃)
    (hrestore : ((baseCount N:ℝ)+55+19*(if exp Z≤53 then 0 else exp Z))*(log N/4)/
       normalizer N Z ≤ restore)
    (hgap : fLoss+book+f₃+restore < 1-0.00230) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  let c := shortCell N Z Y b hN hb0 hz hy hb.le hcut hsize
  have ht : 0 ≤ c.θ := c.theta_nonneg
  have ht' : c.θ ≤ 1/15000 := (shortTheta_range hN hb0 (normalizer_pos hN Z) (normalizer_le N Z)).2
  have hZ : c.Z=Z := rfl
  have hB : c.Bstar=normalizer N Z := rfl
  have hbound := c.signed_diagonal_restore (d:=18) hN
    (hb.trans_le (by rw [hZ]; norm_num; exact hsize)) (by norm_num)
  rw [hZ,hB] at hbound
  norm_num at hbound hrestore
  change c.F₃ ≤ f₃ at hF
  have htriple := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1+2*c.θ)
  have h1 : book+f₃ ≤ 1 := by linarith
  have h2 := mul_le_mul ht' h1 (add_nonneg hbook hF₃) (by norm_num : (0:ℝ)≤1/15000)
  apply c.short_positive_count hN (by change 0 < b; linarith) rfl
    (shortCell_Cmass hN hb0 hz hy hb.le hcut hsize)
    (fun t _ => shortCell_Bmass hN hb0 hz hy hb.le hcut hsize t)
  change 0.00210 < c.average c.FF-c.average (fun t => c.J t*c.VV t)-(1+2*c.θ)*c.F₃
  change 1-fLoss ≤ c.starAverage c.FF at hf
  change c.starAverage (fun t => c.J t*c.VV t) ≤ (1+2*c.θ)*book at hj
  linarith only [hgap,hf,hj,htriple,hbound,hrestore,h2]

end Second.Early





