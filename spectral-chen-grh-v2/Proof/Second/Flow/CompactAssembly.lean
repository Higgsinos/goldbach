import Second.Rows.Assembly
import Second.Rows.StarMarks

namespace Second.Flow.Compact

open Finset Real
open Second.Rows
open scoped Classical
noncomputable section

/-- The signed ordinary diagonal, the two-mark response, and both
reflected costs are paid at the same physical cell. The restoration
budget for the diagonal is incurred only once. -/
theorem high_cell_positive {N : ℕ} (c : Cell N) (hN : 0 < N) (hb : 0 < c.b)
    (h53 : log 53 ≤ c.Z) (hsize : log N < 13*c.Z)
    (hBzero : ∀ t,c.Bmass t=0)
    {F JY JM QSq R Pair F3 G3 : ℝ}
    (hf : F ≤ c.starAverage c.FF)
    (hJY : (∑ q∈activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤ JY)
    (hJM : (∑ q∈activeBand N c.Z c.M,c.starNormProgression c.VV q) ≤ JM)
    (hSQ : (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ QSq)
    (hR : c.restoringCost ≤ R)
    (hPair : Pair ≤ c.starAverage (fun t=>c.Cmass t*c.FF t))
    (hF3 : c.F₃ ≤ F3) (hG3 : c.G₃ ≤ G3)
    (hrow : ∀ t∈range N,0 ≤ c.Cmass t∧c.Cmass t ≤ 50)
    (hpos : 0 < F-cMinus c.θ*JY-2*c.θ*JM-QSq-13*R+
      kappa c.θ*(Pair-50*R)-(1+2*c.θ)*F3-6*c.θ*G3) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  have hθ := c.theta_nonneg
  have hminus := (parameter_bounds c.theta_nonneg c.theta_max).2.1
  have h1 := mul_le_mul_of_nonneg_left hJY hminus
  have h2 := mul_le_mul_of_nonneg_left hJM (by positivity : 0 ≤ 2*c.θ)
  have hj : c.starAverage (fun t=>c.J t*c.VV t) ≤ cMinus c.θ*JY+2*c.θ*JM+QSq := by
    simp_rw [c.Jraw_cell]
    rw [c.star_diagonal_mark_prices]
    linarith only [h1,h2,hSQ]
  have hd := c.diagonal_restore (d:=12) hN h53 (by norm_num; linarith only [hsize])
  norm_num at hd
  have hp := c.pair_restore_lower hN h53 (A:=50) (by norm_num) hrow
  have hκ : 0 ≤ kappa c.θ := (parameter_bounds c.theta_nonneg c.theta_max).2.2.2.2
  have hp' : kappa c.θ*(Pair-50*R) ≤ kappa c.θ*c.average (fun t=>c.Cmass t*c.FF t) :=
    mul_le_mul_of_nonneg_left (by linarith only [hPair,hR,hp]) hκ
  have hz0 : c.average (fun t=>c.Bmass t*c.VV t)=0 := by simp [Cell.average,hBzero]
  have hz1 : c.average c.Bmass=0 := by simp [Cell.average,hBzero]
  have h := c.lower_observed
  simp only [hz0,hz1,mul_zero,sub_zero] at h
  have hF3' := mul_le_mul_of_nonneg_left hF3 (by positivity : 0 ≤ 1+2*c.θ)
  have hG3' := mul_le_mul_of_nonneg_left hG3 (by positivity : 0 ≤ 6*c.θ)
  apply c.positive_count_real_weight hb
  linarith only [h,hf,hj,hd,hR,hp',hF3',hG3',hpos]

/-- In the low-middle row budget, the measured pair term and the
ordinary diagonal have their own restoration errors. -/
theorem middle_cell_positive {N : ℕ} (c : Cell N) (hN : 0 < N) (hb : 0 < c.b)
    (h53 : log 53 ≤ c.Z) {d : ℕ} (hsize : log N < (d+1)*c.Z)
    {F J Qu CPair BPair BMass R F3 G3 Ccap Bcap : ℝ}
    (hf : F ≤ c.starAverage c.FF)
    (hj : c.starAverage (fun t=>c.J t*c.VV t) ≤ J+Qu)
    (hCPair : CPair ≤ c.starAverage (fun t=>c.Cmass t*c.FF t))
    (hBPair : c.starAverage (fun t=>c.Bmass t*c.VV t) ≤ BPair)
    (hBMass : c.average c.Bmass ≤ BMass)
    (hR : c.restoringCost ≤ R) (hF3 : c.F₃ ≤ F3) (hG3 : c.G₃ ≤ G3)
    (hCcap : 0 ≤ Ccap) (hBcap : 0 ≤ Bcap)
    (hrowC : ∀ t∈range N,0 ≤ c.Cmass t∧c.Cmass t ≤ Ccap)
    (hrowB : ∀ t∈range N,0 ≤ c.Bmass t∧c.Bmass t ≤ Bcap)
    (hpos : 0 < F-J-Qu-(1+d)*R+kappa c.θ*(CPair-Ccap*R)-
      (503/500)*c.θ*(BPair+Bcap*R)-(503/500)*c.θ*eh c.h*BMass-
      (1+2*c.θ)*F3-6*c.θ*G3) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  have hdiag := c.diagonal_restore hN h53 hsize
  have hCP := c.pair_restore_lower hN h53 hCcap hrowC
  have hBP := c.pair_restore_upper hN h53 hBcap hrowB
  have hκ : 0 ≤ kappa c.θ := (parameter_bounds c.theta_nonneg c.theta_max).2.2.2.2
  have hp := mul_le_mul_of_nonneg_left (show CPair-Ccap*R ≤ c.average (fun t=>c.Cmass t*c.FF t) by
    nlinarith only [hCPair,hCP,mul_le_mul_of_nonneg_left hR hCcap]) hκ
  have ht := c.theta_nonneg
  have he : 0 ≤ eh c.h := by unfold eh; positivity
  have hbP := mul_le_mul_of_nonneg_left (show c.average (fun t=>c.Bmass t*c.VV t) ≤ BPair+Bcap*R by
    nlinarith only [hBPair,hBP,mul_le_mul_of_nonneg_left hR hBcap]) (show 0 ≤ (503/500:ℝ)*c.θ by positivity)
  have hbM := mul_le_mul_of_nonneg_left hBMass (show 0 ≤ (503/500:ℝ)*c.θ*eh c.h by positivity)
  have hF3' := mul_le_mul_of_nonneg_left hF3 (by positivity : 0 ≤ 1+2*c.θ)
  have hG3' := mul_le_mul_of_nonneg_left hG3 (by positivity : 0 ≤ 6*c.θ)
  have hR' := mul_le_mul_of_nonneg_left hR (show 0 ≤ 1+(d:ℝ) by positivity)
  have h := c.lower_observed
  apply c.positive_count_real_weight hb
  linarith only [h,hf,hj,hdiag,hR',hp,hbP,hbM,hF3',hG3',hpos]

end
end Second.Flow.Compact
