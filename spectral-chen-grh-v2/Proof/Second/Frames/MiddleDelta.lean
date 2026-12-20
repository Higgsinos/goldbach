import Second.Frames.MiddleMatrix
import Second.Frames.MiddleTriple
import Second.Frames.OrderedPhysicalDiagonal

/-! Factor the positive majorant only after the grouped character sum.
The resulting two scalar sums retain their totient and column weights. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows

def blockP0 (J R₂3 R₄3 R₂15 R₄15 x : ℝ) : ℝ :=
    4/3*middleP J R₂3 R₄3 x+8/3*middleP J R₂15 R₄15 x

def blockP1 (J R₂3 R₄3 R₂15 R₄15 x : ℝ) : ℝ :=
    4/(3*√3)*middleP J R₂3 R₄3 x+8/(3*√15)*middleP J R₂15 R₄15 x

def splitMajor (b a J R₂3 R₄3 R₂15 R₄15 σ β w : ℝ) (n : ℕ) : ℝ :=
    3*b/2*(√σ*exp (-a/2)*blockP0 J R₂3 R₄3 R₂15 R₄15 (log n)+
      √β*exp ((w-a)/2)*blockP1 J R₂3 R₄3 R₂15 R₄15 (log n)/√(n:ℝ))

theorem middleP_nonneg {J R₂ R₄ x : ℝ} (hJ : 0≤ J) (h₂ : 0≤ R₂) (hx : 0≤ x) : 0 ≤ middleP J R₂ R₄ x := by
  unfold middleP Moment.price
  positivity

theorem middleGramMajor_nonneg {b a J R₂3 R₄3 R₂15 R₄15 σ β w : ℝ} (hb : 0≤ b) (hJ : 0≤ J)
    (h3 : 0≤ R₂3) (h15 : 0≤ R₂15) (n : ℕ) :
    0 ≤ middleGramMajor b a J R₂3 R₄3 R₂15 R₄15 σ β w n := by
  unfold middleGramMajor
  have hp3:=middleP_nonneg (R₄:=R₄3) hJ h3 (log_natCast_nonneg n)
  have hp15:=middleP_nonneg (R₄:=R₄15) hJ h15 (log_natCast_nonneg n)
  positivity

theorem splitMajor_nonneg {b a J R₂3 R₄3 R₂15 R₄15 σ β w : ℝ} (hb : 0≤ b) (hJ : 0≤ J)
    (h3 : 0≤ R₂3) (h15 : 0≤ R₂15) (n : ℕ) :
    0 ≤ splitMajor b a J R₂3 R₄3 R₂15 R₄15 σ β w n := by
  unfold splitMajor blockP0 blockP1
  have hp3:=middleP_nonneg (R₄:=R₄3) hJ h3 (log_natCast_nonneg n)
  have hp15:=middleP_nonneg (R₄:=R₄15) hJ h15 (log_natCast_nonneg n)
  positivity

theorem middleGramMajor_split {b a J R₂3 R₄3 R₂15 R₄15 σ β w : ℝ} (hb : 0≤ b) (hJ : 0≤ J)
    (h3 : 0≤ R₂3) (h15 : 0≤ R₂15) (hσ : 0≤σ) (hβ : 0≤β) {n : ℕ} (hn : 0<n) :
    middleGramMajor b a J R₂3 R₄3 R₂15 R₄15 σ β w n≤(n.totient:ℝ)*splitMajor b a J R₂3 R₄3 R₂15 R₄15 σ β w n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hs (k : ℝ) (hk : 0<k) : √(σ+β*exp w/(k*n))≤√σ+√β*exp (w/2)/(√k*√(n:ℝ)) := by
    have h0 : 0≤β*exp w/(k*n) := by positivity
    have he : √(β*exp w/(k*n))=√β*exp (w/2)/(√k*√(n:ℝ)) := by
      rw [sqrt_div (by positivity),sqrt_mul hβ,sqrt_mul hk.le]
      have he' : √(exp w)=exp (w/2) := by
        apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
        rw [sq_sqrt (exp_pos _).le,pow_two,←exp_add,show w/2+w/2=w by ring]
      rw [he']
    rw [←he]
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_sqrt hσ,sq_sqrt h0,mul_nonneg (sqrt_nonneg σ) (sqrt_nonneg (β*exp w/(k*n)))]
  unfold middleGramMajor splitMajor blockP0 blockP1
  have hp3:=middleP_nonneg (R₄:=R₄3) hJ h3 (log_natCast_nonneg n)
  have hp15:=middleP_nonneg (R₄:=R₄15) hJ h15 (log_natCast_nonneg n)
  have hmain := add_le_add (mul_le_mul_of_nonneg_left (hs 3 (by norm_num)) (show 0≤4/3*middleP J R₂3 R₄3 (log n) by positivity))
    (mul_le_mul_of_nonneg_left (hs 15 (by norm_num)) (show 0≤8/3*middleP J R₂15 R₄15 (log n) by positivity))
  refine (mul_le_mul_of_nonneg_left hmain (show 0≤3*b/2*exp (-a/2)*(n.totient:ℝ) by positivity)).trans_eq ?_
  have he : exp (-a/2)*exp (w/2)=exp ((w-a)/2) := by rw [←exp_add]; congr 1; ring
  rw [←he]
  ring

theorem middle_mean_bound {K N U : ℕ} {b a J R₂3 R₄3 R₂15 R₄15 σ β w : ℝ}
    (hb : 0≤ b) (hJ : 0≤ J) (h3 : 0≤ R₂3) (h15 : 0≤ R₂15) (hσ : 0≤σ) (hβ : 0≤β) :
    meanPrice (labels K N U) colH (rowPrice (labels K N U)
      (fun d e=>singleWeight d e*middleGramMajor b a J R₂3 R₄3 R₂15 R₄15 σ β w (level (d∪e))) colH)≤
      (∑ g∈labels K N U,∑ j∈(labels K N U).filter (fun j=>level g*level j≤ U),
        ∑ k∈(labels K N U).filter (fun k=>level g*level k≤ U),phiWeight g*phiWeight j*phiWeight k*
          splitMajor b a J R₂3 R₄3 R₂15 R₄15 σ β w (level g*level j*level k))/columnMass (labels K N U) colH := by
  rw [meanPrice_radical (K:=K) (N:=N) (U:=U) (fun d=>middleGramMajor b a J R₂3 R₄3 R₂15 R₄15 σ β w (level d))]
  apply div_le_div_of_nonneg_right _ (sum_nonneg fun d hd=>sq_nonneg _)
  calc
    _ ≤ ∑ d∈labels K N U,∑ e∈labels K N U,phiWeight (d∪e)*splitMajor b a J R₂3 R₄3 R₂15 R₄15 σ β w (level (d∪e)) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      have hl : 0<level (d∪e) := level_pos (fun p hp=>(mem_union.mp hp).elim (fun hh=>(prime_mem_label hd hh).1) (fun hh=>(prime_mem_label he hh).1))
      exact (mul_le_mul_of_nonneg_left (middleGramMajor_split hb hJ h3 h15 hσ hβ hl) (labelWeight_nonneg _)).trans_eq (by unfold phiWeight; ring)
    _ ≤ _ := phiWeight_split_bound _ (splitMajor_nonneg hb hJ h3 h15)

end
end Second.Frames

