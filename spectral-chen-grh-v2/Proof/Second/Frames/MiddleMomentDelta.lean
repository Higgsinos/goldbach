import Second.Frames.MiddleQuotientRead
import Second.Frames.MiddleFActual

/-! The three logarithmic moments of each scalar block are now the only
integer quantities in the grouped Gram price. The square-root frequency
weight remains attached to all three positive integer factors. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered

def coeffP (J R₂ R₄ : ℝ) (i : ℕ) :=
  if i=0 then Moment.price R₂ J+0.259*max 0 (R₄-R₂^2)
  else if i=1 then (0.518*R₂+1.296*J)*J else 0.259*J^2

def coeffBlock (half : Bool) (r : MiddleConstants) (i : ℕ) :=
  (if half then 4/(3*√3) else (4/3:ℝ))*coeffP r.J r.R₂3 r.R₄3 i+
  (if half then 8/(3*√15) else (8/3:ℝ))*coeffP r.J r.R₂15 r.R₄15 i

theorem coeffP_nonneg {J R₂ R₄ : ℝ} (hJ : 0≤J) (h₂ : 0≤R₂) (i : ℕ) : 0≤ coeffP J R₂ R₄ i := by unfold coeffP Moment.price; split_ifs <;> positivity

theorem coeffBlock_nonneg (r : MiddleConstants) (hr : r.checked) (half : Bool) (i : ℕ) : 0≤ coeffBlock half r i := by
  have hJ:=hr.1.2.1
  have h3:=hr.1.2.2.2.1
  have h15:=hr.1.2.2.2.2.2.1
  unfold coeffBlock
  have h3':=coeffP_nonneg (R₄:=r.R₄3) hJ h3 i
  have h15':=coeffP_nonneg (R₄:=r.R₄15) hJ h15 i
  split_ifs <;> positivity

theorem middleP_expand (J R₂ R₄ x : ℝ) : middleP J R₂ R₄ x=∑ i∈range 3,coeffP J R₂ R₄ i*x^i := by
  unfold middleP coeffP Moment.price
  norm_num [sum_range_succ]
  ring

theorem blockP_expand (r : MiddleConstants) (half : Bool) (x : ℝ) :
    (if half then blockP1 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 x else blockP0 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 x)=
      ∑ i∈range 3,coeffBlock half r i*x^i := by
  cases half <;> simp only [Bool.false_eq_true,ite_false,ite_true,blockP0,blockP1,coeffBlock,middleP_expand]
  all_goals rw [mul_sum,mul_sum,←sum_add_distrib]; exact sum_congr rfl fun i hi=>by ring

theorem midRealWeight_full {n : ℕ} (hn : eligibleInteger n) : midRealWeight false n=intPhiWeight n := by simp [midRealWeight,hn,intPhiWeight]
theorem midRealWeight_half {n : ℕ} (hn : eligibleInteger n) : midRealWeight true n=intPhiWeight n/√(n:ℝ) := by simp [midRealWeight,hn,intPhiWeight]

theorem integer_triple_mode (r : MiddleConstants) (half omit7 : Bool) (U : ℕ) :
    (∑ g∈middleRange omit7 U,∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),
      intPhiWeight g*intPhiWeight j*intPhiWeight k*
        ((if half then blockP1 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 (log ((g*j*k:ℕ):ℝ))/√((g*j*k:ℕ):ℝ)
         else blockP0 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 (log ((g*j*k:ℕ):ℝ)))))=
    ∑ i∈range 3,coeffBlock half r i*quotientTriple (midRealWeight half) omit7 U i := by
  let W:=midRealWeight half
  have he (g j k : ℕ) (hg : g∈middleRange omit7 U) (hj : j∈middleRange omit7 (U/g)) (hk : k∈middleRange omit7 (U/g)) :
    intPhiWeight g*intPhiWeight j*intPhiWeight k*
        ((if half then blockP1 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 (log ((g*j*k:ℕ):ℝ))/√((g*j*k:ℕ):ℝ)
         else blockP0 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 (log ((g*j*k:ℕ):ℝ))))=
      ∑ i∈range 3,W g*W j*W k*(coeffBlock half r i*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i) := by
    have hge:=(mem_filter.mp hg).2.1
    have hje:=(mem_filter.mp hj).2.1
    have hke:=(mem_filter.mp hk).2.1
    have hg0 : (0:ℝ)<g := by exact_mod_cast hge.1
    have hj0 : (0:ℝ)<j := by exact_mod_cast hje.1
    have hk0 : (0:ℝ)<k := by exact_mod_cast hke.1
    have hlog : log ((g*j*k:ℕ):ℝ)=log (g:ℝ)+log (j:ℝ)+log (k:ℝ) := by
      push_cast
      rw [log_mul (mul_pos hg0 hj0).ne' hk0.ne',log_mul hg0.ne' hj0.ne']
    cases half
    · rw [if_neg (by decide),hlog,show blockP0 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 (log (g:ℝ)+log ↑j+log ↑k)=_ from blockP_expand r false _]
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      dsimp [W]; rw [midRealWeight_full hge,midRealWeight_full hje,midRealWeight_full hke]
    · rw [if_pos rfl,hlog,show blockP1 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 (log (g:ℝ)+log ↑j+log ↑k)=_ from blockP_expand r true _]
      rw [sum_div,mul_sum]
      apply sum_congr rfl
      intro i hi
      dsimp [W]; rw [midRealWeight_half hge,midRealWeight_half hje,midRealWeight_half hke]
      push_cast
      rw [sqrt_mul (mul_nonneg hg0.le hj0.le),sqrt_mul hg0.le]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
  calc
    _ = ∑ g∈middleRange omit7 U,∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),∑ i∈range 3,W g*W j*W k*(coeffBlock half r i*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i) :=
      sum_congr rfl (fun g hg=>sum_congr rfl (fun j hj=>sum_congr rfl (fun k hk=>he g j k hg hj hk)))
    _ = ∑ g∈middleRange omit7 U,∑ j∈middleRange omit7 (U/g),∑ i∈range 3,∑ k∈middleRange omit7 (U/g),W g*W j*W k*(coeffBlock half r i*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i) := by
      apply sum_congr rfl; intro g hg
      apply sum_congr rfl; intro j hj
      exact sum_comm
    _ = ∑ g∈middleRange omit7 U,∑ i∈range 3,∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),W g*W j*W k*(coeffBlock half r i*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i) := by
      apply sum_congr rfl; intro g hg
      exact sum_comm
    _ = ∑ i∈range 3,∑ g∈middleRange omit7 U,∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),W g*W j*W k*(coeffBlock half r i*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i) := sum_comm
    _ = _ := by
      unfold quotientTriple
      simp only [mul_sum]
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro g hg
      apply sum_congr rfl; intro j hj
      apply sum_congr rfl; intro k hk
      ring
theorem middleDelta_moments (c : Cell) {a σ : ℝ} (hσ : 0≤σ) (r : MiddleConstants) (hr : r.checked)
    {N U : ℕ} {omit7 : Bool} (h7 : omit7=true→7∣15*N) :
    middleDeltaBound c a r σ N U≤3*c.b/2*(√σ*exp (-a/2)*
       (∑ i∈range 3,coeffBlock false r i*quotientTriple (midRealWeight false) omit7 U i)+
      √r.beta*exp ((c.b-2*c.Y-a)/2)*(∑ i∈range 3,coeffBlock true r i*quotientTriple (midRealWeight true) omit7 U i)) := by
  have hb:=c.bpos
  have hJ:=hr.1.2.1
  have h3:=hr.1.2.2.2.1
  have h15:=hr.1.2.2.2.2.2.1
  unfold middleDeltaBound
  refine (triple_integer_bound (K:=15) (N:=N) (U:=U) (by decide) (by decide) h7 _ (splitMajor_nonneg hb.le hJ h3 h15)).trans_eq ?_
  -- Distribute only the positive split scalar expression.
  unfold splitMajor
  simp only [mul_add,mul_sum,←sum_mul,sum_add_distrib]
  simp only [←mul_assoc]
  -- Keep the two mode sums identical to the checked integer triple modes.
  have h0:=integer_triple_mode r false omit7 U
  have h1:=integer_triple_mode r true omit7 U
  simp only [Bool.false_eq_true,ite_false] at h0
  simp only [ite_true] at h1
  calc
    _ = 3*c.b/2*(√σ*exp (-a/2)*(∑ g∈middleRange omit7 U,∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),intPhiWeight g*intPhiWeight j*intPhiWeight k*blockP0 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 (log ((g*j*k:ℕ):ℝ)))+
      √r.beta*exp ((c.b-2*c.Y-a)/2)*(∑ g∈middleRange omit7 U,∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),intPhiWeight g*intPhiWeight j*intPhiWeight k*(blockP1 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 (log ((g*j*k:ℕ):ℝ))/√((g*j*k:ℕ):ℝ)))) := by
      simp only [mul_add,mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro g hg
      apply sum_congr rfl; intro j hj
      apply sum_congr rfl; intro k hk
      ring
    _ = _ := by
      rw [h0,h1]
      simp only [mul_add,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro i hi <;> ring

end
end Second.Frames



