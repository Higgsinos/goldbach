import Second.Frames.CompactProducts
import Second.Frames.HSTracePower

/-! The squared Hilbert--Schmidt trace at exponent two. The reciprocal
square sum of the actual columns is controlled by the positive Euler
product; the size error is controlled separately in the finite norm. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem label_reciprocal_square {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 149≤U) :
    (∑ g∈labels K N U,1/(level g:ℝ)^2)≤1.04^2 := by
  let P:=eligible K N U
  have hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1,eligible_ge_seven h3 h5 hp,by simpa using (mem_filter.mp hp).1⟩
  have h:=sum_le_sum_of_subset_of_nonneg (filter_subset (fun d : Finset ℕ=>(∏ p∈d,p)≤U) P.powerset)
    (f:=fun g=>1/(level g:ℝ)^2) (fun _ _ _=>by positivity)
  refine h.trans ?_
  have he (g : Finset ℕ) : 1/(level g:ℝ)^2=∏ p∈g,1/(p:ℝ)^2 := by
    unfold level
    rw [Nat.cast_prod,←prod_pow]
    simp only [one_div,prod_inv_distrib]
  simp_rw [he]
  rw [←show (∏ p∈P,(1+1/(p:ℝ)^2))=∑ r∈P.powerset,∏ p∈r,1/(p:ℝ)^2 by
    simp only [add_comm (1:ℝ),prod_add,prod_const_one,mul_one]]
  refine (prod_exp_bound P _ (fun _ _=>by positivity)).trans ?_
  have hsum : (∑ p∈P,1/(p:ℝ)^2)≤0.065 := by
    have hh (p : ℕ) (hp : p∈P) : 1/(p:ℝ)^2≤(1/2)*(2/((p:ℝ)*((p:ℝ)-2))) := by
      have hp' : (7:ℝ)≤p := by exact_mod_cast (hP p hp).2.1
      rw [show (1/2:ℝ)*(2/((p:ℝ)*((p:ℝ)-2)))=1/((p:ℝ)*((p:ℝ)-2)) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) (by linarith)) (by nlinarith)
    refine (sum_le_sum hh).trans ?_
    rw [←mul_sum]
    linarith [compact_euler_total hU hP]
  refine (exp_le_exp.mpr hsum).trans ?_
  have h:=Real.exp_bound' (x:=0.065) (by norm_num) (by norm_num) (n:=3) (by decide)
  exact h.trans (by norm_num [sum_range_succ])

theorem square_sum_triangle {ι : Type*} (S : Finset ι) (a b : ι→ℝ) :
    (∑ i∈S,(a i+b i)^2)≤(√(∑ i∈S,(a i)^2)+√(∑ i∈S,(b i)^2))^2 := by
  have ha : 0≤∑ i∈S,(a i)^2 := sum_nonneg fun _ _=>sq_nonneg _
  have hb : 0≤∑ i∈S,(b i)^2 := sum_nonneg fun _ _=>sq_nonneg _
  have h:=sum_mul_sq_le_sq_mul_sq S a b
  have hh:=Real.le_sqrt_of_sq_le h
  rw [sqrt_mul ha] at hh
  have he : (∑ i∈S,(a i+b i)^2)=∑ i∈S,(a i)^2+2*(∑ i∈S,a i*b i)+∑ i∈S,(b i)^2 := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _=>by ring
  rw [he]
  nlinarith only [hh,sq_sqrt ha,sq_sqrt hb]

theorem log_ratio_compact {U : ℕ} (hU : 16000000≤U) :
    (1+log U)/(U:ℝ)≤18/16000000 := by
  have hu : (16000000:ℝ)≤U := by exact_mod_cast hU
  have hu0 : 0<(U:ℝ) := by linarith
  have hl:=log_le_sub_one_of_pos (show 0<(U:ℝ)/16000000 by positivity)
  rw [log_div hu0.ne' (by norm_num)] at hl
  have hl0:=log_le_log (by norm_num : (0:ℝ)<16000000) (by norm_num : (16000000:ℝ)≤2^24)
  rw [log_pow] at hl0
  have hl1 : log (16000000:ℝ)≤17 := by norm_num at hl0; linarith [log_two_lt_d9]
  rw [div_le_iff₀ hu0]
  linarith only [hu,hl,hl1]

theorem compactHS_square {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 16000000≤U)
    (hinner : ∀ g∈labels K N U,innerMassPow 2 K N U g≤(2/15)*1.14+4.8*√((level g:ℝ)/U)) :
    (∑ d∈labels K N U,∑ e∈labels K N U,
      ((level (d∪e):ℝ)/(U:ℝ)^2)^2*(singleWeight d e)^2)≤0.17^2 := by
  let J:=labels K N U
  let a (g : Finset ℕ):=(2/15:ℝ)*1.14/level g
  let b (g : Finset ℕ):=4.8*√((level g:ℝ)/U)/level g
  have hu : 0<(U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have hentry (g : Finset ℕ) (hg : g∈J) : (innerMassPow 2 K N U g)^2/(level g:ℝ)^2≤(a g+b g)^2 := by
    rw [←div_pow]
    have h:=div_le_div_of_nonneg_right (hinner g hg) (by positivity : (0:ℝ)≤level g)
    exact pow_le_pow_left₀ (div_nonneg (innerMassPow_nonneg 2 K N U g) (by positivity)) (by simpa [a,b,add_div] using h) 2
  refine (HS_trace_pow 2 (show 0<U by omega)).trans ((sum_le_sum hentry).trans ((square_sum_triangle J a b).trans ?_))
  have ha : (∑ g∈J,(a g)^2)≤0.159^2 := by
    have he (g : Finset ℕ) (hg : g∈J) : (a g)^2=((2/15:ℝ)*1.14)^2*(1/(level g:ℝ)^2) := by
      unfold a
      rw [div_pow]
      ring
    rw [sum_congr rfl he,←mul_sum]
    have h:=mul_le_mul_of_nonneg_left (label_reciprocal_square (N:=N) h3 h5 (by omega : 149≤U)) (sq_nonneg ((2/15:ℝ)*1.14))
    exact h.trans (by norm_num)
  have hb : (∑ g∈J,(b g)^2)≤0.006^2 := by
    have he (g : Finset ℕ) (hg : g∈J) : (b g)^2=(4.8:ℝ)^2/U*(1/(level g:ℝ)) := by
      have hg' : (0:ℝ)<level g := by exact_mod_cast label_level_pos hg
      unfold b
      rw [div_pow,mul_pow,sq_sqrt (by positivity)]
      field_simp [hg'.ne',hu.ne']
    rw [sum_congr rfl he,←mul_sum]
    have h:=mul_le_mul_of_nonneg_left (label_harmonic_upper (K:=K) (N:=N) (U:=U) (by omega)) (by positivity : 0≤(4.8:ℝ)^2/U)
    refine h.trans ?_
    rw [div_mul_eq_mul_div]
    have h' := mul_le_mul_of_nonneg_left (log_ratio_compact hU) (sq_nonneg (4.8:ℝ))
    rw [←mul_div_assoc] at h'
    exact h'.trans (by norm_num)
  have hsa : √(∑ g∈J,(a g)^2)≤0.159 := (sqrt_le_iff).mpr ⟨by norm_num,ha⟩
  have hsb : √(∑ g∈J,(b g)^2)≤0.006 := (sqrt_le_iff).mpr ⟨by norm_num,hb⟩
  exact (pow_le_pow_left₀ (by positivity) (show √(∑ g∈J,(a g)^2)+√(∑ g∈J,(b g)^2)≤0.17 by linarith) 2)

end
end Second.Frames



