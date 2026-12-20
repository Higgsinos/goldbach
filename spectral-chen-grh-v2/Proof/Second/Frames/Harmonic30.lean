import Second.Frames.CoprimeHExact

/-! The harmonic sum on the complete residue classes modulo thirty,
with its constant term and explicit endpoint error. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section


def base30 : Finset ℕ := {2,3,5}
def gamma30 : ℝ := eulerMascheroniConstant+log 2+(log 3)/2+(log 5)/4

theorem gamma_bounds : 0.5752≤eulerMascheroniConstant ∧ eulerMascheroniConstant≤0.58 := by
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 256
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  have hlow : (612434/100000:ℚ)≤harmonic 256 := by rw [harmonic]; decide +kernel
  have hupp : harmonic 256≤(612435/100000:ℚ) := by rw [harmonic]; decide +kernel
  have hv1 : (6.12434:ℝ)≤((harmonic 256:ℚ):ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).2 hlow
    push_cast at h
    linarith only [h]
  have hv2 : ((harmonic 256:ℚ):ℝ)≤6.12435 := by
    have h := (Rat.cast_le (K:=ℝ)).2 hupp
    push_cast at h
    linarith only [h]
  have hl : log (256:ℝ)=8*log 2 := by
    rw [show (256:ℝ)=2^8 by norm_num,log_pow]; norm_num
  have hlog : log 257≤log 256+1/256 := by
    have h:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<257/256)
    rw [log_div (by norm_num) (by norm_num)] at h
    linarith
  rw [Real.eulerMascheroniSeq] at h1
  rw [Real.eulerMascheroniSeq',if_neg (by decide : (256:ℕ)≠0)] at h2
  simp only [Nat.cast_ofNat,show (256:ℝ)+1=257 by norm_num] at h1
  simp only [Nat.cast_ofNat] at h2
  rw [hl] at h2 hlog
  constructor <;> linarith only [h1,h2,hv1,hv2,hlog,log_two_lt_d9,log_two_gt_d9]
theorem gamma30_bounds : 2.22≤gamma30 ∧ gamma30≤2.23 := by
  rcases gamma_bounds with ⟨h1,h2⟩
  unfold gamma30
  constructor <;> linarith [log_two_lt_d9,log_two_gt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

theorem harmonics_eq (n : ℕ) : harmonics n=((harmonic n:ℚ):ℝ) := by
  induction n with
  | zero => norm_num [harmonics,harmonic]
  | succ n ih =>
    have hset : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by
      ext p; simp only [mem_Icc,mem_insert]; omega
    unfold harmonics
    rw [hset,sum_insert (by simp),←show harmonics n=∑ p∈Icc 1 n,1/(p:ℝ) from rfl,ih,harmonic_succ]
    push_cast
    ring

theorem harmonic_floor_bound (x : ℝ) (hx : 1≤x) :
    |harmonics ⌊x⌋₊-(log x+eulerMascheroniConstant)|≤2/x := by
  let n:=⌊x⌋₊
  have hn : 1≤n := Nat.le_floor (by simpa using hx)
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hx0 : 0<x := by linarith
  have hnl : (n:ℝ)≤x := Nat.floor_le (by linarith)
  have hnu : x<(n:ℝ)+1 := Nat.lt_floor_add_one x
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq] at h1
  rw [Real.eulerMascheroniSeq',if_neg (by omega : n≠0)] at h2
  rw [←harmonics_eq] at h1 h2
  have hl := log_le_log hn0 hnl
  have hu := log_le_log hx0 hnu.le
  have hr := log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) hn0.ne'] at hr
  have he : ((n:ℝ)+1)/n-1=1/n := by field_simp; ring
  rw [he] at hr
  have he' : 1/(n:ℝ)≤2/x := by
    rw [div_le_div_iff₀ hn0 hx0]
    linarith
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2,hr,hl,hu,he']
theorem floor_div_nat (x : ℝ) (hx : 0≤x) {d : ℕ} (hd : 0<d) :
    ⌊x/d⌋₊=⌊x⌋₊/d := by
  let n:=⌊x⌋₊
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  apply Nat.eq_of_le_of_lt_succ
  · apply Nat.le_floor
    apply (le_div_iff₀ hd').mpr
    have h := Nat.div_mul_le_self n d
    exact (by exact_mod_cast h : ((n/d:ℕ):ℝ)*d≤n).trans (Nat.floor_le hx)
  · apply (Nat.floor_lt (by positivity : 0≤x/d)).mpr
    apply (div_lt_iff₀ hd').mpr
    have h : n<(n/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have hh : (n:ℝ)+1≤((n/d+1:ℕ):ℝ)*d := by exact_mod_cast h
    push_cast at hh ⊢
    exact (Nat.lt_floor_add_one x).trans_le hh
theorem Hempty (n : ℕ) : coprimeH ∅ n=harmonics n := by simp [coprimeH,coprimeRange,harmonics]

theorem H30_expansion (n : ℕ) :
    coprimeH base30 n=harmonics n-harmonics (n/2)/2-harmonics (n/3)/3-harmonics (n/5)/5+
       harmonics (n/6)/6+harmonics (n/10)/10+harmonics (n/15)/15-harmonics (n/30)/30 := by
  unfold base30
  rw [coprimeH_remove {3,5} n 2 (by decide) (by decide) (by decide)]
  simp_rw [coprimeH_remove {5} _ 3 (by decide) (by decide) (by decide)]
  simp_rw [show ({5}:Finset ℕ)=insert 5 ∅ by rfl,coprimeH_remove ∅ _ 5 (by decide) (by decide) (by simp), Hempty]
  simp only [Nat.div_div_eq_div_mul]
  norm_num
  ring

theorem H30_approx {x : ℝ} (hx : 30≤x) :
    |coprimeH base30 ⌊x⌋₊-(4/15)*(log x+gamma30)|≤16/x := by
  have hx0 : 0<x := by linarith
  have h (d : ℕ) (hd : 1≤d) (hd' : d≤30) :
      |harmonics (⌊x⌋₊/d)-(log x-log d+eulerMascheroniConstant)|≤2*(d:ℝ)/x := by
    have hd0 : (0:ℝ)<d := by exact_mod_cast hd
    have hv : (d:ℝ)≤30 := by exact_mod_cast hd'
    have hdx : (d:ℝ)≤x := hv.trans hx
    have hh:=harmonic_floor_bound (x/d) ((le_div_iff₀ hd0).mpr (by simpa using hdx))
    rw [floor_div_nat x hx0.le (by omega),log_div hx0.ne' hd0.ne'] at hh
    convert hh using 1 <;> field_simp [hd0.ne',hx0.ne']
  have h1:=abs_le.mp (h 1 (by decide) (by decide))
  have h2:=abs_le.mp (h 2 (by decide) (by decide))
  have h3:=abs_le.mp (h 3 (by decide) (by decide))
  have h5:=abs_le.mp (h 5 (by decide) (by decide))
  have h6:=abs_le.mp (h 6 (by decide) (by decide))
  have h10:=abs_le.mp (h 10 (by decide) (by decide))
  have h15:=abs_le.mp (h 15 (by decide) (by decide))
  have h30:=abs_le.mp (h 30 (by decide) (by decide))
  norm_num at h1 h2 h3 h5 h6 h10 h15 h30
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)] at h6
  rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)] at h10
  rw [show (15:ℝ)=3*5 by norm_num,log_mul (by norm_num) (by norm_num)] at h15
  rw [show (30:ℝ)=2*(3*5) by norm_num,log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num)] at h30
  rw [H30_expansion]
  unfold gamma30
  simp only [div_eq_mul_inv] at h1 h2 h3 h5 h6 h10 h15 h30 ⊢
  norm_num at h1 h2 h3 h5 h6 h10 h15 h30
  apply abs_le.mpr
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,
    h6.1,h6.2,h10.1,h10.2,h15.1,h15.2,h30.1,h30.2]

theorem base30_density : densityProduct base30=(4/15:ℝ) := by norm_num [base30,densityProduct]

theorem H30_lower {x : ℝ} (hx : 0<x) :
    densityProduct base30*(log x+2.22-32/√x)≤coprimeH base30 ⌊x⌋₊ := by
  have hsq:=Real.sq_sqrt hx.le
  have hpos:=Real.sqrt_pos.2 hx
  rw [base30_density]
  by_cases h30:30≤x
  · have h:= (abs_le.mp (H30_approx h30)).1
    have he : 60/x≤32/√x := by
      rw [div_le_div_iff₀ hx hpos]
      have h1 : 2≤√x := (Real.le_sqrt (by norm_num) hx.le).mpr (by linarith)
      nlinarith only [hsq,mul_nonneg (sub_nonneg.mpr h1) hpos.le]
    simp only [div_eq_mul_inv] at h he ⊢
    linarith only [h,he,gamma30_bounds.1]
  · have h30':x≤30 := le_of_not_ge h30
    have hs : √x≤5.5 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    have he : (5.8:ℝ)≤32/√x := (le_div_iff₀ hpos).mpr (by linarith)
    have hl := log_le_log hx h30'
    rw [show (30:ℝ)=2*(3*5) by norm_num,log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num)] at hl
    have hh : (4/15:ℝ)*(log x+2.22-32/√x)≤0 := by
      linarith [log_two_lt_d9,log_three_lt_d9,log_five_lt_d9]
    exact hh.trans (sum_nonneg fun _ _=>by positivity)

end
end Second.Frames




