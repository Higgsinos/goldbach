import Second.Frames.HalfTrace
import SpectralChen.Reflection.GlobalOrderedGridClock
import SpectralChen.Transfer.GlobalResolventExpTable

/-! Directed cutoff and endpoint bounds used by every compact cell. The
integer floor costs at most 1e-7 in the logarithmic trace. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows
open SignedReflection.Targets
open SpectralChen.Resolvent.Finite (prec prec_pos lower lower_le)

def compactU (H : ℝ) : ℕ := ⌊exp (H/2)⌋₊

theorem compactU_large {H : ℝ} (hH : 36≤H) : 16000000≤compactU H := by
  have he : (2.7:ℝ)^18≤exp 18 := by
    have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) (by linarith [exp_one_gt_d9] : (2.7:ℝ)≤exp 1) 18
    rw [←exp_nat_mul] at h
    simpa only [Nat.cast_ofNat,mul_one] using h
  exact Nat.le_floor ((by norm_num : (16000000:ℝ)≤2.7^18).trans (he.trans (exp_le_exp.mpr (by linarith))))

theorem compactU_square (H : ℝ) : (compactU H:ℝ)^2≤exp H := by
  have h:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (compactU H)) (Nat.floor_le (exp_pos (H/2)).le) 2
  rw [←exp_nat_mul] at h
  norm_num at h
  rwa [show 2*(H/2)=H by ring] at h

theorem compactU_ge_z {Z H : ℝ} (hZ : 0≤Z) (h : Z+1≤H/2) : exp Z≤(compactU H:ℝ) := by
  have hh : exp Z+1≤exp (H/2) := by
    have hz : 1≤exp Z := one_le_exp_iff.mpr hZ
    have he : 2*exp Z≤exp (Z+1) := by
      rw [exp_add]
      have h:=mul_le_mul_of_nonneg_left (show (2:ℝ)≤exp 1 by linarith [exp_one_gt_d9]) (exp_pos Z).le
      linarith
    exact (by linarith : exp Z+1≤2*exp Z).trans (he.trans (exp_le_exp.mpr h))
  have hu:=Nat.lt_floor_add_one (exp (H/2))
  change exp (H/2)<(compactU H:ℝ)+1 at hu
  linarith

theorem compactU_log_floor {H : ℝ} (hH : 36≤H) : H/2-0.0000001≤log (compactU H) := by
  let U:=compactU H
  have hU := compactU_large hH
  change 16000000≤U at hU
  have hu : (16000000:ℝ)≤U := by exact_mod_cast hU
  have hu0 : 0<(U:ℝ) := by linarith
  have hh := log_le_sub_one_of_pos (show 0<exp (H/2)/(U:ℝ) by positivity)
  rw [log_div (exp_pos _).ne' hu0.ne',log_exp] at hh
  have hfloor:=Nat.lt_floor_add_one (exp (H/2))
  change exp (H/2)<(U:ℝ)+1 at hfloor
  have hratio : exp (H/2)/(U:ℝ)≤1+1/(U:ℝ) := by
    rw [div_le_iff₀ hu0]
    rw [add_mul,one_mul,div_mul_cancel₀ _ hu0.ne']
    exact hfloor.le
  have hsmall : 1/(U:ℝ)≤0.0000001 := (div_le_iff₀ hu0).mpr (by linarith)
  linarith only [hh,hratio,hsmall]

theorem compact_z_large {Z : ℝ} (hZ : 9.875≤Z) : 19000≤exp Z := by
  have he : 19000*prec≤lower 79 8 := by decide +kernel
  have hh : (19000:ℝ)*(prec:ℝ)≤(lower 79 8:ℝ) := by exact_mod_cast he
  have hb:=lower_le (a:=79) (b:=8) (by decide)
  have h:=hh.trans hb
  have hz : (19000:ℝ)≤exp ((79:ℝ)/8) := by
    apply le_of_mul_le_mul_right _ prec_pos
    simpa [mul_comm] using h
  exact hz.trans (exp_le_exp.mpr (by linarith))

theorem compact_decay_endpoint {a : ℝ} (ha : 106≤a) : a^2*exp (-0.75*a)≤1/1000000000 := by
  have ha0 : 0<a := by linarith
  have h := log_le_sub_one_of_pos (show 0<a/106 by positivity)
  rw [log_div ha0.ne' (by norm_num)] at h
  have hl : 2*log a-0.75*a≤2*log 106-79.5 := by linarith
  have he := exp_le_exp.mpr hl
  rw [exp_sub,exp_sub] at he
  have h2 (x : ℝ) (hx : 0<x) : exp (2*log x)=x^2 := by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hx]
  rw [h2 a ha0,h2 106 (by norm_num)] at he
  have h79 : (2:ℝ)^48≤exp 48 := by
    have hh:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith [exp_one_gt_d9] : (2:ℝ)≤exp 1) 48
    rw [←exp_nat_mul] at hh
    simpa only [Nat.cast_ofNat,mul_one] using hh
  have h79' := h79.trans (exp_le_exp.mpr (by norm_num : (48:ℝ)≤79.5))
  rw [show -0.75*a=-(0.75*a) by ring,exp_neg,←one_div,mul_one_div]
  exact he.trans ((div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h79').trans (by norm_num))

theorem compact_endpoint (g : GRH) {N : ℕ} (hN : 0<N) {a b Z H : ℝ}
    (ha : 106≤a) (hNa : a≤log N) (hb : 0<b) (hb' : 20*b≤21*a)
    (hZ : 9.875≤Z) (hZa : 10*Z≤a) (hH : H≤a/2) :
    b*(compactU H:ℝ)/(((N:ℝ)/6)*V N (exp Z))≤1e-8 := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hZ' : 0<Z := by linarith
  have hV : 0.738/Z≤V N (exp Z) := (Grid.v_lower g hZ).trans (Grid.v_le_V hZ N)
  have hVpos : 0<0.738/Z := by positivity
  have hu : (compactU H:ℝ)≤exp (H/2) := Nat.floor_le (exp_pos _).le
  have hpart := mul_le_mul_of_nonneg_left hu hb.le
  have hden := mul_le_mul_of_nonneg_left hV (by positivity : 0≤(N:ℝ)/6)
  have hratio := div_le_div₀ (mul_nonneg hb.le (exp_pos _).le) hpart (by positivity : 0<(N:ℝ)/6*(0.738/Z)) hden
  refine hratio.trans ?_
  have hnum : 6*b*Z/0.738≤a^2 := by
    have hb0 : b≤1.05*a := by linarith
    have hz0 : Z≤0.1*a := by linarith
    have h:=mul_le_mul hb0 hz0 hZ'.le (by linarith : 0≤1.05*a)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.738)]
    nlinarith only [h,sq_nonneg a]
  have hdec : exp (H/2)/N≤exp (-0.75*a) := by
    rw [show (N:ℝ)=exp (log N) from (exp_log hN').symm,←exp_sub]
    exact exp_le_exp.mpr (by linarith)
  calc
    _ = (6*b*Z/0.738)*(exp (H/2)/N) := by field_simp [hN'.ne',hZ'.ne'] <;> ring
    _ ≤ a^2*exp (-0.75*a) := mul_le_mul hnum hdec (by positivity) (sq_nonneg _)
    _ ≤ _ := (compact_decay_endpoint ha).trans (by norm_num)

end
end Second.Frames
