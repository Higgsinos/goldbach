import Second.Frames.HalfInputs

/-! The summed Hilbert–Schmidt error is below a fixed rational tolerance
on the entire half-line, by an elementary monotonic exponential estimate. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SignedReflection.Targets

def halfError (L : ℝ) (d e : Finset ℕ) : ℝ :=
  6*L^3*exp (-0.015*L)*singleWeight d e*
    √(6*(level (d∪e):ℝ)/(halfU L:ℝ)^2)

theorem halfError_nonneg (L : ℝ) (hL : 0≤L) (d e : Finset ℕ) :
    0≤halfError L d e := by
  have hS : 0 ≤ singleWeight d e := by unfold singleWeight colH; exact prod_nonneg fun _ _ => by unfold localH; positivity
  unfold halfError
  positivity

theorem halfError_sq {L : ℝ} (hL : 4600≤L) (d e : Finset ℕ) :
    (halfError L d e)^2 =
      (216*L^6*exp (-0.03*L)) *
        ((level (d∪e):ℝ)/(halfU L:ℝ)^2)*(singleWeight d e)^2 := by
  unfold halfError
  simp only [mul_pow]
  rw [Real.sq_sqrt (by positivity),← exp_nat_mul]
  norm_num
  rw [show -(2*(3/200*L : ℝ)) = -(3/100*L) by ring]
  ring

theorem half_decay (L : ℝ) (hL : 4600≤L) :
    216*L^7*exp (-0.03*L) ≤ 1/10^28 := by
  have h0 : 0<L := by linarith
  have hlog := log_le_sub_one_of_pos (by positivity : 0<L/4600)
  rw [log_div h0.ne' (by norm_num)] at hlog
  have hf : 7*log L-0.03*L ≤ 7*log 4600-138 := by linarith
  have he : L^7*exp (-0.03*L) ≤ (4600:ℝ)^7*exp (-138) := by
    have he := exp_le_exp.mpr hf
    have h7 : exp (7*log L)=L^7 := by
      rw [show (7:ℝ)=((7:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log h0]
    have h7' : exp (7*log 4600)=(4600:ℝ)^7 := by
      rw [show (7:ℝ)=((7:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log (by norm_num : (0:ℝ)<4600)]
    rw [exp_sub,exp_sub,h7,h7'] at he
    simpa only [neg_mul, exp_neg, div_eq_mul_inv] using he
  have he138 : (2.7:ℝ)^138 ≤ exp 138 := by
    calc
      _ ≤ (exp 1)^138 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = _ := by rw [← exp_nat_mul]; norm_num
  have hnum : 216*(4600:ℝ)^7/(2.7:ℝ)^138 ≤ 1/10^28 := by norm_num
  calc
    _ ≤ 216*((4600:ℝ)^7*exp (-138)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    _ = 216*(4600:ℝ)^7/exp 138 := by rw [exp_neg, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (by positivity) he138).trans hnum

theorem halfError_trace (N : ℕ) (hL : 4600≤log N) :
    (∑ d∈labels 15 N (halfU (log N)), ∑ e∈labels 15 N (halfU (log N)),
      (halfError (log N) d e)^2) ≤ (1/10^14)^2 := by
  let L := log N
  let U := halfU L
  have hU := halfU_ge L hL
  have hU' : 0<(U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have hlog : log U ≤ 0.2425*L := (log_le_log hU' (halfU_le_exp L)).trans_eq (log_exp _)
  simp_rw [halfError_sq hL]
  have he : (∑ d∈labels 15 N U, ∑ e∈labels 15 N U,
       216*L^6*exp (-0.03*L)*((level (d∪e):ℝ)/(U:ℝ)^2)*(singleWeight d e)^2) =
      (216*L^6*exp (-0.03*L)) *
      ∑ d∈labels 15 N U, ∑ e∈labels 15 N U,
        ((level (d∪e):ℝ)/(U:ℝ)^2)*(singleWeight d e)^2 := by
    simp only [mul_sum,mul_assoc]
  rw [he]
  have hHS := HS_trace_numeric (K := 15) (N := N) (U := U) (by decide) (by decide)
    (by omega : 1≤U)
  have hL' : 0<L := by dsimp [L]; linarith
  have hsize : 4*(1+log U)≤L := by
    change 4600≤L at hL
    linarith
  calc
    _ ≤ (216*L^6*exp (-0.03*L))*(4*(1+log U)) :=
      mul_le_mul_of_nonneg_left hHS (by positivity)
    _ ≤ (216*L^6*exp (-0.03*L))*L := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = 216*L^7*exp (-0.03*L) := by ring
    _ ≤ _ := (half_decay L hL).trans_eq (by norm_num)

theorem frame_gram_uniform (g : GRH) (b : Bool) (N : ℕ) (hN : 0<N)
    (hL : 4600≤log N) (M : ℝ)
    (hM : (∑ i∈(halfFrame b N hL).sample, (halfFrame b N hL).density N i) / ((N:ℝ)/6) ≤ M)
    (v : Finset ℕ → ℝ) :
    energy (halfFrame b N hL).sample
      ((halfFrame b N hL).maskedWeight N 15 (baseAlpha halfBase N))
      (synth (labels 15 N (halfU (log N))) (fun d i => column N d (prod i)) v) ≤
      (M+1/10^14)*(∑ d∈labels 15 N (halfU (log N)),(v d)^2) := by
  let L := log N
  let f := halfFrame b N hL
  let J := labels 15 N (halfU L)
  refine hilbertSchmidt_gram f.sample J (f.maskedWeight N 15 (baseAlpha halfBase N))
    (fun d i => column N d (prod i)) (halfError L) (f.principalOrdered N) M (1/10^14)
    (fun d e _ _ => halfError_nonneg L (by dsimp [L]; linarith) d e)
    (fun d _ => f.principalOrdered_le N d (frame_nonnegative b N hL) hM)
    ?_ (by norm_num) (halfError_trace N hL) v
  intro d e hd he
  change |f.jointGram N halfBase d e - (if d=e then f.principalOrdered N d else 0)| ≤ _
  -- The base modulus is 3*5; the column set already excludes the prime 2.
  have hh := half_error_entry f hN hL (frame_primes b N hL)
    (frame_a b N hL).1 (frame_a b N hL).2 (frame_b b N hL)
    (frame_short_odd b N hL) (frame_short_le b N hL)
    (frame_short_mass g b N hL) (frame_spacing b N hL) (frame_units b N hL)
    (fun m hm hcap => by letI := hm; exact frame_T5 g b N hL m hcap) hd he
  exact hh

end
end Second.Frames


