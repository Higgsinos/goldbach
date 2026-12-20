import Second.Frames.HalfMatrix
import Second.Frames.CompactSquareNorm
import Second.Frames.CompactHarmonicNorm

/-! Uniform compact matrix bounds before evaluating the interval endpoints.
The source has a separate diagonal mass and congruence spacing. The two
positive contributions are combined in the Hilbert--Schmidt square. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier

def compactError (U : ℕ) (A σ β : ℝ) (d e : Finset ℕ) : ℝ :=
  A*singleWeight d e*√(σ*((level (d∪e):ℝ)/(U:ℝ)^2)^2+β*((level (d∪e):ℝ)/(U:ℝ)^2))

def compactHS (U : ℕ) : ℝ := (4/15)*((0.36:ℝ)^2*(log U+2.3)+8.01*1.14^2)

theorem compactError_nonneg (U : ℕ) {A σ β : ℝ} (hA : 0≤A) (d e : Finset ℕ) : 0≤compactError U A σ β d e := by
  have hS : 0 ≤ singleWeight d e := by unfold singleWeight colH; exact prod_nonneg fun _ _=>by unfold localH; positivity
  unfold compactError
  positivity

theorem compactError_sum {N U : ℕ} (hU : 16000000≤U) {A σ β : ℝ} (hA : 0≤A) (hσ : 0≤σ) (hβ : 0≤β)
    (hinner2 : ∀ g∈labels 15 N U,innerMassPow 2 15 N U g≤(2/15)*1.14+4.8*√((level g:ℝ)/U))
    (hinner1 : ∀ g∈labels 15 N U,innerMassPow 1 15 N U g≤(4/15)*1.14+2*√((level g:ℝ)/U))
    (hglobal : ∀ g∈labels 15 N U,innerMassPow 1 15 N U g≤1.14) :
    (∑ d∈labels 15 N U,∑ e∈labels 15 N U,(compactError U A σ β d e)^2)≤
      (A*√(σ*0.17^2+β*compactHS U))^2 := by
  have hS : 0≤compactHS U := by unfold compactHS; positivity
  have hh (d e : Finset ℕ) : (compactError U A σ β d e)^2=A^2*(σ*((level (d∪e):ℝ)/(U:ℝ)^2)^2*(singleWeight d e)^2+
      β*((level (d∪e):ℝ)/(U:ℝ)^2)*(singleWeight d e)^2) := by
    unfold compactError
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    ring
  simp_rw [hh]
  simp_rw [mul_assoc σ,mul_assoc β]
  simp only [sum_add_distrib,←mul_sum]
  have h2 := compactHS_square (K:=15) (N:=N) h3 h5 hU hinner2
  have h1 := compactHS_first (K:=15) (N:=N) h3 h5 hU hinner1 hglobal
  change _≤_
  rw [mul_pow,sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
  have h1': (∑ d∈labels 15 N U,∑ e∈labels 15 N U,((level (d∪e):ℝ)/(U:ℝ)^2)*(singleWeight d e)^2)≤compactHS U := h1
  nlinarith only [mul_le_mul_of_nonneg_left h2 hσ,mul_le_mul_of_nonneg_left h1' hβ]
where
  h3 : (3:ℕ)∣15 := by decide
  h5 : (5:ℕ)∣15 := by decide

theorem compact_entry (f : AsymFrame) {N Q U : ℕ} (hN : 0<N) (hU : 0<U)
    {H a b J B₁ σ β w : ℝ} (ha : a≤log N) (hb : f.kernel.b=b)
    (hfa : 0≤f.a) (hf : f.primes) (hJ : 0≤J) (hB₁ : 0≤B₁)
    (hσ : 0≤σ) (hβ : 0≤β) (hH : 0≤H)
    (hu : (U:ℝ)^2≤exp H)
    (hodd : ∀ q∈f.short,Odd q) (hQ : ∀ q∈f.short,q≤Q)
    (hmass : mass f.short≤σ) (hspacing : spacing f.short Q≤β*exp w)
    (hunit : ∀ i∈f.sample,(prod i).Coprime 15)
    (ht : ∀ m : ℕ, ∀ (hm : NeZero m), (m:ℝ)≤15*exp H→@AsymFrame.T5all f m J B₁)
    {d e : Finset ℕ} (hd : d∈labels 15 N U) (he : e∈labels 15 N U) :
    |f.jointGram N halfBase d e-(if d=e then f.principalOrdered N d else 0)|≤
      compactError U (24*f.a*b*Moment.price (B₁+J*(H+3.402)) J*exp (H-a/2)) σ (β*exp (w-H)) d e := by
  let l:=level (d∪e)
  have hd' : d∈labels (level halfBase) N U := by rwa [halfBase_level]
  have he' : e∈labels (level halfBase) N U := by rwa [halfBase_level]
  have hl : 0<l := level_pos (union_primes hd' he')
  have hl' : (0:ℝ)<l := by exact_mod_cast hl
  have hu' : (0:ℝ)<U := by exact_mod_cast hU
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hle : (l:ℝ)≤(U:ℝ)^2 := by exact_mod_cast level_union_upper hd he
  letI : NeZero (level halfBase*l) := ⟨mul_ne_zero (by rw [halfBase_level]; decide) hl.ne'⟩
  have hcap : ((level halfBase*l:ℕ):ℝ)≤15*exp H := by
    push_cast; rw [halfBase_level]
    exact mul_le_mul_of_nonneg_left (hle.trans hu) (by norm_num)
  have hmat:=f.concrete_matrix_bound_all hN hf hfa halfBase_primes hd' he' (halfAlpha_pos N)
    hodd hQ (by simpa [halfBase_level] using hunit) hJ hB₁ (ht (level halfBase*l) inferInstance hcap)
  have hlog : log ((level halfBase*l:ℕ):ℝ)≤H+3.402 := by
    have hh:=log_le_log (by exact_mod_cast Nat.mul_pos (level_pos halfBase_primes) hl : 0<((level halfBase*l:ℕ):ℝ)) hcap
    rw [log_mul (by norm_num) (exp_pos H).ne',log_exp] at hh
    have h15:=log_le_log (by norm_num : (0:ℝ)<15) (by norm_num : (15:ℝ)≤2^4)
    rw [log_pow] at h15
    norm_num at h15
    linarith [log_two_lt_d9]
  have hc : 0≤B₁+J*log ((level halfBase*l:ℕ):ℝ) := by have h:=log_natCast_nonneg (level halfBase*l); positivity
  have hp : Moment.price (B₁+J*log ((level halfBase*l:ℕ):ℝ)) J≤Moment.price (B₁+J*(H+3.402)) J := by
    unfold Moment.price
    have h:=mul_le_mul_of_nonneg_left hlog hJ
    gcongr <;> linarith
  have hcost : f.cost l Q≤√(σ+β*exp w/l) := by
    unfold AsymFrame.cost
    exact sqrt_le_sqrt (add_le_add hmass (div_le_div_of_nonneg_right hspacing hl'.le))
  have hφ : (l.totient:ℝ)≤l := by exact_mod_cast Nat.totient_le l
  have hS : 0 ≤ singleWeight d e := by unfold singleWeight colH; exact prod_nonneg fun _ _=>by unfold localH; positivity
  have hb' : 0<b := by rw [←hb]; exact f.kernel.bpos
  have hPrice : 0≤Moment.price (B₁+J*(H+3.402)) J := by unfold Moment.price; positivity
  have hPrice0 : 0≤Moment.price (B₁+J*log ((level halfBase*l:ℕ):ℝ)) J := by unfold Moment.price; positivity
  have hCost0 : 0≤f.cost l Q := sqrt_nonneg _
  refine hmat.trans ?_
  rw [show (2:ℝ)^halfBase.card=4 by rw [halfBase_card]; norm_num,hb]
  change _≤compactError U _ _ _ d e
  have hpre : 4*singleWeight d e*(f.a*b*(l.totient:ℝ)*f.cost l Q* (√(N:ℝ)*Moment.price (B₁+J*log ((level halfBase*l:ℕ):ℝ)) J))/((N:ℝ)/6)≤
      4*singleWeight d e*(f.a*b*(l:ℝ)*√(σ+β*exp w/l)*(√(N:ℝ)*Moment.price (B₁+J*(H+3.402)) J))/((N:ℝ)/6) := by
    have h1:=mul_le_mul_of_nonneg_left hφ (mul_nonneg hfa hb'.le)
    have h2:=mul_le_mul h1 hcost hCost0 (by positivity : 0≤f.a*b*(l:ℝ))
    have h3:=mul_le_mul h2 (mul_le_mul_of_nonneg_left hp (sqrt_nonneg (N:ℝ)))
      (mul_nonneg (sqrt_nonneg _) hPrice0) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity : 0≤4*singleWeight d e)) (by positivity)
  refine hpre.trans ?_
  have hident : (l:ℝ)*√(σ+β*exp w/l)=exp H*√(σ*((l:ℝ)/exp H)^2+(β*exp (w-H))*((l:ℝ)/exp H)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),exp_sub]
    field_simp [hl'.ne',(exp_pos H).ne'] <;> ring
  have hratio : (l:ℝ)/exp H≤(l:ℝ)/(U:ℝ)^2 := div_le_div_of_nonneg_left hl'.le (by positivity) hu
  have hroot : √(σ*((l:ℝ)/exp H)^2+(β*exp (w-H))*((l:ℝ)/exp H))≤
      √(σ*((l:ℝ)/(U:ℝ)^2)^2+(β*exp (w-H))*((l:ℝ)/(U:ℝ)^2)) := by
    apply sqrt_le_sqrt
    gcongr
  have hNroot : exp H/√(N:ℝ)≤exp (H-a/2) := by
    have he : √(N:ℝ)=exp (log N/2) := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
      rw [sq_sqrt hN'.le,pow_two,←exp_add,show log (N:ℝ)/2+log N/2=log N by ring,exp_log hN']
    rw [he,←exp_sub]
    exact exp_le_exp.mpr (by linarith)
  unfold compactError
  rw [show 4*singleWeight d e*(f.a*b*(l:ℝ)*√(σ+β*exp w/l)*(√(N:ℝ)*Moment.price (B₁+J*(H+3.402)) J))/((N:ℝ)/6)=
       24*f.a*b*Moment.price (B₁+J*(H+3.402)) J*singleWeight d e*((l:ℝ)*√(σ+β*exp w/l))/√(N:ℝ) by
    have hs:=sq_sqrt hN'.le
    field_simp [(sqrt_pos.2 hN').ne',hN'.ne']
    rw [hs]
    ring,hident]
  calc
    _=24*f.a*b*Moment.price (B₁+J*(H+3.402)) J*singleWeight d e*(exp H/√(N:ℝ))*
      √(σ*((l:ℝ)/exp H)^2+(β*exp (w-H))*((l:ℝ)/exp H)) := by ring
    _≤(24*f.a*b*Moment.price (B₁+J*(H+3.402)) J*singleWeight d e)*exp (H-a/2)*
      √(σ*((l:ℝ)/(U:ℝ)^2)^2+(β*exp (w-H))*((l:ℝ)/(U:ℝ)^2)) := by
      convert mul_le_mul_of_nonneg_left (mul_le_mul hNroot hroot (sqrt_nonneg _) (exp_pos _).le)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ)≤24 by norm_num) hfa) hb'.le) hPrice) hS) using 1 <;> ring
    _=_ := by ring

end
end Second.Frames





