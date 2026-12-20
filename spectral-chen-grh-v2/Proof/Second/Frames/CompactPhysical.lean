import Second.Frames.CompactGram
import Second.Frames.CompactInner
import Second.Frames.CompactNormalize

/-! The reflected mass in the true ordered rectangle at the compact
cutoff, after the Gram norm and the positive column trace are combined. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SpectralChen.Intervals.Rows
open SignedReflection.Targets

theorem compact_gram_uniform (f : AsymFrame) {N U : ℕ} (hU : 16000000≤U)
    (hf : f.nonnegative) {M A σ β : ℝ} (hA : 0≤A) (hσ : 0≤σ) (hβ : 0≤β)
    (hM : (∑ i∈f.sample,f.density N i)/((N:ℝ)/6)≤M)
    (hentry : ∀ d∈labels 15 N U,∀ e∈labels 15 N U,
      |f.jointGram N halfBase d e-(if d=e then f.principalOrdered N d else 0)|≤compactError U A σ β d e)
    (v : Finset ℕ→ℝ) :
    energy f.sample (f.maskedWeight N 15 (baseAlpha halfBase N))
      (synth (labels 15 N U) (fun d i=>column N d (prod i)) v)≤
      (M+A*√(σ*0.17^2+β*compactHS U))*(∑ d∈labels 15 N U,(v d)^2) := by
  let J:=labels 15 N U
  have hδ : 0≤A*√(σ*0.17^2+β*compactHS U) := by positivity
  refine hilbertSchmidt_gram f.sample J (f.maskedWeight N 15 (baseAlpha halfBase N))
    (fun d i=>column N d (prod i)) (compactError U A σ β) (f.principalOrdered N) M _
    (fun d e _ _=>compactError_nonneg U hA d e)
    (fun d _=>f.principalOrdered_le N d hf hM) ?_ hδ ?_ v
  · intro d e hd he
    have h := hentry d hd e he
    simpa only [AsymFrame.jointGram, halfBase_level] using h
  · refine compactError_sum hU hA hσ hβ
      (fun g hg=>innerMassPow_compact_two (by decide) (by decide) (by omega) hg)
      (fun g hg=>innerMassPow_compact_one (by decide) (by decide) (by omega) hg) ?_
    intro g hg
    have he := innerMass_euler hg (by omega : 0<U)
    change innerMassPow 1 15 N U g≤1.14
    have hh : innerMassPow 1 15 N U g=innerMass 15 N U g := by simp [innerMassPow,innerMass]
    rw [hh]
    exact he.trans (eulerWeight_total_compact (by decide) (by decide) (by omega))

theorem compact_reflected_mass (f : AsymFrame) {N U : ℕ} (hN : 0<N) (heven : 2∣N)
    {Z : ℝ} (hZ : 0<Z) (hz : 19000≤exp Z) (hb : log N≤12*Z)
    (hU : 16000000≤U) (hUz : exp Z≤U) (hv : 0.738/Z≤V 1 (exp Z))
    (hf : f.nonnegative) (hpr : f.primes)
    {M A σ β : ℝ} (hMpos : 0<M) (hA : 0≤A) (hσ : 0≤σ) (hβ : 0≤β)
    (hM : (∑ i∈f.sample,f.density N i)/((N:ℝ)/6)≤M)
    (hq : ∀ q∈f.short,exp Z<(q:ℝ)) (hr : ∀ r∈f.long₁,exp Z<(r:ℝ)) (hs : ∀ r∈f.long₂,exp Z<(r:ℝ))
    (hentry : ∀ d∈labels 15 N U,∀ e∈labels 15 N U,
      |f.jointGram N halfBase d e-(if d=e then f.principalOrdered N d else 0)|≤compactError U A σ β d e) :
    f.largeMass N U / (((N:ℝ)/6)*V N (exp Z))≤
      ((1.322/0.738)*Z/(log U+2.03))*
        ((M+A*√(σ*0.17^2+β*compactHS U))/(1-3/(exp Z-1))^2) := by
  let z:=exp Z
  let α:=baseAlpha halfBase N
  let G:=columnMass (labels 15 N U) colH
  let D:=M+A*√(σ*0.17^2+β*compactHS U)
  let ε:=3/(z-1)
  have hG : 0<G := columnMass_pos 15 N (by omega)
  have hV:=V_pos N z
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hD : 0<D := lt_of_lt_of_le hMpos (le_add_of_nonneg_right (by positivity))
  have hε : ε<1 := by unfold ε; exact (div_lt_one (by linarith : 0<z-1)).mpr (by linarith)
  have hε' : 0<1-ε := sub_pos.2 hε
  have hm:=f.largeMass_uniform hN (by decide : 0<(15:ℕ)) (by omega : 15≤U) hf (halfAlpha_pos N) hD hε
    (fun i hi=>f.loss_three_columns hpr (by linarith : 2≤z) hq hr hs i hi)
    (compact_gram_uniform f hU hf hA hσ hβ hM hentry)
  have hratio:=compact_trace_ratio hN heven hZ hz hb hU hUz hv
  change _≤(1.322/0.738*Z/(log U+2.03))*(D/(1-ε)^2)
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans ?_
  calc
    _ = (α/(V N z*G))*(D/(1-ε)^2) := by
      change α*((N:ℝ)/6)*(D/(G*(1-ε)^2))/(((N:ℝ)/6)*V N z)=_
      field_simp [hV.ne',hG.ne',hN'.ne',hε'.ne']
    _ ≤ _ := by gcongr

end
end Second.Frames
