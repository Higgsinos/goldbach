import Second.Flow.CompactAssembly
import Second.Early.Cell

namespace Second.Flow.Compact

open Finset Real
open Second.Rows Second.Rows.ActualDensity
open scoped Classical
noncomputable section

def shortPhysicalCell (N : ℕ) (Z M Y b : ℝ) (hN : 0 < N) (hb0 : 14 ≤ b)
    (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y) (hb : log N < b)
    (hcut : b ≤ Z+3*Y) (hcut₂ : b ≤ 2*M+2*Y) (hdim : b ≤ 19*Z) : Cell N where
  Z := Z
  M := M
  Y := Y
  b := b
  θ := shortTheta (Second.Early.normalizer N Z) N b
  h := 16384
  Bstar := Second.Early.normalizer N Z
  positiveNorm := Second.Early.normalizer_pos hN Z
  theta_nonneg := (shortTheta_range hN hb0 (Second.Early.normalizer_pos hN Z) (Second.Early.normalizer_le N Z)).1.le
  theta_max := (shortTheta_range hN hb0 (Second.Early.normalizer_pos hN Z) (Second.Early.normalizer_le N Z)).2.trans (by norm_num)
  Z_nonneg := hZ
  Z_le_M := hZM
  M_le_Y := hMY
  log_le_b := hb.le
  cut₁ := hcut
  cut₂ := hcut₂
  dim_bound := hdim
  height_bound := by norm_num
  mode := residueRows N Z M Y _
    (shortTheta_range hN hb0 (Second.Early.normalizer_pos hN Z) (Second.Early.normalizer_le N Z)).1.le
    (shortTheta_range hN hb0 (Second.Early.normalizer_pos hN Z) (Second.Early.normalizer_le N Z)).2
    (activeBand N Z M) (activeBand N M Y) Subset.rfl Subset.rfl (by
      intro t ht
      have hd := factor_dim_all (d:=18) (mem_sample.mp ht).1 hZ hZM hMY
        (hb.trans_le (by norm_num; exact hdim))
      omega)

lemma shortPhysical_C {N : ℕ} (Z M Y b : ℝ) (hN : 0 < N) (hb0 : 14 ≤ b)
    (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y) (hb : log N < b)
    (hcut : b ≤ Z+3*Y) (hcut₂ : b ≤ 2*M+2*Y) (hdim : b ≤ 19*Z)
    (t : ℕ) (ht : t∈sample N) :
    0 ≤ (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).Cmass t ∧
      (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).Cmass t ≤ 81 := by
  let c := shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim
  have he : c.Cmass t = crossSignal (activeBand N Z M) (N-t) := by
    unfold c shortPhysicalCell Cell.Cmass
    exact residueRows_C _ _ _ _ Subset.rfl Subset.rfl _ ht
  rw [he]
  unfold crossSignal
  have hsub := window_factor_subset ht (P:=activeBand N Z M) Subset.rfl
  have h := factor_dim_all (d:=18) (mem_sample.mp ht).1 hZ hZM hMY
    (hb.trans_le (by norm_num; exact hdim))
  have hc := card_le_card hsub
  have hc' : ((activeBand N Z M).filter fun q => q∣N-t).card ≤ 18 := by unfold ellC at h; omega
  exact ⟨by unfold crossMass; positivity,(crossMass_bound _ hc').trans (by norm_num)⟩

lemma shortPhysical_B {N : ℕ} (Z M Y b : ℝ) (hN : 0 < N) (hb0 : 14 ≤ b)
    (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y) (hb : log N < b)
    (hcut : b ≤ Z+3*Y) (hcut₂ : b ≤ 2*M+2*Y) (hdim : b ≤ 19*Z)
    (t : ℕ) :
    0 ≤ (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).Bmass t ∧
      (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).Bmass t ≤ 81 := by
  let c := shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim
  exact ⟨(c.mode t).massB_nonneg,(c.mode t).massB_bound⟩

/-- Enlarge the two one-mark prices to the total positive book. The
physical C and B bands in this cell retain their original cutoff. -/
lemma shortPhysical_book {N : ℕ} (c : Cell N) {A Q : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hY : (∑ q∈activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤ A)
    (hM : (∑ q∈activeBand N c.Z c.M,c.starNormProgression c.VV q) ≤ A)
    (hSq : (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ Q) :
    c.starAverage (fun t=>c.J t*c.VV t) ≤ (1+2*c.θ)*(A/2+Q) := by
  simp_rw [c.Jraw_cell]
  rw [c.star_diagonal_mark_prices]
  have hminus := (parameter_bounds c.theta_nonneg c.theta_max).2.1
  have h1 := mul_le_mul_of_nonneg_left hY hminus
  have h2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*c.θ by linarith [c.theta_nonneg])
  have h3 := mul_nonneg c.theta_nonneg hQ
  unfold cMinus at *
  linarith only [h1,h2,h3,hSq]

theorem shortPhysical_positive {N : ℕ} (Z M Y b : ℝ) (hN : 0 < N) (hb0 : 14 ≤ b)
    (hZ : 0 ≤ Z) (hZM : Z ≤ M) (hMY : M ≤ Y) (hb : log N < b)
    (hcut : b ≤ Z+3*Y) (hcut₂ : b ≤ 2*M+2*Y) (hdim : b ≤ 19*Z) (hdim' : log N < 13*Z)
    (h53 : log 53 ≤ Z)
    {fLoss book f3 restore : ℝ} (hf0 : 0 ≤ fLoss) (hj0 : 0 ≤ book) (hF0 : 0 ≤ f3) (hR0 : 0 ≤ restore)
    (hf : 1-fLoss ≤ (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).starAverage
      (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).FF)
    (hj : (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).starAverage
        (fun t => (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).J t *
            (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).VV t) ≤ (1+2*(shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).θ)*book)
    (hf3 : (shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).F₃ ≤ f3)
    (hrestore : 13*(shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim).restoringCost ≤ restore)
    (hgap : fLoss+book+f3+restore < 1-0.00230) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  let c := shortPhysicalCell N Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim
  have ht := c.theta_nonneg
  have ht' : c.θ ≤ 1/15000 := (shortTheta_range hN hb0 (Second.Early.normalizer_pos hN Z) (Second.Early.normalizer_le N Z)).2
  have hd := c.diagonal_restore (d:=12) hN h53 (by norm_num; exact hdim')
  norm_num at hd
  have hF3' := mul_le_mul_of_nonneg_left hf3 (show 0 ≤ 1+2*c.θ by positivity)
  have hsum : book+f3 ≤ 1 := by linarith
  have hθmul := mul_le_mul ht' hsum (add_nonneg hj0 hF0) (by norm_num : 0 ≤ (1/15000:ℝ))
  change 13*c.restoringCost ≤ restore at hrestore
  change 1-fLoss ≤ c.starAverage c.FF at hf
  change c.starAverage (fun t=>c.J t*c.VV t) ≤ (1+2*c.θ)*book at hj
  change c.F₃ ≤ f3 at hf3
  apply c.short_positive_count hN (by change 0 < b; linarith) rfl
    (shortPhysical_C Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim)
    (fun t _=>shortPhysical_B Z M Y b hN hb0 hZ hZM hMY hb hcut hcut₂ hdim t)
  linarith only [hd,hF3',hsum,hθmul,hrestore,hf,hj,hf3,hgap]

end
end Second.Flow.Compact
