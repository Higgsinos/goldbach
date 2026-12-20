import Second.Early.FortyBudget
import Second.Early.FortyCredit

/-! A single final scalar comparison for the actual forty-two through
fifty-six spectral cells. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow SpectralChen.Lanes
open SignedReflection.Targets
open scoped Classical

set_option maxRecDepth 32768

theorem forty_cell_positive_credited (G : GRH) {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128)
    (hmark : ((config45Literal g.H true).packedProfile (ticks45.take g.count)).1=true)
    (hplain : ((config45Literal g.H false).packedProfile (ticks45.take g.count)).1=true)
    (href : let c := actualCell45 N g row hg hr hN hl hu
      c.F₃ ≤ (row.reflection:ℝ)/10^12+0.0025+inactiveMark N c.Z c.Y/2)
    (hcost : let cfg := config45Literal g.H true
      let ts := ticks45.take g.count
      let X := (cfg.packedProfile ts).2.envelope (cfg.H+1) false
      let J := min 416 (row.lo/16)
      priceAt (config45Literal g.H false) ts true (row.lo/8)+
        units (Short.markedCost row.lastPrime X (row.lo/8) (row.Y/4))/2+
        units (Short.squaredCost row.lastPrime X (row.lo/8) J)+
        15*(row.hi:ℝ)*row.tail/(100*128*row.v)+(row.reflection:ℝ)/10^12+0.0025+0.00004 < 1-0.00230) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  let c := actualCell45 N g row hg hr hN hl hu
  let cfg := config45Literal g.H true
  let ts := ticks45.take g.count
  let X := (cfg.packedProfile ts).2.envelope (cfg.H+1) false
  let J := min 416 (row.lo/16)
  let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  let D := priceAt (config45Literal g.H false) ts true (row.lo/8)
  let A := units (Short.markedCost row.lastPrime X (row.lo/8) (row.Y/4))/2
  let Q := units (Short.squaredCost row.lastPrime X (row.lo/8) J)
  let T := 15*(row.hi:ℝ)*row.tail/(100*128*row.v)
  let F := (row.reflection:ℝ)/10^12+0.0025
  let E := (Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar)
  let restore := ((baseCount N:ℝ)+55+19*(if exp c.Z≤53 then 0 else exp c.Z))*(log N/4)/c.Bstar
  have hA : 0 ≤ A := by unfold A units; positivity
  have hQ : 0 ≤ Q := by unfold Q units; positivity
  have hD : 0 ≤ D := by unfold D priceAt; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hE : 0 ≤ E := by unfold E; positivity [c.positiveNorm]
  have hrestore : 0 ≤ restore := by
    unfold restore
    have h : 0≤(if exp c.Z≤53 then 0 else exp c.Z) := by split <;> positivity
    positivity [c.positiveNorm]
  have hcost' : D+A+Q+T+F+0.00004 < 1-0.00230 := by
    change D+A+Q+T+(row.reflection:ℝ)/10^12+0.0025+0.00004 < 1-0.00230 at hcost
    unfold F
    linarith only [hcost]
  have hbound : A+Q ≤ 1 := by linarith
  obtain ⟨hz,hy,hb,hcut,hsize,hlog,hlog',_,_,_⟩ := forty_parameters hg hr hl hu
  have hv := forty_vacant hg hr
  have hv' : (0.15:ℝ) ≤ vacant (r c.Z) ∅ := hv
  have heps : 0 ≤ eps := by unfold eps eh; positivity
  have heps' : eps ≤ 1/10^12 := by
    unfold eps
    have h₀ : 0 < vacant (r c.Z) ∅ := by linarith
    apply (div_le_iff₀ h₀).mpr
    norm_num [eh]
    linarith only [hlog',hv']
  have hsmall := mul_le_mul heps' hbound (by linarith) (by norm_num : (0:ℝ)≤1/10^12)
  let book := (1+eps)*(A+Q)+T+E
  have hbook : 0 ≤ book := by unfold book; positivity
  have hbnd := actual_diagonal45_credited G hg hr hN he hl hu hmark
  have ht := forty_tail_price hg hr hl hu
  change (log N/4)/(vacant (r c.Z) ∅)*(1/(2*(exp ((J:ℝ)/32)-2))) ≤ T at ht
  have htheta := c.theta_nonneg
  have hpart : 0 ≤ (1+eps)*Q+T+E := by positivity
  have hpart' := mul_nonneg (show 0 ≤ 2*c.θ by positivity) hpart
  have hdiag : c.starAverage (fun t => c.J t*c.VV t)+cPlus c.θ*inactiveMark N c.Z c.Y ≤ (1+2*c.θ)*book := by
    unfold book
    change c.starAverage (fun t => c.J t*c.VV t)+cPlus c.θ*inactiveMark N c.Z c.Y ≤
      (1+2*c.θ)*((1+eps)*(A+Q)+T+E)
    change c.starAverage (fun t => c.J t*c.VV t)+cPlus c.θ*inactiveMark N c.Z c.Y ≤
      cPlus c.θ*(1+eps)*units (Short.markedCost row.lastPrime X (row.lo/8) (row.Y/4))+(1+eps)*Q+
        (log N/4)/(vacant (r c.Z) ∅)*(1/(2*(exp ((J:ℝ)/32)-2)))+E at hbnd
    have heq : units (Short.markedCost row.lastPrime X (row.lo/8) (row.Y/4))=2*A := by unfold A; ring
    rw [heq] at hbnd
    unfold cPlus at hbnd ⊢
    nlinarith only [hbnd,ht,hpart']
  have hrest := forty_restoration_end hg hr hN hl hu
  change restore+E ≤ 0.000036 at hrest
  have hgap : D+16/1000000000000+book+F+restore < 1-0.00230 := by
    unfold book
    nlinarith only [hcost',hrest,hsmall]
  have hp := forty_plain_cell_lower G hg hr hN he hl hu hplain
  have hf : 1-(D+16/1000000000000) ≤ c.starAverage c.FF := by
    change 1-16/1000000000000-D ≤ c.starAverage c.FF at hp
    linarith only [hp]
  have href' : c.F₃ ≤ F+inactiveMark N c.Z c.Y/2 := href
  have hrf := mul_le_mul_of_nonneg_left href' (show 0 ≤ 1+2*c.θ by positivity)
  have hcombined : c.starAverage (fun t => c.J t*c.VV t)+(1+2*c.θ)*c.F₃ ≤ (1+2*c.θ)*(book+F) := by
    unfold cPlus at hdiag
    nlinarith only [hdiag,hrf]
  exact shortCell_positive_of_combined_prices hN hb hz hy hu hcut hsize _ _ _
    (by positivity [hD]) (add_nonneg hbook hF) hrestore hf hcombined le_rfl (by linarith only [hgap])

end Second.Early
