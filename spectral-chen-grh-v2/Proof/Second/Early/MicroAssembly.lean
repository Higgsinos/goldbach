import Second.Early.MicroSquares
import Second.Early.MicroBudget

/-! Assemble the fine genuine square bins and the terminal odd-prime
price. The signed square coefficient is charged only after its upper
price is made nonnegative. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow SpectralChen.Lanes
open SignedReflection.Targets
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem actual_square03_bound (G : GRH) {N : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    (hcheck : ((config03Literal g.H true).packedProfile (ticks03.take g.count)).1=true)
    (hc : ∀ l ∈ Ioc (4*row.Z) (min (4*row.Y) 832),checkCore03 l=true)
    {U : ℝ} (hU : (log N/4)/(vacant (r ((row.Z:ℝ)/16)) ∅) ≤ U) :
    let c := actualCell03 N g row hg hr hN hl hu
    let cfg := config03Literal g.H true
    let ts := ticks03.take g.count
    let k := row.lo*2/25
    let i := 4*row.Z
    let J := min (4*row.Y) 832
    let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
    let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
    (∑ q ∈ activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤
      (1+eps)*(∑ l ∈ Ioc i J,((bins03[l]?.getD (0,0)).2:ℝ)/S*squareOffer03 W U k l)/2+
      U*(1/(2*(exp ((J:ℝ)/64)-2)))+
      (3/2)*(Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar) := by
  dsimp only
  let c := actualCell03 N g row hg hr hN hl hu
  let cfg := config03Literal g.H true
  let ts := ticks03.take g.count
  let k := row.lo*2/25
  let i := 4*row.Z
  let J := min (4*row.Y) 832
  let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
  let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  let A := fun q : ℕ => 1-factorCost c.θ c.M c.Y q
  let endCost := 2*(log N/4)/c.Bstar
  have hA (q : ℕ) : 0 ≤ A q ∧ A q ≤ 1 := by
    obtain ⟨hh,hh'⟩ := factorCost_bounds c.theta_nonneg c.theta_max q
    unfold A
    constructor <;> linarith
  have hV : 0 < vacant (r c.Z) ∅ := (by norm_num : (0:ℝ)<0.16).trans_le (vacant03 (geometry03 hg hr).2.2.2.2.2.2.2.2.2.2)
  have hU' : 0 ≤ U := (by positivity : 0 ≤ (log N/4)/(vacant (r c.Z) ∅)).trans hU
  have hE : 0 ≤ eps := by unfold eps eh; positivity
  have hEnd : 0 ≤ endCost := by unfold endCost; positivity [c.positiveNorm]
  have hW : ∀ l,0 ≤ W l := fun l => zero_le_one.trans (packedMajor_one (cfg.packedProfile ts).2 (cfg.H+1) k l)
  let F := (activePrimes N c.Z).filter (fun q => q^2 ≤ N)
  let P := F.filter (fun q => shift 64 q ≤ J)
  let T := F.filter (fun q => ¬ shift 64 q ≤ J)
  have hsum : (∑ q ∈ activePrimes N c.Z,A q*c.starNormProgression c.VV (q^2)) =
      ∑ q ∈ F,A q*c.starNormProgression c.VV (q^2) := by
    unfold F
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hq' : q^2 ≤ N
    · simp [hq']
    · have h := star_square_outside (Z:=c.Z) (lt_of_not_ge hq') c.VV
      simp [hq',Cell.starNormProgression,h]
  have hcomponents (q : ℕ) (hq : q ∈ F) : q.Prime ∧ c.Z < log q ∧ q^2 ≤ N := by
    obtain ⟨hq,hsq⟩ := mem_filter.mp hq
    obtain ⟨_,hp,_,hZ⟩ := mem_filter.mp hq
    exact ⟨hp,hZ,hsq⟩
  have hgeom := geometry03 hg hr
  obtain ⟨_,_,_,_,hZY,_,_,_,_,hZlo,hZhi⟩ := hgeom
  have hi : 160 ≤ i := by unfold i; omega
  have hJ : i ≤ J := by unfold i J; omega
  have hJ' : J ≤ 832 := min_le_right _ _
  have hJY : J ≤ 4*row.Y := min_le_left _ _
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ shift 64 q ∈ Ioc i J := by
    obtain ⟨hq,hj⟩ := mem_filter.mp hq
    obtain ⟨hp,hz,_⟩ := hcomponents q hq
    have hqpos : (0:ℝ)<q := by exact_mod_cast hp.pos
    refine ⟨hp,mem_Ioc.mpr ⟨?_,hj⟩⟩
    rw [←not_le,shift_le (by decide) hp.pos]
    apply not_le.mpr
    apply (lt_log_iff_exp_lt hqpos).mp
    change (row.Z:ℝ)/16 < log q at hz
    unfold i
    push_cast
    linarith
  have hPbound (q : ℕ) (hq : q ∈ P) :
      A q*c.starNormProgression c.VV (q^2) ≤
        ((1+eps)*squareOffer03 W U k (shift 64 q)/((q:ℝ)*((q:ℝ)-1)))/2+endCost/2 := by
    obtain ⟨hqf,hqj⟩ := mem_filter.mp hq
    have hqa := (mem_filter.mp hqf).1
    have hpr := (hP q hq).1
    have hq1 : (1:ℝ)<q := by exact_mod_cast hpr.one_lt
    have hz' := (hcomponents q hqf).2.1
    have hqY : log q ≤ c.Y := by
      have hh := (shift_le (by decide) hpr.pos).mp (hqj.trans hJY)
      have hh' := (log_le_iff_le_exp (by exact_mod_cast hpr.pos : (0:ℝ)<q)).mpr hh
      change log q ≤ (row.Y:ℝ)/16
      push_cast at hh'
      linarith
    have hAhalf : A q ≤ 1/2 := by
      have hM : c.M=c.Y := rfl
      unfold A factorCost
      rw [hM,ite_eq_left hqY]
      unfold cPlus
      linarith [c.theta_nonneg]
    have hcap := micro_cell_square_point G hg hr hN he hl hu hcheck hqa hU
    let R := (1+eps)*squareOffer03 W U k (shift 64 q)/((q:ℝ)*((q:ℝ)-1))
    have hcap' : c.starNormProgression c.VV (q^2) ≤ R+endCost := hcap
    have hR : 0 ≤ R := by unfold R; positivity [squareOffer03_nonneg hU' hW k (shift 64 q)]
    have hh := (mul_le_mul_of_nonneg_left hcap' (hA q).1).trans
      (mul_le_mul_of_nonneg_right hAhalf (add_nonneg hR hEnd))
    linarith only [hh,hEnd]
  have hPcard : (P.card:ℝ) ≤ Nat.sqrt N := by
    have hsub : P ⊆ Icc 1 (Nat.sqrt N) := by
      intro q hq
      obtain ⟨hp,_,hsq⟩ := hcomponents q (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨hp.pos,Nat.le_sqrt'.mpr hsq⟩
    have hh := card_le_card hsub
    rw [Nat.card_Icc] at hh
    simp at hh
    exact_mod_cast hh
  have hcore := core03_weighted_square P hi hJ' hP (squareOffer03 W U k)
    (squareOffer03_nonneg hU' hW k) hc
  have hPsum : (∑ q ∈ P,A q*c.starNormProgression c.VV (q^2)) ≤
      (1+eps)*(∑ l ∈ Ioc i J,((bins03[l]?.getD (0,0)).2:ℝ)/S*squareOffer03 W U k l)/2+
      (Nat.sqrt N:ℝ)*(endCost/2) := by
    have h := sum_le_sum hPbound
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,mul_div_assoc,←mul_sum] at h
    have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcore (by norm_num : (0:ℝ)≤2))
      (show 0 ≤ 1+eps by linarith)
    have h₂ := mul_le_mul_of_nonneg_right hPcard (show 0≤endCost/2 by positivity)
    nlinarith only [h,h₁,h₂]
  have hZ : log 3 ≤ c.Z := by
    change log 3 ≤ (row.Z:ℝ)/16
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    have hh : (40:ℝ) ≤ row.Z := by exact_mod_cast hZlo
    linarith
  have hJpos : (2:ℝ)<exp ((J:ℝ)/64) := by
    have hh : (160:ℝ) ≤ J := by exact_mod_cast hi.trans hJ
    linarith only [hh,add_one_le_exp ((J:ℝ)/64)]
  have hT (q : ℕ) (hq : q ∈ T) : q.Prime ∧ c.Z < log q ∧ exp ((J:ℝ)/64) ≤ (q:ℝ) := by
    obtain ⟨hq,hqj⟩ := mem_filter.mp hq
    obtain ⟨hp,hZ,_⟩ := hcomponents q hq
    exact ⟨hp,hZ,(lt_of_not_ge (fun h => hqj ((shift_le (by decide) hp.pos).mpr h))).le⟩
  have ht := c.weighted_square_tail_cap he hN hZ hJpos rfl A hA T hT
  have hTsum := ht.trans (add_le_add (mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ 1/(2*(exp ((J:ℝ)/64)-2)))) le_rfl)
  change (∑ q ∈ activePrimes N c.Z,A q*c.starNormProgression c.VV (q^2)) ≤ _
  rw [hsum,←sum_filter_add_sum_filter_not F (fun q => shift 64 q ≤ J)]
  change (∑ q ∈ P,A q*c.starNormProgression c.VV (q^2))+(∑ q ∈ T,A q*c.starNormProgression c.VV (q^2)) ≤ _
  change (∑ q ∈ T,A q*c.starNormProgression c.VV (q^2)) ≤ U*(1/(2*(exp ((J:ℝ)/64)-2)))+(Nat.sqrt N:ℝ)*endCost at hTsum
  linarith only [hPsum,hTsum]

end Second.Early
