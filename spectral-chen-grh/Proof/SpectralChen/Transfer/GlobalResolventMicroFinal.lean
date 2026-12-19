import SpectralChen.Transfer.GlobalResolventMicroReady
import SpectralChen.Transfer.GlobalResolventMicroWindow

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real SignedReflection.Targets
open Lanes (spos view)
open SpectralChen.Intervals.Rows (B V tripleWeight)
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
variable {p : Row} {m N k : ℕ} {c : Ordered.Cell}

set_option maxHeartbeats 1800000 in
theorem triple_bound (g : GRH) (hp : p ∈ Ordered.Micro.current)
    (hc : Ordered.Micro.Matches c p) (hn : 4 ≤ N)
    (ha : (p.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (p.hi:ℝ)/400)
    (hm : Lanes.S ≤ 8*m)
    (hmass : c.L N (fun _ => 1) ≤ (N:ℝ)/6 * ((m:ℝ)/Lanes.S))
    (hr : coeffCheck p = true) (h : (reflected p m).check = true)
    (hk : k*(1/(64:ℝ)) ≤ (p.lo:ℝ)/800) :
    let T := reflected p m
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      1/10^8 + (m/(Lanes.S:ℝ))*(1+(view T.n 1.015 T.initial k).1) := by
  let T := reflected p m
  let P := T.primes
  let C := V N c.z / v P
  obtain ⟨hlo,hhi,hstep,hz,hz',hy,hmul,hcut⟩ := margins_ok hp
  have ⟨hh,hb',hy',hz''⟩ := hc
  have hL : 29 ≤ log N := by
    have : (11600:ℝ) ≤ p.lo := by exact_mod_cast hlo
    linarith only [ha,this]
  have hU : c.b ≤ 43 := by
    have : (p.hi:ℝ) ≤ 17200 := by exact_mod_cast hhi
    linarith only [hb',this]
  have hshort : c.b ≤ 1.05 * log N := by
    have : 20*(p.hi:ℝ) ≤ 21*p.lo := by exact_mod_cast hstep
    linarith only [ha,hb',this]
  have hwidth : c.Z ≤ c.Y-c.h := by
    have : (p.iz:ℝ)+1 ≤ p.iy := by exact_mod_cast hy
    linarith only [hy',hz'',hh,this]
  have ht : (p.lo:ℝ)/800 ≤ log N/2 := by linarith only [ha]
  have hg : (gap p:ℝ)/800 ≤ p.lo/800-c.b+2*c.Y := by
    simp only [coeffCheck,decide_eq_true_eq] at hr
    have he := hr.1
    rw [gap,Nat.cast_sub he,hb',hy']
    push_cast
    linarith only
  have hm' : 0 < m := by have := spos; omega
  have hl : 0.125 ≤ (m:ℝ)/Lanes.S := by
    have hu : (Lanes.S:ℝ) ≤ 8*m := by exact_mod_cast hm
    rw [le_div_iff₀ scale_pos]
    linarith
  have hseg := segment_ok hz hz'
  rw [←hz''] at hseg
  obtain ⟨h12,h240,hd,hpr,hv⟩ := hseg
  have hd' : P.Nodup := hd
  have hcover : ∀ p, p ∈ P ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z := hpr
  have ho := fun q hq => ((hcover q).mp hq).2.1
  have hv' : 3 ≤ 21*v P := hv
  have h3 : 3 ≤ c.z := by change 3 ≤ exp c.Z; linarith
  have hp' := prob_range (N:=N) hd' ho
  have hprob : prob N P = V N c.z := by
    simpa [primeReference,prob] using reference_value (N:=N) (q:=1) hd' hcover
  have hV : 1/7 ≤ V N c.z := by linarith only [hprob,hv',hp'.1]
  have hC : 1 ≤ C := (one_le_div hp'.2.2).mpr (hp'.1.trans_eq hprob)
  have heven : 3 ∣ N → 2 ≤ C := by
    intro hN
    apply (le_div_iff₀ hp'.2.2).mpr
    exact (prob_scale hd' ho ((hcover _).mpr ⟨Nat.prime_three,le_rfl,by simpa using h3⟩)
      hN).trans_eq hprob
  have hi : Input c N P C (m/(Lanes.S:ℝ)) := by
    refine ⟨by omega,by linarith only [hL],hshort,hl,by linarith only [h3],hwidth,
      hd',fun q hq => ⟨((hcover q).mp hq).1,ho q hq⟩,?_,hC,hmass.trans_eq (mul_comm _ _),?_⟩
    · linarith only [hv',mul_le_mul_of_nonneg_right hL hp'.2.2.le]
    · intro a hmem _
      rw [prob_match hd' hcover (c.sample_unit (by linarith only [h3]) hwidth hmem).2,
        hprob,show C*v P = V N c.z by exact div_mul_cancel₀ _ hp'.2.2.ne']
  have hbound : ∀ q ∈ P, (q:ℝ) ≤ c.z := fun q hq => ((hcover q).mp hq).2.2
  have hdata : Prices (price p) c N P C := by
    obtain ⟨hs,hw⟩ := Ordered.Micro.T9 g hp hc N
    exact ⟨price_nn p,by linarith only [hL],hb'.le,hbound,hs,Ordered.Micro.T5' g hp hc,
      hw,h3,heven⟩
  have hcut' : 33 ≤ log N ∨ c.z ≤ 53 := by
    rcases hcut with hcut|hcut
    · have hu : (13200:ℝ) ≤ p.lo := by exact_mod_cast hcut
      exact Or.inl (by linarith only [hu,ha])
    right
    have hZ : c.Z ≤ (62:ℝ)/16 := by
      have : (p.iz:ℝ) ≤ 62 := by exact_mod_cast hcut
      linarith only [this,hz'']
    apply (exp_le_exp.mpr hZ).trans
    have hel : exp (62/16) ≤ (53:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 53)
      rw [←exp_nat_mul,show (↑(16:ℕ):ℝ)*(62/16) = ↑(62:ℕ)*1 by norm_num,exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le) _).trans (by norm_num)
    exact hel
  have hready := full_ready (key:=0) h hmul hr hm' ht (hb.trans_eq hb'.symm) hg hi hdata
  exact hi.root_value hn (hb.trans_eq hb'.symm) hU h240 hcut' hbound hV
    (hi.reflected_reading hready.covers hk)

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.triple_bound
