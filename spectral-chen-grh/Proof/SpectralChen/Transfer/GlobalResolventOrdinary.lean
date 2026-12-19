import SpectralChen.Transfer.GlobalResolventCorrections
import SpectralChen.Transfer.GlobalResolventOpeningCheck
import SpectralChen.Clocks.GlobalLaneSplit

/-! Read the same signed table at the three ordinary moduli.
A prime q uses its own shift. All active squares up to exp Y use
the same final budget index i−j. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (V V_pos S B)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_seven)
open SignedReflection.Packets.FinitePrime
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset SignedStep
open SpectralChen.Lanes (outerList view shift_time)

def Transfer (N : ℕ) (Z t : ℝ) (z : OpeningGroup) (W : Bounds) : Prop :=
  ∀ {q : ℕ}, Covers (data N q (exp Z) 0 (P Z)) 1 t (1/z.K)
      (outerList Z) opening (view z.n 1.0005 (z.initial false)) →
    Cap (data N q (exp Z) 0 (P Z)) 1 1.0005 (P Z ++ seven) →
    Covers (data N q (exp Z) 0 (P Z)) 1 t (1/z.K) [] (P Z ++ seven) W

structure Ordinary (N : ℕ) (Z Y t : ℝ) (i j : ℕ) (z : OpeningGroup) (W : Bounds) : Prop where
  geo : Corrections.Geometry N Z Y
  even : Even N
  grh : GRH
  valid : z.valid = true
  checked : z.certificate = true
  upper : log N ≤ z.H
  half : t ≤ log N / 2
  width : Y ≤ t
  budget : i/(z.K:ℝ) = t
  cutoff : j/(z.K:ℝ) = Y
  transfer : Transfer N Z t z W

namespace Ordinary
variable {N q b i j k : ℕ} {Z Y t X : ℝ} {z : OpeningGroup} {W : Bounds}
    (h : Ordinary N Z Y t i j z W)
include h

theorem grid_pos : 0 < z.K := (OpeningGroup.tables h.checked).pos

theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.geo.hn; omega, by linarith only [h.geo.low],
    exp_le_exp.mpr h.geo.zmax,P_seven_nodup _,fun _ => mem_P_seven h.geo.zmin,
    hq,hu,hb,hv,hc⟩

theorem base_one : Base N 1 1 (exp Z) (P Z) := by
  apply h.base (by decide) (by simp) (by decide)
  · exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  · simp

theorem base_power {u : ℝ} (hq : q ∈ activeBand N (exp Z) u)
    {e : ℕ} (he : 0 < e) : Base N (q^e) q (exp Z) (P Z) := by
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hs⟩ := mem_filter.mp (mem_filter.mp hq').1
  apply h.base (pow_pos hp.pos e) ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
    (dvd_pow_self _ he.ne')
  · exact fun p hpr hd => (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
  · intro p hm
    obtain ⟨hpr,_,hle⟩ := (mem_P_seven h.geo.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)

theorem read (hb : Base N q b (exp Z) (P Z)) (hk : k*(1/(z.K:ℝ)) ≤ t - log q) :
    B .first N (exp Z) * (1-(W k).2) / q.totient ≤ starred N (exp Z) q ∧
    starred N (exp Z) q ≤ B .first N (exp Z) * (1+(W k).1) / q.totient := by
  have hz := h.geo.zmin
  have hmin : 6 ≤ log N * v (P Z ++ seven) := by
    have hd := SpectralChen.Intervals.Rows.Ordered.Grid.v_lower h.grh hz
    have hL := h.geo.low
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [h.geo.zmax,hL]
  have hi := OpeningGroup.prime_initial (key:=0) h.valid h.checked hb h.grh
    h.half h.upper (Lanes.split hz) hmin
  have hc := finite_prime_cap (key:=0) hb.hn hb.positive
    (by linarith only [hb.low]) hb.nodup hb.cover hb.clear hmin
  exact prime_reading h.geo.hn h.even hb.positive hb.nodup hb.cover
    (h.transfer hi hc.cap_bound) hk

theorem index {l : ℕ} (hq : log q ≤ l*(1/(z.K:ℝ))) (hl : l ≤ j) :
    ((i-l:ℕ):ℝ)*(1/(z.K:ℝ)) ≤ t - log q := by
  have hp := h.grid_pos
  have hji : j ≤ i := by
    have hle : j/(z.K:ℝ) ≤ i/(z.K:ℝ) := by rw [h.cutoff,h.budget]; exact h.width
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hle
  rw [Nat.cast_sub (hl.trans hji),sub_mul,←div_eq_mul_one_div,h.budget]
  linarith only [hq]

theorem marked : ∀ q ∈ activeBand N (exp Z) (exp Y),
    starred N (exp Z) q ≤ B .first N (exp Z) * (1+(W (i-Lanes.shift z.K q)).1) / ((q:ℝ)-1) := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1
  have hb : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have hl : Lanes.shift z.K q ≤ j := (Lanes.shift_le h.grid_pos hp.pos).mpr (by rwa [h.cutoff])
  have hh := (h.read hb (h.index (shift_time h.grid_pos q) hl)).2
  rwa [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh

theorem square : ∀ q ∈ activeBand N (exp Z) (exp (Y/2)),
    starred N (exp Z) (q^2) ≤ B .first N (exp Z)*(1+(W (i-j)).1)/(q^2 : ℕ).totient := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1.pos
  have hv : log ((q^2:ℕ):ℝ) ≤ j*(1/(z.K:ℝ)) := by
    rw [←div_eq_mul_one_div,h.cutoff,Nat.cast_pow,log_pow,Nat.cast_ofNat]
    have hh := (log_le_iff_le_exp (by positivity : 0 < (q:ℝ))).mpr hle
    linarith
  exact (h.read (h.base_power hq (by decide : 0 < 2)) (h.index hv le_rfl)).2

theorem unmarked : B .first N (exp Z) * (1-(W i).2-0.0000001) ≤ S .first N (exp Z) 1 := by
  apply h.geo.unmarked
  have hh := (h.read h.base_one (k:=i) (by
    rw [←div_eq_mul_one_div,h.budget]; simp)).1
  simpa using hh

theorem ordinary (hu : 0 ≤ (W (i-j)).1)
    (h1 : (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) ≤ B .first N (exp Z)*X) :
    SpectralChen.Intervals.Rows.debit .first N (exp Z) (exp Y) ≤
      B .first N (exp Z) * (X/2 + (1+(W (i-j)).1)*(2/exp Z) + 0.0002 + 0.0000001) :=
  h.geo.ordinary hu h1 h.square

end Ordinary
end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Ordinary.marked
#print axioms SpectralChen.Resolvent.Finite.Ordinary.unmarked
#print axioms SpectralChen.Resolvent.Finite.Ordinary.ordinary
