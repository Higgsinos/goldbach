import SpectralChen.Prime.GlobalMiddleGeometry
import SpectralChen.Transfer.GlobalResolventMiddleRebate

/-! Read the same signed table at the three ordinary moduli.
A prime q uses its own shift. All active squares up to exp Y use
the same final budget index i−j. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows (V V_pos S B)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_base)
open SignedReflection.Packets.FinitePrime
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset SignedStep
open SpectralChen.Lanes (outerList view shift_time)


def Reads (N : ℕ) (Z t : ℝ) (K : ℕ) (W : Bounds) : Prop :=
  ∀ {q b : ℕ}, Base N q b (exp Z) (P Z) →
    Covers (data N q (exp Z) 0 (P Z)) 1 t (1/K) [] (P Z ++ seven) W

structure Reading (N : ℕ) (Z Y t : ℝ) (i j K : ℕ) (W : Bounds) : Prop where
  geo : Shape N Z Y
  even : Even N
  grid_pos : 0 < K
  width : Y ≤ t
  budget : i/(K:ℝ) = t
  cutoff : j/(K:ℝ) = Y
  reads : Reads N Z t K W

theorem middle_reads {N u d : ℕ} {Z Y t : ℝ} {z : OpeningGroup}
    (geo : Shape N Z Y) (G : GRH) (hv : valid z = true) (hi : certificate z = true)
    (hK : z.K ∣ 32) (ht : t ≤ log N / 2) (h : log N ≤ z.H)
    (he : Z = (u:ℝ)/z.K) (ha : accept z false d u = true)
    (hp : Lanes.pays (SpectralChen.Intervals.Rows.Ordered.Grid.extra z.K u) = true) :
    Reads N Z t z.K (result z false d u) := by
  intro q b hb
  have hin := prime_initial (key:=0) hv hi hb G ht h (Lanes.split_base geo.zmin) geo.mass
  have hc := finite_prime_cap (key:=0) hb.hn hb.positive
    (by linarith only [hb.low]) hb.nodup hb.cover hb.clear geo.mass
  exact transfer G hv hi hK geo.zmin he (by linarith only [ht,h])
    ha le_rfl hp (by norm_num) hin hc.cap_bound

namespace Reading
variable {N q b i j k K : ℕ} {Z Y t X : ℝ} {W : Bounds}
    (h : Reading N Z Y t i j K W)
include h

theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.geo.hn; omega, by linarith only [h.geo.low],
    exp_le_exp.mpr h.geo.zmax,P_seven_nodup _,fun _ => mem_P_base h.geo.zmin,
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
    obtain ⟨hpr,_,hle⟩ := (mem_P_base h.geo.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)

theorem read (hb : Base N q b (exp Z) (P Z)) (hk : k*(1/(K:ℝ)) ≤ t - log q) :
    B .first N (exp Z) * (1-(W k).2) / q.totient ≤ starred N (exp Z) q ∧
    starred N (exp Z) q ≤ B .first N (exp Z) * (1+(W k).1) / q.totient := by
  exact prime_reading h.geo.hn h.even hb.positive hb.nodup hb.cover
    (h.reads hb) hk

theorem index {l : ℕ} (hq : log q ≤ l*(1/(K:ℝ))) (hl : l ≤ j) :
    ((i-l:ℕ):ℝ)*(1/(K:ℝ)) ≤ t - log q := by
  have hp := h.grid_pos
  have hji : j ≤ i := by
    have hle : j/(K:ℝ) ≤ i/(K:ℝ) := by rw [h.cutoff,h.budget]; exact h.width
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hle
  rw [Nat.cast_sub (hl.trans hji),sub_mul,←div_eq_mul_one_div,h.budget]
  linarith only [hq]

theorem marked : ∀ q ∈ activeBand N (exp Z) (exp Y),
    starred N (exp Z) q ≤ B .first N (exp Z) * (1+(W (i-Lanes.shift K q)).1) / ((q:ℝ)-1) := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1
  have hb : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have hl : Lanes.shift K q ≤ j := (Lanes.shift_le h.grid_pos hp.pos).mpr (by rwa [h.cutoff])
  have hh := (h.read hb (h.index (shift_time h.grid_pos q) hl)).2
  rwa [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh

theorem square : ∀ q ∈ activeBand N (exp Z) (exp (Y/2)),
    starred N (exp Z) (q^2) ≤ B .first N (exp Z)*(1+(W (i-j)).1)/(q^2 : ℕ).totient := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1.pos
  have hv : log ((q^2:ℕ):ℝ) ≤ j*(1/(K:ℝ)) := by
    rw [←div_eq_mul_one_div,h.cutoff,Nat.cast_pow,log_pow,Nat.cast_ofNat]
    have hh := (log_le_iff_le_exp (by positivity : 0 < (q:ℝ))).mpr hle
    linarith
  exact (h.read (h.base_power hq (by decide : 0 < 2)) (h.index hv le_rfl)).2

theorem unmarked : B .first N (exp Z) * (1-(W i).2-0.0000001) ≤ S .first N (exp Z) 1 := by
  apply h.geo.unmarked
  have hh := (h.read h.base_one (k:=i) (by
    rw [←div_eq_mul_one_div,h.budget]; simp)).1
  simpa using hh


theorem square_at (q : ℕ) {l : ℕ} (hl : l ≤ i)
    (hq : q ∈ activeBand N (exp Z) (exp ((l:ℝ)/K/2))) :
    starred N (exp Z) (q^2) ≤ B .first N (exp Z)*(1+(W (i-l)).1)/(q^2 : ℕ).totient := by
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1.pos
  have hv : log ((q^2:ℕ):ℝ) ≤ l*(1/(K:ℝ)) := by
    rw [←div_eq_mul_one_div,Nat.cast_pow,log_pow,Nat.cast_ofNat]
    have hh := (log_le_iff_le_exp (by positivity : 0 < (q:ℝ))).mpr hle
    linarith
  have hd : ((i-l:ℕ):ℝ)*(1/(K:ℝ)) ≤ t - log ((q^2:ℕ):ℝ) := by
    rw [Nat.cast_sub hl,sub_mul,←div_eq_mul_one_div,h.budget]
    linarith only [hv]
  exact (h.read (h.base_power hq (by decide : 0 < 2)) hd).2

end Reading
end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.middle_reads
#print axioms SpectralChen.Resolvent.Finite.Middle.Reading.marked
#print axioms SpectralChen.Resolvent.Finite.Middle.Reading.square_at
