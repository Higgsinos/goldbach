import Chen.Intervals.S678.S678Budget
import SpectralChen.Prime.GlobalMiddleCredit
import SpectralChen.Transfer.GlobalResolventEarlierInitial

/-! From the checked profiles to actual sums of prime partners.
The inactive marks retain their full credit. -/
noncomputable section
namespace SignedReflection.Reciprocal.Lower
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos V)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Lanes
open SignedReflection.Packets.FinitePrime
open S09 (Row)
open Real SignedReflection.Targets
set_option maxHeartbeats 1200000

def profile (h : Bool) (z : OpeningGroup) (r : Row) :=
  view z.n 1.0005 (root h z r)

variable {h : Bool} {t : Quote} {z : OpeningGroup} {r : Row} {N : ℕ}
namespace Notes
variable (p : Notes h r z t)
include p

theorem cutoff : (r.iz:ℝ)/128 = (r.lower z:ℝ)/z.K := by
  rw [div_eq_div_iff (by norm_num) (by rw [p.grid]; norm_num),mul_comm (r.lower z:ℝ)]
  exact_mod_cast p.i.symm

theorem reading (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    Middle.Reading N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z.K
      (profile h z r) := by
  have hh := p.toPlace.shape_of G hn ha hb
  have ht : (r.lo:ℝ)/256 ≤ log N / 2 := by linarith only [ha]
  have hk : 0 < z.K := by rw [p.grid]; decide
  have hd : z.K ∣ 32 := by rw [p.grid]
  have hH : log N ≤ z.H := by
    have hhi : (r.hi:ℝ) ≤ 128*z.H := by exact_mod_cast p.hi
    linarith only [hb,hhi]
  refine ⟨hh,he,hk,?_,?_,?_,?_⟩
  · have hh' : (2:ℝ)*(r.iy+r.iz) ≤ r.lo := by exact_mod_cast p.sum
    linarith only [hh',Nat.cast_nonneg (α:=ℝ) r.iz]
  · rw [div_eq_div_iff (by positivity) (by norm_num),mul_comm (r.k z:ℝ)]
    exact_mod_cast p.k
  · rw [div_eq_div_iff (by positivity) (by norm_num),mul_comm (r.upper z:ℝ)]
    exact_mod_cast p.j
  cases h
  · intro q b base
    have hi := Earlier.prime_initial (key:=0) p.valid p.cert base G ht hH
      (SpectralChen.Lanes.split_base hh.zmin) hh.mass
    have hc := finite_prime_cap (key:=0) base.hn base.positive
      (by linarith only [base.low]) base.nodup base.cover base.clear hh.mass
    exact Earlier.transfer (ref:=false) (m:=degree) (R:=r.lower z) G p.valid p.cert hd hh.zmin
      p.cutoff (by linarith only [ht,hH]) p.prime le_rfl p.first (by norm_num) hi hc.cap_bound
  · exact Middle.middle_reads (d:=degree) hh G p.valid p.cert hd ht hH p.cutoff p.prime p.first

theorem level (j : ℕ) : (profile h z r (r.k z-j)).1 =
    val (plus z r (root h z r) j) := by
  rw [plus,fetch_lane,profile,view_at _ _ ((Nat.sub_le _ _).trans_lt p.fits)]

theorem minimum (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    B .first N (exp (r.iz/128)) * (1-val (negative z r (root h z r))-0.0000001) ≤
      SpectralChen.Intervals.Rows.S .first N (exp (r.iz/128)) 1 := by
  have hs := (p.reading G hn he ha hb).unmarked
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_left _ (B_pos hn _ _).le
  have hv : (profile h z r (r.k z)).2 ≤ val (negative z r (root h z r)) := by
    rw [profile,view_at _ _ p.fits,negative,fetch_lane]
    exact min_le_right _ _
  linarith only [hv]

theorem total (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), starred N (exp (r.iz/128)) q) +
      B .first N (exp (r.iz/128)) * Middle.rebate N (r.iz/128) (r.iy/128) ≤
      B .first N (exp (r.iz/128)) * units (marked z r (root h z r)) := by
  have hcap : 0 ≤ (1.0005:ℝ) := by norm_num
  have hv := p.reading G hn he ha hb
  have hs := Middle.all_marks G (by rw [p.grid] : z.K ∣ 32) hv p.cutoff p.band
    (anti_spec hcap p.anti) (fun k => (view_valid _ hcap (root h z r) k).1)
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (B_pos hn _ _).le
  simp_rw [p.level]
  simp only [plus,fetch_lane]
  exact (charge_cost _ _ _ _ _ p.band.le).le

theorem rate (G : GRH) : norm t.v ≤ V N (exp (r.iz/128)) := by
  have hh : (624:ℝ) ≤ r.iz := by exact_mod_cast p.zmin
  exact (p.toPlace.boundLo G).trans (Grid.v_le_V_base (by linarith) _)

end Notes
#print axioms Notes.minimum
#print axioms Notes.total
end SignedReflection.Reciprocal.Lower
