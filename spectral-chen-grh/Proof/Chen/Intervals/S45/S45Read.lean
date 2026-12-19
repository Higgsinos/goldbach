import Chen.Intervals.S45.S45Bounds
import SpectralChen.Prime.GlobalMiddleCredit

/-! The unmarked and marked initial vectors have distinct spectral
charges. Both read the same log clock, including fractional endpoints. -/
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Resolvent.Finite.Lower (mem_P_low segment15 segment20 small_initial marked_initial prime_initial)
open SpectralChen.Intervals.Rows (B B_pos V)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Lanes SpectralChen.SignedStep
open SignedReflection.Packets.FinitePrime
open SignedReflection.Reciprocal.Lower (Quote norm)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open S09 (Row)
open Real Finset SignedReflection.Targets
set_option maxHeartbeats 1500000

namespace Shape
variable {N q b : ℕ} {Z Y : ℝ} (h : Shape N Z Y)
include h

theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.hn; omega, by linarith only [h.low],
    exp_le_exp.mpr h.zmax,P_seven_nodup _,fun _ => mem_P_low h.zmin,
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
    obtain ⟨hpr,_,hle⟩ := (mem_P_low h.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)


end Shape

variable {N q b a l : ℕ} {z : OpeningGroup} {r : Row} {t : Quote}

def level (r : Row) (z : OpeningGroup) (a j : ℕ) :=
  1+val (fetch (ordinary r z a true).u (r.k z-j))

namespace Notes
variable (p : Notes r z a t)
include p

theorem cutoff : r.iz/128 = (r.lower z:ℝ)/z.K := by
  rw [div_eq_div_iff (by norm_num) (by rw [p.grid]; norm_num),mul_comm (r.lower z:ℝ)]
  exact_mod_cast p.i.symm

theorem top_eq : r.iy/128 = (r.upper z:ℝ)/32 := by
  have hh := p.j
  rw [p.grid] at hh
  rw [div_eq_div_iff (by norm_num) (by norm_num),mul_comm (r.upper z:ℝ)]
  exact_mod_cast hh.symm

theorem rate (G : GRH) : norm t.v ≤ V N (exp (r.iz/128)) := by
  have hh : (512:ℝ) ≤ r.iz := by exact_mod_cast p.zmin
  exact (p.toPlace.boundLo G).trans (v_le_V_low (by linarith) _)

theorem start_reads (G : GRH) (hn : 4 ≤ N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (base : Base N q b (exp (r.iz/128)) (P (r.iz/128))) (mark : Bool)
    (hm : mark = true → 3 ≤ log q) :
    Covers (data N q (exp (r.iz/128)) 0 (P (r.iz/128))) 1 ((r.k z:ℝ)/z.K) (1/z.K)
      [] (P (r.iz/128) ++ seven) (view z.n 1.0005 (ordinary r z a mark)) := by
  have h := p.toPlace.shape_of G hn ha hb
  have ht : (r.k z:ℝ)/z.K ≤ log N/2 := by
    have hk := p.k
    rw [p.grid] at hk ⊢
    have hh : (256:ℝ)*r.k z ≤ r.lo*32 := by exact_mod_cast hk
    norm_num
    linarith only [ha,hh]
  have hh : log N ≤ z.H := by
    have hhi : (r.hi:ℝ) ≤ 128*z.H := by exact_mod_cast p.hi
    linarith only [hb,hhi]
  by_cases he : a = 29
  · subst a
    have hz : 4.875 ≤ (r.iz:ℝ)/128 := by
      rw [show r.iz = 624 by have := p.branch; omega]
      norm_num
    have hp := p.first
    simp only [passes,ite_true,Bool.and_eq_true] at hp
    have hgood : SpectralChen.Resolvent.Finite.Lower.accept z false mark 29 degree
        (r.lower z) = true := by
      cases mark
      · exact hp.1.2
      · exact hp.1.1
    have hc := finite_prime_cap (key:=0) base.hn base.positive
      (by linarith only [base.low]) base.nodup base.cover base.clear h.mass
    have hi : Covers (data N q (exp (r.iz/128)) 0 (P (r.iz/128))) 1 ((r.k z:ℝ)/z.K)
        (1/z.K) (outerList (r.iz/128)) opening
        (view z.n 1.0005 (SpectralChen.Resolvent.Finite.Lower.initial z false mark 29)) := by
      cases mark
      · exact prime_initial p.valid p.cert base G ht hh (split_base hz) h.mass
      · exact marked_initial p.valid p.cert base G (hm rfl) ht hh (split_base hz) h.mass
    exact SpectralChen.Resolvent.Finite.Lower.transfer G p.valid p.cert
      (SpectralChen.Resolvent.Finite.Lower.prime_ok p.cert mark)
      (by rw [p.grid]) hz p.cutoff (by linarith only [ht,hh]) hgood le_rfl hp.2 (by norm_num)
      hi hc.cap_bound
  · have he' : P (r.iz/128) ++ seven = SpectralChen.Resolvent.Finite.Lower.segment a := by
      rcases p.branch with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨_,h₂⟩
      · rw [h₁,h₂,show ((520:ℕ):ℝ)/128 = 65/16 by norm_num]
        exact segment15
      · rw [h₁,h₂,show ((552:ℕ):ℝ)/128 = 69/16 by norm_num]
        exact segment20
      · exact (he h₂).elim
    rw [ordinary,ite_eq_right he]
    exact small_initial p.valid p.cert base G ht hh he' h.mass mark hm

theorem minimum (G : GRH) (hn : 4 ≤ N) (he : Even N) (ha : r.lo/128 ≤ log N)
    (hb : log N ≤ r.hi/128) :
    B .first N (exp (r.iz/128)) * (1-val (minus r z a)-0.00002) ≤
      SpectralChen.Intervals.Rows.S .first N (exp (r.iz/128)) 1 := by
  have h := p.toPlace.shape_of G hn ha hb
  have base := h.base_one
  have hc := p.start_reads G hn ha hb base false (by simp)
  have hi := (prime_reading (k:=r.k z) hn he base.positive base.nodup base.cover
    hc (by rw [←div_eq_mul_one_div]; simp)).1
  rw [view_at _ _ p.fits,Nat.totient_one,Nat.cast_one,div_one] at hi
  apply h.unmarked
  rw [minus,fetch_lane]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (min_le_right _ _) _) (B_pos hn _ _).le) hi

theorem upper (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (base : Base N q b (exp (r.iz/128)) (P (r.iz/128)))
    (h3 : 3 ≤ log q) (hq : log q ≤ l*(1/(32:ℝ))) (hl : l ≤ r.k z) :
    starred N (exp (r.iz/128)) q ≤ B .first N (exp (r.iz/128)) * level r z a l / q.totient := by
  have hc := p.start_reads G hn ha hb base true (fun _ => h3)
  have ht : (↑(r.k z-l:ℕ):ℝ)*(1/(z.K:ℝ)) ≤ (r.k z:ℝ)/z.K - log q := by
    rw [p.grid,Nat.cast_sub hl,Nat.cast_ofNat]
    linarith only [hq]
  have h := (prime_reading hn he base.positive base.nodup base.cover hc ht).2
  rw [view_at _ _ ((Nat.sub_le _ _).trans_lt p.fits)] at h
  rw [level,fetch_lane]
  exact h

theorem mono : Monotone (level r z a) := by
  intro x y hxy
  have hh := (anti_spec (by norm_num : (0:ℝ) ≤ 1.0005) p.anti
    (Nat.sub_le_sub_left hxy (r.k z))).1
  rw [view_at _ _ ((Nat.sub_le _ y).trans_lt p.fits),
    view_at _ _ ((Nat.sub_le _ x).trans_lt p.fits)] at hh
  rw [level,level,fetch_lane,fetch_lane]
  exact add_le_add le_rfl hh

end Notes
#print axioms Notes.minimum
#print axioms Notes.upper
end SignedReflection.Reciprocal.Tiny
