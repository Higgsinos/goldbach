import Chen.Intervals.S45.S45Marks
import SpectralChen.Prime.GlobalHalfSquare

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

open SpectralChen.Intervals.Rows (band outer)
open SignedReflection.Reciprocal.Lower (norm_exp norm_pos)
variable {N a q : ℕ} {z : OpeningGroup} {r : Row} {t : Quote}

open SpectralChen.Intervals.Rows.Quadratic (marked_total)
open SpectralChen.Resolvent.Finite.Corrections (marked_squares half_debit)
open SpectralChen.Intervals.Rows (debit)

def cost (r : Row) (z : OpeningGroup) (t : Quote) (a : ℕ) : ℝ :=
  units (marks r z t a) / 2 + 1.5*((r.hi:ℝ)/128)/norm t.v*(0.1*norm t.f)

theorem outer_tick {u b : ℝ} (G : GRH) (hu : 10.5 ≤ u) (hb : u ≤ b) :
    Middle.SquareTail (b:=b) u (0.1*exp (-u)) := by
  intro s hs
  apply ((Middle.initial_high G (by linarith : 9.875 ≤ u)).square
    (by linarith) hb s hs).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10.5) hu]) (exp_pos _).le

theorem charge (G : GRH) (p : Notes r z a t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    debit .first N (exp (r.iz/128)) (exp (r.iy/128)) +
      B .first N (exp (r.iz/128)) * Middle.rebate N (r.iz/128) (r.iy/128)/2 ≤
    B .first N (exp (r.iz/128))*(cost r z t a + 0.00002) := by
  let Z := (r.iz:ℝ)/128
  let Y := (r.iy:ℝ)/128
  let T := (last r z:ℝ)/32
  have h := p.toPlace.shape_of G hn ha hb
  have ht : 10.5 ≤ T := by
    have hh : (336:ℝ) ≤ last r z := by exact_mod_cast p.start
    unfold T; linarith only [hh]
  have hzt : Z ≤ T := by
    have hh : (r.iz:ℝ) ≤ 7*128 := by exact_mod_cast p.small
    unfold Z; linarith only [hh,ht]
  have hty : T ≤ Y := by
    unfold T Y; rw [p.top_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr p.stop) (by norm_num)
  have hy : Y ≤ r.hi/128 := by unfold Y; linarith only [hb,h.sum,h.zmin,h.low]
  have he' : exp (-T) ≤ norm t.f := by
    have hq := norm_exp (by decide : 0 < 32) p.tail
    rw [Nat.cast_ofNat] at hq
    exact hq
  have htail : Middle.SquareTail (b:=r.hi/128) T (0.1*norm t.f) := by
    intro s hs
    exact (outer_tick G ht (hty.trans hy) s hs).trans
      (mul_le_mul_of_nonneg_left he' (by norm_num))
  have hl := Middle.outside hn hb htail (mul_nonneg (by norm_num) (SignedReflection.Reciprocal.Lower.norm_nn _))
    (norm_pos p.pos) (p.rate (N:=N) G)
  have hs := half_debit N (exp_le_exp.mpr hzt) (exp_le_exp.mpr hty)
  have hm := marked_total N (exp_pos Z).le (exp_pos Y).le
  have hu := marked_squares N (exp_pos Z).le (exp_pos T).le
  have hc : (exp Y + 1)*(exp Z + 1) ≤ 4*√N := h.sizes.2.2.2.2
  have hcard := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)
  have hcard' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (add_le_add (exp_le_exp.mpr hty) (le_refl 1))
      (by positivity : 0 ≤ exp Z + 1)).trans hc) (log_natCast_nonneg N)
  have hi := p.total G hn he ha hb
  have hh := p.squares G hn he ha hb
  have hn' := B_pos hn .first (exp Z)
  have hx := mul_nonneg hn'.le (show 0 ≤ units (Short.squaredCost t.g
    (ordinary r z a true).u (r.k z) (last r z)) by unfold units; positivity)
  unfold cost marks
  rw [units_add,show 2*Short.squaredCost t.g (ordinary r z a true).u (r.k z) (last r z) = _ from two_mul _,units_add]
  unfold Z Y T at *
  linarith only [hs,hm,hu,hl,hcard,hcard',h.endpoint,hi,hh,hn',hx]

#print axioms charge
end SignedReflection.Reciprocal.Tiny
