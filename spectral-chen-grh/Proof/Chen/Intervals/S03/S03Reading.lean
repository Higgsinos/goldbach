import Chen.Intervals.S03.S03Bounds

/-! Ordinary marks are read before any removal of prime powers. On a
square we also have the two-residue estimate, with the same local mass. -/
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes
open SpectralChen.Resolvent.Finite.Micro (plain_reading marked_reading Table)
open SpectralChen.Intervals.Rows (V B B_pos band outer)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand unmarked_all marked_total
  square_mod_six marked_le_star bound_active_card)
open SpectralChen.Resolvent.Finite.Corrections (inactive_square)
open Real Finset SignedReflection.Targets
set_option maxHeartbeats 1700000
variable {r : Row} {N q b l : ℕ} {y : ℝ}

structure Scene (r : Row) (N : ℕ) : Prop extends Conditions r where
  hn : 4 ≤ N
  he : Even N
  ha : r.lo/400 ≤ log N
  hb : log N ≤ r.hi/400

namespace Scene
variable (h : Scene r N)
include h

theorem log_bounds : 21 ≤ log N ∧ log N ≤ 43 := by
  have hv : (8400:ℝ) ≤ r.lo := by exact_mod_cast h.low
  have ht : (r.hi:ℝ) ≤ 17200 := by exact_mod_cast h.high
  constructor <;> linarith only [hv,ht,h.ha,h.hb]

theorem minimum (G : GRH) :
    B .first N (exp r.Z) * (1-val r.D) ≤
      SpectralChen.Intervals.Rows.S .first N (exp r.Z) 1 + (√N+56)*(log N/4) := by
  have hi := plain_reading G h.hn h.he h.log_bounds.1 h.log_bounds.2 h.start h.stop
    h.exactHi h.hb h.plain_ok (Conditions.timing h.ha)
  change B .first N (exp r.Z) *
    (1-(view r.plain.n 1.001 r.plain.initial r.k).2) ≤ starred N (exp r.Z) 1 at hi
  rw [view_at _ _ h.fits] at hi
  rw [D,fetch_lane]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (min_le_right _ _) _) (B_pos h.hn _ _).le)
    (hi.trans (unmarked_all (by have := h.hn;omega)))

theorem tagged_at (G : GRH) (hp : b.Prime) (hz : exp r.Z < (b:ℝ)) (hQ : q=b ∨ q=b^2)
    (hc : N.Coprime q) (ht : log q ≤ l*(1/(64:ℝ))) (hle : l ≤ r.k) :
    starred N (exp r.Z) q ≤ B .first N (exp r.Z) * val (Fine.read r.X r.k l) / q.totient := by
  have ht' : (↑(r.k-l:ℕ):ℝ)*(1/(64:ℝ)) ≤ log N/2-log q := by
    rw [Nat.cast_sub hle]
    linarith only [ht,Conditions.timing h.ha]
  have hi := marked_reading G h.hn h.he h.log_bounds.1 h.log_bounds.2 h.start h.stop h.exactHi
    h.hb hp hz hQ hc h.tag_ok ht'
  change starred N (exp r.Z) q ≤ B .first N (exp r.Z) *
    (1+(view r.tagged.n 1.001 r.tagged.initial (r.k-l)).1)/q.totient at hi
  rw [view_at _ _ ((Nat.sub_le _ _).trans_lt h.fits')] at hi
  rw [Fine.val_read,fetch_lane]
  exact hi

theorem inside' : 96 ≤ r.i ∧ r.i ≤ min 832 r.j := by
  constructor
  · unfold i; have := h.start; omega
  · rw [←cut_eq]; exact h.inside

theorem fee_mono : Monotone (fun l => val (Fine.read r.X r.k l)) := by
  intro x y hxy
  have hh := (Table.antitone h.tag_ok (by norm_num : (0:ℝ) ≤ 1.001)
    (Nat.sub_le_sub_left hxy r.k)).1
  rw [view_at _ _ ((Nat.sub_le _ y).trans_lt h.fits'),
    view_at _ _ ((Nat.sub_le _ x).trans_lt h.fits')] at hh
  simp only [Fine.val_read,fetch_lane]
  exact add_le_add le_rfl hh

theorem pr (G : GRH) :
    (∑ q ∈ band N (exp r.Z) (exp r.Y), SpectralChen.Intervals.Rows.S .first N (exp r.Z) q) ≤
      B .first N (exp r.Z) * units r.full + (exp r.Y+1)*((exp r.Z+1)*(log N/4)) := by
  apply (marked_total N (exp_pos _).le (exp_pos _).le).trans
  apply add_le_add _ le_rfl
  have hs : ∀ q ∈ activeBand N (exp r.Z) (exp r.Y), q.Prime ∧
      exp ((r.i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((r.j:ℝ)/64) := by
    intro q hq
    obtain ⟨hh,hu⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨_,hp,hl⟩ := mem_filter.mp hh
    rw [←Z_eq,←Y_eq];exact ⟨hp,hl,hu⟩
  have hv := Fine.pr_total G h.inside'.1 h.inside'.2 hs h.fee_mono
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (B_pos h.hn .first (exp r.Z)).le)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,hz,hy⟩ := hs q hq
  have hc := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hq).2).symm
  have hq' : shift 64 q ≤ r.j := (shift_le (by decide : 0 < 64) hp.pos).mpr
    (by rw [Nat.cast_ofNat];exact hy)
  rw [←Z_eq] at hz
  have hh := h.tagged_at G hp hz (Or.inl rfl) hc
    (by rw [←show (↑(64:ℕ):ℝ)=64 by norm_num];exact shift_time (by decide) _) (hq'.trans h.width)
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh
  rw [←mul_div_assoc]
  exact hh

theorem sq (G : GRH) (hq : q ∈ activeBand N (exp r.Z) y) :
    SpectralChen.Intervals.Rows.S .first N (exp r.Z) (q^2) ≤
    B .first N (exp r.Z)*val (Fine.sqRead r.X r.k r.R (shift 64 q)) /
      ((q:ℝ)*((q:ℝ)-1)) + (exp r.Z+1)*(log N/4) := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hz⟩ := mem_filter.mp (mem_filter.mp hm).1
  have hv := h.toConditions.expZ
  have hb := (B_pos h.hn .first (exp r.Z)).le
  have hd : 0 ≤ (q:ℝ)*((q:ℝ)-1) := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le))
  have ht := square_mod_six h.hn (by linarith only [hv]) hp (h.toConditions.density N)
    h.toConditions.base_pos h.hb
  have he := ht.trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.toConditions.price hb) hd)
    (mul_le_mul_of_nonneg_right (by linarith only [hv] : (2:ℝ) ≤ exp r.Z+1)
      (div_nonneg (log_natCast_nonneg _) (by norm_num))))
  unfold Fine.sqRead
  split
  · rename_i hk
    have hc' := ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right 2)
    have ht' := h.tagged_at G hp hz (Or.inr rfl) hc' (by
      have hh := shift_time (by decide : 0 < 64) q
      rw [Nat.cast_ofNat] at hh
      rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [hh]) hk
    rw [show (2:ℕ)=1+1 by decide,Nat.totient_prime_pow_succ hp,pow_one,
      Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at ht'
    rcases le_total (Fine.read r.X r.k (2 * shift 64 q)) r.R with h₁|h₁
    · rw [min_eq_left h₁]
      apply (marked_le_star N _ _).trans
      exact add_le_add ht' (mul_le_mul_of_nonneg_right
        (by push_cast; exact add_le_add (Nat.floor_le (exp_pos _).le) le_rfl)
        (div_nonneg (log_natCast_nonneg _) (by norm_num)))
    rw [min_eq_right h₁]
    exact he
  exact he

end Scene
#print axioms Scene.pr
#print axioms Scene.sq
#print axioms Scene.minimum
end SignedReflection.Reciprocal.Micro.Row
