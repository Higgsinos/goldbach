import Chen.Estimates.Early.ReciprocalMicroBand
import Chen.Estimates.Early.ReciprocalMicroResidue

noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {c : Cell} {p q r s z y d l D u N w C T : ℕ}

structure GridBox (c : Cell) (z y d l : ℕ) : Prop where
  zlow : 152 ≤ z
  ylow : 256 ≤ y
  Z : 64*c.Z = z
  Y : 64*(c.Y-c.h) = y
  hi : 64*c.b = d
  width : 64*c.h = l
  short : d ≤ z+2*y+2*l+834
  qhi : d ≤ 2*y+2*l+834

structure Window (c : Cell) (N D u w : ℕ) : Prop where
  low : (D:ℝ) + 3 ≤ 64*log N + u
  high : 64*log N ≤ D
  win : ∃ C T : ℕ, c.b ≤ C ∧ Prices C u T w

lemma window_zero (h : Window c N D u w) : lane32 w 0 = 0 := by
  obtain ⟨C,T,-,hp⟩ := h.win
  have h0 := hp.check ⟨0,by decide⟩
  change windowCheck C u T w 0 = true at h0
  simp only [windowCheck,Bool.and_eq_true,decide_eq_true_eq] at h0
  exact h0.1.2.1 trivial

lemma prime_seven (hp : p.Prime) (h : 152 ≤ bin p) : 7 < p := by
  by_contra h'
  have h1 : (152:ℝ) ≤ bin p := by exact_mod_cast h
  have h2 := (bin_log hp).1
  have h3 := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (show (p:ℝ) ≤ 2^3 by exact_mod_cast (by omega : p ≤ 2^3))
  rw [log_pow] at h3
  push_cast at h3
  linarith [Real.log_two_lt_d9]

lemma GridBox.short_spec (h : GridBox c z y d l) (hq : q ∈ c.short N) :
    q.Prime ∧ z ≤ bin q ∧ bin q < d-2*y-2*l := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos (c.b-2*c.Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ c.Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have hs : z < bin q+1 := by exact_mod_cast (show (z:ℝ) < bin q+1 by linarith [h.Z])
  have ht : bin q + 2*y+2*l < d := by
    exact_mod_cast (show (bin q:ℝ) + 2*y +2*l < d by linarith [h.hi,h.Y,h.width])
  exact ⟨hp,by omega,by omega⟩

lemma GridBox.long_spec (h : GridBox c z y d l) (hr : r ∈ c.long) :
    r.Prime ∧ y ≤ bin r ∧ bin r < d-z-y := by
  obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp hr
  obtain ⟨ha',hb'⟩ := bin_log hp
  unfold Cell.U at hb
  have hs : y < bin r+1 := by exact_mod_cast (show (y:ℝ) < bin r+1 by linarith [h.Y])
  have ht : bin r + z + y < d := by
    exact_mod_cast (show (bin r:ℝ) + z+y < d by linarith [h.hi,h.Y,h.Z])
  exact ⟨hp,by omega,by omega⟩

def arg (N q r s : ℕ) := (↑(q*r*s:ℕ):ℝ)/N

lemma win_point (h : Window c N D u w) (hn : 0 < N)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk : D < bin q + bin r + bin s + 1024) :
    arg N q r s * c.W (arg N q r s) ≤ (lane32 w (D-(bin q+bin r+bin s)):ℝ)/E := by
  obtain ⟨C,T,hc,hp⟩ := h.win
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : 0 < arg N q r s := by unfold arg; positivity
  by_cases he : arg N q r s ≤ 1
  · have hlog : log (arg N q r s) = log q + log r + log s - log N := by
      unfold arg
      rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    refine hp.win hc hx he hk ?_ ?_ <;> push_cast <;>
      linarith [h.low,h.high,bin_log hq,bin_log hr,bin_log hs]
  · simp [Cell.W,Cell.w,he]; positivity

lemma outside (h : Window c N D u w) (hn : 0 < N)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk : D ≤ bin q + bin r + bin s) : c.W (arg N q r s) = 0 := by
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hlog : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hk' : (D:ℝ) ≤ bin q + bin r + bin s := by exact_mod_cast hk
  have hx : 1 < arg N q r s := by
    apply (log_pos_iff (by unfold arg; positivity)).mp
    linarith [h.high,bin_log hq,bin_log hr,bin_log hs]
  simp [Cell.W,Cell.w,hx.not_ge]

end SignedReflection.Reciprocal.Micro
