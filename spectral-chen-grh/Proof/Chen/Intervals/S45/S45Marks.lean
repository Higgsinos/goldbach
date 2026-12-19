import Chen.Intervals.S45.S45Read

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

theorem level_ge (r : Row) (z : OpeningGroup) (a j : ℕ) : 1 ≤ level r z a j :=
  le_add_of_nonneg_right (val_nonneg _)

namespace Notes
variable (p : Notes r z a t)
include p

theorem bound_g : (t.g:ℝ) ≤ exp (r.iz/128) := by
  have hh := log_bound (by have := p.two; omega : 0 < t.g) (by decide : 0 < 128) p.prime
  exact (log_le_iff_le_exp (by exact_mod_cast (show 0 < t.g by have := p.two; omega))).mp
    (by simpa using hh)

theorem total (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), starred N (exp (r.iz/128)) q) +
      B .first N (exp (r.iz/128)) * Middle.rebate N (r.iz/128) (r.iy/128) ≤
      B .first N (exp (r.iz/128)) * units (Short.markedCost t.g
        (ordinary r z a true).u (r.k z) (r.upper z)) := by
  let Z := (r.iz:ℝ)/128
  let Y := (r.iy:ℝ)/128
  have h := p.toPlace.shape_of G hn ha hb
  have hp := (B_pos hn .first (exp Z)).le
  have hs : ∀ q ∈ band N (exp Z) (exp Y), q.Prime ∧ exp Z < (q:ℝ) ∧
      (q:ℝ) ≤ exp ((r.upper z:ℝ)/32) := by
    intro q hq
    obtain ⟨hh,hl⟩ := mem_filter.mp hq
    obtain ⟨_,hq,hz⟩ := mem_filter.mp hh
    exact ⟨hq,hz,by rw [← p.top_eq];exact hl⟩
  have hv := Short.ordinary_bound G p.two p.bound_g p.band hs
    (X:=(ordinary r z a true).u) (k:=r.k z) (fun _ => rfl) p.mono
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hp)
  rw [mul_sum,←sum_filter_add_sum_filter_not (band N (exp Z) (exp Y)) (fun p => p ∣ N)]
  rw [add_comm,Middle.rebate,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro q hq
    have hpr := (hs q (mem_filter.mp hq).1).1
    have hq' : (1:ℝ) < q := by exact_mod_cast hpr.one_lt
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (level_ge _ _ _ _) (sub_nonneg.mpr hq'.le)) hp
  apply sum_le_sum
  intro q hq
  obtain ⟨hpr,hz,hle⟩ := hs q (mem_filter.mp hq).1
  have base : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have h3 := (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : (0:ℝ)< q)).mpr hz
  unfold Z at h3
  have hl : SpectralChen.Lanes.shift 32 q ≤ r.upper z := (shift_le (by decide : 0 < 32) hpr.pos).mpr (by norm_num; exact hle)
  have hh := p.upper G hn he ha hb base (by linarith only [h3,h.zmin])
    (by have h₁ := shift_time (by decide : 0 < 32) q; norm_num at h₁ ⊢; exact h₁) (hl.trans p.top)
  rw [Nat.totient_prime hpr,Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hh
  rw [←mul_div_assoc]
  exact hh

theorem squares (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp ((last r z:ℝ)/32)),
        starred N (exp (r.iz/128)) (q^2)) ≤
      B .first N (exp (r.iz/128)) * units (Short.squaredCost t.g
        (ordinary r z a true).u (r.k z) (last r z)) := by
  let Z := (r.iz:ℝ)/128
  let T := (last r z:ℝ)/32
  have h := p.toPlace.shape_of G hn ha hb
  have hp := (B_pos hn .first (exp Z)).le
  have hs : ∀ q ∈ activeBand N (exp Z) (exp T), q.Prime ∧ exp Z < (q:ℝ) ∧ (q:ℝ) ≤ exp T := by
    intro q hq
    obtain ⟨hh,hl⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨_,hq,hz⟩ := mem_filter.mp hh
    exact ⟨hq,hz,hl⟩
  have hv := Short.square_bound G p.two p.bound_g (J:=last r z)
    (by have := p.start;omega) (min_le_left _ _) hs
    (X:=(ordinary r z a true).u) (k:=r.k z) (fun _ => rfl) p.mono
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hp)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hpr,hz,hle⟩ := hs q hq
  have base := h.base_power hq (by decide : 0 < 2)
  have h3 := (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : (0:ℝ)< q)).mpr hz
  unfold Z at h3
  have hl : SpectralChen.Lanes.shift 32 q ≤ last r z := (shift_le (by decide : 0 < 32) hpr.pos).mpr (by norm_num; exact hle)
  have hle' : 2 * SpectralChen.Lanes.shift 32 q ≤ r.k z := by unfold last at hl; omega
  have hh := p.upper G hn he ha hb base (by
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]; linarith only [h3,h.zmin])
    (by
      have hs := shift_time (by decide : 0 < 32) q
      norm_num at hs
      rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [hs]) hle'
  rw [show (2:ℕ) = 1+1 by decide,Nat.totient_prime_pow_succ hpr,pow_one,
    Nat.cast_mul,Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hh
  rw [←mul_div_assoc]
  exact hh

end Notes
#print axioms Notes.squares
#print axioms Notes.total
end SignedReflection.Reciprocal.Tiny
