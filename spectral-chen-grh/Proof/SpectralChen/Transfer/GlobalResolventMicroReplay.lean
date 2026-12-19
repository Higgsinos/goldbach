import SpectralChen.Transfer.GlobalResolventMicroTable

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Lanes Real
variable {T : Table} {D : Sample} {s cap t : ℝ} {I J A : List ℕ} {X : Pair}

structure Ready (T : Table) (D : Sample) (s cap t : ℝ) : Prop where
  good : T.check = true
  coeff : 0 < s
  time : t ≤ ((T.H:ℝ)/32)/2
  odd : ∀ p ∈ T.primes, 3 ≤ p
  bound : Cap D s cap T.primes
  pos : 0 ≤ cap
  top : cap ≤ val T.capInt
  start : Covers D s t (1/64) T.primes [] (fun _ => (val T.seed,cap))
  charge : ∀ {J I A k}, T.primes = J ++ I → A.Sublist J → Finite.Fits D t (1/64) A k →
    I.length ≤ 8 → gate I ≤ k → |value D s I A| ≤ (T.entry I).amount T.m k

namespace Ready
variable (h : Ready T D s cap t)
include h

theorem depth (k : ℕ) (hk : k*(1/(64:ℝ)) ≤ ((T.H:ℝ)/32)/2) : k < T.n := by
  exact Nat.lt_succ_of_le (by exact_mod_cast (show (k:ℝ) ≤ T.H by linarith))

theorem update (he : T.primes = J ++ I) (hx : X.wide T.n)
    (hc : Covers D s t (1/64) J I (view T.n cap X))
    (hp : T.checkOffer I = true) :
    Covers D s t (1/64) J I (view T.n cap (T.adjust I X)) := by
  rw [Table.adjust]
  split
  · rename_i hlen
    rw [Table.checkOffer,ite_eq_left hlen,Bool.and_eq_true] at hp
    have hh := Table.checked h.good
    have hm : T.m ≤ 2048 := by unfold Table.m; split <;> exact le_trans (by simp) hh.1.1
    have hg (k : ℕ) (hk : k < T.n) := listing hp.1 hh.2.1 hm hk
    have hs : Small T.n (T.offer I) := fun k hk => (hg k hk).2
    intro A ha hact k hk
    have hn : 0 ≤ D.logProduct A := by
      unfold Sample.logProduct
      apply add_nonneg (log_natCast_nonneg _)
      clear * - A
      induction A with
      | nil => simp
      | cons p A ih => simpa using add_nonneg (log_natCast_nonneg p) ih
    have hi := h.depth k (hk.trans ((sub_le_self _ hn).trans h.time))
    have hv := hc A ha hact k hk
    rw [view_at _ _ hi] at hv
    obtain ⟨hu,hd⟩ := lane_head hi hx hs (gate I)
    rw [view_at _ _ hi,hu,hd]
    by_cases hj : gate I ≤ k
    · have hb := (h.charge he ha hk hlen hj).trans (hg k hi).1
      rw [ite_eq_left hj,ite_eq_left hj,val_min,val_min]
      exact ⟨le_min hv.1 ((le_abs_self _).trans hb),le_min (hv.2.trans (min_le_left _ _))
        (le_min (hv.2.trans (min_le_right _ _)) ((neg_le_abs _).trans hb))⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact hv
  · exact hc

theorem replay (he : T.primes = J ++ I) (hc : T.valid I = true) :
    Covers D s t (1/64) J I (view T.n cap (T.replay I)) := by
  have hh : T.capInt < lim := by unfold Table.capInt; split <;> decide
  induction I generalizing J with
  | nil =>
    have hb := (Table.checked h.good).1.2
    have hx : (Lanes.start T.n T.capInt T.seed).bounded T.n :=
      ⟨fits_fill _ hb,fits_fill _ hh⟩
    rw [List.append_nil] at he
    subst J
    exact h.update (by simp) hx.wide (h.start.guards h.time
      (guards_start hh hb h.top le_rfl h.depth)) hc
  | cons p I ih =>
    simp only [Table.valid,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := T.shape.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid T.n h.pos (T.replay I)
    obtain ⟨ha,hj⟩ := hr.bounds (by change 0 < 64; decide)
    have hj' : log p ≤ T.shape.shift p*(1/(64:ℝ)) := by simpa [Table.shape] using hj
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj'
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hh hr.upper h.top h.depth (T.shape.shift p))
    exact h.update he (step_wide hx hx.wide hh hr.upper _) h₂ hc.2

theorem covers : Covers D s t (1/64) [] T.primes (view T.n cap T.initial) :=
  h.replay (by simp) (Table.checked h.good).2.2.1

end Ready
end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Ready.covers
