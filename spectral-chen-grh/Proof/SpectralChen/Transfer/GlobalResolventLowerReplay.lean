import SpectralChen.Transfer.GlobalResolventLowerCheck

/-! Each refresh can use a strictly smaller modulus budget, since
k/K−log(I.prod) is known to be at least the selected saving. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open Real Lanes


variable {z : OpeningGroup} {ref mark : Bool} {x y : ℕ}
    {D : Sample} {a t cap seed : ℝ} {L J I : List ℕ} {X : Pair} {prices : ℕ → Price}

structure Ready (z : OpeningGroup) (ref mark : Bool) (x y : ℕ) (D : Sample)
    (a t cap seed : ℝ) (L : List ℕ) (prices : ℕ → Price) : Prop where
  valid : Lower.valid z = true
  tables : Tables z.K z.n x y
  coeff : 0 < a
  time : t ≤ z.H/2
  odd : ∀ p ∈ L, 3 ≤ p
  bound : Cap D a cap L
  pos : 0 ≤ cap
  top : cap ≤ val (capInt ref)
  seed_le : seed ≤ val (Lower.seed z ref)
  start : Covers D a t (1/z.K) L [] (fun _ => (seed,cap))
  major : ∀ u, Major z.K (prices u) (pay z ref mark u)
  charge : ∀ {J I A k}, L = J ++ I → A.Sublist J → Finite.Fits D t (1/z.K) A k →
    ∀ u : ℕ, log I.prod + u/2 ≤ k*(1/(z.K:ℝ)) → |value D a I A| ≤ prices u I k

namespace Ready
variable (h : Ready z ref mark x y D a t cap seed L prices)
include h

theorem update (he : L = J ++ I) (hx : X.wide z.n)
    (hc : Covers D a t (1/z.K) J I (view z.n cap X))
    (l : List ℕ) (hp : l.all (checkPrice z ref mark I) = true) :
    (readjust z ref mark x y I X l).wide z.n ∧
    Covers D a t (1/z.K) J I (view z.n cap (readjust z ref mark x y I X l)) := by
  induction l with
  | nil => exact ⟨hx,hc⟩
  | cons u l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨hw,hs⟩ := ih hp.2
    let X' := readjust z ref mark x y I X l
    let A := (Lower.coeff z ref mark u I).1
    let B := (Lower.coeff z ref mark u I).2
    let j := z.gate I + ceilQuot (u*z.K) 2
    have hu := price_ok z ref mark hp.1
    have hh {k : ℕ} (hk : k < z.n) :=
      lane_head hk hw (quote_small z.n A B x y) j
    rw [readjust]
    change (refresh z.n j A B x y X').wide z.n ∧
      Covers D a t (1/z.K) J I (view z.n cap (refresh z.n j A B x y X'))
    constructor
    · constructor
      · intro k hk
        rw [refresh,(hh hk).1]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hw.1 k hk)
        · exact hw.1 k hk
      · intro k hk
        rw [refresh,(hh hk).2]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hw.2 k hk)
        · exact hw.2 k hk
    intro T ha hact k hk
    have ho : ∀ p ∈ I, 3 ≤ p := fun p hm => h.odd p (by rw [he]; exact List.mem_append_right _ hm)
    have hp' : 0 < I.prod := by
      clear * - ho
      induction I with
      | nil => simp
      | cons p I ih =>
        have := ho p List.mem_cons_self
        rw [List.prod_cons]
        exact Nat.mul_pos (by omega) (ih fun p hm => ho p (List.mem_cons_of_mem _ hm))
    have hn : 0 ≤ D.logProduct T := by
      unfold Sample.logProduct
      apply add_nonneg (log_natCast_nonneg _)
      clear * - T
      induction T with
      | nil => simp
      | cons p T ih => simpa using add_nonneg (log_natCast_nonneg p) ih
    have hi := covers_range z h.valid h.tables k
      (hk.trans ((sub_le_self _ hn).trans h.time))
    have hv := hs T ha hact k hk
    rw [view_at _ _ hi] at hv
    rw [refresh,view_at _ _ hi,(hh hi).1,(hh hi).2]
    by_cases hj : j ≤ k
    · have hk' : log I.prod + u/2 ≤ k*(1/(z.K:ℝ)) := by
        have hpos := h.tables.pos
        apply le_trans (add_le_add_left (log_bound hp' hpos hu.shift) _)
        rw [← div_eq_mul_one_div]
        have hj' : 2*(z.gate I:ℝ) + u*z.K ≤ 2*k := by
          exact_mod_cast (show 2*z.gate I+u*z.K ≤ 2*k by
            unfold j ceilQuot at hj
            omega)
        field_simp
        linarith only [hj']
      have hb := (h.charge he ha hk u hk').trans
        ((h.major u).quote_bound h.tables ho hu.charge hu.sizeA hu.sizeB hi)
      rw [ite_eq_left hj,ite_eq_left hj,val_min,val_min]
      exact ⟨le_min hv.1 ((le_abs_self _).trans hb),le_min (hv.2.trans (min_le_left _ _))
        (le_min (hv.2.trans (min_le_right _ _)) ((neg_le_abs _).trans hb))⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact hv

theorem replay_ok (he : L = J ++ I) (hc : check z ref mark x y I = true) :
    Covers D a t (1/z.K) J I (view z.n cap (replay z ref mark x y I)) := by
  have hc' : capInt ref < lim := by cases ref <;> decide
  induction I generalizing J with
  | nil =>
    have hb : Lower.seed z ref < lim := by
      obtain ⟨_,_,_,_,_,h₁,h₂⟩ := valid_spec z h.valid
      cases ref
      · exact h₂
      · exact h₁
    have hx : (Lanes.start z.n (capInt ref) (Lower.seed z ref)).bounded z.n :=
      ⟨fits_fill _ hb,fits_fill _ hc'⟩
    rw [List.append_nil] at he
    subst J
    exact (h.update (by simp) hx.wide
      (h.start.guards h.time (guards_start hc' hb h.top h.seed_le
        (covers_range z h.valid h.tables))) saves hc).2
  | cons p I ih =>
    simp only [check,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := z.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid z.n h.pos (replay z ref mark x y I)
    obtain ⟨ha,hj⟩ := hr.bounds h.tables.pos
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hc' hr.upper h.top (covers_range z h.valid h.tables) (z.shift p))
    rw [replay]
    split
    · rename_i hp
      rw [ite_eq_left hp] at hc
      exact (h.update he (step_wide hx hx.wide hc' hr.upper _) h₂ saves hc.2).2
    · exact h₂

end Ready
end SpectralChen.Resolvent.Finite.Lower
#print axioms SpectralChen.Resolvent.Finite.Lower.Ready.replay_ok
