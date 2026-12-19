import SpectralChen.Transfer.GlobalResolventHead

/-! Transport requires no checks beyond the greatest tabulated time.
Outside the grid we supply an explicit upper envelope with second
component cap. Only the initial table needs to be antitone. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real SignedStep

inductive Guarded (cap w H : ℝ) (P : Bounds) : Charges → Bounds → Prop where
  | nil (hp : Valid cap P) : Guarded cap w H P [] P
  | cons {L : Charges} {R Q : Bounds} {M : ℝ} {j : ℕ}
      (hprev : Guarded cap w H P L R) (hM : 0 ≤ M) (hsorted : ∀ a ∈ L, a.1 ≤ j)
      (hq : Valid cap Q) (hblock : Guards w H (block cap (exp M - 1) j R Q) Q) :
      Guarded cap w H P ((j,M)::L) Q

variable {cap w H t s : ℝ} {P Q : Bounds} {L : Charges}

theorem Guarded.paid (hc : Guarded cap w H P L Q) (hw : 0 ≤ w) :
    ∃ Q' : Bounds, Paid cap P L Q' ∧ ∀ k : ℕ, k*w ≤ H/2 → Q' k = Q k := by
  induction hc with
  | nil hp => exact ⟨_,.nil hp,fun _ _ => rfl⟩
  | @cons L R Q M j hprev hM hj hq hb ih =>
    obtain ⟨R',hr',hr⟩ := ih
    let x := exp M-1
    have hx : 0 ≤ x := sub_nonneg.mpr (one_le_exp_iff.mpr hM)
    have hcap : 0 ≤ cap := (hq 0).2.1.trans (hq 0).2.2
    let Q' : Bounds := fun k =>
      if k*w ≤ H/2 then Q k else (bump x (R' k).1 cap,cap)
    have he : ∀ k : ℕ, k*w ≤ H/2 → Q' k = Q k := fun k hk => ite_eq_left hk
    have hv : Valid cap Q' := by
      intro k
      by_cases hk : k*w ≤ H/2
      · rw [he k hk]; exact hq k
      · dsimp only [Q']
        rw [ite_eq_right hk]
        have hpos := (hr'.valid k).1
        exact ⟨add_nonneg hpos (mul_nonneg hx (add_nonneg hpos hcap)),hcap,le_rfl⟩
    refine ⟨Q',.cons hr' hM hj hv ?_,he⟩
    intro k
    by_cases hk : k*w ≤ H/2
    · have hl : ((k-j:ℕ):ℝ)*w ≤ H/2 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k j)) hw).trans hk
      unfold block
      rw [he k hk,hr k hk,he (k-j) hl]
      exact hb k hk
    · have hk' : Q' k = (bump x (R' k).1 cap,cap) := ite_eq_right hk
      unfold block
      rw [hk']
      split
      · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hv (k-j)).2.2) hx),min_le_left _ _⟩
      · exact le_rfl

theorem Covers.guarded {D : Sample} {T J I B : List ℕ} {f : ℕ → ℕ}
    (hc : Covers D s t w (J ++ B) I P) (hs : 0 < s)
    (hr : T = J ++ (B ++ I)) (ho : ∀ p ∈ T, 3 ≤ p) (hc₀ : Cap D s cap T)
    (hp : Valid cap P) (ha : Antitone P)
    (hj : ∀ p ∈ B, log p ≤ f p*w) (hf : B.Pairwise (fun a b => f b ≤ f a))
    (hg : Guarded cap w H P L Q) (ht : ∀ u, tail u (charges f B) ≤ tail u L)
    (hw : 0 ≤ w) (hH : t ≤ H/2) :
    Covers D s t w J (B ++ I) Q := by
  obtain ⟨Q',hpay,hq⟩ := hg.paid hw
  exact (hc.transport hs hr ho hc₀ hp ha hj hf hpay ht).guards hH (fun k hk => (hq k hk).le)

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Covers.guarded
