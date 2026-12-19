import SpectralChen.Transfer.GlobalResolventMicroShift

noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes
open Middle (rest)
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
variable {d k : ℕ} {P I J : List ℕ} {F : Fee} {A y x : ℝ} {f : ℕ → ℝ}

theorem many_rates
    (h : ∀ d : ℕ, 0 < d → A*f d ≤ F.eval (x+log d/32) (1/√d) y)
    (hx : 0 ≤ x) (hi : ∀ p ∈ I, gentle p) (hd : 0 < d) :
    A*expand f I d ≤ (F.iterate I).eval (x+log d/32) (1/√d) y := by
  induction I generalizing d with
  | nil => exact h d hd
  | cons p I ih =>
    have hp := hi p List.mem_cons_self
    have hi' := fun q hq => hi q (List.mem_cons_of_mem p hq)
    have hl := ih hi' hd
    have hu := ih hi' (Nat.mul_pos hp.1 hd)
    rw [expand,mul_add,Fee.iterate,Fee.eval_add]
    apply add_le_add hl
    apply hu.trans
    have hp' := hp.1
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),sqrt_mul (by positivity),
      show x+(log p+log d)/32 = x + log d/32 + log p/32 by ring,
      show 1/(√p*√d) = (1:ℝ)/√d/√p by ring]
    exact Fee.eval_shift _ hp (add_nonneg hx (div_nonneg (log_natCast_nonneg _) (by norm_num)))
      (by positivity)

theorem all_gentle {i : ℕ} (hi : i ≤ 8) :
    ∀ p ∈ Lower.segment i, gentle p := by
  have test : ∀ p ∈ Lower.segment 8, gentle p := by
    unfold gentle
    decide +kernel
  exact fun p hp => test p (List.drop_sublist_drop_left opening (by omega : 29-8 ≤ 29-i) |>.subset hp)

theorem suffix (h : Lower.segment k = J ++ I) : Lower.segment I.length = I := by
  have hsub : I <:+ opening := by
    have hk : I <:+ Lower.segment k := ⟨J,h.symm⟩
    exact hk.trans (List.drop_suffix _ _)
  obtain ⟨L,hl⟩ := hsub
  have hlen : opening.length = 29 := rfl
  unfold Lower.segment
  rw [←hl] at hlen ⊢
  rw [List.length_append] at hlen
  rw [show 29-I.length=L.length by omega,List.drop_left]

theorem fee_cover {p : Row} {m : ℕ} (hi : ∀ q ∈ I, gentle q) (hx : 0 ≤ x)
    (h : ∀ d : ℕ, 0 < d → A*f d ≤ (startFee p m I).eval (x+log d/32) (1/√d) y) :
    A*expand f (rest I) (anchor I) ≤ (refFee p m I).eval x 1 y := by
  have he : ∀ q ∈ rest I, gentle q := by
    unfold rest
    split
    · rename_i hI
      exact fun q hq => hi q (by rw [hI]; exact List.mem_append_left _ hq)
    · exact hi
  have hr {d : ℕ} (hd : 0 < d) := many_rates h hx he hd
  unfold rest at hr
  unfold anchor refFee rest
  split
  · rename_i he
    have hm : gentle 3 := by unfold gentle; decide +kernel
    have ht := hr (by decide : 0 < 3)
    rw [ite_eq_left he] at ht
    exact ht.trans (Fee.eval_shift _ hm hx zero_le_one)
  · rename_i he
    have ht := hr (by decide : 0 < 1)
    rw [ite_eq_right he] at ht
    simpa using ht

end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.fee_cover
