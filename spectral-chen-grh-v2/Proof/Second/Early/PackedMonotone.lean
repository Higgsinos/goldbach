import Second.Early.PackedEnvelope

namespace Second.Early
open SpectralChen.Lanes Second.Flow
theorem envelopeLoop_le {n x : ℕ} (hx : ∀ i < n,lane x i < 2*lim)
    (k i a : ℕ) (hi : i < n) (ha : a ≤ i) (hgap : i-a < 2^k) :
    lane (envelopeLoop n k x) i ≤ lane x a := by
  induction k generalizing i a with
  | zero =>
    have he : a=i := by simp at hgap; omega
    subst a
    exact le_rfl
  | succ k ih =>
    have hh : ∀ v < n,lane (envelopeLoop n k x) v < 2*lim := by
      intro v hv
      obtain ⟨j,hj,he⟩ := envelopeLoop_witness hx k v hv
      rw [he]
      exact hx j (hj.trans_lt hv)
    rw [envelopeLoop,envelopeStep_spec hh hi]
    by_cases h : i-a < 2^k
    · have hprice := ih i a hi ha h
      split
      · exact (min_le_left _ _).trans hprice
      · exact hprice
    · have hstep : 2^k ≤ i := (Nat.le_of_not_gt h).trans (Nat.sub_le _ _)
      rw [ite_eq_left hstep]
      have hgap' : (i-2^k)-a < 2^k := by rw [Nat.pow_succ] at hgap; omega
      have hle : a ≤ i-2^k := by omega
      exact (min_le_right _ _).trans (ih (i-2^k) a ((Nat.sub_le _ _).trans_lt hi) hle hgap')

theorem envelopeLoop_antitone {n x : ℕ} (hx : ∀ i < n,lane x i < 2*lim)
    {i j : ℕ} (hi : i ≤ j) (hj : j < n) :
    lane (envelopeLoop n (n.log2+1) x) j ≤ lane (envelopeLoop n (n.log2+1) x) i := by
  obtain ⟨a,ha,he⟩ := envelopeLoop_witness hx (n.log2+1) i (hi.trans_lt hj)
  rw [he]
  exact envelopeLoop_le hx _ _ _ hj (ha.trans hi)
    ((Nat.sub_le _ _).trans_lt (hj.trans (Nat.lt_log2_self (n:=n))))

end Second.Early

