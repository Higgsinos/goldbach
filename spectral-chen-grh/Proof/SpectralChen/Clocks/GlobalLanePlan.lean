import SpectralChen.Clocks.GlobalLaneGuard
import SpectralChen.Reflection.GlobalOrderedBinCost

/-! Common signed propagation on a whole interval of logarithmic cutoffs.
At the endpoint the residual mass is charged at the largest shift. -/
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent.Finite SpectralChen.Intervals.Rows.Ordered.Grid

def firstBin (K : ℕ) := K*153/32

def lengthTo (K r : ℕ) := r - firstBin K

def planAux (K : ℕ) : ℕ → Charges
  | 0 => []
  | i+1 =>
    let j := firstBin K + (i+1)
    (j,val (tick K j)) :: planAux K i

def plan (K r : ℕ) : Charges :=
  (r,val (extra K r)) :: planAux K (lengthTo K r)

def stream (n c m K : ℕ) (X : Pair) : ℕ → Pair
  | 0 => X
  | i+1 =>
    let j := firstBin K + (i+1)
    cross n c (price (tick K j)) j (stream n c m K X i) m

def validStream (n c m K : ℕ) (X : Pair) : ℕ → Bool
  | 0 => X.check n
  | i+1 =>
    validStream n c m K X i &&
      pays (tick K (firstBin K+(i+1))) && (stream n c m K X (i+1)).check n

def finish (n c m K : ℕ) (X : Pair) (r : ℕ) :=
  cross n c (price (extra K r)) r (stream n c m K X (lengthTo K r)) 1

variable {X : Pair} {cap w H : ℝ} {n c m K i j r : ℕ}

theorem planAux_sorted {a : ℕ × ℝ} (h : a ∈ planAux K i) :
    a.1 ≤ firstBin K + i := by
  induction i with
  | zero => simp [planAux] at h
  | succ i ih =>
    simp only [planAux,List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · exact (ih h).trans (by omega)

theorem validStream.le (hv : validStream n c m K X i = true) (hj : j ≤ i) :
    validStream n c m K X j = true := by
  induction i with
  | zero => rwa [show j=0 by omega]
  | succ i ih =>
    rcases eq_or_lt_of_le hj with rfl|hj
    · exact hv
    simp only [validStream,Bool.and_eq_true] at hv
    exact ih hv.1.1 (by omega)

theorem stream_guard (hc : c < lim) (hcap : 0 ≤ cap) (hce : cap ≤ val c)
    (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) (hv : validStream n c m K X i = true) :
    Guarded cap w H (view n cap X) (planAux K i) (view n cap (stream n c m K X i)) ∧
      (stream n c m K X i).bounded n := by
  induction i with
  | zero => exact ⟨.nil (view_valid _ hcap _),Pair.check_spec hv⟩
  | succ i ih =>
    simp only [validStream,Bool.and_eq_true,pays,decide_eq_true_eq] at hv
    obtain ⟨⟨ht,ha,hpay⟩,hq⟩ := hv
    obtain ⟨hprev,hb⟩ := ih ht
    refine ⟨.cons hprev (val_nonneg _) (fun a ha =>
      (planAux_sorted ha).trans (by omega)) (view_valid _ hcap _) ?_,Pair.check_spec hq⟩
    exact view_cross hb hc ha hcap hce (exp_price hpay) hmax _ _

theorem finish_guard (hc : c < lim) (hcap : 0 ≤ cap) (hce : cap ≤ val c)
    (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) (hr : firstBin K ≤ r)
    (hv : validStream n c m K X i = true) (hi : lengthTo K r ≤ i)
    (he : pays (extra K r) = true) :
    Guarded cap w H (view n cap X) (plan K r) (view n cap (finish n c m K X r)) := by
  obtain ⟨hprev,hb⟩ := stream_guard hc hcap hce hmax (validStream.le hv hi)
  rw [pays,decide_eq_true_eq] at he
  refine .cons hprev (val_nonneg _) (fun a ha =>
    (planAux_sorted ha).trans ?_) (view_valid _ hcap _) ?_
  · unfold lengthTo
    omega
  · exact view_cross hb hc he.1 hcap hce (exp_price he.2) hmax _ _

#print axioms finish_guard
end SpectralChen.Lanes
