import SpectralChen.Clocks.GlobalLaneOrder
import SpectralChen.Clocks.GlobalLaneView

/-! A self-contained check of any finite number of directed sweeps.
A cell can use more sweeps if its resolution demands it. -/
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent.Finite SpectralChen.SignedStep Real

variable {X Y : Pair} {cap w H z : ℝ} {n c a j k m : ℕ}

theorem view_le (h : Pair.le n X Y) (cap : ℝ) :
    view n cap X ≤ view n cap Y := by
  intro k
  by_cases hk : k < n
  · rw [view_at _ _ hk,view_at _ _ hk]
    exact ⟨val_mono (h k hk).1,min_le_min le_rfl (val_mono (h k hk).2)⟩
  simp [view,hk]

theorem block_bound {X Y : Bounds} (hx : Valid cap X) (hy : Valid cap Y)
    (hz : z ≤ val a) (j : ℕ) :
    block cap z j X Y ≤ block cap (val a) j X Y := by
  intro i
  have hi := hx i
  have hj := hy (i-j)
  have hp := hi.2.1.trans hi.2.2
  unfold block bump
  split
  · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (add_nonneg hi.1 hj.2.1)),
      min_le_min le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hz (add_nonneg hi.2.1 hj.1)))⟩
  · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (add_nonneg hi.1 hp)),le_rfl⟩

theorem view_cross (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S)
    (hcap : 0 ≤ cap) (hce : cap ≤ val c) (hz : z ≤ val a)
    (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) (j m : ℕ) :
    Guards w H (block cap z j (view n cap X) (view n cap (cross n c a j X m)))
      (view n cap (cross n c a j X m)) := by
  intro k hk
  have ht := view_move hx (cross_wide hx hc ha j m) hc ha hce (hmax k hk) j
  exact (block_bound (view_valid n hcap X) (view_valid _ hcap _) hz j k).trans
    (ht.trans (view_le (cross_le hx hc ha j m) cap k))

theorem log_lower {x : ℝ} (hx : 0 ≤ x) : x - x^2/2 ≤ log (1+x) := by
  let f := fun t : ℝ => log (1+t) - (t - t^2/2)
  have fd : ∀ t ∈ Set.Ici (0:ℝ), HasDerivAt f (1/(1+t) - (1-2*t/2)) t := by
    intro t ht
    have hp : 0 < 1+t := by linarith only [show 0 ≤ t from ht]
    have h := (hasDerivAt_id' t)
    convert (((h.const_add 1).log hp.ne').sub (h.sub ((h.pow 2).div_const 2))) using 1
    simp
  have hm : MonotoneOn f (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (fd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (fd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hh : t ∈ Set.Ici (0:ℝ) := interior_subset ht
      have hp : 0 < 1+t := by linarith only [show 0 ≤ t from hh]
      rw [(fd t hh).deriv]
      field_simp
      nlinarith [sq_nonneg t]
  have z := hm (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl) (show x ∈ Set.Ici (0:ℝ) from hx) hx
  simpa [f,sub_nonneg] using z

theorem exp_price (hp : 2*S*m + a^2 ≤ 2*S*a) :
    exp (val m) - 1 ≤ val a := by
  have h : 2*(S:ℝ)*m + (a:ℝ)^2 ≤ 2*(S:ℝ)*a := by exact_mod_cast hp
  have hh : val m ≤ val a - val a^2/2 := by
    have := positive
    unfold val
    field_simp
    nlinarith only [h]
  have hv := (hh.trans (log_lower (val_nonneg a)))
  rw [le_log_iff_exp_le (by linarith [val_nonneg a])] at hv
  linarith

def price (m : ℕ) := m + (m*m + 2*(S-2*m)-1)/(2*(S-2*m))
def pays (m : ℕ) := decide (price m ≤ S ∧ 2*S*m + (price m)^2 ≤ 2*S*price m)

#print axioms view_cross
#print axioms exp_price
end SpectralChen.Lanes
