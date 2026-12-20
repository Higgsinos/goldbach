import Chen.Estimates.Early.ReciprocalMicroCurve
import Chen.Estimates.Early.ReciprocalMicroGeometry
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {c : Cell} {p q r s z y d l D u N w C T H : ℕ}

lemma Curve.denom (h : Curve y w n H) (ht : t < 105) (hk : k < n) (hm : k < 512)
    (hz : lane32 w 0 = 0) :
    (∑ j ∈ range (834-y), (masked t (y+j):ℝ)/E * lane32 w (k-j)) ≤
        (score t:ℝ)/15 * atN R H k := by
  have hw : (∑ j ∈ range (834-y), masked t (y+j) * lane32 w (k-j)) * 15
        ≤ atN R H k * (score t * E) := by
    refine le_trans ?_ (h.spec ht hk)
    apply Nat.mul_le_mul_right
    apply sum_le_sum
    intro j hj
    by_cases hj' : j ≤ k
    · apply le_trans _ (single_le_sum (f:=fun l => if j+l=k then masked t (y+j) * lane32 w l else 0)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : k-j<512)))
      simp [Nat.add_sub_cancel' hj']
    · simp [Nat.sub_eq_zero_of_le (by omega : k ≤ j),hz]
  simp_rw [div_mul_eq_mul_div,←sum_div]
  rw [div_le_iff₀ E_pos]
  have hw' : (∑ j ∈ range (834-y), (masked t (y+j):ℝ)*lane32 w (k-j)) * 15
        ≤ atN R H k * ((score t:ℝ) * E) := by exact_mod_cast hw
  linarith

def atom (c : Cell) (N q r s : ℕ) : ℝ := (E:ℝ)/s *
  (c.G (log r)*c.G (log s)*(arg N q r s*c.W (arg N q r s))*test N (q*r*s))

lemma atom_bound (hw : Window c N D u w) (hn : 0 < N)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk : D < bin q + bin r + bin s + 1024) : atom c N q r s ≤
      1/(s:ℝ)*lane32 w (D-(bin q+bin r+bin s)) := by
  have he := E_pos
  have gx := c.G_bounds (log r)
  have gy := c.G_bounds (log s)
  have gg : c.G (log r) * c.G (log s) ≤ 1 := mul_le_one₀ gx.2 gy.1 gy.2
  have ht : test N (q*r*s) ≤ 1 := by unfold test; split <;> norm_num
  have htp : 0 ≤ test N (q*r*s) := by unfold test; split <;> norm_num
  have hxp : 0 ≤ arg N q r s*c.W (arg N q r s) :=
    mul_nonneg (by unfold arg; positivity) (c.W_bounds _).1
  unfold atom
  apply le_trans (b:=(E:ℝ)/s*((lane32 w (D-(bin q+bin r+bin s)):ℝ)/E))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ((mul_le_of_le_one_right (mul_nonneg (mul_nonneg gx.1 gy.1) hxp) ht).trans
      (mul_le_of_le_one_left hxp gg)).trans (win_point hw hn hq hr hs hk)
  · have := hs.pos
    exact le_of_eq (by field_simp)

def clipped (c : Cell) := c.long.filter fun s => bin s < 834

lemma inner (hc : GridBox c z y d 1) (hw : Window c N D u w) (hn : 0 < N)
    (h : Curve y w n H) (hk : D-z-2*y < n) (hu : D-z-2*y < 512)
    (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    (∑ s ∈ clipped c, atom c N q r s) ≤
      (score N:ℝ)/15 * atN R H (D-bin q-bin r-y) := by
  obtain ⟨hq,hq',-⟩ := hc.short_spec hq
  obtain ⟨hr,hr',-⟩ := hc.long_spec hr
  obtain ⟨he,ht⟩ := turn_spec N q r hq
    (prime_seven hq (hc.zlow.trans hq')) hr (prime_seven hr (by have := hc.ylow;omega))
  let k := D-bin q-bin r-y
  have hb : k ≤ D-z-2*y := by unfold k; omega
  rw [←he]
  apply le_trans _ (h.denom (t:=turn N (q*r))
    (Nat.mod_lt _ (by decide : 0 < 105)) (hb.trans_lt hk) (hb.trans_lt hu) (window_zero hw))
  let S := (clipped c).filter fun s => pass N (q*r*s)
  have hS : ∀ s ∈ S, s.Prime ∧ y ≤ bin s ∧ bin s < 834 ∧ pass (turn N (q*r)) (cls s) := by
    intro s hs
    obtain ⟨hs,hp⟩ := mem_filter.mp hs
    obtain ⟨hs,hb⟩ := mem_filter.mp hs
    obtain ⟨hs,hy,-⟩ := hc.long_spec hs
    exact ⟨hs,hy,hb,ht s hp⟩
  have hsub : (∑ s ∈ clipped c, atom c N q r s) = ∑ s ∈ S, atom c N q r s := by
    symm
    refine sum_subset (filter_subset _ _) fun s hs h' => ?_
    have hh : ¬pass N (q*r*s) := fun h => h' (mem_filter.mpr ⟨hs,h⟩)
    simp [atom,test,hh]
  rw [hsub,←sum_fiberwise_of_maps_to (t:=range (834-y)) (g:=fun s => bin s-y)
    (fun s hs => mem_range.mpr (by have := hS s hs; omega))]
  refine sum_le_sum fun j hj => ?_
  let U := group S y j
  have hU : ∀ s ∈ U, s.Prime ∧ bin s = y+j ∧ pass (turn N (q*r)) (cls s) := by
    intro s hs
    obtain ⟨hs,hj⟩ := mem_filter.mp hs
    obtain ⟨hs,hy,-,hp⟩ := hS s hs
    exact ⟨hs,by omega,hp⟩
  have hj' := mem_range.mp hj
  have hh : (∑ s ∈ U, 1/(s:ℝ)) ≤ (masked (turn N (q*r)) (y+j):ℝ)/E := by
    apply masked_bound (by have := hc.ylow; omega) (by omega)
    intro s hs
    obtain ⟨hs,he,hp⟩ := hU s hs
    rw [←he]
    exact ⟨hs,hp,bin_exp hs⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (lane32 w (k-j))))
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,he,-⟩ := hU s hs
  rw [show k-j=D-(bin q+bin r+bin s) by unfold k; omega]
  exact atom_bound hw hn hq hr hs (by omega)

end SignedReflection.Reciprocal.Micro
