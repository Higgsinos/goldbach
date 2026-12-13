import SpectralChen.CubatureBalance
import SpectralChen.CubatureSlabs
import SpectralChen.CubatureTangent

/-!
# The real cost certified by a single leaf
-/

noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Shape Wave

variable {v : T}

def T.mid (v : T) := point v.real (centroid v.wt)

theorem mid_pos (h : Active v.real v.wt) : 0 < len v.mid := by
  have hp (i) : 0 < weights v.wt i :=
    add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  exact h.positive (centroid_barycentric h.w_pos)
    (fun i => div_pos (hp i) (Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty))

theorem even_eq (hv : Domain v) (h : Active v.real v.wt)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (hg : linearOn v.real (G x y)) (hr : linearOn v.real (R x y)) :
    evenTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2 x y =
      5 * (v.even t u:ℝ) / ((v.length v.cent:ℝ)*D*v.factor) := by
  have b := centered h
  change (G x y v.mid - R x y v.mid)/(2*a) = _
  rw [T.even,Int.cast_mul,Int.cast_sub,b.cross hv ht hu hg,b.reflected hv ht hu hr,b.length hv]
  have hs := mid_pos h
  have he := b.pos
  have hd := Dpos
  unfold T.mid at hs ⊢
  unfold a
  field_simp
  ring

theorem odd_eq (hv : Domain v) (h : Active v.real v.wt)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (hg : linearOn v.real (G x y)) (hr : linearOn v.real (R x y))
    (hm : linearOn v.real (m x)) (hn : linearOn v.real (m y)) :
    oddTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2 x y =
      5 * (v.odd t u:ℝ) / ((v.length v.cent:ℝ)*D*v.factor) := by
  have b := centered h
  change (G x y v.mid + R x y v.mid)/(2*a) - m x v.mid * m y v.mid / (a * len v.mid) = _
  simp only [T.odd,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,b.cross hv ht hu hg,
    b.reflected hv ht hu hr,b.length hv,b.mass hv ht hm,b.mass hv hu hn]
  have hs := mid_pos h
  have he := b.pos
  have hd := Dpos
  unfold T.mid at hs ⊢
  unfold a
  field_simp
  ring

theorem leaf_upper (hv : Domain v) (h : Active v.real v.wt)
    {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    bound v.real v.wt (param k) (param j) ≤ (v.cap k j:ℝ) / scale := by
  have b := centered h
  have hs : 0 < (v.length v.cent:ℝ) := by
    rw [b.length hv]
    exact mul_pos (mul_pos Dpos b.pos) (mid_pos h)
  have E := support_bound hk b.pos hs v.even
    (evenTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2)
    (even_eq hv h lo_eq lo_eq h.Gaa h.Raa) (even_eq hv h lo_eq hi_eq h.Gab h.Rab)
    (even_eq hv h hi_eq hi_eq h.Gbb h.Rbb)
  have O := support_bound hj b.pos hs v.odd
    (oddTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2)
    (odd_eq hv h lo_eq lo_eq h.Gaa h.Raa h.ma h.ma)
    (odd_eq hv h lo_eq hi_eq h.Gab h.Rab h.ma h.mb)
    (odd_eq hv h hi_eq hi_eq h.Gbb h.Rbb h.mb h.mb)
  rw [le_div_iff₀ Spos,T.cap,Int.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add E O)
  unfold bound cap T.mid T.factor
  ring

theorem cell_bound {k j : ℕ} {path : List Plane} (h : v.ok path k j = true) :
    CellBound v.real ((v.score k j:ℝ)/scale) := by
  simp only [T.ok,Bool.and_eq_true] at h
  have hv := domain h.1.1.1.2
  have ha := affinity h.1.1.2 hv
  by_cases hk : k = 0
  · simp only [hk,ite_true,decide_eq_true_eq] at h
    exact .skip ha hv.lengths hv.interior (skipped hv ha h.2.2 h.2.1)
      (by simp [T.score,hk])
  simp only [hk,ite_false,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := regular hv ha h.2.2
  have h₂ := Nat.pos_of_ne_zero hk
  simp only [T.score,hk,ite_false]
  exact .active v.wt (param k) (param j) h₁ (.inl (param_pos h₂)) (.inl (param_pos h.2.1))
    (leaf_upper hv h₁ h₂ h.2.1)

end SpectralChen.Endpoint.Mesh
