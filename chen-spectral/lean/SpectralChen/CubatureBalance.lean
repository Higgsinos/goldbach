import SpectralChen.CubatureRounding

/-!
# Recovering the Gram matrices at a weighted barycenter

The integer weights sum to e. All affine readings acquire the same
factor eD. Multiplication by the residual length clears the single
denominator from the projected constant mode.
-/

noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Shape Cubature Wave

structure Balance (v : T) (w : P → ℤ) (l : Vert → ℝ) (e : ℝ) : Prop where
  bary : Barycentric l
  pos : 0 < e
  matching : ∀ i, (w (v.atV i):ℝ) = l i * e

variable {v : T} {w : P → ℤ} {l : Vert → ℝ} {e : ℝ}

theorem Balance.read (b : Balance v w l e) (f : P → ℤ) (g : Triple → ℝ)
    (h : linearOn v.real g) (he : ∀ i, (f (v.atV i):ℝ) / D = g (v.real i)) :
    ((v.sum (fun p => w p * f p)):ℝ) = D * e * g (point v.real l) := by
  rw [T.sum_eq,h _ b.bary,blend,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,b.matching,← he]
  have hd := Dpos.ne'
  field_simp

theorem Balance.length (b : Balance v w l e) (hv : Domain v) :
    (v.length w : ℝ) = D * e * len (point v.real l) := by
  apply b.read (fun p => p.rem) len linear_length
  intro i
  rw [Int.cast_natCast,T.real,(hv.ordered i).len_eq]

theorem Balance.mass (b : Balance v w l e) (hv : Domain v)
    {t : ℕ} {u : ℝ} (ht : t / (D:ℝ) = u) (ha : linearOn v.real (m u)) :
    (v.mass w t : ℝ) = D * e * m u (point v.real l) := by
  subst u
  exact b.read (fun p => p.M t) _ ha (fun i => mass_eval (hv.ordered i) t)

theorem Balance.cross (b : Balance v w l e) (hv : Domain v)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (ha : linearOn v.real (G x y)) :
    (v.cross w t u : ℝ) = D * e * G x y (point v.real l) := by
  subst x y
  exact b.read (fun p => p.G t u) _ ha (fun i => cross_eval (hv.ordered i) t u)

theorem Balance.reflected (b : Balance v w l e) (hv : Domain v)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (ha : linearOn v.real (R x y)) :
    (v.reflected w t u : ℝ) = D * e * R x y (point v.real l) := by
  subst x y
  exact b.read (fun p => p.R t u) _ ha (fun i => reflected_eval (hv.ordered i) t u)

theorem central (v : T) : Balance v (fun _ => 1) center 4 :=
  ⟨center_coords,by norm_num,fun _ => by norm_num [center]⟩

theorem skipped (hv : Domain v) (ha : AffineData v.real) {t : ℕ}
    (ht : t = lo ∨ t = hi) (he : v.skip t) : Part.Vanish .full v.real center := by
  have hh : t / (D:ℝ) = a ∨ t / (D:ℝ) = b₀ := by
    rcases ht with rfl|rfl
    · exact Or.inl lo_eq
    · exact Or.inr hi_eq
  obtain ⟨hG,hM⟩ := Part.affine .full hh ha
  refine ⟨_,hh,?_⟩
  have hs := T.skip.eq_def v t
  rw [hs] at he
  have hr := congrArg (Int.cast (R := ℝ)) he
  simp only [Int.cast_mul,(central v).length hv,
    (central v).mass hv (t:=t) rfl hM,(central v).cross hv (t:=t) (u:=t) rfl rfl hG] at hr
  have hn : 0 < len (point v.real center) := by
    obtain ⟨i,hi⟩ := hv.interior
    rw [linear_length _ center_coords]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (center_coords.nonneg j) (hv.lengths j))
      ⟨i, Finset.mem_univ _,mul_pos (by norm_num [center]) hi⟩
  simp only [Part.diag,Part.quad,Part.avg,Cubature.gram]
  apply sub_eq_zero.mpr
  rw [eq_div_iff hn.ne']
  apply mul_left_cancel₀ (show (D:ℝ)^2*16 ≠ 0 by have := Dpos; positivity)
  linarith only [hr]

def T.factor (v : T) : ℝ := (∑ j, weights v.wt j) * scale

theorem centered (h : Active v.real v.wt) :
    Balance v v.cent (centroid v.wt) v.factor := by
  have hp (i) : 0 < weights v.wt i :=
    add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  have hq := Finset.sum_pos (s := Finset.univ) (fun i _ => hp i) Finset.univ_nonempty
  refine ⟨centroid_barycentric h.w_pos,mul_pos hq Spos,fun i => ?_⟩
  rw [centroid,T.factor,← mul_assoc,div_mul_cancel₀ _ hq.ne',T.cent,Int.cast_add,T.sum_eq]
  simp only [weights,T.wt,← Finset.sum_div,← add_div,div_mul_cancel₀ _ Spos.ne']

end SpectralChen.Endpoint.Mesh
