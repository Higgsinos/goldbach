import Chen.Intervals.S678.S678Data
import SpectralChen.Prime.GlobalMiddleGeometry

/-! Uniform interpretation of Euler and exponential entries. -/
noncomputable section
namespace SignedReflection.Reciprocal.Lower
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V)
open S09 (Row)
open Clock (P)
open Real SignedReflection.Targets
set_option maxHeartbeats 1200000

def norm (n : ℕ) : ℝ := (n:ℝ) / C
theorem scale_pos : 0 < (C:ℝ) := by norm_num [C]
theorem norm_nn (n : ℕ) : 0 ≤ norm n :=
  div_nonneg (Nat.cast_nonneg _) scale_pos.le
theorem norm_pos {n : ℕ} (hn : 0 < n) : 0 < norm n :=
  div_pos (Nat.cast_pos.mpr hn) scale_pos

theorem norm_exp {a b u : ℕ} (hb : 0 < b) (h : C*prec ≤ u*lower a b) :
    exp (-((a:ℝ)/b)) ≤ norm u := by
  rw [norm,le_div_iff₀ scale_pos,mul_comm]
  exact inverse_bound hb h

theorem priceLo {i a : ℕ} (G : GRH) (hi : 128 ≤ i) (h : lowerOK i a = true) :
    norm a ≤ v (P ((i:ℝ)/32) ++ seven) := by
  have he : (128:ℝ) ≤ i := by exact_mod_cast hi
  unfold lowerOK at h
  split at h
  · obtain ⟨x,hx,hp⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
    apply le_trans _ (Small.v_checked hx (by linarith) (by rw [hp.1]))
    rw [norm,show (C:ℝ) = 10^10 by norm_num [C]]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hp.2) (by positivity)
  · rename_i hj
    have hi' : (316:ℝ) ≤ i := by exact_mod_cast le_of_not_gt hj
    apply le_trans _ (Grid.v_lower G (show 9.875 ≤ (i:ℝ)/32 by linarith))
    have hh : (1000:ℝ)*i*a ≤ 738*32*C := by exact_mod_cast of_decide_eq_true h
    have hh' := scale_pos
    have hi₀ : (0:ℝ) < i := by linarith
    unfold norm
    field_simp
    linarith only [hh]

theorem priceHi {i a : ℕ} (G : GRH) (hi : 128 ≤ i) (h : upperOK i a = true) :
    v (P ((i:ℝ)/32) ++ seven) ≤ norm a := by
  have he : (128:ℝ) ≤ i := by exact_mod_cast hi
  unfold upperOK at h
  split at h
  · obtain ⟨x,hx,hp⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
    apply (Small.v_upper_checked hx (by linarith : 4 ≤ (i:ℝ)/32) (by rw [hp.1])).trans
    rw [norm,show (C:ℝ) = 10^10 by norm_num [C]]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp.2) (by positivity)
  rename_i hj
  have hi' : (316:ℝ) ≤ i := by exact_mod_cast le_of_not_gt hj
  have hi₀ : (0:ℝ) < i := by linarith
  have hh' := scale_pos
  split at h
  · rename_i ha
    have hu : (100:ℝ)*i ≤ 1386*32 := by exact_mod_cast ha
    apply (Small.middle_upper G (show 9.875 ≤ (i:ℝ)/32 by linarith) (by linarith)).trans
    have hh : (743:ℝ)*32*C ≤ 1000*i*a := by exact_mod_cast of_decide_eq_true h
    unfold norm
    field_simp
    linarith only [hh]
  rename_i ha
  have hu : (1386:ℝ)*32 < 100*i := by exact_mod_cast lt_of_not_ge ha
  apply (Small.upper_tail G (show 13.86 ≤ (i:ℝ)/32 by linarith)).trans
  have hh : (7445:ℝ)*32*C ≤ 10000*i*a := by exact_mod_cast of_decide_eq_true h
  unfold norm
  field_simp
  linarith only [hh]

structure Place (r : Row) (z : OpeningGroup) (t : Quote) : Prop where
  low : 56*128 ≤ r.lo
  high : r.hi ≤ 106*128
  zmin : 624 ≤ r.iz
  zmax : 10*r.iz ≤ r.lo
  ymin : 32*r.hi ≤ 100*r.iy
  sum : 2*(r.iy+r.iz) ≤ r.lo
  cover : r.hi ≤ r.iz+3*r.iy
  grid : z.K = 32
  den : z.d = 256
  hi : r.hi ≤ 128*z.H
  gap : 256*z.G + 2*r.hi*z.d ≤ (r.lo+4*r.iy)*z.d
  refl : r.iz ≤ 4*t.j
  time : 20*t.j ≤ r.lo
  fits : r.k z < z.n
  k : 256*r.k z = r.lo*z.K
  i : 128*r.lower z = r.iz*z.K
  j : 128*r.upper z = r.iy*z.K
  band : r.lower z < r.upper z
  top : r.upper z ≤ r.k z
  cut : r.iz = r.iz/4*4
  pos : 0 < t.v
  density : 6*128*C ≤ r.lo*t.v
  decay : C*prec ≤ t.e*lower r.iz 128
  loOK : lowerOK (r.iz/4) t.v = true
  hiOK : upperOK t.j t.w = true

variable {r : Row} {t : Quote} {z : OpeningGroup} {N : ℕ}

theorem certified (hr : r ∈ region) :
    idx r < (if high r then 7 else 8) ∧
    Place r (group (high r) (idx r)) (ticket r) ∧
    spec (high r) r (group (high r) (idx r)) (ticket r) = true := by
  have ht := List.all_eq_true.mp checked r hr
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,shape] at ht
  obtain ⟨⟨⟨⟨hi,a,b,c,d,e,f,g,i,j,k,l,m,n,o,q,u,v,w,x,y,pp,rr,ss⟩,hh⟩,h₁⟩,h₂⟩ := ht
  exact ⟨hi,⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,q,u,v,w,x,y,pp,rr,ss,h₁,h₂⟩,hh⟩

namespace Place
variable (p : Place r z t)
include p

theorem Z_eq : (r.iz:ℝ)/128 = (↑(r.iz/4:ℕ):ℝ)/32 := by
  have h : (r.iz:ℝ) = ↑(r.iz/4:ℕ)*4 := by exact_mod_cast p.cut
  linarith

theorem boundLo (G : GRH) : norm t.v ≤ v (P ((r.iz:ℝ)/128) ++ seven) := by
  rw [p.Z_eq]
  exact priceLo G (by have := p.zmin; omega) p.loOK

theorem boundHi (G : GRH) : v (P ((t.j:ℝ)/32) ++ seven) ≤ norm t.w :=
  priceHi G (by have := p.refl; have := p.zmin; omega) p.hiOK

theorem costExp : exp (-((r.iz:ℝ)/128)) ≤ norm t.e := by
  simpa using norm_exp (by decide : 0 < 128) p.decay

theorem shape_of (G : GRH) (hn : 4 ≤ N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    Middle.Shape N (r.iz/128) (r.iy/128) := by
  have h₁ : (56:ℝ)*128 ≤ r.lo := by exact_mod_cast p.low
  have h₂ : (r.hi:ℝ) ≤ 106*128 := by exact_mod_cast p.high
  have h₃ : (624:ℝ) ≤ r.iz := by exact_mod_cast p.zmin
  have h₄ : (10:ℝ)*r.iz ≤ r.lo := by exact_mod_cast p.zmax
  have h₅ : (32:ℝ)*r.hi ≤ 100*r.iy := by exact_mod_cast p.ymin
  have h₆ : (2:ℝ)*(r.iy+r.iz) ≤ r.lo := by exact_mod_cast p.sum
  refine ⟨hn,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  apply le_trans _ (mul_le_mul ha (p.boundLo G) (norm_nn _) (log_natCast_nonneg N))
  have ht : (6:ℝ)*128*C ≤ r.lo*t.v := by exact_mod_cast p.density
  have hC := scale_pos
  unfold norm
  field_simp
  linarith only [ht]

end Place
#print axioms Place.shape_of
#print axioms certified
end SignedReflection.Reciprocal.Lower
