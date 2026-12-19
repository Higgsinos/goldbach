import Chen.Intervals.S45.S45Geometry

noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.Lower (Quote C lowerOK upperOK norm norm_exp norm_nn scale_pos norm_pos priceLo priceHi)
open S09 (Row)
open Clock (P)
open Real SignedReflection.Targets
set_option maxHeartbeats 1800000

structure Place (r : Row) (z : OpeningGroup) (a : ℕ) (t : Quote) : Prop where
  low : 42*128 ≤ r.lo
  high : r.hi ≤ 56*128
  zmin : 512 ≤ r.iz
  zmax : 10*r.iz ≤ r.lo
  ymin : 32*r.hi ≤ 100*r.iy
  sum : 2*(r.iy+r.iz) ≤ r.lo
  cover : r.hi ≤ r.iz+3*r.iy
  grid : z.K = 32
  den : z.d = 256
  hi : r.hi ≤ 128*z.H
  gap : 256*z.G + r.hi*2*z.d ≤ (r.lo+4*r.iy)*z.d
  jmin : 156 ≤ t.j
  refl : r.iz ≤ 4*t.j
  time : 20*t.j ≤ r.lo
  fits : r.k z < z.n
  k : 256*r.k z ≤ r.lo*z.K
  i : 128*r.lower z = r.iz*z.K
  j : 128*r.upper z = r.iy*z.K
  cut : r.iz = r.iz/4*4
  band : 224 < r.upper z
  top : r.upper z ≤ r.k z
  start : 336 ≤ last r z
  stop : last r z ≤ r.upper z
  small : r.iz ≤ 7*128
  branch : (r.iz=520 ∧ a=15) ∨ (r.iz=552 ∧ a=20) ∨ (r.iz=624 ∧ a=29)
  two : 2 ≤ t.g
  prime : t.g*prec ≤ lower r.iz 128
  pos : 0 < t.v
  density : 6*128*C ≤ r.lo*t.v
  decay : C*prec ≤ t.e*lower r.iz 128
  tail : C*prec ≤ t.f*lower (last r z) 32
  weight : r.s ≤ z.W
  mass : z.m ≤ r.m
  ratio_ok : (10*C+11*t.e)*t.w*r.m ≤ 10*t.r*t.v*S
  loOK : lowerOK (r.iz/4) t.v = true
  hiOK : upperOK t.j t.w = true

variable {t : Quote} {z : OpeningGroup} {r : Row} {a b D X A N : ℕ}

structure Notes (r : Row) (z : OpeningGroup) (a : ℕ) (t : Quote) : Prop extends Place r z a t where
  valid : SpectralChen.Resolvent.Finite.Lower.valid z = true
  cert : SpectralChen.Resolvent.Finite.Lower.certificate z a = true
  first : passes r z a = true
  product : SpectralChen.Resolvent.Finite.Lower.accept z true false 29 degree t.j = true
  paid : pays (extra z.K t.j) = true
  anti : antiCheck z.n (ordinary r z a true) = true
  money : budget t r.hi (minus r z a) (marks r z t a) (partner r z t) = true

theorem notes (hr : r ∈ S45.rows) :
    Notes r (group (idx r)) (count (idx r)) (ticket r) := by
  have ht := List.all_eq_true.mp checked r hr
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,shape] at ht
  obtain ⟨⟨⟨hi,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33⟩,h₁⟩,h₂⟩ := ht
  have hp := List.all_eq_true.mp (replayed _ hi) r hr
  simp only [beq_self_eq_true,Bool.not_true,Bool.false_or] at hp
  unfold checkAt at hp
  simp only [Bool.and_eq_true] at hp
  exact ⟨⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,h₁,h₂⟩,
    SpectralChen.Resolvent.Finite.Lower.all_valid _ hi,
    SpectralChen.Resolvent.Finite.Lower.all_checked _ hi,
    hp.1.1.1.1,hp.1.1.1.2,hp.1.1.2,hp.1.2,hp.2⟩

namespace Place
variable (p : Place r z a t)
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
    Shape N (r.iz/128) (r.iy/128) := by
  have h₁ : (42:ℝ)*128 ≤ r.lo := by exact_mod_cast p.low
  have h₂ : (r.hi:ℝ) ≤ 56*128 := by exact_mod_cast p.high
  have h₃ : (512:ℝ) ≤ r.iz := by exact_mod_cast p.zmin
  have h₄ : (10:ℝ)*r.iz ≤ r.lo := by exact_mod_cast p.zmax
  have h₅ : (32:ℝ)*r.hi ≤ 100*r.iy := by exact_mod_cast p.ymin
  have h₆ : (2:ℝ)*(r.iy+r.iz) ≤ r.lo := by exact_mod_cast p.sum
  refine ⟨hn,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  apply le_trans _ (mul_le_mul ha (p.boundLo G) (norm_nn _) (log_natCast_nonneg N))
  have ht : (6:ℝ)*128*C ≤ r.lo*t.v := by exact_mod_cast p.density
  have hC := SignedReflection.Reciprocal.Lower.scale_pos
  unfold SignedReflection.Reciprocal.Lower.norm
  field_simp
  linarith only [ht]

end Place
theorem cap (p : budget t b D X A = true) :
    norm t.r * (1+val A) ≤ 0.4 := by
  unfold budget at p
  have h' : (5:ℝ)*t.r*(S+(A:ℝ)) ≤ 2*S*C := by exact_mod_cast (of_decide_eq_true p).1
  have hS := SpectralChen.Lanes.positive
  have hC := SignedReflection.Reciprocal.Lower.scale_pos
  unfold SignedReflection.Reciprocal.Lower.norm val
  field_simp
  linarith only [h']

theorem ticket_budget (hp : 0 < t.v) (p : budget t b D X A = true) :
    val D + units X / 2 + 1.5*((b:ℝ)/128)/norm t.v*(0.1*norm t.f)
    + norm t.r*(1+val A) ≤ 0.999 := by
  have hC := SignedReflection.Reciprocal.Lower.scale_pos
  have hS := SpectralChen.Lanes.positive
  have hV : 0 < (t.v:ℝ) := by positivity
  unfold budget at p
  have h' := (of_decide_eq_true p).2
  have hc : (1000:ℝ)*((2*D*S+X)*(50*128*t.v*C) +
      128*t.v*S*(100*t.r*(S+(A:ℝ))) +
      15*b*t.f*(S:ℝ)^2*C) ≤ 999*(100*128*t.v*C*(S:ℝ)^2) := by
    exact_mod_cast h'
  unfold val units SignedReflection.Reciprocal.Lower.norm
  field_simp
  linarith only [hc]

#print axioms notes
#print axioms ticket_budget
end SignedReflection.Reciprocal.Tiny
