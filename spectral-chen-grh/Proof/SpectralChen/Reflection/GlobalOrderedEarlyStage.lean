import SpectralChen.Reflection.GlobalOrderedEarlyMark
import SpectralChen.Reflection.GlobalOrderedEarlyList
import SpectralChen.Reflection.GlobalOrderedBinCost
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 2400000
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
variable {r φ x y d e : ℕ}

def spectral (r x y : ℕ) := up (6 * (50*(2*x+y) - 791300000000)) (386*r)
def offer (r φ x y d e : ℕ) := up (d*(up U φ + e*spectral r x y)) 5
def menu (r q φ x : ℕ) :=
    let a := offer r φ x 0 16 1
    let b := if q*3 ≤ r then min a (offer r φ x 10986122887 8 2) else a
    let c := if q*15 ≤ r then min b (offer r φ x 27080502012 6 4) else b
    if q*105 ≤ r then min c (offer r φ x 46539603502 5 8) else c

theorem scale_nonneg (x : ℕ) : 0 ≤ scale x := by unfold scale; positivity
theorem scale_add (x y : ℕ) : scale (x+y) = scale x + scale y := by
  rw [scale,Nat.cast_add,add_div]; rfl
theorem scale_min (x y : ℕ) : scale (min x y) = min (scale x) (scale y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,min_eq_left (show scale x ≤ scale y from
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))]
  rw [min_eq_right h,min_eq_right (show scale y ≤ scale x from
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))]

theorem spec_bound (hr : 0 < r) (hR : (r:ℝ) ≤ √N)
    (hx : log q ≤ scale x) (hy : log I.prod ≤ scale y) :
    6/√N * (eta*(log q+log I.prod/2) + -0.205) ≤ scale (spectral r x y) := by
  have hR' := (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).trans_le hR
  rw [div_mul_eq_mul_div,div_le_iff₀ hR']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (scale_nonneg _))
  have hsub : (50:ℝ)*(2*x+y)-791300000000 ≤ (↑(50*(2*x+y)-791300000000:ℕ):ℝ) := by
    have h : 50*(2*x+y) ≤ 50*(2*x+y)-791300000000+791300000000 := by omega
    replace h := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at h
    linarith only [h]
  have hu := up_le (6 * (50*(2*x+y) - 791300000000)) (386*r) (by positivity)
  rw [div_le_iff₀ (by positivity)] at hu
  push_cast at hu
  unfold scale U at hx hy ⊢
  unfold eta spectral
  linarith only [hu,hsub,hx,hy]

theorem price_bound (hr : 0 < r) (hR : (r:ℝ) ≤ √N)
    (hx : log q ≤ scale x) (hy : log I.prod ≤ scale y)
    (hd : v I = (d:ℝ)/16) (he : (2:ℝ)^I.length = e)
    (hφ : φ = q.totient) (hq : 0 < q) :
    price q I (√N) ≤ scale (offer r φ x y d e) := by
  subst φ
  have ht := Nat.totient_pos.mpr hq
  have hi : 1/(q.totient:ℝ) ≤ scale (up U q.totient) := by
    have := up_le U q.totient ht
    rw [scale,le_div_iff₀ (by unfold U; positivity)]
    rw [div_mul_eq_mul_div,one_mul]
    exact this
  have hs := spec_bound hr hR hx hy
  rw [price,rate,hd,he]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hi
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg e))) (by positivity)) ?_
  have hu := up_le (d*(up U q.totient + e*spectral r x y)) 5 (by decide)
  push_cast at hu
  unfold scale offer
  rw [le_div_iff₀ (by unfold U; positivity)]
  refine le_trans ?_ hu
  have : 0 < (U:ℝ) := by unfold U; positivity
  apply le_of_eq
  field_simp


end SpectralChen.Resolvent.Finite.Early


noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 2400000
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
variable {r φ x y d e p : ℕ}

theorem Premise.menu_le (h : Premise N) (G : GRH)
    (hp : p.Prime) (hb : 11 ≤ p) (he : q=p ∨ q=p^2)
    (hr : 0 < r) (hR : (r:ℝ) ≤ √N) (hq : q ≤ r) (hx : log q ≤ scale x)
    (hφ : φ = q.totient) :
    S .first N Z q ≤ B .first N Z * scale (menu r q φ x) := by
  have hpos : 0 < q := by rcases he with rfl|rfl <;> positivity
  have apply_offer (I J : List ℕ) (y d e : ℕ) (hi : P=J++I)
      (hv : v I = (d:ℝ)/16) (he' : (2:ℝ)^I.length = e)
      (hy : log I.prod ≤ scale y) (hm : q*I.prod ≤ r) :
      S .first N Z q ≤ B .first N Z * scale (offer r φ x y d e) :=
    (h.hit G hp hb he hi ((Nat.cast_le.mpr hm).trans hR)).trans
      (mul_le_mul_of_nonneg_left (price_bound hr hR hx hy hv he' hφ hpos)
        (B_pos h.hn .first Z).le)
  have choose (a y d e t : ℕ) (ha : S .first N Z q ≤ B .first N Z * scale a)
      (hb : q*t ≤ r → S .first N Z q ≤ B .first N Z * scale (offer r φ x y d e)) :
      S .first N Z q ≤ B .first N Z *
      scale (if q*t ≤ r then min a (offer r φ x y d e) else a) := by
    split
    · rename_i hh
      rcases min_choice a (offer r φ x y d e) with hl|hl
      · rwa [hl]
      rw [hl]
      exact hb hh
    exact ha
  unfold menu
  apply choose
  · apply choose
    · apply choose
      · exact apply_offer [] P _ _ _ rfl (by norm_num [v]) (by norm_num)
          (by norm_num [scale]) (by simpa)
      · intro ht
        exact apply_offer [3] [7,5] _ _ _ rfl (by norm_num [P,v,g]) (by norm_num [P])
          (log_bound (x:=3) (a:=10986122887) (b:=U) (by decide) (by decide) (by decide +kernel)) ht
    · intro ht
      exact apply_offer [5,3] [7] _ _ _ rfl (by norm_num [P,v,g]) (by norm_num [P])
        (log_bound (x:=15) (a:=27080502012) (b:=U) (by decide) (by decide) (by decide +kernel)) ht
  · intro ht
    exact apply_offer P [] _ _ _ rfl (by norm_num [P,v,g]) (by norm_num [P])
      (log_bound (x:=105) (a:=46539603502) (b:=U) (by decide) (by decide) (by decide +kernel)) ht

def cut (a φ : ℕ) := up (U*a) (20*φ)
def squareFee (a r p : ℕ) :=
    let φ := p*(p-1)
    let C := cut a φ
    if p^2 ≤ r then min C (menu r (p^2) φ (2*l p)) else C

theorem Premise.prime_hit (h : Premise N) (G : GRH)
    (hp : p.Prime) (hb : 11 ≤ p) (ht : p ∈ basis)
    (hr : 0 < r) (hR : (r:ℝ) ≤ √N) (hq : p ≤ r) :
    S .first N Z p ≤ B .first N Z * scale (menu r p (p-1) (l p)) :=
  h.menu_le G hp hb (.inl rfl) hr hR hq (upper hp ht) (Nat.totient_prime hp).symm

theorem Premise.square_hit (h : Premise N) (G : GRH)
    (hp : p.Prime) (hb : 11 ≤ p) (ht : p ∈ basis)
    (hr : 0 < r) (hR : (r:ℝ) ≤ √N) (ha : log N ≤ (b:ℝ)/16) :
    S .first N Z (p^2) ≤ B .first N Z * scale (squareFee b r p) + 2*(log N/4) := by
  have hz : 3 ≤ Z := by linarith only [Z_bounds.1]
  have hV := density_factor N hz nodup cover vP.ge
  have hc : S .first N Z (p^2) ≤ B .first N Z * scale (cut b (p*(p-1))) + 2*(log N/4) := by
    apply (square_mod_six h.hn hz hp hV (by norm_num) ha).trans
    rw [mul_div_assoc]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (B_pos h.hn .first Z).le
    have hu := up_le (U*b) (20*(p*(p-1))) (Nat.mul_pos (by decide) (Nat.mul_pos hp.pos (by omega)))
    rw [scale,cut,le_div_iff₀ (by unfold U; positivity)]
    apply le_trans _ hu
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one,Nat.cast_ofNat]
    have h₀ : 0 < (p:ℝ) := by positivity
    have h₁ : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
    exact le_of_eq (by field_simp; ring)
  unfold squareFee
  dsimp only
  split
  · rename_i he
    rcases min_choice (cut b (p*(p-1))) (menu r (p^2) (p*(p-1)) (2*l p)) with hm|hm
    · rwa [hm]
    rw [hm]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (div_nonneg (log_natCast_nonneg N) (by norm_num)))
    refine h.menu_le G hp hb (.inr rfl) hr hR he ?_ ?_
    · rw [Nat.cast_pow,log_pow,scale,Nat.cast_mul]
      have := upper hp ht
      unfold scale at this
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    rw [Nat.totient_prime_pow_succ hp 1,pow_one]
  exact hc

end SpectralChen.Resolvent.Finite.Early


noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 2400000
variable {N : ℕ}

open SpectralChen.Intervals.Rows.Ordered.Grid (up up_le)
set_option maxRecDepth 65536
structure Row where
  a : ℕ
  iy : ℕ
  r : ℕ
  H : ℕ
  y : ℕ
  t : ℕ
  c : ℕ
  o : ℕ
  x : ℕ

def Row.b (w : Row) := w.a+1
def Row.A (w : Row) := up (56*U) w.r
def Row.tail (w : Row) := if 1500 < w.H then up (U*w.b) 30000 else 0
def Row.powers (w : Row) := up (U*(3*w.c+55)*w.b*3) (10*w.r*w.r)
def Row.first (w : Row) (p : ℕ) :=
  if p ≤ w.y then menu w.r p (p-1) (l p) else 0
def Row.second (w : Row) (p : ℕ) :=
  squareFee w.b w.r p * (if p ≤ w.y then 1 else 2)
def Row.pi (w : Row) := (basis.filter (fun p => p ≤ w.H)).length + 4 + (w.H-1500)
def Row.expLo (a : ℕ) := squares 72 (prec - a*(2^83))
def Row.valid (w : Row) := decide (
    224 ≤ w.a ∧ w.b ≤ 336 ∧ 0 < w.r ∧ 11 ≤ w.y ∧ w.y ≤ w.r ∧ w.y ≤ 1500 ∧
    w.r*prec ≤ lower w.a 32 ∧ prec < (w.H+1)*Row.expLo w.b ∧
    w.y*prec ≤ lower (2*w.iy) 32 ∧ prec < (w.y+1)*Row.expLo (2*w.iy) ∧
    w.b ≤ 3*w.iy ∧ 2*w.iy ≤ 4000 ∧ w.c=w.pi ∧ w.o=(basis.map w.first).sum ∧ w.x=(basis.map w.second).sum ∧
    2*(w.A + w.powers + w.tail + w.t + 40000000) + w.o + w.x ≤ 2*U)

structure Tested (w : Row) : Prop where
  ha : 224 ≤ w.a
  hb : w.b ≤ 336
  hr : 0 < w.r
  hy : 11 ≤ w.y
  hyr : w.y ≤ w.r
  hym : w.y ≤ 1500
  hl : w.r*prec ≤ lower w.a 32
  hu : prec < (w.H+1)*Row.expLo w.b
  hyl : w.y*prec ≤ lower (2*w.iy) 32
  hyu : prec < (w.y+1)*Row.expLo (2*w.iy)
  h3 : w.b ≤ 3*w.iy
  hmax : 2*w.iy ≤ 4000
  hc : w.c = w.pi
  ho : w.o = (basis.map w.first).sum
  hx : w.x = (basis.map w.second).sum
  total : 2*(w.A + w.powers + w.tail + w.t + 40000000) + w.o + w.x ≤ 2*U

variable {w : Row}

theorem tested (h : w.valid = true) : Tested w := by
  rw [Row.valid,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩ := h
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩

lemma exp_upper {i j : ℕ} (hi : i ≤ 4000) (h : prec < (j+1)*Row.expLo i) :
    exp (i/32) < (j:ℝ)+1 := by
  let z := -((i:ℝ)/(32*2^72))
  have hp : 0 < (prec:ℝ) := prec_pos
  have he : (↑(prec - i*(2^83):ℕ):ℝ) ≤ prec * exp z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp z) hp.le)
    rw [Nat.cast_sub (by unfold prec;omega)]
    unfold prec z
    push_cast
    exact le_of_eq (by ring)
  have hh := squares_le 72 he
  rw [show z*2^72 = -(i/32:ℝ) by unfold z; ring,exp_neg] at hh
  have ht : (prec:ℝ) < ((j:ℝ)+1)*Row.expLo i := by exact_mod_cast h
  apply lt_of_mul_lt_mul_left _ hp.le
  field_simp at hh
  unfold Row.expLo at ht
  linarith only [mul_lt_mul_of_pos_right ht (exp_pos (i/32:ℝ)),
     mul_le_mul_of_nonneg_left hh (show 0 ≤ (j:ℝ)+1 by positivity)]

structure InRow (N : ℕ) (w : Row) : Prop extends Tested w where
  even : Even N
  low : w.a/16 ≤ log N
  top : log N ≤ w.b/16

theorem InRow.premise (h : InRow N w) : Premise N := by
  have hl : 14 ≤ log N := by linarith only [h.low,(show (224:ℝ) ≤ w.a by exact_mod_cast h.ha)]
  have hu : log N ≤ 21 := by linarith only [h.top,(show (w.b:ℝ) ≤ 336 by exact_mod_cast h.hb)]
  have hn : 0 < N := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have he := add_one_le_exp (log N)
  rw [exp_log (by positivity)] at he
  exact ⟨by exact_mod_cast (show (4:ℝ) ≤ N by linarith only [hl,he]),h.even,hl,hu⟩

theorem InRow.root (h : InRow N w) : (w.r:ℝ) ≤ √N := by
  have hr := h.hr
  have hn := h.premise.pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt (Nat.cast_nonneg _)]
  have ht := log_bound hr (by decide : 0 < 32) h.hl
  push_cast at ht
  linarith only [ht,h.low]

theorem InRow.upper (h : InRow N w) : ⌊√N⌋₊ ≤ w.H := by
  have hu := exp_upper (h.hb.trans (by decide)) h.hu
  have hn := h.premise.pos
  rw [←Nat.lt_succ_iff,Nat.floor_lt (sqrt_nonneg _),Nat.cast_succ]
  apply lt_of_le_of_lt _ hu
  rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt (Nat.cast_nonneg _),log_exp]
  linarith only [h.top]

theorem Tested.Y (h : Tested w) : (w.y:ℝ) ≤ exp (w.iy/16) ∧ exp (w.iy/16) < (w.y:ℝ)+1 := by
  have hpos : 0 < w.y := by have := h.hy;omega
  have hu := h.hmax
  have ht := log_bound hpos (by decide : 0 < 32) h.hyl
  have hd := exp_upper hu h.hyu
  push_cast at ht hd
  exact ⟨(log_le_iff_le_exp (by positivity)).mp (by linarith only [ht]),
    by rwa [show (w.iy:ℝ)/16 = 2*w.iy/32 by ring]⟩

end SpectralChen.Resolvent.Finite.Early
