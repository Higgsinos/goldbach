import Chen.Estimates.Upper.ReciprocalFastMain

/-! The positive principal window quadrature on the 1/256 cell grid.
The original rational logarithm and branch inequalities are used at the
doubled integer scale; all arithmetic endpoints below are exact. -/
noncomputable section
namespace Second.Frames.CompactPrincipal
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets Finset
open SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Window
open SignedReflection.Reciprocal.Window.Fast (up logval kern branch D_pos up_scale branch_bound kern_bound logval_bound K_cont)
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

abbrev D : ℕ := SignedReflection.Reciprocal.Window.Fast.D

def W (h y : ℕ) := h-2*y
def A (y : ℕ) := 80*(y-4)
def Z (z : ℕ) := 80*z
def U (h y : ℕ) := 80*W h y+640
def C (h y : ℕ) := U h y-14336
def J (h z y : ℕ) := 10*(W h y-376-z)
def x (h z y i : ℕ) := Z z+i*J h z y
def step (h z y i : ℕ) :=
  branch (x h z y i) (x h z y (i+1)) (A y) (C h y) 20480
def part (h z y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => part h z y i + step h z y i

def θ (h z y : ℕ) :=
  up (kern (A y) (C h y-Z z) 20480) 500 +
  part h z y 8 +
  branch (8*x h z y 8) (8*(80*W h y)) (15*A y) (8*U h y) (15*20480)

def S (h z y : ℕ) := up D 500 + logval z (2*z) + logval (2*z) (W h y)
def M (h z y : ℕ) :=
  up ((10*h-1792)*θ h z y) 10240 + up (3*h*24*S h z y) (2*27*(y-4)*1000000)


section GeometryProof
variable {h z y i : ℕ} {t : ℝ}

structure Geometry (h z y : ℕ) : Prop where
  hb : 27136 ≤ h
  hz : 2528 ≤ z
  hy : 9170 ≤ y
  hw : 2*z+2*y ≤ h
  hu : h+12 ≤ z+3*y

def edgeX (h z y i : ℕ) := (x h z y i:ℝ)/20480
def radius (y : ℕ) := (A y:ℝ)/20480
def upper (h y : ℕ) := (80:ℝ)*W h y/20480
def E (h y : ℕ) (t : ℝ) := K (radius y) (k ((U h y:ℝ)/20480 - t))

namespace Geometry
variable (g : Geometry h z y)
include g

lemma raw : 0 < A y ∧ 0 < Z z ∧ 0 < J h z y ∧ 14336 ≤ U h y ∧
    U h y ≤ A y + Z z ∧ Z z ≤ C h y ∧ 2*z ≤ W h y ∧ 2*y ≤ h := by
  rcases g with ⟨hb,hz,hy,hw,hu⟩
  unfold C A Z J U W
  omega

lemma last : x h z y 8 + 30720 = U h y := by
  rcases g with ⟨hb,hz,hy,hw,hu⟩
  unfold x Z J U W
  omega

lemma mono {i j : ℕ} (hij : i ≤ j) : x h z y i ≤ x h z y j := by
  unfold x
  gcongr

lemma start (i : ℕ) : Z z ≤ x h z y i := Nat.le_add_right _ _

lemma xpos (i : ℕ) : 0 < x h z y i := g.raw.2.1.trans_le (g.start i)
lemma increase (i : ℕ) : x h z y i < x h z y (i+1) := by
  have hj := g.raw.2.2.1
  unfold x
  rw [Nat.add_mul,one_mul]
  omega

lemma xedge (i : ℕ) : edgeX h z y 0 ≤ edgeX h z y i := by
  unfold edgeX
  exact div_le_div_of_nonneg_right (by exact_mod_cast (g.mono (Nat.zero_le i))) (by norm_num)

lemma xlast : edgeX h z y 8 ≤ upper h y := by
  have hh : x h z y 8 ≤ 80*W h y := by have := g.last; unfold U at *; omega
  unfold edgeX upper
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by norm_num)

lemma xpos' : 0 < edgeX h z y 0 := by have := g.xpos 0; unfold edgeX; positivity
lemma radius_pos : 0 < radius y := by have := g.raw.1; unfold radius; positivity

lemma cont : Continuous (E h y) := by
  unfold E k
  exact (K_cont g.radius_pos).comp (by fun_prop)

lemma first_line (ht : t ≤ edgeX h z y 8) :
    E h y t = K (radius y) ((C h y:ℝ)/20480 - t) := by
  have h₁ : (x h z y 8:ℝ) + 30720 = U h y := by exact_mod_cast g.last
  unfold edgeX at ht
  unfold E k C
  rw [max_eq_left (by linarith only [ht,h₁]),Nat.cast_sub g.raw.2.2.2.1]
  push_cast
  congr 1
  ring

lemma last_line (ht : edgeX h z y 8 ≤ t) :
    E h y t = K (radius y) (8 * ((U h y:ℝ)/20480 - t)/15) := by
  have h₁ : (x h z y 8:ℝ) + 30720 = U h y := by exact_mod_cast g.last
  unfold edgeX at ht
  unfold E k
  rw [max_eq_right (by linarith only [ht,h₁])]

lemma first_value : 0.002 * E h y (edgeX h z y 0) ≤
    (up (kern (A y) (C h y-Z z) 20480) 500:ℝ)/D := by
  have hh := kern_bound g.raw.1 (show 0 < 20480 by norm_num) (C h y-Z z)
  rw [g.first_line (g.xedge 8),edgeX,radius]
  rw [Nat.cast_sub g.raw.2.2.2.2.2.1] at hh
  rw [show x h z y 0 = Z z by simp [x],←sub_div]
  rw [show ((↑(20480:ℕ)):ℝ) = 20480 by norm_num] at hh
  apply le_trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.002))
  apply le_trans _ (up_scale (show 0 < ((500:ℕ):ℝ) by norm_num))
  rw [show ((↑(500:ℕ)):ℝ) = 500 by norm_num]
  exact le_of_eq (by ring)

lemma short : log ((W h y:ℝ)/z) + 0.002 ≤ (S h z y:ℝ)/D := by
  have hz : 0 < z := by have := g.hz; omega
  have hw := g.raw.2.2.2.2.2.2.1
  have h₁ := logval_bound hz (show z ≤ 2*z by omega)
  have h₂ := logval_bound (show 0 < 2*z by omega) hw
  have h₃ := up_scale (a := D) (show 0 < ((500:ℕ):ℝ) by norm_num)
  have he : (D:ℝ)/(↑(500:ℕ))/D = 0.002 := by have := D_pos; norm_num; field_simp
  rw [he] at h₃
  have hp : 0 < W h y := by omega
  have hz' : 0 < (z:ℝ) := by positivity
  have hu : 0 < (↑(2*z:ℕ):ℝ) := by positivity
  have hv : 0 < (W h y:ℝ) := by positivity
  rw [log_div hu.ne' hz'.ne'] at h₁
  rw [log_div hv.ne' hu.ne'] at h₂
  rw [log_div hv.ne' hz'.ne',S,Nat.cast_add,Nat.cast_add,add_div,add_div]
  linarith only [h₁,h₂,h₃]

end Geometry

end GeometryProof
namespace Geometry
variable {h z y i : ℕ} (g : Geometry h z y)
include g

lemma step_bound (hi : i < 8) :
    (∫ t in Set.Ioc (edgeX h z y i) (edgeX h z y (i+1)), E h y t/t) ≤
      (step h z y i:ℝ)/D := by
  have he := g.mono (show i+1 ≤ 8 by omega)
  have hu := g.last
  have hc : x h z y (i+1) ≤ C h y := by unfold C; omega
  have ha : C h y ≤ A y + x h z y i := by
    have := g.raw.2.2.2.2.1
    have := g.start i
    unfold C
    omega
  have hb := branch_bound g.raw.1 (show 0 < 20480 by norm_num) (show (0:ℝ)<20480 by norm_num)
    (g.xpos i) (g.increase i) hc ha
  rw [show ((20480:ℕ):ℝ) = 20480 by norm_num] at hb
  apply le_trans _ hb
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' : t ≤ edgeX h z y 8 := ht.2.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast he) (by norm_num))
  simp only [g.first_line ht',radius,div_self (by norm_num : (20480:ℝ) ≠ 0),one_mul]

lemma part_bound (hi : i ≤ 8) :
    (∫ t in Set.Ioc (edgeX h z y 0) (edgeX h z y i), E h y t/t) ≤
      (part h z y i:ℝ)/D := by
  induction i with
  | zero => simp [part]
  | succ i ih =>
    have h : edgeX h z y i ≤ edgeX h z y (i+1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (g.increase i).le) (by norm_num)
    rw [int_split g.cont g.xpos' (g.xedge i) h,part,Nat.cast_add,add_div]
    exact add_le_add (ih (by omega)) (g.step_bound (by omega))

lemma tail_bound :
    (∫ t in Set.Ioc (edgeX h z y 8) (upper h y), E h y t/t) ≤
      (branch (8*x h z y 8) (8*(80*W h y)) (15*A y) (8*U h y) (15*20480):ℝ)/D := by
  have hu := g.last
  have hl := g.xpos 8
  have hr : 8*x h z y 8 < 8*(80*W h y) := by unfold U at hu; omega
  have ha : 8*U h y ≤ 15*A y + 8*x h z y 8 := by have := g.hy; unfold A; omega
  have hb := branch_bound (Nat.mul_pos (by decide : 0 < 15) g.raw.1)
    (show 0 < 15*20480 by norm_num) (show (0:ℝ)<8*20480 by norm_num)
    (Nat.mul_pos (by decide : 0 < 8) hl) hr (show 8*(80*W h y) ≤ 8*U h y by unfold U; omega) ha
  have h₁ : (↑(8*x h z y 8:ℕ):ℝ)/(8*20480) = edgeX h z y 8 := by
    unfold edgeX
    push_cast
    ring
  have h₂ : (↑(8*(80*W h y):ℕ):ℝ)/(8*20480) = upper h y := by
    unfold upper
    push_cast
    ring
  rw [h₁,h₂] at hb
  apply le_trans _ hb
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [g.last_line ht.1.le,radius,Nat.cast_mul]
  push_cast
  ring_nf

lemma θ_bound :
    0.002*E h y (edgeX h z y 0) +
      (∫ t in Set.Ioc (edgeX h z y 0) (upper h y), E h y t/t) ≤
      (θ h z y:ℝ)/D := by
  rw [int_split g.cont g.xpos' (g.xedge 8) g.xlast,θ,Nat.cast_add,Nat.cast_add,add_div,
    add_div,←add_assoc]
  exact add_le_add (add_le_add g.first_value (g.part_bound le_rfl)) g.tail_bound


end Geometry
section CellProof
variable {h z y N : ℕ} {d : Cell}

structure Fits (d : Cell) (h z y : ℕ) : Prop where
  hh : d.h = 1/64
  hb : d.b = h/256
  hz : d.Z = z/256
  hy : d.Y = y/256

namespace Geometry
variable (g : Geometry h z y) (f : Fits d h z y)
include g f

lemma hi : 106 ≤ d.b := by
  rw [f.hb]
  have h₁ : (27136:ℝ) ≤ h := by exact_mod_cast g.hb
  linarith

lemma low : 9.875 ≤ d.Z := by
  rw [f.hz]
  have h₁ : (2528:ℝ) ≤ z := by exact_mod_cast g.hz
  linarith

lemma r_eq : radius y = d.Y-d.h := by
  rw [f.hy,f.hh,radius,A,Nat.cast_mul,Nat.cast_sub (by have := g.hy; omega)]
  push_cast
  ring

lemma r_low : 35.8 ≤ radius y := by
  rw [g.r_eq f,f.hy,f.hh]
  have h₁ : (9170:ℝ) ≤ y := by exact_mod_cast g.hy
  linarith

lemma top : d.b-d.Z-2*radius y ≤ radius y := by
  have h₁ : (h:ℝ)+12 ≤ (z:ℝ)+3*y := by exact_mod_cast g.hu
  rw [g.r_eq f,f.hy,f.hh,f.hb,f.hz]
  linarith

lemma edge_eq : edgeX h z y 0 = d.Z := by
  rw [f.hz,edgeX,show x h z y 0 = 80*z by simp [x,Z]]
  push_cast
  ring

lemma upper_eq : upper h y = w₀ d := by
  have hh : 2*y ≤ h := by have := g.hw; omega
  rw [w₀,f.hb,f.hy,upper,W,Nat.cast_sub hh]
  push_cast
  ring

lemma zw : d.Z ≤ w₀ d := by
  rw [←g.edge_eq f,←g.upper_eq f]
  exact (g.xedge 8).trans g.xlast

lemma env_eq : E h y = SignedReflection.Reciprocal.Window.envelope d (radius y) := by
  have hh : 2*y ≤ h := by have := g.hw; omega
  ext t
  unfold E SignedReflection.Reciprocal.Window.envelope
  congr 2
  rw [U,W,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hh,g.r_eq f,f.hy,f.hh,f.hb]
  push_cast
  ring

lemma cdf (G : GRH) :
    Cumulative (d.short N) d.Z (w₀ d) 0.002 :=
  short_cumulative d (by linarith only [g.low f])
    (fun _ ht s hs => Grid.T15 G (g.low f) ht.1 s hs)

lemma short_mass (G : GRH) (N : ℕ) :
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (S h z y:ℝ)/D := by
  apply ((g.cdf f G (N := N)).total (g.zw f)).trans
  have he : w₀ d / d.Z = (W h y:ℝ)/z := by
    rw [←g.upper_eq f,f.hz,upper]
    ring
  rw [he]
  exact g.short

lemma θ_mass (G : GRH) (N : ℕ) :
    (∑ q ∈ d.short N, SignedReflection.Reciprocal.Window.envelope d (radius y) (log q)/q) ≤ (θ h z y:ℝ)/D := by
  have he := g.θ_bound
  rw [g.edge_eq f,g.upper_eq f,g.env_eq f] at he
  have hcont := g.cont
  rw [g.env_eq f] at hcont
  exact (transfer (g.cdf f G) (g.zw f) hcont
    (env_anti d (g.r_eq f) g.radius_pos (g.top f)) (K_pos g.radius_pos _)).trans he

lemma weighted_sum (G : GRH) (hl : log N ≤ d.b) :
    (∑ q ∈ d.short N, price d (radius y) (log N-log q-2*radius y)/q) ≤
      factor d * ((θ h z y:ℝ)/D) + deltaCost (radius y)*((S h z y:ℝ)/D) := by
  calc
    _ ≤ ∑ q ∈ d.short N, (factor d * (SignedReflection.Reciprocal.Window.envelope d (radius y) (log q)/q) +
        deltaCost (radius y) * (1/(q:ℝ))) := by
      apply sum_le_sum
      intro q hq
      have hq' := (short_log d hq).2.2
      have h₁ := price35 d (g.hi f) (g.r_low f)
        (by linarith : log N-log q-2*radius y ≤ d.b-log q-2*radius y)
        (by linarith only [g.top f,hq'.1])
      apply (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg q)).trans
      unfold SignedReflection.Reciprocal.Window.envelope
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (g.θ_mass f G N) (factor_pos d))
        (mul_le_mul_of_nonneg_left (g.short_mass f G N) (deltaCost_pos g.radius_pos))

end Geometry

end CellProof
namespace Geometry
variable {h z y N : ℕ} {d : Cell} (g : Geometry h z y) (f : Fits d h z y)
include g f

lemma price_scale :
    3*d.b/2 * (factor d * ((θ h z y:ℝ)/D) + deltaCost (radius y)*((S h z y:ℝ)/D)) ≤
      (M h z y:ℝ)/D := by
  have hd := D_pos
  have hh : (h:ℝ) > 0 := by have := g.hb; positivity
  have hy : (y:ℝ) > 4 := by exact_mod_cast (show 4 < y by have := g.hy; omega)
  have hyy := sub_pos.mpr hy
  have h₁ : 1792 ≤ 10*h := by have := g.hb; omega
  have h₂ : 4 ≤ y := by have := g.hy; omega
  rw [mul_add,M,Nat.cast_add,add_div]
  apply add_le_add
  · apply le_trans _ (up_scale (show 0 < ((10240:ℕ):ℝ) by norm_num))
    rw [factor,f.hb,Nat.cast_mul,Nat.cast_sub h₁]
    push_cast
    exact le_of_eq (by field_simp; ring)
  · have h₀ : 0 < (↑(2*27*(y-4)*1000000:ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h₂]
      push_cast
      positivity
    apply le_trans _ (up_scale h₀)
    rw [f.hb,deltaCost,delta,radius,A]
    simp only [Nat.cast_mul,Nat.cast_sub h₂]
    push_cast
    exact le_of_eq (by field_simp; ring)

theorem principal (G : GRH) (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * ((M h z y:ℝ)/D) := by
  have := d.bpos
  apply (finite_main d G f.hh (g.r_eq f) (by linarith only [g.r_low f])
    (by linarith only [g.hi f]) hn).trans
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (g.weighted_sum f G hl)
    (by positivity : 0 ≤ 3*d.b/2)).trans (g.price_scale f)) (by positivity)


end Geometry
end Second.Frames.CompactPrincipal



