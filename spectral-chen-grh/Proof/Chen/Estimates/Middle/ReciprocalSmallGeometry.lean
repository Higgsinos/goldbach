import Chen.Estimates.Upper.ReciprocalFastGeometry
import SpectralChen.Transfer.GlobalResolventExpTable

noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory
set_option maxHeartbeats 1600000
variable {h z y i e : ℕ} {t : ℝ}

structure Core (h z y : ℕ) : Prop where
  hb : 5376 ≤ h
  hz : 512 ≤ z
  hy : 1943 ≤ y
  hw : 2*z+2*y ≤ h
  hu : h+6 ≤ z+3*y

open SpectralChen.Resolvent.Finite (prec lower)
def priceθ (h z y e : ℕ) :=
  up (kern (A y) (C h y-Z z) 10240 * e) 10000000000 +
  part h z y 8 +
  branch (8*x h z y 8) (8*(80*W h y)) (15*A y) (8*U h y) (15*10240)
def priceS (h z y e : ℕ) := up (D*e) 10000000000 + logval z (2*z) + logval (2*z) (W h y)
def priceM (h z y e : ℕ) :=
  up ((10*h-896)*priceθ h z y e) 5120 +
  up (3*h*132*142*priceS h z y e*prec) (2*10000*(y-2)*lower (y-2) 256)

namespace Core
variable (g : Core h z y)
include g

lemma raw : 0 < A y ∧ 0 < Z z ∧ 0 < J h z y ∧ 7168 ≤ U h y ∧
    U h y ≤ A y + Z z ∧ Z z ≤ C h y ∧ 2*z ≤ W h y ∧ 2*y ≤ h := by
  rcases g with ⟨hb,hz,hy,hw,hu⟩
  unfold C A Z J U W
  omega

lemma last : x h z y 8 + 15360 = U h y := by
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
    E h y t = K (radius y) ((C h y:ℝ)/10240 - t) := by
  have h₁ : (x h z y 8:ℝ) + 15360 = U h y := by exact_mod_cast g.last
  unfold edgeX at ht
  unfold E k C
  rw [max_eq_left (by linarith only [ht,h₁]),Nat.cast_sub g.raw.2.2.2.1]
  push_cast
  congr 1
  ring

lemma last_line (ht : edgeX h z y 8 ≤ t) :
    E h y t = K (radius y) (8 * ((U h y:ℝ)/10240 - t)/15) := by
  have h₁ : (x h z y 8:ℝ) + 15360 = U h y := by exact_mod_cast g.last
  unfold edgeX at ht
  unfold E k
  rw [max_eq_right (by linarith only [ht,h₁])]

lemma first_value : ((e:ℝ)/10000000000) * E h y (edgeX h z y 0) ≤
    (up (kern (A y) (C h y-Z z) 10240 * e) 10000000000:ℝ)/D := by
  have hh := kern_bound g.raw.1 (show 0 < 10240 by norm_num) (C h y-Z z)
  rw [g.first_line (g.xedge 8),edgeX,radius]
  rw [Nat.cast_sub g.raw.2.2.2.2.2.1] at hh
  rw [show x h z y 0 = Z z by simp [x],←sub_div]
  rw [show ((↑(10240:ℕ)):ℝ) = 10240 by norm_num] at hh
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ ((e:ℝ)/10000000000)))
  apply le_trans _ (up_scale (show 0 < ((10000000000:ℕ):ℝ) by norm_num))
  rw [show ((↑(10000000000:ℕ)):ℝ) = 10000000000 by norm_num]
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

lemma short : log ((W h y:ℝ)/z) + ((e:ℝ)/10000000000) ≤ (priceS h z y e:ℝ)/D := by
  have hz : 0 < z := by have := g.hz; omega
  have hw := g.raw.2.2.2.2.2.2.1
  have h₁ := logval_bound hz (show z ≤ 2*z by omega)
  have h₂ := logval_bound (show 0 < 2*z by omega) hw
  have h₃ := up_scale (a := D*e) (show 0 < ((10000000000:ℕ):ℝ) by norm_num)
  have he : (↑(D*e:ℕ):ℝ)/(↑(10000000000:ℕ))/D = ((e:ℝ)/10000000000) := by have := D_pos; push_cast; field_simp
  rw [he] at h₃
  have hp : 0 < W h y := by omega
  have hz' : 0 < (z:ℝ) := by positivity
  have hu : 0 < (↑(2*z:ℕ):ℝ) := by positivity
  have hv : 0 < (W h y:ℝ) := by positivity
  rw [log_div hu.ne' hz'.ne'] at h₁
  rw [log_div hv.ne' hu.ne'] at h₂
  rw [log_div hv.ne' hz'.ne',priceS,Nat.cast_add,Nat.cast_add,add_div,add_div]
  linarith only [h₁,h₂,h₃]

end Core
end SignedReflection.Reciprocal.Window.Fast
