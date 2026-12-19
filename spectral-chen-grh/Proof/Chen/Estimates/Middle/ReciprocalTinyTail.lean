import Chen.Estimates.Middle.ReciprocalSmallPanels
import SpectralChen.Transfer.GlobalResolventExpTable

noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory
set_option maxHeartbeats 1600000
variable {h z y i e : ℕ} {t : ℝ}

structure Late (h z y : ℕ) : Prop where
  hb : 5376 ≤ h
  hz : 512 ≤ z
  hy : 1943 ≤ y
  hw : z+189+2*y ≤ h
  hu : h+6 ≤ z+3*y

namespace Late
variable (g : Late h z y)
include g

lemma raw : 0 < A y ∧ 0 < Z z ∧ 0 < J h z y ∧ 7168 ≤ U h y ∧
    U h y ≤ A y + Z z ∧ Z z ≤ C h y ∧ z ≤ W h y ∧ 2*y ≤ h := by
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
  have hb := branch_bound g.raw.1 (show 0 < 10240 by norm_num) (show (0:ℝ)<10240 by norm_num)
    (g.xpos i) (g.increase i) hc ha
  rw [show ((10240:ℕ):ℝ) = 10240 by norm_num] at hb
  apply le_trans _ hb
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' : t ≤ edgeX h z y 8 := ht.2.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast he) (by norm_num))
  simp only [g.first_line ht',radius,div_self (by norm_num : (10240:ℝ) ≠ 0),one_mul]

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
      (branch (8*x h z y 8) (8*(80*W h y)) (15*A y) (8*U h y) (15*10240):ℝ)/D := by
  have hu := g.last
  have hl := g.xpos 8
  have hr : 8*x h z y 8 < 8*(80*W h y) := by unfold U at hu; omega
  have ha : 8*U h y ≤ 15*A y + 8*x h z y 8 := by have := g.hy; unfold A; omega
  have hb := branch_bound (Nat.mul_pos (by decide : 0 < 15) g.raw.1)
    (show 0 < 15*10240 by norm_num) (show (0:ℝ)<8*10240 by norm_num)
    (Nat.mul_pos (by decide : 0 < 8) hl) hr (show 8*(80*W h y) ≤ 8*U h y by unfold U; omega) ha
  have h₁ : (↑(8*x h z y 8:ℕ):ℝ)/(8*10240) = edgeX h z y 8 := by
    unfold edgeX
    push_cast
    ring
  have h₂ : (↑(8*(80*W h y):ℕ):ℝ)/(8*10240) = upper h y := by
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

lemma θ_bound {e : ℕ} :
    ((e:ℝ)/10000000000)*E h y (edgeX h z y 0) +
      (∫ t in Set.Ioc (edgeX h z y 0) (upper h y), E h y t/t) ≤
      (priceθ h z y e:ℝ)/D := by
  rw [int_split g.cont g.xpos' (g.xedge 8) g.xlast,priceθ,Nat.cast_add,Nat.cast_add,add_div,
    add_div,←add_assoc]
  exact add_le_add (add_le_add g.first_value (g.part_bound le_rfl)) g.tail_bound

end Late
end SignedReflection.Reciprocal.Window.Fast
