import Chen.Estimates.Middle.ReciprocalSmallGeometry

noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast.Core
open Real MeasureTheory
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {h z y i : ℕ} (g : Core h z y)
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

end SignedReflection.Reciprocal.Window.Fast.Core
