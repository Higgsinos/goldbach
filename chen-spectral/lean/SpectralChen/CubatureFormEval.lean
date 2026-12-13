import SpectralChen.CubatureForms
import SpectralChen.EndpointQuartic

/-!
# Evaluation of homogeneous forms and the nonnegative coefficient test
-/

noncomputable section
namespace SpectralChen.Endpoint.Upper
open Cubature Finset

def Lin.atPoint (p : Lin) (l : Corner → ℝ) :=
  p.x * l 0 + p.y * l 1 + p.z * l 2

def sumTri (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i), f i j

def atom (n : ℕ) (l : Corner → ℝ) (i j : ℕ) := (l 0)^i * (l 1)^j * (l 2)^(n-(i+j))

def eval (n : ℕ) (p : Form) (l : Corner → ℝ) :=
  sumTri n (fun i j => p i j * atom n l i j)

theorem sumTri_add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    sumTri n (fun i j => f i j + g i j) = sumTri n f + sumTri n g := by
  simp only [sumTri,sum_add_distrib]

theorem sumTri_mul (n : ℕ) (a : ℝ) (f : ℕ → ℕ → ℝ) :
    sumTri n (fun i j => a * f i j) = a * sumTri n f := by
  simp only [sumTri,Finset.mul_sum]

private theorem shift_x (n : ℕ) (f : ℕ → ℕ → ℝ) :
    sumTri (n+1) (fun i j => if i = 0 then 0 else f (i-1) j) = sumTri n f := by
  rw [sumTri, sum_range_succ']
  simp [sumTri]

private theorem shift_y (n : ℕ) (f : ℕ → ℕ → ℝ) :
    sumTri (n+1) (fun i j => if j = 0 then 0 else f i (j-1)) = sumTri n f := by
  rw [sumTri, sum_range_succ]
  simp only [Nat.add_sub_cancel_left, sum_range_one,ite_true,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h : n+1+1-i = n+1-i+1 := by have := mem_range.mp hi; omega
  rw [h,sum_range_succ']
  simp

private theorem shift_z (n : ℕ) (f : ℕ → ℕ → ℝ) :
    sumTri (n+1) (fun i j => if i+j ≤ n then f i j else 0) = sumTri n f := by
  rw [sumTri,sum_range_succ]
  simp only [Nat.add_sub_cancel_left, sum_range_one,add_zero,
    Nat.not_succ_le_self,ite_false]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show n+1+1-i = n+1-i+1 by omega,sum_range_succ,ite_eq_right (by omega : ¬ i+(n+1-i) ≤ n),
    add_zero]
  refine sum_congr rfl fun j hj => ?_
  exact ite_eq_left (by have := mem_range.mp hj; omega)

theorem eval_add (n : ℕ) (p q : Form) (l : Corner → ℝ) :
    eval n (add p q) l = eval n p l + eval n q l := by
  simp only [eval,add,Int.cast_add,add_mul,sumTri_add]

theorem eval_step (n : ℕ) (p : Lin) (q : Form) (l : Corner → ℝ) :
    eval (n+1) (step n p q) l = p.atPoint l * eval n q l := by
  let F := fun i j => (q i j : ℝ) * atom n l i j
  have he (i j : ℕ) :
      (step n p q i j : ℝ) * atom (n+1) l i j =
      (if i = 0 then 0 else p.x * l 0 * F (i-1) j) +
      (if j = 0 then 0 else p.y * l 1 * F i (j-1)) +
      (if i+j ≤ n then p.z * l 2 * F i j else 0) := by
    have hx (hi : i ≠ 0) : atom (n+1) l i j = l 0 * atom n l (i-1) j := by
      unfold atom
      rw [show n+1-(i+j) = n-(i-1+j) by omega]
      have hh : l 0 ^ i = l 0 ^ (i-1) * l 0 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      rw [hh]
      ring
    have hy (hj : j ≠ 0) : atom (n+1) l i j = l 1 * atom n l i (j-1) := by
      unfold atom
      rw [show n+1-(i+j) = n-(i+(j-1)) by omega]
      have hh : l 1 ^ j = l 1 ^ (j-1) * l 1 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      rw [hh]
      ring
    have hz (h : i+j ≤ n) : atom (n+1) l i j = l 2 * atom n l i j := by
      unfold atom
      rw [show n+1-(i+j) = n-(i+j)+1 by omega,pow_succ]
      ring
    simp only [step,Int.cast_add,add_mul]
    congr 1
    · congr 1
      · split
        · simp
        · rename_i h; rw [hx h, Int.cast_mul]; unfold F; ring
      · split
        · simp
        · rename_i h; rw [hy h, Int.cast_mul]; unfold F; ring
    · split
      · rename_i h; rw [hz h, Int.cast_mul]; unfold F; ring
      · simp
  rw [eval]
  simp_rw [he]
  rw [sumTri_add,sumTri_add,shift_x n (fun i j => p.x * l 0 * F i j),
    shift_y n (fun i j => p.y * l 1 * F i j),shift_z n (fun i j => p.z * l 2 * F i j),sumTri_mul,sumTri_mul,sumTri_mul,
    Lin.atPoint,add_mul,add_mul]
  rfl

theorem eval_power (p : Lin) (n : ℕ) (c : ℤ) (l : Corner → ℝ) :
    eval n (power p n c) l = c * (p.atPoint l)^n := by
  induction n with
  | zero => simp [eval,power,sumTri,atom,full]
  | succ n ih => rw [power,eval_step,ih,pow_succ]; ring

theorem unity_val {l : Corner → ℝ} (hl : Barycentric l) : unity.atPoint l = 1 := by
  simpa [unity,Lin.atPoint,Fin.sum_univ_succ,add_assoc] using hl.total

theorem eval_right (A B : Lin) {l : Corner → ℝ} (hl : Barycentric l) :
    eval 8 (right A B) l = quartic (A.atPoint l) (B.atPoint l) := by
  simp only [right,eval_step,eval_add,eval_power,unity_val hl,one_mul,quartic]
  push_cast
  ring

theorem eval_left (c : Cell) (A : Lin) (q : Form) (l : Corner → ℝ) :
    eval 8 (left c A q) l =
    eval 3 q l * (c.X.atPoint l * c.Y.atPoint l * c.Z.atPoint l) * A.atPoint l^2 := by
  simp only [left,eval_step]
  ring

theorem eval_mono {n : ℕ} {f g : Form}
    (h : ∀ i j : Fin (n+1), i.val+j.val ≤ n → f i.val j.val ≤ g i.val j.val)
    {l : Corner → ℝ} (hl : Barycentric l) : eval n f l ≤ eval n g l := by
  unfold eval sumTri
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have hh := mem_range.mp hi
  have hn := mem_range.mp hj
  have hu : f i j ≤ g i j := h ⟨i,hh⟩ ⟨j,by omega⟩ (by dsimp; omega)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu)
    (mul_nonneg (mul_nonneg (pow_nonneg (hl.nonneg 0) _) (pow_nonneg (hl.nonneg 1) _))
      (pow_nonneg (hl.nonneg 2) _))

theorem Lin.nonneg {p : Lin} (hp : p.nn) {l : Corner → ℝ} (hl : Barycentric l) :
    0 ≤ p.atPoint l :=
  add_nonneg (add_nonneg (mul_nonneg (by exact_mod_cast hp.1) (hl.nonneg 0))
    (mul_nonneg (by exact_mod_cast hp.2.1) (hl.nonneg 1)))
    (mul_nonneg (by exact_mod_cast hp.2.2) (hl.nonneg 2))

theorem test_bound {c : Cell} {q : Cubic} (ht : test c q)
    {l : Corner → ℝ} (hl : Barycentric l) (hx : 0 < c.X.atPoint l)
    (hy : 0 < c.Y.atPoint l) (hz : 0 < c.Z.atPoint l) :
    0 ≤ eval 3 q.form l ∧
    1000000000 * charge Wave.limitRatio ((c.signal 1).atPoint l) ((c.signal 4).atPoint l) ≤
      eval 3 q.form l * (c.X.atPoint l * c.Y.atPoint l * c.Z.atPoint l) := by
  obtain ⟨ha,hb,hq,he⟩ := ht
  have hn : 0 ≤ eval 3 q.form l := by
    have hu := eval_mono (n := 3) (f := fun _ _ => 0) (g := q.form)
      (fun i j _ => hq i j) hl
    simpa [eval,sumTri] using hu
  refine ⟨hn,?_⟩
  have hr := mul_nonneg hn (mul_pos (mul_pos hx hy) hz).le
  rcases (Lin.nonneg ha hl).eq_or_lt with h|h
  · simpa [charge,← h] using hr
  rcases he with h₀|he
  · have hB : (c.signal 4).atPoint l = 0 := by
      simp [Lin.atPoint,h₀.1,h₀.2.1,h₀.2.2]
    simpa [hB,charge,penalty,response] using hr
  have hu := eval_mono (n := 8) (f := right (c.signal 1) (c.signal 4))
    (g := left c (c.signal 1) q.form) he hl
  rw [eval_right _ _ hl,eval_left] at hu
  exact (mul_le_mul_iff_left₀ (pow_pos h 2)).mp ((charge_bound h (Lin.nonneg hb hl)).trans hu)

end SpectralChen.Endpoint.Upper
