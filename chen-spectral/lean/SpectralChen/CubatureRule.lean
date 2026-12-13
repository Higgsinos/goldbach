import SpectralChen.CubatureGrid

/-!
# Exact rational cubature up to degree seven on a triangle

The rule has twenty nodes. Its signed weights are used only for exact
polynomial integration. They are never applied directly to an inequality.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature.Rule
open Shape

structure Node where
  d : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  weight : ℤ

def nodes : List Node :=
  [⟨3,1,1,1,-84⟩,
   ⟨5,1,1,3,36⟩,
   ⟨5,1,3,1,36⟩,
   ⟨5,3,1,1,36⟩,
   ⟨7,1,1,5,-9⟩,
   ⟨7,1,3,3,-9⟩,
   ⟨7,1,5,1,-9⟩,
   ⟨7,3,1,3,-9⟩,
   ⟨7,3,3,1,-9⟩,
   ⟨7,5,1,1,-9⟩,
   ⟨9,1,1,7,1⟩,
   ⟨9,1,3,5,1⟩,
   ⟨9,1,5,3,1⟩,
   ⟨9,1,7,1,1⟩,
   ⟨9,3,1,5,1⟩,
   ⟨9,3,3,3,1⟩,
   ⟨9,3,5,1,1⟩,
   ⟨9,5,1,3,1⟩,
   ⟨9,5,3,1,1⟩,
   ⟨9,7,1,1,1⟩]

def weights (m : Node) : ℤ := m.weight * m.d^7

def base : ℕ := 11612160

def eval (m : Node) : Corner → ℝ := ![(m.x:ℝ)/m.d,(m.y:ℝ)/m.d,(m.z:ℝ)/m.d]

def valid (m : Node) := 0 < m.d ∧ m.x + m.y + m.z = m.d

instance (m : Node) : Decidable (valid m) := by unfold valid; infer_instance

def check (a b c : ℕ) : ℤ :=
  (nodes.map fun m => m.weight * (m.d:ℤ)^(7-(a+b+c)) * (m.x:ℤ)^a *
    (m.y:ℤ)^b * (m.z:ℤ)^c).sum

def expected (a b c : ℕ) : ℤ :=
  (base:ℤ) * 2 * a.factorial * b.factorial * c.factorial

def checks (a b c : ℕ) : Prop :=
  a+b+c ≤ 7 → check a b c * (2+(a+b+c)).factorial = expected a b c

instance (a b c : ℕ) : Decidable (checks a b c) := by unfold checks; infer_instance

theorem checked : ∀ a b c : Fin 8, checks a.val b.val c.val := by decide +kernel

theorem valid_nodes : ∀ m ∈ nodes, valid m := by decide +kernel

theorem eval_barycentric (m : Node) (h : valid m) : Barycentric (eval m) := by
  have hd : 0 < (m.d : ℝ) := by exact_mod_cast h.1
  constructor
  · intro i
    fin_cases i <;> simp [eval] <;> positivity
  · have he : (m.x:ℝ) + m.y + m.z = m.d := by exact_mod_cast h.2
    simp [eval,Fin.sum_univ_succ,← add_div,← add_assoc, he,hd.ne']

def quadrature (F : (Corner → ℝ) → ℝ) :=
  (nodes.map fun m => (weights m : ℝ) * F (eval m)).sum / base

def term (a b c : ℕ) (l : Corner → ℝ) := (l 0)^a * (l 1)^b * (l 2)^c

theorem term_node {a b c : ℕ} (h : a+b+c ≤ 7) (m : Node) (hm : valid m) :
    (weights m : ℝ) * term a b c (eval m) =
    ((m.weight * (m.d:ℤ)^(7-(a+b+c)) * (m.x:ℤ)^a * (m.y:ℤ)^b * (m.z:ℤ)^c : ℤ) : ℝ) := by
  have hd : 0 < (m.d : ℝ) := by exact_mod_cast hm.1
  simp [weights,term,eval,div_pow]
  have he : (m.d:ℝ)^7 = (m.d:ℝ)^(7-(a+b+c)) * ((m.d:ℝ)^a * m.d^b * m.d^c) := by
    rw [← pow_add,← pow_add,← pow_add,Nat.sub_add_cancel h]
  rw [he]
  field_simp

def exactMean (F : (Corner → ℝ) → ℝ) :=
  Integrable (fun r => F (coord 2 r)) (uniform 2) ∧
  (∫ r, F (coord 2 r) ∂uniform 2) = quadrature F

theorem term_exact {a b c : ℕ} (h : a+b+c ≤ 7) : exactMean (term a b c) := by
  let p : Corner → ℕ := ![a,b,c]
  have he : (fun r => term a b c (coord 2 r)) = monomial (n := 2) p := by
    ext r
    simp [term,p,coord,monomial,Fin.prod_univ_succ,mul_assoc]
  have ht : quadrature (term a b c) = (check a b c : ℝ) / base := by
    rw [quadrature,check,Int.cast_list_sum,List.map_map]
    exact congrArg (fun l : List ℝ => l.sum / base) (List.map_congr_left
      (fun m hm => term_node h m (valid_nodes m hm)))
  have hb : check a b c * (2+(a+b+c)).factorial = expected a b c :=
    checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h
  have hc := congrArg (fun z : ℤ => (z:ℝ)) hb
  unfold expected at hc
  push_cast at hc
  simp only [← add_assoc] at hc
  have hd : (0:ℝ) < base := by norm_num [base]
  rw [exactMean,he,uniform_monomial,ht]
  refine ⟨uniform_monomial_integrable _,?_⟩
  simp only [p,Fin.prod_univ_succ,Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.prod_empty, Finset.sum_empty,mul_one,add_zero,
    ← add_assoc]
  rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]]
  field_simp
  linarith only [hc]

inductive Poly (n : ℕ) : ((Corner → ℝ) → ℝ) → Prop where
  | mono (a b c : ℕ) (h : a+b+c ≤ n) : Poly n (term a b c)
  | add {F G} (hf : Poly n F) (hg : Poly n G) : Poly n (fun l => F l + G l)
  | scale {F} (k : ℝ) (hf : Poly n F) : Poly n (fun l => k * F l)
  | congr {F G} (hf : Poly n F) (h : ∀ l, Barycentric l → F l = G l) : Poly n G

variable {n k : ℕ} {F G : (Corner → ℝ) → ℝ}

theorem Poly.exact (hf : Poly n F) (h : n ≤ 7) : exactMean F := by
  induction hf with
  | mono a b c he => exact term_exact (he.trans h)
  | @add f g _ _ ih ig =>
    refine ⟨ih.1.add ig.1,?_⟩
    rw [integral_add ih.1 ig.1,ih.2,ig.2]
    simp only [quadrature,mul_add,List.sum_map_add,add_div]
  | @scale f k _ ih =>
    refine ⟨ih.1.const_mul _,?_⟩
    rw [integral_const_mul,ih.2]
    simp only [quadrature,mul_left_comm _ k,List.sum_map_mul_left,mul_div_assoc]
  | @congr f g _ he ih =>
    have hr : (fun r => f (coord 2 r)) =ᵐ[uniform 2] (fun r => g (coord 2 r)) :=
      (coord_barycentric 2).mono fun _ hh => he _ hh
    refine ⟨ih.1.congr hr,?_⟩
    rw [← integral_congr_ae hr,ih.2,quadrature,quadrature]
    exact congrArg (fun l : List ℝ => l.sum / base) (List.map_congr_left (fun m hm =>
      congrArg ((weights m : ℝ) * ·) (he _ (eval_barycentric m (valid_nodes m hm)))))

theorem Poly.weaken (hf : Poly n F) (h : n ≤ k) : Poly k F := by
  induction hf with
  | mono a b c he => exact .mono _ _ _ (he.trans h)
  | add _ _ ih ig => exact ih.add ig
  | scale c _ ih => exact ih.scale c
  | congr _ he ih => exact ih.congr he

theorem Poly.term_mul {a b c : ℕ} (hh : a+b+c ≤ n) (hg : Poly k G) :
    Poly (n+k) (fun l => term a b c l * G l) := by
  induction hg with
  | mono x y z he =>
    refine (Poly.mono (a+x) (b+y) (c+z) (by omega : a+x+(b+y)+(c+z) ≤ n+k)).congr ?_
    intro l _
    simp only [term,pow_add]
    ring
  | add _ _ ih ig => exact (ih.add ig).congr fun _ _ => (mul_add _ _ _).symm
  | scale d _ ih => exact (ih.scale d).congr fun _ _ => mul_left_comm _ _ _
  | congr _ he ih => exact ih.congr fun l hl => congrArg (_ * ·) (he l hl)

theorem Poly.mul (hf : Poly n F) (hg : Poly k G) : Poly (n+k) (fun l => F l * G l) := by
  induction hf with
  | mono a b c he => exact hg.term_mul he
  | add _ _ ih ig => exact (ih.add ig).congr fun _ _ => (add_mul _ _ _).symm
  | scale d _ ih => exact (ih.scale d).congr fun _ _ => (mul_assoc _ _ _).symm
  | congr _ he ih => exact ih.congr fun l hl => congrArg (· * _) (he l hl)

theorem Poly.sub (hf : Poly n F) (hg : Poly n G) : Poly n (fun l => F l - G l) :=
  (hf.add (hg.scale (-1))).congr (fun _ _ => by ring)

theorem Poly.sq (hf : Poly n F) : Poly (n+n) (fun l => (F l)^2) :=
  (hf.mul hf).congr (fun _ _ => (pow_two _).symm)

theorem Poly.coord (i : Corner) : Poly 1 (fun l => l i) := by
  fin_cases i
  · exact (Poly.mono 1 0 0 (by decide : 1+0+0 ≤ 1)).congr fun _ _ => by simp [term]
  · exact (Poly.mono 0 1 0 (by decide : 0+1+0 ≤ 1)).congr fun _ _ => by simp [term]
  · exact (Poly.mono 0 0 1 (by decide : 0+0+1 ≤ 1)).congr fun _ _ => by simp [term]

theorem Poly.const (x : ℝ) : Poly n (fun _ => x) :=
  ((Poly.mono 0 0 0 (Nat.zero_le n)).scale x).congr (fun _ _ => by simp [term])

end SpectralChen.Cubature.Rule
