import Second.Frames.ColumnConvolution
import Second.Frames.TraceConstants

/-! Exact first logarithmic moment of a finite Euler product, and a
uniform upper bound for its local logarithmic loss. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def traceLocal (p : ℕ) : ℝ := 1/((p:ℝ)*((p:ℝ)-2))
def traceWeight (d : Finset ℕ) : ℝ := ∏ p ∈ d, traceLocal p
def traceEuler (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1+traceLocal p)

theorem traceLocal_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ traceLocal p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))

theorem traceWeight_eq {K N U : ℕ} {d : Finset ℕ} (hd : d ∈ labels K N U) :
    labelWeight d/(level d:ℝ) = traceWeight d := by
  rw [labelWeight_prod hd]
  unfold level traceWeight traceLocal
  rw [Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [div_div, mul_comm ((p:ℝ)-2)]

theorem traceWeight_nonneg {P d : Finset ℕ} (hd : d ⊆ P) (hP : ∀ p ∈ P, 3 ≤ p) :
    0 ≤ traceWeight d := prod_nonneg fun p hp => traceLocal_nonneg (hP p (hd hp))

theorem traceEuler_pos {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) :
    0 < traceEuler P := prod_pos fun p hp => by linarith [traceLocal_nonneg (hP p hp)]

theorem traceWeight_total (P : Finset ℕ) :
    (∑ d ∈ P.powerset, traceWeight d) = traceEuler P := by
  unfold traceEuler traceWeight
  simp only [add_comm (1:ℝ), prod_add, prod_const_one, mul_one]

theorem moment_product (P : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ p ∈ P, 1+f p ≠ 0) :
    (∑ d ∈ P.powerset, (∏ p ∈ d, f p) * ∑ p ∈ d, g p) =
      (∏ p ∈ P, (1+f p)) * ∑ p ∈ P, (f p/(1+f p))*g p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hfS : ∀ q ∈ S, 1+f q ≠ 0 := fun q hq => hf q (mem_insert_of_mem hq)
    rw [sum_powerset_insert hp, prod_insert hp, sum_insert hp]
    have hsum : (∑ d ∈ S.powerset, ∏ q ∈ d, f q) = ∏ q ∈ S, (1+f q) := by
      simp only [add_comm (1:ℝ), prod_add,prod_const_one,mul_one]
    have he (d : Finset ℕ) (hd : d ∈ S.powerset) :
        (∏ q ∈ insert p d, f q) * ∑ q ∈ insert p d, g q =
        f p*(g p*(∏ q ∈ d,f q) + (∏ q ∈ d,f q)*∑ q ∈ d,g q) := by
      have hnp : p ∉ d := fun h => hp ((mem_powerset.mp hd) h)
      rw [prod_insert hnp,sum_insert hnp]
      ring
    rw [sum_congr rfl he, ← mul_sum, sum_add_distrib, ← mul_sum, hsum, ih hfS]
    field_simp [hf p (mem_insert_self p S)]
    ring

theorem traceEuler_logmoment {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) :
    (∑ d ∈ P.powerset, traceWeight d * log (level d)) =
      traceEuler P * ∑ p ∈ P, log p/((p:ℝ)-1)^2 := by
  have he (d : Finset ℕ) (hd : d ∈ P.powerset) :
      log (level d) = ∑ p ∈ d, log p := by
    unfold level
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    have h := hP p ((mem_powerset.mp hd) hp)
    exact_mod_cast (show p ≠ 0 by omega)
  rw [sum_congr rfl (fun d hd => by rw [he d hd])]
  unfold traceWeight traceEuler
  rw [moment_product P traceLocal (fun p => log p) (fun p hp => by
    have hh := traceLocal_nonneg (hP p hp); linarith)]
  congr 1
  apply sum_congr rfl
  intro p hp
  have hh : (3:ℝ) ≤ p := by exact_mod_cast hP p hp
  unfold traceLocal
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (p:ℝ)-2 ≠ 0 := by linarith
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have h3 : 1+1/((p:ℝ)*((p:ℝ)-2)) ≠ 0 := by
    have h := traceLocal_nonneg (hP p hp)
    unfold traceLocal at h
    linarith
  have he : 1+1/((p:ℝ)*((p:ℝ)-2)) =
      ((p:ℝ)-1)^2/((p:ℝ)*((p:ℝ)-2)) := by
    field_simp [hp0,h2]
    ring
  rw [he]
  field_simp [h1,h2,hp0]

theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ √x := by
  have hpos := Real.sqrt_pos.2 hx
  have hl := log_le_sub_one_of_pos (by positivity : 0 < √x/2)
  rw [Real.log_div hpos.ne' (by norm_num)] at hl
  have he := Real.log_sqrt hx.le
  linarith [Real.log_two_lt_d9]

def lossTerm (p : ℕ) : ℝ := log p/((p:ℝ)-1)^2

theorem lossTerm_upper {p : ℕ} (hp : 7 ≤ p) :
    lossTerm p ≤ (11/5)*(1/√((p:ℝ)-2)-1/√((p:ℝ)-1)) := by
  have h7 : (7:ℝ) ≤ p := by exact_mod_cast hp
  let a := √((p:ℝ)-2)
  let b := √((p:ℝ)-1)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hsqA : a^2 = (p:ℝ)-2 := Real.sq_sqrt (by linarith)
  have hsqB : b^2 = (p:ℝ)-1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hlog := log_le_sqrt (x := (p:ℝ)) (by linarith)
  have hs : √(p:ℝ) ≤ (11/10)*b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hsqB,h7]
  have hh : 1/(b^3) ≤ 2*(1/a-1/b) := by
    have hmid : a*b*(a+b) ≤ 2*b^3 := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hab hb.le)
        (show a+b ≤ 2*b by linarith) (by positivity) (by positivity)
      nlinarith only [h1]
    have he : (1/a-1/b) * (a*b*(a+b)) = 1 := by
      field_simp [ha.ne',hb.ne']
      nlinarith only [hsqA,hsqB]
    have hpos : 0 < a*b*(a+b) := by positivity
    apply le_of_mul_le_mul_left _ hpos
    have hh' : a*b*(a+b) * (1/b^3) ≤ 2 := by
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      exact hmid
    rw [show a*b*(a+b)*(2*(1/a-1/b)) = 2*((1/a-1/b)*(a*b*(a+b))) by ring,he,mul_one]
    exact hh'
  unfold lossTerm
  calc
    _ ≤ ((11/10)*b)/((p:ℝ)-1)^2 := div_le_div_of_nonneg_right (hlog.trans hs) (sq_nonneg _)
    _ = (11/10)*(1/b^3) := by rw [← hsqB]; field_simp [hb.ne']
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 11/10)
      change (11/10)*(1/b^3) ≤ (11/5)*(1/a-1/b)
      linarith only [h]

theorem telescoping_root {U : ℕ} (hU : 6 ≤ U) :
    (∑ p ∈ Icc 7 U, (1/√((p:ℝ)-2)-1/√((p:ℝ)-1))) =
      1/√5-1/√((U:ℝ)-1) := by
  induction U,hU using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hset : Icc 7 (n+1) = insert (n+1) (Icc 7 n) := by
      ext p
      simp only [mem_insert,mem_Icc]
      omega
    rw [hset,sum_insert (by simp),ih]
    push_cast
    rw [show (n:ℝ)+1-2 = n-1 by ring, show (n:ℝ)+1-1=n by ring]
    ring

theorem lossTerm_total (P : Finset ℕ) {U : ℕ} (hP : P ⊆ Icc 7 U) :
    (∑ p ∈ P, lossTerm p) ≤ 1 := by
  by_cases hU : 6 ≤ U
  · have h := (sum_le_sum_of_subset_of_nonneg hP (f:=lossTerm) (fun p hp _ =>
      div_nonneg (log_natCast_nonneg p) (sq_nonneg _))).trans
      (sum_le_sum (fun p hp => lossTerm_upper (mem_Icc.mp hp).1))
    rw [← mul_sum,telescoping_root hU] at h
    have hn : 0 ≤ 1/√((U:ℝ)-1) := by positivity
    have hc : (11/5:ℝ)/√5 ≤ 1 := (div_le_one (by positivity)).mpr
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
    rw [show (11/5:ℝ)/√5 = (11/5)*(1/√5) by ring] at hc
    linarith only [h,hc,mul_nonneg (by norm_num : (0:ℝ)≤11/5) hn]
  · have hzero : P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := mem_Icc.mp (hP hp)
      omega
    simp [hzero]

end
end Second.Frames

