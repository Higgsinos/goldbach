import Chen.Estimates.Common.ReciprocalMainData
import Chen.Estimates.Common.ReciprocalShift

noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {i z : ℕ}

def c : ℝ := 4597/13800
def x (i : ℕ) : ℝ := (i:ℝ)/42000
def top (i : ℕ) := (1-x i)/c - 1
def ell (z : ℕ) : ℝ := (z:ℝ)/10000000
def coef (i z : ℕ) := (ell z + 1/1000000000)/(1-x (i+1))

lemma log_bound (hi : i < 14000) (h : valid i z) : log (top i) ≤ ell z := by
  have hr : (i:ℝ) < 14000 := by exact_mod_cast hi
  have hp : 0 < top i := by unfold top x c; linarith only [hr]
  have he := sum_le_exp_of_nonneg (by unfold ell; positivity : 0 ≤ ell z) 7
  apply (log_le_iff_le_exp hp).mpr
  apply le_trans _ he
  unfold valid poly at h
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 42000)] at hh
  push_cast at hh
  norm_num [sum_range_succ, Nat.factorial, ell,top,x,c]
  linarith only [hh]

lemma price_bound (hi₀ : 3738 ≤ i) (hi : i < 14000) (z : ℕ) :
    coef i z * (1/(i:ℝ)+1/1000000000000) ≤ (price i z:ℝ) / 1000000000000 := by
  let a := (100*z+1)*(1000000000000+i)*42000
  let b := 1000000000*i*(41999-i)
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have h : a ≤ price i z * b := by
    change a ≤ (a/b + 1)*b
    have h₁ := Nat.div_add_mod a b
    have h₂ := Nat.mod_lt a hb
    rw [add_mul, one_mul, Nat.mul_comm (a/b)]
    omega
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  unfold a b at hh
  rw [Nat.cast_mul _ (1000000000*i*(41999-i)),Nat.cast_mul _ (41999-i),
    Nat.cast_sub (by omega : i ≤ 41999)] at hh
  push_cast at hh
  have hi₁ : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hi₂ : (i:ℝ) < 14000 := by exact_mod_cast hi
  have hd : 0 < 1-x (i+1) := by unfold x; push_cast; linarith
  rw [coef, div_mul_eq_mul_div,div_le_div_iff₀ hd (by norm_num)]
  unfold ell x
  push_cast
  field_simp
  linarith only [hh]

lemma coef_pos (hi : i < 14000) (z : ℕ) : 0 < coef i z := by
  have hi₂ : (i:ℝ) < 14000 := by exact_mod_cast hi
  have hd : 0 < 1-x (i+1) := by unfold x; push_cast; linarith
  unfold coef ell
  positivity

lemma short_charge (g : GRH) {L : ℝ} (hL : 4600 ≤ L) (hi₀ : 3738 ≤ i)
    (hi : i < 14000) (z : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ L*x i ≤ log p ∧ log p ≤ L*x (i+1)) :
    (∑ p ∈ s, coef i z / (p:ℝ)) ≤ (price i z:ℝ) / 1000000000000 := by
  have h₀ : 0 < L := by linarith
  have h₁ : (3738:ℝ) ≤ i := by exact_mod_cast hi₀
  have h₂ : 0 < (i:ℝ) := by linarith
  have hu : 15 ≤ L * x i := by
    unfold x
    linarith only [mul_le_mul hL h₁ (by norm_num) h₀.le]
  have huv : L*x i ≤ L*x (i+1) := by
    apply mul_le_mul_of_nonneg_left _ h₀.le
    unfold x
    push_cast
    linarith
  have h := t2 g hu huv s (fun p hp => by
    obtain ⟨hₚ,hlo,hhi⟩ := hs p hp
    have hpos : (0:ℝ)<p := by exact_mod_cast hₚ.pos
    exact ⟨hₚ,(le_log_iff_exp_le hpos).mp hlo,(log_le_iff_le_exp hpos).mp hhi⟩)
  have he : (L*x (i+1))/(L*x i) = 1+1/(i:ℝ) := by
    unfold x
    push_cast
    field_simp
  have hu' : 200 ≤ L*x i := by
    unfold x
    linarith only [mul_le_mul hL h₁ (by norm_num) h₀.le]
  rw [he] at h
  have hlog := log_le_sub_one_of_pos (show 0 < 1+1/(i:ℝ) by positivity)
  have hh : (∑ p ∈ s, 1/(p:ℝ)) ≤ 1/(i:ℝ)+1/1000000000000 := by
    linarith only [h,hlog,endpoint_small hu',endpoint_small (hu'.trans huv)]
  have ht := (mul_le_mul_of_nonneg_left hh (coef_pos hi z).le).trans (price_bound hi₀ hi z)
  simpa only [div_eq_mul_inv,one_mul,← mul_sum] using ht

end SignedReflection.Reciprocal.Main
