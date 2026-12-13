import SpectralChen.CubatureInteger

/-!
# Correctness of the integer vertex readings
-/

noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Shape Cubature Wave

private theorem min_eq (x y : ℕ) : x - (x-y) = min x y := by omega

private theorem pos_cast (x y : ℕ) :
    ((x-y : ℕ):ℝ) / D = max ((x:ℝ)/D - (y:ℝ)/D) 0 := by
  rw [← sub_div]
  rcases le_total y x with h|h
  · rw [Nat.cast_sub h,max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) Dpos.le)]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) Dpos.le)]

private theorem min_cast (x y : ℕ) :
    ((x - (x-y) : ℕ):ℝ) / D = min ((x:ℝ)/D) ((y:ℝ)/D) := by
  rw [min_eq]
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) Dpos.le)]
  · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) Dpos.le)]

theorem clip_eq {p : P} (h : Ordered p) (t : ℕ) (j : Mask) :
    (p.clip t j:ℝ) / D = clipped (t / (D:ℝ)) j p.real := by
  have he (b : Bool) (n : ℕ) : ((if b then n else 0 : ℕ):ℝ) =
      if b then (n:ℝ) else 0 := by cases b <;> simp
  have hf (b : Bool) (n : ℝ) : (if b then n else 0) / D =
      if b then n / D else 0 := by cases b <;> simp
  rw [P.clip,min_cast,pos_cast,clipped,cut,h.len_eq]
  simp only [P.offset,Nat.cast_add,he,add_div,hf,shifted,P.real]
  congr 2
  ring

theorem alt_eq (f : Mask → ℤ) :
    (alt f : ℝ) / D = ∑ i, weight i * ((f i : ℝ) / D) := by
  simp only [alt,Mask,Fintype.sum_prod_type,Fintype.sum_bool,weight,Bool.false_eq_true,
    ite_true,ite_false]
  push_cast
  ring

theorem mass_eval {p : P} (h : Ordered p) (t : ℕ) :
    (p.M t : ℝ) / D = m (t / (D:ℝ)) p.real := by
  rw [P.M,alt_eq]
  simp only [Int.cast_natCast,clip_eq h]
  rfl

theorem cross_eval {p : P} (h : Ordered p) (t u : ℕ) :
    (p.G t u : ℝ) / D = G (t / (D:ℝ)) (u / (D:ℝ)) p.real := by
  rw [P.G,alt_eq]
  simp only [alt_eq,Int.cast_natCast,min_cast,clip_eq h,Finset.mul_sum,← mul_assoc]
  rfl

theorem reflected_eval {p : P} (h : Ordered p) (t u : ℕ) :
    (p.R t u : ℝ) / D = R (t / (D:ℝ)) (u / (D:ℝ)) p.real := by
  rw [P.R,alt_eq]
  simp only [alt_eq,Int.cast_natCast,pos_cast,Nat.cast_add,add_div,
    clip_eq h,← h.len_eq,Finset.mul_sum,← mul_assoc]
  rfl

end SpectralChen.Endpoint.Mesh
