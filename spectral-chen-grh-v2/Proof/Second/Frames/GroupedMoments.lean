import Second.Frames.GroupedSource
import Second.Frames.PairCharacters

/-! The second and fourth base moments are retained before the short
Parseval average and before integrating the height variable. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem base_fourth_mean (C : ι→ℝ) (hC : ∀ i,0≤C i) {R₂ R₄ x : ℝ}
    (h₂ : 0≤R₂) (h₄ : 0≤R₄) (hx : 0≤x)
    (h2 : (∑ i,C i^2)≤(Fintype.card ι:ℝ)*R₂^2)
    (h4 : (∑ i,C i^4)≤(Fintype.card ι:ℝ)*R₄^2) :
    (∑ i,(C i+x)^4)≤(Fintype.card ι:ℝ)*(R₄+2*R₂*x+x^2)^2 := by
  let n:ℝ:=Fintype.card ι
  have hn : 0<n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α:=ι))
  have h1 : (∑ i,C i)≤n*R₂ := by
    have h:=sum_mul_sq_le_sq_mul_sq (univ : Finset ι) C (fun _=>1:ι→ℝ)
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have he : (∑ i,C i)^2≤(n*R₂)^2 := by
      exact h.trans ((mul_le_mul_of_nonneg_right h2 hn.le).trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by positivity))
  have h3 : (∑ i,C i^3)≤n*R₂*R₄ := by
    have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) C (fun i=>C i^2)
    simp_rw [←pow_succ',show ∀ y:ℝ,(y^2)^2=y^4 by intro y; ring] at h
    have he : (∑ i,C i^3)^2≤(n*R₂*R₄)^2 := by
      exact h.trans ((mul_le_mul h2 h4 (sum_nonneg fun i _=>by positivity) (by positivity)).trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by positivity))
  have h2' : (∑ i,C i^2)≤n*R₄ := by
    have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) (fun i=>C i^2) (fun _=>1:ι→ℝ)
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    simp_rw [show ∀ y:ℝ,(y^2)^2=y^4 by intro y; ring] at h
    have he : (∑ i,C i^2)^2≤(n*R₄)^2 := by
      exact h.trans ((mul_le_mul_of_nonneg_right h4 hn.le).trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by positivity))
  have hsum : (∑ i,(C i+x)^4) = (∑ i,C i^4)+4*x*(∑ i,C i^3)+6*x^2*(∑ i,C i^2)+4*x^3*(∑ i,C i)+n*x^4 := by
    simp only [mul_sum,←sum_add_distrib]
    have hn' : n*x^4=∑ i:ι,x^4 := by simp [n,nsmul_eq_mul]
    rw [hn',←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have h22 : 4*x^2*(∑ i,C i^2)≤4*x^2*n*R₂^2 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h2 (show 0≤4*x^2 by positivity)
  have h24 : 2*x^2*(∑ i,C i^2)≤2*x^2*n*R₄ := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h2' (show 0≤2*x^2 by positivity)
  have h11 := mul_le_mul_of_nonneg_left h1 (show 0≤4*x^3 by positivity)
  have h33 := mul_le_mul_of_nonneg_left h3 (show 0≤4*x by positivity)
  change _≤n*(R₄+2*R₂*x+x^2)^2
  rw [hsum]
  nlinarith only [h4,h22,h24,h11,h33]

end
end Second.Frames
