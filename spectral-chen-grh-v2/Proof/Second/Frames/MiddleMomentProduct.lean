import Second.Frames.MiddlePrefix

/-! The degree-two logarithmic price is expanded over one quotient block
using three ordinary positive moments. The formula retains all the mixed
terms and requires only the same six directed prefix values. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def blockMoment (W : ℕ→ℝ) (s : Finset ℕ) (i : ℕ) : ℝ := ∑ n∈s,W n*(log n)^i

def tripleMoment (W : ℕ→ℝ) (s t : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ g∈s,∑ j∈t,∑ k∈t,W g*W j*W k*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i

theorem tripleMoment_product (W : ℕ→ℝ) (s t : Finset ℕ) (i j k : ℕ) :
    (∑ g∈s,∑ p∈t,∑ q∈t,W g*W p*W q*(log g)^i*(log p)^j*(log q)^k)=
      blockMoment W s i*blockMoment W t j*blockMoment W t k := by
  calc
    _ = ∑ g∈s,∑ p∈t,(W g*(log g)^i)*(W p*(log p)^j)*(∑ q∈t,W q*(log q)^k) := by
      apply sum_congr rfl
      intro g hg
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      exact sum_congr rfl fun q hq=>by ring
    _ = ∑ g∈s,(W g*(log g)^i)*(∑ p∈t,W p*(log p)^j)*(∑ q∈t,W q*(log q)^k) := by
      apply sum_congr rfl
      intro g hg
      rw [←sum_mul,←mul_sum]
    _ = _ := by
      unfold blockMoment
      rw [←sum_mul,←sum_mul]
theorem tripleMoment_zero (W : ℕ→ℝ) (s t : Finset ℕ) :
    tripleMoment W s t 0=blockMoment W s 0*(blockMoment W t 0)^2 := by
  unfold tripleMoment
  have h:=tripleMoment_product W s t 0 0 0
  simp only [pow_zero,mul_one] at h ⊢
  rw [h,pow_two,mul_assoc]

theorem tripleMoment_one (W : ℕ→ℝ) (s t : Finset ℕ) :
    tripleMoment W s t 1=blockMoment W s 1*(blockMoment W t 0)^2+
      2*blockMoment W s 0*blockMoment W t 0*blockMoment W t 1 := by
  unfold tripleMoment
  have he (g p q : ℕ) : W g*W p*W q*(log g+log p+log q)^1=
      W g*W p*W q*(log g)^1*(log p)^0*(log q)^0+
      W g*W p*W q*(log g)^0*(log p)^1*(log q)^0+
      W g*W p*W q*(log g)^0*(log p)^0*(log q)^1 := by ring
  simp_rw [he,sum_add_distrib,tripleMoment_product]
  ring

theorem tripleMoment_two (W : ℕ→ℝ) (s t : Finset ℕ) :
    tripleMoment W s t 2=blockMoment W s 2*(blockMoment W t 0)^2+
      4*blockMoment W s 1*blockMoment W t 0*blockMoment W t 1+
      2*blockMoment W s 0*blockMoment W t 0*blockMoment W t 2+
      2*blockMoment W s 0*(blockMoment W t 1)^2 := by
  unfold tripleMoment
  have he (g p q : ℕ) : W g*W p*W q*(log g+log p+log q)^2=
      W g*W p*W q*(log g)^2*(log p)^0*(log q)^0+
      W g*W p*W q*(log g)^0*(log p)^2*(log q)^0+
      W g*W p*W q*(log g)^0*(log p)^0*(log q)^2+
      2*(W g*W p*W q*(log g)^1*(log p)^1*(log q)^0)+
      2*(W g*W p*W q*(log g)^1*(log p)^0*(log q)^1)+
      2*(W g*W p*W q*(log g)^0*(log p)^1*(log q)^1) := by ring
  simp_rw [he,sum_add_distrib,←mul_sum,tripleMoment_product]
  ring

end
end Second.Frames

