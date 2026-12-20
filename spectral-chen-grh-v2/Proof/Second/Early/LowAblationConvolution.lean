import Second.Early.LowAblationSum

namespace Second.Early.LowAblation
open Finset SignedReflection.Reciprocal.Micro

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- The single-phase absolute-price envelope before maximisation over
the 105 phases has the same directed window and convolution as the
signed row. -/
def absoluteCurve (l : ℕ) : ℕ :=
  ((∑ k∈range 146,absoluteBin (303+k)*lane32 w24 (l-k))+E-1)/E

def roundedConvolution (q r s w : ℕ→ℕ) (n m b l e : ℕ) : ℕ :=
  ∑ i∈range n,∑ j∈range m,q i*r j*(((∑ k∈range b,s k*w (l-i-j-k))+e-1)/e)

def phasePay : ℕ :=
  roundedConvolution (fun i=>raw (152+i)) (fun j=>raw (303+j))
    (fun k=>absoluteBin (303+k)) (lane32 w24) 144 146 146 146 E
private theorem ceil_mul_ge_of_pos (a e : ℕ) (he : 0<e) :
    a≤e*((a+e-1)/e) := by
  have hrem:=Nat.mod_lt (a+e-1) he
  have heq:=Nat.mod_add_div (a+e-1) e
  omega

theorem ceil_mul_ge (a : ℕ) : a≤E*((a+E-1)/E) :=
  ceil_mul_ge_of_pos a E (by decide)

theorem convolution_le (q r s w : ℕ→ℕ) (n m b l e : ℕ) (he : 0<e) :
    rawConvolution q r s w n m b l ≤ e*roundedConvolution q r s w n m b l e := by
  unfold rawConvolution roundedConvolution
  calc
    _ = ∑ i∈range n,∑ j∈range m,q i*r j*(∑ k∈range b,s k*w (l-i-j-k)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro k hk
      ring
    _ ≤ ∑ i∈range n,∑ j∈range m,e*(q i*r j*(((∑ k∈range b,s k*w (l-i-j-k))+e-1)/e)) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      let a := ∑ k∈range b,s k*w (l-i-j-k)
      have h := Nat.mul_le_mul_left (q i*r j) (ceil_mul_ge_of_pos a e he)
      calc
        _ ≤ q i*r j*(e*((a+e-1)/e)) := h
        _ = e*(q i*r j*((a+e-1)/e)) := by ring
    _ = _ := by simp only [mul_sum]
end Second.Early.LowAblation
