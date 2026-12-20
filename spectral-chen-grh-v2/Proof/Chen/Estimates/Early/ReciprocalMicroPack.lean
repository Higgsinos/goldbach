import Chen.Estimates.Early.ReciprocalMicroDigit
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}

def vec (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => vec B f n + f n * B^n

def atN (B x k : ℕ) := x / B^k % B

lemma vec_sum (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : vec B f n = ∑ i ∈ range n, f i * B^i := by
  induction n with
  | zero => simp [vec]
  | succ n ih => rw [vec,ih,sum_range_succ]

lemma vec_one (f : ℕ → ℕ) (n : ℕ) : vec 1 f n = ∑ i ∈ range n, f i := by
  simp [vec_sum]

lemma vec_read (B x n : ℕ) : vec B (atN B x) n = x % B^n := by
  induction n with
  | zero => simp [vec,Nat.mod_one]
  | succ n ih =>
    rw [vec,ih,atN,pow_succ,←Nat.mod_mul_right_div_self]
    have he := Nat.mod_add_div (x%(B^n*B)) (B^n)
    rw [Nat.mod_mod_of_dvd x (dvd_mul_right _ _),mul_comm] at he
    exact he

lemma vec_prod (hB : 0 < B) (f g : ℕ → ℕ) (a b k : ℕ)
    (h : vec 1 f a * vec 1 g b < B) :
    atN B (vec B f a * vec B g b) k =
      ∑ i ∈ range a, ∑ j ∈ range b, if i+j=k then f i * g j else 0 := by
  rw [vec_one,vec_one,sum_mul_sum,←sum_product'] at h
  rw [vec_sum,vec_sum,sum_mul_sum,←sum_product',←sum_product']
  let m : ℕ × ℕ → ℕ := fun p => f p.1 * g p.2
  let d : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have he : ∀ p : ℕ × ℕ, f p.1 * B^p.1 * (g p.2 * B^p.2) = m p * B^(d p) := by
    intro p
    unfold m d
    rw [pow_add]; ring
  simp_rw [he]
  exact read_any hB m d k h

lemma vec_prod3 (hB : 0 < B) (f g q : ℕ → ℕ) (a b n k : ℕ)
    (h : vec 1 f a * vec 1 g b * vec 1 q n < B) :
    atN B (vec B f a * vec B g b * vec B q n) k =
      ∑ i ∈ range a, ∑ j ∈ range b, ∑ l ∈ range n,
        if i+j+l=k then f i * g j * q l else 0 := by
  rw [vec_one,vec_one,vec_one,sum_mul_sum,←sum_product',sum_mul_sum,←sum_product'] at h
  rw [vec_sum,vec_sum,vec_sum,sum_mul_sum,←sum_product',sum_mul_sum,←sum_product',
    ←sum_product',←sum_product']
  let m : (ℕ × ℕ) × ℕ → ℕ := fun p => f p.1.1 * g p.1.2 * q p.2
  let d : (ℕ × ℕ) × ℕ → ℕ := fun p => p.1.1 + p.1.2 + p.2
  have he : ∀ p : (ℕ × ℕ) × ℕ,
      f p.1.1 * B^p.1.1 * (g p.1.2 * B^p.1.2) * (q p.2 * B^p.2) = m p * B^(d p) := by
    intro p
    unfold m d
    rw [pow_add,pow_add]; ring
  simp_rw [he]
  exact read_any hB m d k h

end SignedReflection.Reciprocal.Micro
