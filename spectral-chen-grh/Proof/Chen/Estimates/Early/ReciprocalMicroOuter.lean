import Chen.Estimates.Early.ReciprocalMicroTail
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
variable {z y l J : ℕ} {s : Finset ℕ}

def line (q r f : ℕ → ℕ) (a b n k : ℕ) :=
  atN radix (vec radix q a * vec radix r b * vec radix f n) k
def safe (q r f : ℕ → ℕ) (a b n : ℕ) :=
  vec 1 q a * vec 1 r b * vec 1 f n < radix

lemma line_eq {q r f : ℕ → ℕ} (hs : safe q r f a b n) (fz : f 0 = 0) (hk : k < n) :
    line q r f a b n k = ∑ i ∈ range a, q i * ∑ j ∈ range b, r j * f (k-i-j) := by
  rw [line,vec_prod3 radix_pos q r f a b n k hs]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (k-i-j) (mem_range.mpr (by omega))]
  · split
    · rw [mul_assoc]
    · rw [show k-i-j = 0 by omega,fz,mul_zero,mul_zero]
  · intro u _ hu
    simp [show i+j+u ≠ k by omega]

def penalty (q f : ℕ → ℕ) (l b J : ℕ) :=
  l * 18000000 * vec 1 q (b-J) * upcost f (b-J)

def total (q r f : ℕ → ℕ) (a b n l J k : ℕ) :=
  line q r f a b n k + penalty q f l b J

lemma pen_le (q f : ℕ → ℕ) (l J : ℕ) (hk : k ≤ b) :
    ∑ i ∈ range a, q i * (l*18000000*upcost f (k-i-J)) ≤ penalty q f l b J := by
  let F := fun i => q i * (l*18000000*upcost f (k-i-J))
  have hx : (∑ i ∈ range a, F i) ≤ ∑ i ∈ range (b-J), F i := by
    apply le_trans (b:=∑ i ∈ range (max a (b-J)), F i)
    · exact sum_le_sum_of_subset (range_mono (le_max_left _ _))
    · exact (sum_subset (range_mono (le_max_right _ _)) (fun i _ hi => by
        have := mt mem_range.mpr hi
        simp [F,show k-i-J = 0 by omega,upcost,vec])).symm.le
  refine hx.trans ?_
  rw [penalty,vec_one,mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  unfold F
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (l*18000000)
    (upcost_mono f (by omega : k-i-J ≤ b-J)))).trans_eq (by ring)

def quote (r f : ℕ → ℕ) (b l J k : ℕ) :=
  (∑ j ∈ range b, r j * f (k-j)) + l * 18000000 * upcost f (k-J)

lemma total_le {q r f : ℕ → ℕ} (l J : ℕ) (hs : safe q r f a b n)
    (fz : f 0 = 0) (hk : k < n) (hb : k ≤ b) :
    (∑ i ∈ range a, q i * quote r f b l J (k-i)) ≤ total q r f a b n l J k := by
  simp only [total,line_eq hs fz hk,quote,mul_add,sum_add_distrib]
  exact Nat.add_le_add_left (pen_le q f l J hb) _

lemma short_cost {r f : ℕ → ℕ} (l J : ℕ)
    (hs : safe (fun i => raw (z+i)) r f a b n) (fz : f 0 = 0)
    (hk : k < n) (hb : k ≤ b) (hz : 96 ≤ z) (ha : a+z ≤ 834 ∨ a=0)
    (ht : Above s z) (hm : ∀ p ∈ s, bin p-z < a) :
    ∑ q ∈ s, (E:ℝ)/q * quote r f b l J (k-(bin q-z)) ≤
      ↑(total (fun i => raw (z+i)) r f a b n l J k) := by
  have he := mass_fiber ht hm 1 (fun i => quote r f b l J (k-i))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at he
  rw [he]
  refine le_trans ?_ (Nat.cast_le.mpr (total_le l J hs fz hk hb))
  rw [Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mass_bound hz (by have := mem_range.mp hi; omega) ht)
    (by positivity)

end SignedReflection.Reciprocal.Micro
