import Second.Frames.TraceConstants

/-! A full period of the integers coprime to thirty. Counting and the
first weighted sum are reduced to the thirty exact endpoint values. -/

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

def coprime30Count (n : ℕ) : ℕ :=
  ∑ m ∈ range n, if m.Coprime 30 then 1 else 0

def coprime30Weighted (n : ℕ) : ℕ :=
  ∑ m ∈ range n, if m.Coprime 30 then m else 0

theorem coprime30_shift (n k : ℕ) : (30*k+n).Coprime 30 ↔ n.Coprime 30 := by
  rw [add_comm]
  exact Nat.coprime_add_mul_left_left n 30 k

theorem count30_period (k r : ℕ) :
    coprime30Count (30*k+r) = coprime30Count (30*k)+coprime30Count r := by
  unfold coprime30Count
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl fun n hn => by simp only [coprime30_shift]

theorem count30_blocks (k : ℕ) : coprime30Count (30*k)=8*k := by
  induction k with
  | zero => simp [coprime30Count]
  | succ k ih =>
    rw [Nat.mul_succ,count30_period,ih,show coprime30Count 30=8 by decide]
    omega

theorem weighted30_period (k r : ℕ) :
    coprime30Weighted (30*k+r) =
      coprime30Weighted (30*k) + 30*k*coprime30Count r+coprime30Weighted r := by
  unfold coprime30Weighted coprime30Count
  rw [sum_range_add,mul_sum]
  simp only [coprime30_shift]
  rw [add_assoc,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun n hn => by split_ifs <;> ring

theorem weighted30_blocks (k : ℕ) : coprime30Weighted (30*k)=120*k^2 := by
  induction k with
  | zero => simp [coprime30Weighted]
  | succ k ih =>
    rw [Nat.mul_succ,weighted30_period,ih,show coprime30Count 30=8 by decide,
      show coprime30Weighted 30=120 by decide]
    ring

theorem count30_remainder : ∀ r : Fin 30, 15*coprime30Count (r.val+1) ≤ 4*r.val+15 := by
  decide

theorem weighted30_remainder : ∀ r : Fin 30, 15*coprime30Weighted (r.val+1) ≤ 2*r.val^2+36*r.val := by
  decide

theorem count30_bound (n : ℕ) : 15*coprime30Count (n+1) ≤ 4*n+15 := by
  let k := n/30
  let r := n%30
  have hn : n=30*k+r := (Nat.div_add_mod n 30).symm
  have hr : r<30 := Nat.mod_lt _ (by decide)
  have he : n+1=30*k+(r+1) := by omega
  rw [he,count30_period,count30_blocks]
  have h := count30_remainder ⟨r,hr⟩
  change 15*coprime30Count (r+1)≤4*r+15 at h
  omega

theorem weighted30_bound (n : ℕ) :
    15*coprime30Weighted (n+1) ≤ 2*n^2+36*n := by
  let k := n/30
  let r := n%30
  have hn : n=30*k+r := (Nat.div_add_mod n 30).symm
  have hr : r<30 := Nat.mod_lt _ (by decide)
  have he : n+1=30*k+(r+1) := by omega
  rw [he,weighted30_period,weighted30_blocks,hn]
  have h1 := Nat.mul_le_mul_left (30*k) (count30_remainder ⟨r,hr⟩)
  have h2 := weighted30_remainder ⟨r,hr⟩
  nlinarith only [h1,h2,show 0≤k by omega]

def coprime30Range (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun k => k.Coprime 30

theorem coprime30Range_eq (n : ℕ) :
    coprime30Range n = (range (n+1)).filter (fun k => k.Coprime 30) := by
  ext k
  simp only [coprime30Range,mem_filter,mem_Icc,mem_range,Nat.lt_succ_iff]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · rintro ⟨h,hc⟩
    have h0 : k≠0 := by intro he; subst k; norm_num at hc
    exact ⟨⟨by omega,h⟩,hc⟩

theorem coprime30Range_count (n : ℕ) :
    ((coprime30Range n).card:ℝ) ≤ (4/15:ℝ)*n+1 := by
  rw [coprime30Range_eq]
  have he : ((range (n+1)).filter (fun k => k.Coprime 30)).card = coprime30Count (n+1) := by
    rw [coprime30Count,←sum_filter,sum_const]
    simp
  rw [he]
  have h : (15:ℝ)*coprime30Count (n+1)≤4*n+15 := by exact_mod_cast count30_bound n
  linarith

theorem coprime30Range_weighted (n : ℕ) :
    (∑ k∈coprime30Range n,(k:ℝ)) ≤ (2/15:ℝ)*n^2+(12/5:ℝ)*n := by
  rw [coprime30Range_eq,← Nat.cast_sum]
  have he : (∑ k∈(range (n+1)).filter (fun k => k.Coprime 30),k) = coprime30Weighted (n+1) := by
    rw [coprime30Weighted,sum_filter]
  rw [he]
  have hn : (15:ℝ)*coprime30Weighted (n+1)≤2*(n:ℝ)^2+36*n := by exact_mod_cast weighted30_bound n
  linarith

end
end Second.Frames

