import SpectralChen.Reflection.GlobalOrderedLowerInterval
import SpectralChen.Reflection.GlobalOrderedLowerWeight
/-! Integer prices for the T9 mass and spacing, in billionths. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real SignedReflection.Targets
open SpectralChen.Lanes (shift shift_le)
set_option maxHeartbeats 1600000
variable {i j : ℕ} {s : Finset ℕ}

def total (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f i n + f (i+n+1)

def W (i j k : ℕ) := if i < k then weight (j-k) else 0

def M (i j : ℕ) :=
  Grid.up (total price i (j-i)*10^9) (2^52) + E j*10000

def D (i j : ℕ) :=
  let energy := total (fun k => price k*W i j k) i (j-i)
  let diff := total (fun k => W i j (k-1)-W i j k) i (j-i)
  Grid.up (energy*10^9+(diff+W i j j)*E j*10000*2^52) (2^52*R^2)

theorem total_eq (f : ℕ → ℕ) (h : i ≤ j) : total f i (j-i) = ∑ k ∈ Ioc i j, f k := by
  induction j,h using Nat.le_induction with
  | base => simp [total]
  | succ j hj ih =>
    rw [Nat.succ_sub hj,total,ih,Nat.add_sub_of_le hj,sum_Ioc_succ_top hj]

theorem mass (g : GRH) (hi : 80 ≤ i) (hj : i ≤ j)
    (hs : ∀ p ∈ s, p.Prime ∧ i < shift 32 p ∧ shift 32 p ≤ j) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (M i j:ℝ)/10^9 := by
  have h := interval g (s:=s) (fun p hp => (hs p hp).1) hi hj le_rfl
  unfold delta at h
  rw [sum_sub_distrib,bucket_sum,← sum_div,filter_true_of_mem (fun p hp =>
    mem_Ioc.mpr (hs p hp).2)] at h
  have he := Grid.up_le ((∑ k ∈ Ioc i j, price k)*10^9) (2^52) (by positivity)
  rw [M,total_eq _ hj,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he,h]

theorem debit (g : GRH) (hi : 80 ≤ i) (hj : i ≤ j)
    (hs : ∀ p ∈ s, p.Prime ∧ i < shift 32 p ∧ shift 32 p ≤ j) :
    (∑ p ∈ s, (1/(p:ℝ))*(weight (j-shift 32 p):ℝ)) ≤
      (D i j:ℝ)/10^9*(R:ℝ)^2 := by
  have h := weighted g (s:=s) (fun p hp => (hs p hp).1) hi hj (W i j)
  have he : (∑ k ∈ Ioc i j, bucket s k*(W i j k:ℝ)) =
      (∑ p ∈ s, (1/(p:ℝ))*(weight (j-shift 32 p):ℝ)) := by
    simp only [bucket,sum_filter,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨_,ha,hb⟩ := hs p hp
    rw [sum_ite_eq,ite_eq_left (mem_Ioc.mpr ⟨ha,hb⟩),W,ite_eq_left ha]
  rw [← he]
  refine h.trans ?_
  simp only [D,total_eq _ hj]
  generalize (∑ k ∈ Ioc i j, price k*W i j k) = a
  generalize (∑ k ∈ Ioc i j, (W i j (k-1) - W i j k)) = b
  have hh := Grid.up_le (a*10^9+(b+W i j j)*E j*10000*2^52) (2^52*R^2)
    (by unfold R; positivity)
  have hr := Rpos
  rw [div_le_iff₀ (by unfold R; positivity)] at hh
  push_cast at hh ⊢
  linarith only [hh]

end SpectralChen.Intervals.Rows.Ordered.Shell
