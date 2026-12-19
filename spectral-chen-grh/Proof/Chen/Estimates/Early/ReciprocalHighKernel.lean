import Chen.Estimates.Early.ReciprocalHighLong
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {c : Cell} {p q r s z y d D N w C T H : ℕ}

def packedW := vec R (lane32 w43) 1024
def upperFn (y b k : ℕ) :=
  atN R (vec R (upperR y) b * packedW) k +
  if k ≤ 834-y then 0 else 4*18000000*1481481482

lemma win_cap : vec 1 (lane32 w43) 1024 ≤ 1024*2^32 := by
  rw [vec_one]
  exact (sum_le_sum (s:=range 1024) (fun i _ => (lane32_lt w43 i).le)).trans (by simp)

lemma w_zero : lane32 w43 0 = 0 := by decide +kernel

lemma upper_fn_eq (hs : vec 1 (upperR y) b * (1024*2^32) < R) (hk : k < 1024) :
    upperFn y b k = (∑ j ∈ range b, upperR y j * lane32 w43 (k-j)) +
      if k ≤ 834-y then 0 else 4*18000000*1481481482 := by
  rw [upperFn,packedW,vec_prod (by decide : 0 < R) _ _ _ _ _
    ((Nat.mul_le_mul_left _ win_cap).trans_lt hs)]
  refine congrArg (fun m : ℕ => m + if k ≤ 834-y then 0 else 4*18000000*1481481482) ?_
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (k-j) (mem_range.mpr (by omega))]
  · split
    · rfl
    · simp [show k-j=0 by omega,w_zero]
  · intro i _ hi
    simp [show j+i ≠ k by omega]

lemma upper_zero (hs : vec 1 (upperR y) b * (1024*2^32) < R) : upperFn y b 0 = 0 := by
  rw [upper_fn_eq hs (by decide)]
  simp [w_zero]

lemma upper_bound (hs : vec 1 (upperR y) b * (1024*2^32) < R) (hk : k < 1024) :
    quote (upperR y) (lane32 w43) b 4 (834-y) k ≤ upperFn y b k := by
  rw [upper_fn_eq hs hk,quote]
  apply Nat.add_le_add_left
  split
  · rename_i h
    simp [Nat.sub_eq_zero_of_le h,upcost,vec]
  · exact Nat.mul_le_mul_left _ (window_up prices43 (by omega))

def highTerm (c : Cell) (N q r s : ℕ) : ℝ :=
  (E:ℝ)/s * c.G (log s) * (arg N q r s * c.W (arg N q r s))

lemma high_inner (G : GRH) (hc : GridBox c z y d 4)
    (hw : Window c N D 5 w43) (hn : 0 < N) (hd : D ≤ d)
    (hu : d-z-2*y < 1024) (hcap : vec 1 (upperR y) (d-z-2*y) * (1024*2^32)<R)
    (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    (∑ s ∈ c.long, highTerm c N q r s) ≤
      (upperFn y (d-z-2*y) (D-bin q-bin r-y):ℝ) / (4*E) := by
  obtain ⟨hq,hq',-⟩ := hc.short_spec hq
  obtain ⟨hr,hr',-⟩ := hc.long_spec hr
  have hk : D-bin q-bin r-y ≤ d-z-2*y := by omega
  have hw' := upper_weighted G hc (lane32 w43) w_zero hk
  rw [←div_div,le_div_iff₀ E_pos,sum_mul]
  apply le_trans _ (hw'.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (upper_bound hcap (hk.trans_lt hu))) (by norm_num)))
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hs',-⟩ := hc.long_spec hs
  have hi := win_point hw hn hq hr hs (by omega)
  have he : D-bin q-bin r-y-(bin s-y) = D-(bin q+bin r+bin s) := by omega
  rw [he,highTerm,mul_assoc ((E:ℝ)/s*c.G _)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ E_pos).mp hi)
    (mul_nonneg (by positivity) (c.G_bounds _).1)

lemma high_double (G : GRH) (hc : GridBox c z y d 4)
    (hw : Window c N D 5 w43) (hn : 0 < N) (hd : D ≤ d)
    (hu : d-z-2*y < 1024) (hcap : vec 1 (upperR y) (d-z-2*y) * (1024*2^32)<R)
    (hq : q ∈ c.short N) :
    (∑ r ∈ c.long, (E:ℝ)/r * c.G (log r) * ∑ s ∈ c.long, highTerm c N q r s) ≤
      (quote (upperR y) (upperFn y (d-z-2*y)) (d-z-2*y) 4 (834-y) (D-bin q-2*y):ℝ)/(16*E) := by
  have hh := hc.short_spec hq
  have hw' := upper_weighted G hc _ (upper_zero hcap) (by omega : D-bin q-2*y ≤ d-z-2*y)
  rw [show (16:ℝ)*E = 4*(4*E) by ring,←div_div]
  apply le_trans _ (div_le_div_of_nonneg_right hw' (by positivity))
  rw [sum_div]
  refine sum_le_sum fun r hr => ?_
  rw [show D-bin q-2*y-(bin r-y) = D-bin q-bin r-y by have := hc.long_spec hr; omega,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (high_inner G hc hw hn hd hu hcap hq hr)
    (mul_nonneg (by positivity) (c.G_bounds _).1)

end SignedReflection.Reciprocal.Micro
