import Second.Frames.MiddleInteger

/-! Directed moment prefix sums. The positive per-integer bounds are
summed first; prefix differences only subtract the very same stored
integer terms. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def midIntWeight (half : Bool) (omit7 : Bool) (n : ℕ) : ℕ :=
  if omit7 && decide (7∣n) then 0 else if half then halfInt n else fullInt n

def midMomentTerm (half omit7 : Bool) (i : ℕ) (logs : ℕ→ℕ) (n : ℕ) : ℕ :=
  if i=0 then midIntWeight half omit7 n else midIntWeight half omit7 n*(logs n)^i/middleScale^i+1

def midPrefix (half omit7 : Bool) (i : ℕ) (logs : ℕ→ℕ) (U : ℕ) : ℕ :=
  ∑ n∈Icc 1 U,midMomentTerm half omit7 i logs n

def midRealWeight (half : Bool) (n : ℕ) : ℝ :=
  if eligibleInteger n then (n.totient:ℝ)/(colDen n:ℝ)/(if half then √(n:ℝ) else 1) else 0

theorem midRealWeight_nonneg (half : Bool) (n : ℕ) : 0≤ midRealWeight half n := by
  unfold midRealWeight
  split_ifs <;> positivity

theorem midIntWeight_read {half omit7 : Bool} {n : ℕ} (h7 : omit7=true→¬7∣n) :
    midRealWeight half n≤(midIntWeight half omit7 n:ℝ)/middleScale := by
  have he : (omit7 && decide (7∣n))=false := by
    cases omit7
    · rfl
    · simp [h7 rfl]
  unfold midIntWeight midRealWeight
  rw [he]
  simp only [Bool.false_eq_true,ite_false]
  by_cases hn : eligibleInteger n
  · rw [ite_eq_left hn]
    cases half
    · simpa using fullInt_upper hn
    · simpa using halfInt_upper hn
  · rw [ite_eq_right hn]
    positivity

theorem midMomentTerm_read {half omit7 : Bool} {i n : ℕ} {logs : ℕ→ℕ}
    (hn : 1≤ n) (h7 : omit7=true→¬7∣n) (hl' : log (n:ℝ)≤(logs n:ℝ)/middleScale) :
    midRealWeight half n*(log (n:ℝ))^i≤(midMomentTerm half omit7 i logs n:ℝ)/middleScale := by
  have hW:=midIntWeight_read (half:=half) (n:=n) h7
  unfold midMomentTerm
  by_cases hi : i=0
  · subst i; simpa using hW
  · rw [ite_eq_right hi]
    have hlog :=pow_le_pow_left₀ (log_natCast_nonneg n) hl' i
    have hmul :=mul_le_mul hW hlog (pow_nonneg (log_natCast_nonneg n) _) (by positivity)
    have ht:=ceilNat_upper (a:=midIntWeight half omit7 n*(logs n)^i) (b:=middleScale^i) (by positivity)
    apply hmul.trans
    calc
      _ = ((midIntWeight half omit7 n*(logs n)^i:ℕ):ℝ)/((middleScale^i:ℕ):ℝ)/middleScale := by
        push_cast
        rw [div_pow]
        field_simp [show (middleScale:ℝ)≠0 by norm_num]
        <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ)≤ middleScale)

theorem midPrefix_read {half omit7 : Bool} {i U : ℕ} (logs : ℕ→ℕ)
    (s : Finset ℕ) (hs : s⊆Icc 1 U) (h7 : ∀ n∈s,omit7=true→¬7∣n)
    (hl : ∀ n∈s,log (n:ℝ)≤(logs n:ℝ)/middleScale) :
    (∑ n∈s,midRealWeight half n*(log (n:ℝ))^i)≤(midPrefix half omit7 i logs U:ℝ)/middleScale := by
  refine (sum_le_sum (fun n hn=>midMomentTerm_read (mem_Icc.mp (hs hn)).1 (h7 n hn) (hl n hn))).trans ?_
  rw [←sum_div,←Nat.cast_sum]
  unfold midPrefix
  exact div_le_div_of_nonneg_right (by exact_mod_cast (sum_le_sum_of_subset hs)) (by norm_num)

theorem midPrefix_split (half omit7 : Bool) (i : ℕ) (logs : ℕ→ℕ) {l r : ℕ} (h : l≤ r) :
    midPrefix half omit7 i logs r-midPrefix half omit7 i logs l=
      ∑ n∈Ioc l r,midMomentTerm half omit7 i logs n := by
  unfold midPrefix
  have hsub : Icc 1 l⊆Icc 1 r := Icc_subset_Icc_right h
  have he : Icc 1 r\Icc 1 l=Ioc l r := by
    ext n
    simp only [mem_sdiff,mem_Icc,mem_Ioc]
    omega
  rw [←he,←sum_sdiff hsub]
  omega

end
end Second.Frames


