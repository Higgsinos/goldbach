import SpectralChen.Reflection.GlobalOrderedAnchorAbel

/-! Removing powers from the lower reciprocal sum by geometric separation
for each integer base. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor
open Real Finset SignedReflection.Reciprocal
open scoped ArithmeticFunction Classical

variable {p m a n : ℕ}

theorem geom (hp : 2 ≤ p) (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ n ∈ s, a ≤ n ∧ ∃ k : ℕ, 2 ≤ k ∧ n = p^k) :
    (∑ n ∈ s, 1/(2*(n:ℝ))) ≤ (p:ℝ) / (2*(p-1)*a) := by
  have hp₁ : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
  have hp₂ : 0 < (p:ℝ)-1 := by linarith
  induction s using Finset.induction_on_min generalizing a with
  | empty => rw [sum_empty]; positivity
  | insert n s hmin ih =>
    have hn := hs n (mem_insert_self _ _)
    have hn₀ : 0 < n := ha.trans_le hn.1
    have hprev (i : ℕ) (hi : i ∈ s) : n*p ≤ i ∧ ∃ k : ℕ, 2 ≤ k ∧ i = p^k := by
      have he := (hs i (mem_insert_of_mem hi)).2
      refine ⟨?_,he⟩
      obtain ⟨j,hj,hj'⟩ := hn.2
      obtain ⟨k,hk,hk'⟩ := he
      have hlt := hmin i hi
      rw [hj',hk'] at hlt ⊢
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by omega : 1 ≤ p)
        (Nat.succ_le_of_lt (lt_of_not_ge fun h => hlt.not_ge (pow_le_pow_right₀ (by omega) h)))
    rw [sum_insert (fun h => (hmin n h).false)]
    have hpₙ : 0 < p := by omega
    refine (add_le_add le_rfl (ih (by positivity : 0<n*p) hprev)).trans ?_
    have hp₀ : 0 < (p:ℝ) := by linarith
    have he : (a:ℝ) ≤ n := Nat.cast_le.mpr hn.1
    rw [Nat.cast_mul]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right he hp₀.le]

def powers (m p : ℕ) := (Ioc 1048576 m).filter (fun n => ∃ k : ℕ, 2 ≤ k ∧ n = p^k)


def fee (m p : ℕ) := ∑ n ∈ powers m p, 1/(2*(n:ℝ))

theorem fee_pos (m p : ℕ) : 0 ≤ fee m p := sum_nonneg (fun _ _ => by positivity)

theorem fee_small (hp : 2 ≤ p) :
    fee m p ≤ (p:ℝ)/(2*(p-1)*1048576) := by
  have he := geom hp (by decide : 0<1048576) (powers m p) (fun n hn =>
    ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1.le,(mem_filter.mp hn).2⟩)
  push_cast at he
  exact he

theorem fee_large (hp : 1024 < p) :
    fee m p ≤ 1/(2*((p:ℝ)-1)) - 1/(2*(p:ℝ)) := by
  have hp₀ : 0 < p := by omega
  have he := geom (by omega : 2 ≤ p) (by positivity : 0 < p^2) (powers m p) (by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := (mem_filter.mp hn).2
    exact ⟨pow_le_pow_right₀ (by omega) hk, k,hk,rfl⟩)
  have hp₁ : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
  have hp₂ : 0 < (p:ℝ)-1 := by linarith
  refine he.trans_eq ?_
  rw [Nat.cast_pow]
  field_simp
  <;> ring

theorem fee_tail (hm : 1024 ≤ m) :
    (∑ p ∈ Ioc 1024 m, fee m p) ≤ 1/2048 := by
  refine (sum_le_sum (fun p hp => fee_large (m:=m) (mem_Ioc.mp hp).1)).trans ?_
  have he (r : ℕ) (hr : 1024 ≤ r) :
      (∑ p ∈ Ioc 1024 r, (1/(2*((p:ℝ)-1)) - 1/(2*(p:ℝ)))) =
      1/2048 - 1/(2*(r:ℝ)) := by
    induction r,hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      rw [sum_Ioc_succ_top hr,ih,Nat.cast_succ,add_sub_cancel_right]
      ring
  rw [he m hm]
  exact sub_le_self _ (by positivity)

theorem fee_total (hm : 1048576 ≤ m) :
    (∑ p ∈ Ioc 1 m, fee m p) ≤ 0.0013 := by
  have hf (p : ℕ) (hp : p ∈ Ioc 2 1024) : fee m p ≤ 0.75/1048576 := by
    have h := (mem_Ioc.mp hp).1
    have h₁ : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    refine (fee_small (by omega : 2 ≤ p)).trans ?_
    have : 0 < (p:ℝ)-1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := sum_le_sum hf
  rw [sum_const,Nat.card_Ioc,nsmul_eq_mul] at h
  have h₂ := fee_small (m:=m) (by decide : 2 ≤ 2)
  norm_num at h h₂
  rw [← sum_Ioc_consecutive _ (by decide : 1 ≤ 2) (by omega),
    ← sum_Ioc_consecutive _ (by decide : 2 ≤ 1024) (by omega),
    show Ioc 1 2 = ({2}:Finset ℕ) by decide,sum_singleton]
  linarith only [h,h₂,fee_tail (by omega : 1024 ≤ m)]

end SpectralChen.Intervals.Rows.Ordered.Anchor
