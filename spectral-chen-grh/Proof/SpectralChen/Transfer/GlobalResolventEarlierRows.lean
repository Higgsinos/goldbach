import SpectralChen.Transfer.GlobalResolventEarlierCost
noncomputable section
namespace SpectralChen.Resolvent.Finite.Earlier
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep

open Middle (Input rest debit)

structure PriceInput (c : Cell) (N : ℕ) (P : List ℕ) (ξ t H S G m M : ℝ) : Prop where
  length : 42 ≤ log N
  height : c.b ≤ H
  within : log N ≤ c.b
  time : t ≤ log N / 2
  upper : 2 ≤ exp ξ
  width : ξ ≤ c.Y-c.h
  range : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ
  short : 0.741 * Fourier.mass (c.short N) ≤ S
  long : ∃ α : ℝ, 0 ≤ α ∧ α ≤ 0.465 ∧ ∀ d : ℕ, c.T5 d α 0.962
  gap : G ≤ t-c.b+2*c.Y
  positive : 0 < m
  lower : m ≤ M/1.265

  z3 : 3 ≤ c.z
  spacing : Fourier.spacing (c.short N) c.Q ≤ 0.162 * exp (c.b-2*c.Y)

namespace PriceInput
variable {c : Cell} {N : ℕ} {P I J A K : List ℕ} {ξ t H S G m M w C key u : ℝ}
variable (h : Input c N P C M) (r : PriceInput c N P ξ t H S G m M)
include h r

theorem cost (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ u/2)
    {L : List ℕ} (hl : L.Nodup) (hL : L ⊆ A ++ I)
    {R : ℕ} (hc : R.Coprime L.prod) :
    |c.L N (Cell.residue R L.prod) - c.L N (Cell.reference L.prod)| / ((N:ℝ)/6) ≤
      kernel c N H S u L.prod := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1

  have hsub := List.Subset.trans hL hs.subset
  have hpr := fun p hm => hp p (hL hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hl hL)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ u/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hl
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  obtain ⟨α,hα,hα',ht₀⟩ := r.long
  exact kernel_T9 h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc hα hα' (ht₀ _) r.short r.height hb r.spacing

theorem product_cost (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J)
    (ht : log A.prod + log (I ++ K).prod ≤ u/2) (hK : K = [] ∨ K = [3]) :
    ProductBound N (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K))
      (A ++ I) (kernel c N H S u) := by
  have hs : (A ++ I ++ K).Sublist (P ++ seven) := by
    rw [he,List.append_assoc]
    exact ha.append (List.Sublist.refl _)
  have hp := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hp p (List.mem_append_left _ (hl hm))).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  have hsub : L ⊆ A ++ (I ++ K) := by
    rw [← List.append_assoc]
    exact fun _ hm => List.mem_append_left _ (hl hm)
  have h₀ : |(reflection c N - reflectedRef c N P) (bits N L)| ≤ kernel c N H S u L.prod := by
    have hs' : L ⊆ A ++ I ++ K := fun _ hm => List.mem_append_left _ (hl hm)
    rw [reflected_trace h.nodup hd (List.Subset.trans hs' hs.subset)
      (fun p hm => hp p (hs' hm)) ha',abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
    exact cost h r he ha ht hd hsub hc
  rcases hK with rfl|rfl
  · simpa only [restrictBy_apply,prefixMask,one_mul] using h₀
  by_cases h3 : 3 ∣ N
  · simpa only [restrictBy_apply,prefixMask,extend,hit,ite_eq_left h3,sub_zero,one_mul]
      using h₀
  have h3' : 3 ∉ A ++ I := by
    have hnd := h.nodup.sublist hs
    exact fun hm => (List.nodup_append.mp hnd).2.2 3 hm 3 (by simp) rfl
  have hc3 := head_coprime Nat.prime_three (fun hL => h3' (hl hL))
    (fun p hm => hp p (List.mem_append_left _ (hl hm)))
  have hs' : 3::L ⊆ A ++ I ++ [3] := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hL
    · simp
    exact List.mem_append_left _ (hl hL)
  have hd' := List.nodup_cons.mpr ⟨show 3 ∉ L from fun hm => h3' (hl hm),hd⟩
  have hot : ∀ p ∈ 3::L, ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact ha' p hm
  rw [Middle.three_trace r.z3 h.support h.nodup hd' (List.Subset.trans hs' hs.subset)
    (fun p hm => hp p (hs' hm)) hot,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  have hk := cost h r he ha ht hd' (by rw [← List.append_assoc]; exact hs')
    (R:=Middle.other N L.prod) (by rw [List.prod_cons]; exact Middle.other_coprime h3 hc3 hc)
  rw [List.prod_cons] at hk
  exact hk.trans ((kernel_cost c N S (c.bpos.le.trans r.height)
    (show 0 ≤ u by linarith only [ht,log_natCast_nonneg A.prod,
      log_natCast_nonneg (I ++ [3]).prod])).down 3 _ le_rfl)

theorem bound
    (he : P ++ seven = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (reflectedSample c N P key C) t w A k)
    (hl : log I.prod + (H-u)/2 ≤ k*w) :
    |value (reflectedSample c N P key C) (M / 0.2814) I A| ≤
      2^(rest I).length / v I * Middle.debit H S G m u (k*w) := by
  have hA : A.Sublist (P ++ seven) := by rw [he]; exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have ht : log A.prod + log I.prod ≤ u/2 := by
    linarith only [hl,hk,r.time,r.within,r.height]
  have hH := c.bpos.le.trans r.height
  have hu : 0 ≤ u := by linarith only [ht, log_natCast_nonneg A.prod,log_natCast_nonneg I.prod]
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hs : ∃ K, (K = [] ∨ K = [3]) ∧ I = rest I ++ K := by
    unfold rest
    split
    · exact ⟨[3],Or.inr rfl,by assumption⟩
    · exact ⟨[],Or.inl rfl,by simp⟩
  obtain ⟨K,hK,he'⟩ := hs
  have hb := h.amplitude (key:=key) r.length (product_cost h r (he.trans (congrArg (J ++ ·) he'))
    ha (u:=u) (by rw [← he']; exact ht) hK) (kernel_cost c N S hH hu)
    (he.trans (congrArg (J ++ ·) he')) ha
  rw [← he'] at hb
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Middle.kernel_payment (S:=S) h.positive hpos hH hu r.time r.positive r.lower r.gap hk)
    (by positivity : 0 ≤ 2^(rest I).length / v I))
  exact le_of_eq (by unfold kernel; ring)

end PriceInput
end SpectralChen.Resolvent.Finite.Earlier
#print axioms SpectralChen.Resolvent.Finite.Earlier.PriceInput.bound
