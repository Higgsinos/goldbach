import SpectralChen.Transfer.GlobalResolventLowerCost
import SpectralChen.Transfer.GlobalResolventLowerInput
import SpectralChen.Transfer.GlobalResolventMiddleSpectrum
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Middle (three_trace other other_coprime rest mask_split)
open Real Finset SignedStep

structure PriceInput (c : Cell) (N : ℕ) (P : List ℕ) (ξ t H S G m M : ℝ) : Prop where
  length : 42 ≤ log N
  height : c.b ≤ H
  within : log N ≤ c.b
  time : t ≤ log N / 2
  upper : 2 ≤ exp ξ
  width : ξ ≤ c.Y-c.h
  range : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ
  short : Fourier.mass (c.short N) ≤ S
  long : ∃ J : ℝ, 0 ≤ J ∧ J ≤ 0.492 ∧ ∀ d : ℕ, c.T5 d J 0.961
  gap : G ≤ t-c.b+2*c.Y
  positive : 0 < m
  lower : m ≤ M

  z3 : 3 ≤ c.z
  spacing : Fourier.spacing (c.short N) c.Q ≤ 0.22 * exp (c.b-2*c.Y)

namespace Input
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
  obtain ⟨α,hα,hα',hlong⟩ := r.long
  exact kernel_T9 h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc hα hα' (hlong _) r.short r.height hb r.spacing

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
    exact h.cost r he ha ht hd hsub hc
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
  rw [three_trace r.z3 h.support h.nodup hd' (List.Subset.trans hs' hs.subset)
    (fun p hm => hp p (hs' hm)) hot,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  have hk := h.cost r he ha ht hd' (by rw [← List.append_assoc]; exact hs')
    (R:=other N L.prod) (by rw [List.prod_cons]; exact other_coprime h3 hc3 hc)
  rw [List.prod_cons] at hk
  exact hk.trans ((kernel_cost c N S (c.bpos.le.trans r.height)
    (show 0 ≤ u by linarith only [ht,log_natCast_nonneg A.prod,
      log_natCast_nonneg (I ++ [3]).prod])).down 3 _ le_rfl)


end Input
namespace Input
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : Input c N P C M)
include h

theorem amplitude {K : List ℕ} (hL : 42 ≤ log N)
    (hb : ProductBound N (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K)) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J) :
    |value (reflectedSample c N P key C) (M / 0.2814) (I ++ K) A| ≤
      1.00001 * 2 ^ I.length / v (I ++ K) * (A.prod * F A.prod / M) := by
  let D := reflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have ht : (A ++ I ++ K).Sublist (P ++ seven) := by rw [he,List.append_assoc]; exact ha.append (List.Sublist.refl _)
  have hs := (List.sublist_append_left (A++I) K).trans ht
  have hi : (I ++ K).Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist (P ++ seven) := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v (I ++ K) := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=I) (J:=[]) hf D h.large (fun p hm => ho p (List.mem_append_left _ hm))
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hs) (by simp) 1
  rw [restrictBy_apply] at hu
  simp only [bits,List.map_nil,List.prod_nil,mul_one] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 42 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / 0.2814 := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith only [h.scale]))
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v (I ++ K) * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mask_split I K]
  have hu' : |(reflection c N - reflectedRef c N P) (fun ω => (prefixMask N I ω * prefixMask N K ω) * packet (hit N) g D.lam 1 A ω)| ≤ (1 + 4 * D.lam 1) * (2^I.length * F A.prod) := by
    refine le_trans (le_of_eq ?_) hu
    congr 2
    funext ω
    ring
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu' (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ 2 ^ I.length * F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)


theorem bound {ξ H S G m u : ℝ} (r : PriceInput c N P ξ t H S G m M)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (reflectedSample c N P key C) t w A k)
    (hl : log I.prod + (H-u)/2 ≤ k*w) :
    |value (reflectedSample c N P key C) (M / 0.2814) I A| ≤
      2^(rest I).length / v I * debit H S G m u (k*w) := by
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
  have hb := h.amplitude (key:=key) r.length (h.product_cost r (he.trans (congrArg (J ++ ·) he'))
    ha (u:=u) (by rw [← he']; exact ht) hK) (kernel_cost c N S hH hu)
    (he.trans (congrArg (J ++ ·) he')) ha
  rw [← he'] at hb
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (kernel_payment (S:=S) h.positive hpos hH hu r.time r.positive r.lower r.gap hk)
    (by positivity : 0 ≤ 2^(rest I).length / v I))
  exact le_of_eq (by ring)

end Input
end SpectralChen.Resolvent.Finite.Lower
#print axioms SpectralChen.Resolvent.Finite.Lower.Input.bound
