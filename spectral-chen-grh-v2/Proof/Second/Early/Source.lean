import Second.Rows.ActualBand
import SpectralChen.Reflection.GlobalOrderedEarlyCost

/-! Small-height deleted-character source bounds. Product marks use the
radical of the entire external modulus, with the same log-mass budget as
a single mark of that size. -/
noncomputable section
namespace Second.Early

open Finset Real
open scoped Classical
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Intervals.Rows.Quadratic.Mark
open Second.Rows.ActualDensity
open Second.Flow

def CostSet (N : ℕ) (E : Finset ℕ) (e : ℝ) : Prop :=
  ∀ {f : ℕ} [NeZero f], (f:ℝ) ≤ √N →
    ∀ χ : DirichletCharacter ℂ f, ‖starQ N E χ-Q N χ‖+tail N f ≤ e*√N

theorem log_bases_bound {N Q : ℕ} {S : Finset ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (hS : ∀ p ∈ S, p.Prime ∧ (p ∣ N ∨ p ∣ Q)) :
    ∑ p ∈ S, log p ≤ log N+log Q := by
  have hsub : S ⊆ (N*Q).primeFactors := by
    intro p hp
    obtain ⟨hpr,hdiv⟩ := hS p hp
    rcases hdiv with h|h
    · exact hpr.mem_primeFactors (dvd_mul_of_dvd_left h Q) (Nat.mul_ne_zero hN.ne' hQ.ne')
    · exact hpr.mem_primeFactors (dvd_mul_of_dvd_right h N) (Nat.mul_ne_zero hN.ne' hQ.ne')
  have hh := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => log_natCast_nonneg p
  have hm : 2 ≤ N*Q ∨ N*Q = 1 := by have := Nat.mul_pos hN hQ; omega
  rcases hm with hm|hm
  · have h := Second.Rows.prime_log_sum_le hm
    rw [Nat.cast_mul,log_mul (by exact_mod_cast hN.ne') (by exact_mod_cast hQ.ne')] at h
    exact hh.trans h
  · have h1 : N = 1 := Nat.dvd_one.mp (hm ▸ dvd_mul_right N Q)
    have h2 : Q = 1 := Nat.dvd_one.mp (hm ▸ dvd_mul_left Q N)
    simp [h1,h2] at hsub ⊢
    rw [hsub]
    simp

theorem long_base_cost {N Q : ℕ} {S : Finset ℕ} {H a c : ℝ}
    (hN : 0 < N) (hQ : 0 < Q) (hL : log N ≤ H) (hq : (Q:ℝ) ≤ √N)
    (hS : ∀ p ∈ S, p.Prime ∧ a < p ∧ (p ∣ N ∨ p ∣ Q))
    (hc : 0 ≤ c) (hcoef : ∀ p ∈ S, 1/4+1/((p:ℝ)-1) ≤ c) :
    ∑ p ∈ S, Micro.weight p ≤ c*(3*H/2) := by
  have hlogQ := log_le_log (by exact_mod_cast hQ) hq
  rw [log_sqrt (Nat.cast_nonneg _)] at hlogQ
  have hlog := log_bases_bound hN hQ (fun p hp => ⟨(hS p hp).1,(hS p hp).2.2⟩)
  have hsum : ∑ p ∈ S, log p ≤ 3*H/2 := by linarith
  unfold Micro.weight
  calc
    _ ≤ ∑ p ∈ S, log p * c := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcoef p hp) (log_natCast_nonneg p)
    _ ≤ _ := by rw [← sum_mul,mul_comm]; exact mul_le_mul_of_nonneg_left hsum hc

theorem cost_early {N Q : ℕ} {Z : ℝ}
    (hN : 0 < N) (hQ : 0 < Q) (hL : 14 ≤ log N) (hH : log N ≤ 21)
    (hz : exp Z < 11) (hq : (Q:ℝ) ≤ √N) :
    CostSet N (deletedBases N Z Q) 0.02 := by
  intro f inst hf χ
  let E := deletedBases N Z Q
  have hpr : ∀ p ∈ E, p.Prime := fun _ hp => deletedBases_prime hp
  have hstar := starQ_geometric hN hpr χ
  have ha := Mark.Early.short (s:=E.filter fun p => p ≤ 10)
    (fun p hp => ⟨hpr p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have hb : ∑ p ∈ E.filter (fun p => ¬p ≤ 10), Micro.weight p ≤ 11.025 := by
    apply (long_base_cost (a:=10) (c:=0.35) (H:=21) hN hQ hH hq ?_ (by norm_num) ?_).trans (by norm_num)
    · intro p hp
      obtain ⟨hp',hp10⟩ := mem_filter.mp hp
      have hp11 : 11 ≤ p := by omega
      have hp11' : (11:ℝ) ≤ p := by exact_mod_cast hp11
      have h := (mem_deletedBases hN hQ (hpr p hp')).mp hp'
      refine ⟨hpr p hp',by linarith,h.resolve_left ?_⟩
      intro hh
      have hh' := (log_le_iff_le_exp (by exact_mod_cast (hpr p hp').pos)).mp hh
      linarith
    · intro p hp
      have hp11 : 11 ≤ p := by have := (mem_filter.mp hp).2; omega
      have hp11' : (11:ℝ) ≤ p := by exact_mod_cast hp11
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10) (show 10 ≤ (p:ℝ)-1 by linarith)
      linarith
  have hsplit := sum_filter_add_sum_filter_not E (fun p => p ≤ 10) Micro.weight
  have hcost := Mark.Early.bound hN hL hH hf
  unfold tail at *
  unfold Micro.weight at ha hb hsplit
  linarith only [hstar,ha,hb,hsplit,hcost]

theorem cost_micro {N Q : ℕ} {Z : ℝ}
    (hN : 0 < N) (hQ : 0 < Q) (hL : 21 ≤ log N) (hH : log N ≤ 43)
    (hz : exp Z ≤ 240) (hq : (Q:ℝ) ≤ √N) :
    CostSet N (deletedBases N Z Q) 0.004 := by
  intro f inst hf χ
  let E := deletedBases N Z Q
  have hpr : ∀ p ∈ E, p.Prime := fun _ hp => deletedBases_prime hp
  have hstar := starQ_geometric hN hpr χ
  have ha := Micro.short (s:=E.filter fun p => p ≤ 240)
    (fun p hp => ⟨hpr p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have hb : ∑ p ∈ E.filter (fun p => ¬p ≤ 240), Micro.weight p ≤ 16.575 := by
    apply (long_base_cost (a:=240) (c:=0.255) (H:=43) hN hQ hH hq ?_ (by norm_num) ?_).trans (by norm_num)
    · intro p hp
      obtain ⟨hp',hp240⟩ := mem_filter.mp hp
      have hp241 : 241 ≤ p := by omega
      have hp241' : (241:ℝ) ≤ p := by exact_mod_cast hp241
      have h := (mem_deletedBases hN hQ (hpr p hp')).mp hp'
      refine ⟨hpr p hp',by linarith,h.resolve_left ?_⟩
      intro hh
      have hh' := (log_le_iff_le_exp (by exact_mod_cast (hpr p hp').pos)).mp hh
      linarith
    · intro p hp
      have hp241 : 241 ≤ p := by have := (mem_filter.mp hp).2; omega
      have hp241' : (241:ℝ) ≤ p := by exact_mod_cast hp241
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<200) (show 200 ≤ (p:ℝ)-1 by linarith)
      linarith
  have hsplit := sum_filter_add_sum_filter_not E (fun p => p ≤ 240) Micro.weight
  have hcost := Micro.bound hN hL hH hf
  unfold tail at *
  unfold Micro.weight at ha hb hsplit
  linarith only [hstar,ha,hb,hsplit,hcost]

theorem cost_high {N m : ℕ} {Z : ℝ}
    (hN : 0 < N) (hL : 42 ≤ log N) (hZ : Z ≤ log N/10)
    (hm : m.primeFactors.card ≤ 2) : CostSet N (deletedBases N Z m) 0.001 := by
  intro f inst hf χ
  let E := deletedBases N Z m
  have hc := deletedBases_count hN hZ hm
  have hpr : ∀ p ∈ E, p.Prime := fun _ hp => deletedBases_prime hp
  have hl := log_le_log (by exact_mod_cast NeZero.pos f : (0:ℝ)<f) hf
  rw [log_sqrt (Nat.cast_nonneg _)] at hl
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hsqrt : √(N:ℝ) = exp (log N/2) := by rw [← log_sqrt hn.le,exp_log (sqrt_pos.mpr hn)]
  have hbudget :
      E.card*log N/4 + (1/2+(log f+70)*(N:ℝ)^(-(1/4:ℝ))) ≤ 0.001*√N := by
    rw [hsqrt,show (0.001:ℝ)=1/1000 by norm_num]
    apply double_star_budget_arithmetic hL hc (log_natCast_nonneg f) hl
    rw [rpow_def_of_pos hn]
    exact exp_le_one_iff.mpr (by linarith)
  unfold tail
  linarith only [starQ_log hN hpr χ,hbudget]

/-- The primitive explicit formula with the general deleted base set. -/
theorem primitive_cost {N f : ℕ} [NeZero f] {E : Finset ℕ} {e M K : ℝ}
    (g : GRH) (hN : 16 ≤ (N:ℝ)) (hc : CostSet N E e)
    (hf : (f:ℝ) ≤ √N) (hl : log f ≤ M) (hk : 1.06 ≤ eta*M+K) (hk₀ : 0 ≤ K)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖starQ N E χ-centerTerm N f‖ ≤ √N*(eta*M+fee χ*(100/193)+e+K*delta f) := by
  have ht : 0 < N := Nat.cast_pos.mp (by linarith : 0 < (N:ℝ))
  have hq : ‖Q N χ-centerTerm N f‖ ≤
      √N*(eta*M+fee χ*(100/193)+K*delta f)+tail N f := by
    by_cases he : f = 1
    · refine (g.quadratic ht hp).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)) _)
      rw [C,delta,ite_eq_left he,show log f=0 by rw [he,Nat.cast_one,log_one]]
      linarith only [hk,fee_lower χ]
    rw [delta,ite_eq_right he,mul_zero,add_zero]
    refine (nonprincipal g he hp hN).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_left ?_ _) (sqrt_nonneg _)) _)
    exact mul_le_mul_of_nonneg_left hl (by norm_num [eta])
  rw [← sub_add_sub_cancel _ (Q N χ) (centerTerm N f)]
  exact (norm_add_le _ _).trans (by linarith only [hc hf χ,hq])

/-- A common averaged marked source. Both the early small support and
the later eleven-coefficient support are supplied through their exact
mean archimedean fee. -/
theorem averaged_cost (g : GRH) {N m d : ℕ} [NeZero m] [NeZero d] {Z e K B S : ℝ}
    (hN : 16 ≤ (N:ℝ)) (ht : CostSet N (deletedBases N Z m) e)
    (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, p.Prime → p ∣ m*d → p ∈ deletedBases N Z m)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (S*(100/193)-e-B)*m.totient)
    (hfee : ∀ χ : DirichletCharacter ℂ d,
      (∑ ψ : DirichletCharacter ℂ m,fee (induced ψ χ)) ≤ -S*m.totient)
    (χ : DirichletCharacter ℂ d) :
    (∑ ψ : DirichletCharacter ℂ m,
       ‖transform N (SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z m)) (tensor ψ χ) -
         centerTerm N (tensor ψ χ).conductor‖) ≤
      (m.totient:ℝ)*(√N*(eta*log ((m*d:ℕ):ℝ)-B)) := by
  have h₁ (ψ : DirichletCharacter ℂ m) (_ : ψ ∈ univ) :
      ‖transform N (SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z m)) (tensor ψ χ) -
        centerTerm N (tensor ψ χ).conductor‖ ≤
      √N*(eta*log ((m*d:ℕ):ℝ)+fee (induced ψ χ)*(100/193)+e+
           (if ψ=1 then K else 0)) := by
    let ξ := tensor ψ χ
    have : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    have hlevel : (ξ.conductor:ℝ) ≤ ((m*d:ℕ):ℝ) := Nat.cast_le.mpr
      (Nat.le_of_dvd (NeZero.pos _) ξ.conductor_dvd_level)
    have hl := log_le_log (Nat.cast_pos.mpr (NeZero.pos ξ.conductor) : 0 < (ξ.conductor:ℝ)) hlevel
    rw [induced_star he]
    refine (primitive_cost g hN ht (hlevel.trans h) hl hk hk₀ ξ.primitiveCharacter_isPrimitive).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply add_le_add_right
    change K*delta (tensor ψ χ).conductor ≤ _
    by_cases hψ : ψ=1 <;> by_cases hχ : χ=1 <;> simp [delta,tensor_one hc,hψ,hχ,hk₀]
  apply le_trans (sum_le_sum h₁)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    card_univ,char_card,nsmul_eq_mul,nsmul_eq_mul,← sum_mul,sum_ite_eq',ite_eq_left (mem_univ _),
    mul_left_comm (m.totient:ℝ) (√(N:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  linarith only [hfee χ,hb]

end Second.Early


