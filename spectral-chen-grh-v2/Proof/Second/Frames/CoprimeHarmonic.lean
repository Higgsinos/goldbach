import Second.Frames.InnerTrace

/-! Restricted harmonic mass. Removing one prime can delete at most
its reciprocal share of the already restricted positive integer mass. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def harmonics (U : ℕ) : ℝ := ∑ n ∈ Icc 1 U, 1/(n:ℝ)

def coprimeRange (P : Finset ℕ) (U : ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun n => ∀ p ∈ P, ¬ p ∣ n

def coprimeH (P : Finset ℕ) (U : ℕ) : ℝ :=
  ∑ n ∈ coprimeRange P U, 1/(n:ℝ)

def densityProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p:ℝ))

theorem harmonics_lower (U : ℕ) : log ((U:ℝ)+1) ≤ harmonics U := by
  induction U with
  | zero => norm_num [harmonics]
  | succ n ih =>
    have hset : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext p
      simp only [mem_insert,mem_Icc]
      omega
    unfold harmonics
    rw [hset,sum_insert (by simp)]
    have hpos : 0 < (n:ℝ)+1 := by positivity
    have hl := log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+2)/((n:ℝ)+1))
    rw [log_div (by positivity) hpos.ne'] at hl
    have he : ((n:ℝ)+2)/((n:ℝ)+1)-1 = 1/((n:ℝ)+1) := by field_simp; ring
    rw [he] at hl
    push_cast
    change log ((n:ℝ)+1) ≤ ∑ p ∈ Icc 1 n, 1/(p:ℝ) at ih
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    linarith

theorem coprimeH_drop_prime (P : Finset ℕ) (U p : ℕ) (hp : 0 < p) :
    (1-1/(p:ℝ))*coprimeH P U ≤ coprimeH (insert p P) U := by
  let T := coprimeRange P U
  let S := T.filter (fun n => p ∣ n)
  let F (n : ℕ) := n/p
  have hinj : Set.InjOn F ↑S := by
    intro n hn m hm he
    have hn' := (mem_filter.mp hn).2
    have hm' := (mem_filter.mp hm).2
    change n/p = m/p at he
    have h := congrArg (fun k : ℕ => k*p) he
    simpa only [Nat.div_mul_cancel hn', Nat.div_mul_cancel hm'] using h
  have hmap : S.image F ⊆ T := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨hn',hdiv⟩ := mem_filter.mp hn
    obtain ⟨hmem,hcop⟩ := mem_filter.mp hn'
    obtain ⟨hnpos,hnU⟩ := mem_Icc.mp hmem
    have hnp : (n/p)*p = n := Nat.div_mul_cancel hdiv
    have hpos : 1 ≤ F n := by
      change 1 ≤ n/p
      exact Nat.div_pos (Nat.le_of_dvd hnpos hdiv) hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,(Nat.div_le_self n p).trans hnU⟩,?_⟩
    intro q hq hqd
    exact hcop q hq (hnp ▸ dvd_mul_of_dvd_left hqd p)
  have hpn : 0 < (p:ℝ) := by exact_mod_cast hp
  have hineq := sum_le_sum_of_injOn (f := fun n : ℕ => (p:ℝ)*(1/(n:ℝ)))
    (g := fun k : ℕ => 1/(k:ℝ)) F hinj hmap
    (fun n hn => by
      have hdiv := (mem_filter.mp hn).2
      have hnp : (n/p)*p = n := Nat.div_mul_cancel hdiv
      have hF : (F n : ℝ)*(p:ℝ) = n := by exact_mod_cast hnp
      have hpos : 0 < (n:ℝ) := by
        exact_mod_cast (mem_Icc.mp ((mem_filter.mp (mem_filter.mp hn).1).1)).1
      have hF' : 0 < (F n : ℝ) := by
        rw [← hF] at hpos
        exact pos_of_mul_pos_left hpos hpn.le
      apply le_of_eq
      field_simp [hF'.ne',hpos.ne']
      linarith only [hF]) (fun _ _ _ => by positivity)
  rw [← mul_sum] at hineq
  have hsplit : (∑ n ∈ S, 1/(n:ℝ)) + coprimeH (insert p P) U = coprimeH P U := by
    have he : coprimeRange (insert p P) U = T.filter (fun n => ¬ p ∣ n) := by
      ext n
      simp only [T,coprimeRange,mem_filter,mem_insert]
      constructor
      · rintro ⟨hn,hall⟩
        exact ⟨⟨hn,fun q hq => hall q (Or.inr hq)⟩,hall p (Or.inl rfl)⟩
      · rintro ⟨⟨hn,hall⟩,hp⟩
        exact ⟨hn,fun q hq => hq.elim (fun he => he.symm ▸ hp) (hall q)⟩
    unfold coprimeH
    rw [he]
    exact sum_filter_add_sum_filter_not T _ _
  have hh : (∑ n ∈ S, 1/(n:ℝ)) ≤ coprimeH P U/(p:ℝ) := by
    apply (le_div_iff₀ hpn).mpr
    simpa only [coprimeH,mul_comm] using hineq
  rw [sub_mul,one_mul,div_eq_mul_one_div] at *
  linarith only [hh,hsplit]

theorem densityProduct_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p) :
    0 ≤ densityProduct P := by
  unfold densityProduct
  apply prod_nonneg
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast hP p hp
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))

theorem coprimeH_lower (P : Finset ℕ) (U : ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    densityProduct P*log ((U:ℝ)+1) ≤ coprimeH P U := by
  induction P using Finset.induction_on with
  | empty =>
    simpa [densityProduct,coprimeH,coprimeRange,harmonics] using harmonics_lower U
  | @insert p S hp ih =>
    have hp' := hP p (mem_insert_self p S)
    have hS : ∀ q ∈ S, 2 ≤ q := fun q hq => hP q (mem_insert_of_mem hq)
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp'
    have hnon : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    unfold densityProduct at *
    rw [prod_insert hp, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hS) hnon).trans (coprimeH_drop_prime S U p (by omega))

end
end Second.Frames


