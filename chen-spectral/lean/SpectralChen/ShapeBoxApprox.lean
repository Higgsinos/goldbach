import SpectralChen.ShapeBoxFamily

/-!
# Error of the marked-prime approximation

On the intended compact rows the approximation is an average with
exactly as many terms as the denominator. Outside those rows only
large prime squares can create extra terms.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes Finset Real
open scoped Classical

variable {i N L m : ℕ} {F : Form} {C : ℝ}

def approximation (i N L : ℕ) (F : Form) (m : ℕ) :=
  F [1] * single 0 N m + total i N L F m

theorem on_row (hf : Stable F) (hc : Control F (i+1) C)
    (hL : 0 < L) (hm : 1 < m) (hr : compactRow i N m) (hn : ¬m.Prime) :
    |F (lengths N m) - total i N L F m| ≤ C / L := by
  let n : ℝ := m.primeFactorsList.length
  have he : (m.primeFactors.card:ℝ) = n := by
    rw [← Nat.toFinset_factors,List.toFinset_card_of_nodup hr.1]
  have hp : 0 < n := by
    unfold n
    exact_mod_cast (List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr hm))
  have hs (x : ℝ) : (∑ _p ∈ m.primeFactors, x/n) = x := by
    rw [sum_const,nsmul_eq_mul,he,mul_div_cancel₀ _ hp.ne']
  rw [total,← hs (F _),← hs (C / L),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p h
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp h
  have ht : δ i ≤ len N p := hr.2.2 p ((Nat.mem_primeFactorsList h₃).mpr ⟨h₁,h₂⟩)
  obtain ⟨hu,hl⟩ := marked_row (by omega) hr hn h₁ h₂
  have hn' : ((m/p).primeFactorsList.length:ℝ)+1 = n := by
    unfold n
    exact_mod_cast ((mark (by omega) h₁ h₂).length_eq.symm :
      (m/p).primeFactorsList.length+1 = m.primeFactorsList.length)
  simp only [ht,ite_true,coeff,hu,hn',← hf.perm hl]
  rw [← sub_div,abs_div,abs_of_pos hp,abs_sub_comm]
  have hl' : (lengths N (m/p)).length < i+1 :=
    Nat.lt_succ_of_le ((lengths_size _ _).trans hu.2.2.1)
  refine div_le_div_of_nonneg_right ((hc.change _ hl' lengths_nonneg _ _ (value_nonneg _ _)
    (len_nonneg _ _)).trans ?_) hp.le
  exact (mul_le_mul_of_nonneg_left (close _ _ hL) (zero_le_one.trans hc.pos)).trans_eq
    (by ring)

theorem approximation_error (hf : Stable F) (hc : Control F (i+1) C)
    (hL : 0 < L) (hN : 1024 ≤ N) (hm : m ∈ center N) :
    |sample i F N m - approximation i N L F m| ≤
      C / L + if Bad i N m then budget i C else 0 := by
  have hn := center_gt_one (by omega) hm
  have hp : 0 < m := by omega
  have hu := sum_bound hc (show 2 ≤ N by omega)
    (fun p => value L (index N L p)) (fun _ => value_nonneg _ _)
    (fun p => δ i ≤ len N p) (fun _ h => h) m
  have hb := zero_le_one.trans hc.pos
  have hb' := hb.trans (budget_ge i hc.pos)
  have hc' : 0 ≤ C / (L:ℝ) := by positivity
  have hd : 0 ≤ if Bad i N m then budget i C else 0 := by split; exact hb'; exact le_rfl
  have ho : m ∈ Ioc 0 N := mem_Ioc.mpr ⟨hp,(mem_center.mp hm).1.le⟩
  by_cases h : m.Prime
  · have ht : total i N L F m = 0 := by
      refine sum_eq_zero fun p hq => ?_
      obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hq
      have he : p = m := (Nat.dvd_prime h).mp h₂ |>.resolve_left h₁.ne_one
      have h₀ : ¬Good i N 1 := by simp [Good]
      simp [he,Nat.div_self hp,coeff,h₀]
    simp only [sample,restrictTo,primes_compact (i:=i) hN hm h,ite_true,lengths_prime h,
      hf.prime _ (center_log hN hm),approximation,single,ho,h,and_self,mul_one,ht,add_zero,
      sub_self,abs_zero]
    exact add_nonneg hc' hd
  simp only [sample,restrictTo,approximation,single,h,and_false,ite_false,mul_zero,zero_add]
  by_cases hr : compactRow i N m
  · simp only [hr,ite_true]
    exact (on_row hf hc hL hn hr h).trans (le_add_of_nonneg_right hd)
  simp only [hr,ite_false,zero_sub,abs_neg]
  by_cases ht : total i N L F m = 0
  · rw [ht,abs_zero]
    exact add_nonneg hc' hd
  have hd' := ((hu.2 ht).2.resolve_left (fun he => hr he.1))
  simp only [hd',ite_true]
  exact hu.1.trans (le_add_of_nonneg_left hc')

end SpectralChen.ShapeBox
