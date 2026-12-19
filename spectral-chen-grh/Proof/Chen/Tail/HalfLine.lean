import Chen.Tail.HalfPrime
import Chen.Tail.HalfReflected

/-!
# The infinite range of the signed character theorem

The three inequalities are stated on the same prime rows, before passing
to an unrestricted count. The witness includes the possibility that the
second summand is itself prime.
-/
noncomputable section
namespace SignedReflection
namespace Packets.HalfLine
open SpectralChen.Intervals.Rows
open SignedReflection.Targets
open Quantitative High Real

variable {N : ℕ}

theorem bounds (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    High.BoundsAt N (halfZ N) (halfY N) 0.000616 (0.797727+0.192449) := by
  obtain ⟨hs,ho⟩ := prime_rows G hn hL he
  exact ⟨hs,by rw [add_mul]; exact add_le_add ho (reflected_rows G hn hL)⟩

theorem retained (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    0.009208 * B .first N (halfZ N) ≤ representationWeight .first N (halfZ N) := by
  obtain ⟨hs,hc⟩ := bounds G hn hL he
  have hu := comparison (N:=N) (w:=.first) (z:=halfZ N) (y:=halfY N) (cut_tail hn)
  simp only [correction,reduceCtorEq,ite_false,add_zero] at hu
  linarith only [hs,hc,hu]

theorem large_four (hL : 4600 ≤ log N) : 4 ≤ N := by
  have h := Early.above (N:=N) (by linarith only [hL] : 21 < log N)
  omega

/-- A direct quantitative count for every even integer in the upper interval. -/
theorem quantitative (G : GRH) (N : ℕ) (he : Even N) (hL : 4600 ≤ log N) :
    (N:ℝ) / (20 * (log N)^2) < Rstar N := by
  have hn := large_four hL
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [hL]
  have hv : 0.738 / (0.089 * log N) ≤ V N (halfZ N) :=
    Reciprocal.Product.V_lower G (by linarith only [hL]) N
  rw [div_le_iff₀ (by positivity)] at hv
  have hw := (retained G hn hL he).trans (weight_card N (halfZ N))
  rw [B] at hw
  apply (div_lt_iff₀ (by positivity : 0 < 20 * (log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv hn'.le,mul_le_mul_of_nonneg_right hw hl.le,hn']

theorem common_bound (G : GRH) (N : ℕ) (he : Even N) (hL : 4600 ≤ log N) :
    (N:ℝ) / (1000 * (log N)^2) < Rstar N :=
  (div_le_div_of_nonneg_left (by positivity)
    (by have : 0 < log N := by linarith only [hL]
        positivity : 0 < 20*(log N)^2)
    (by linarith only [sq_nonneg (log N)])).trans_lt (quantitative G N he hL)

end Packets.HalfLine

open Packets.Quantitative Targets

theorem solution_of_count {N : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : x < Rstar N) :
    solution N := by
  classical
  have hc : 0 < (representations N).card := by
    change 0 < Rstar N
    exact_mod_cast hx.trans_lt h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  obtain ⟨ht,ha,hb⟩ := Finset.mem_filter.mp hp
  have hn := (Finset.mem_range.mp ht).le
  refine ⟨p,ha,?_⟩
  rcases hb with hb | ⟨q,r,hq,hr,_,hm⟩
  · exact Or.inl ⟨N-p,hb,(Nat.add_sub_of_le hn).symm⟩
  · exact Or.inr ⟨q,r,hq,hr,by rw [← hm,Nat.add_sub_of_le hn]⟩

theorem chen_above_4600 (G : GRH) (N : ℕ) (he : Even N) (hL : 4600 ≤ Real.log N) :
    solution N :=
  solution_of_count (by positivity) (Packets.HalfLine.quantitative G N he hL)

#print axioms Packets.HalfLine.quantitative
#print axioms chen_above_4600
end SignedReflection
