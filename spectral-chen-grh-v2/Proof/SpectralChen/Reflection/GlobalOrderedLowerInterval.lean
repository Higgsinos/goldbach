import SpectralChen.Reflection.GlobalOrderedLowerCharge
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real SignedReflection.Targets
open SpectralChen.Lanes (shift shift_le)
set_option maxHeartbeats 1200000
variable {i j : ℕ} {s : Finset ℕ}

def delta (s : Finset ℕ) (k : ℕ) := bucket s k - (price k:ℝ)/2^52

def E (j : ℕ) := if 416 < j then (201:ℕ) else 0

lemma early (hs : ∀ p ∈ s, p.Prime) (hi : 80 ≤ i) (hj : j ≤ 416) :
    (∑ k ∈ Ioc i j, delta s k) ≤ 0 :=
  sum_nonpos (fun k hk => sub_nonpos.mpr (near_bucket s hs
    (by have := mem_Ioc.mp hk;omega) ((mem_Ioc.mp hk).2.trans hj)))

lemma suffix (g : GRH) (hs : ∀ p ∈ s, p.Prime) (hi : 416 ≤ i) (hj : i ≤ j) :
    (∑ k ∈ Ioc i j, delta s k) ≤ 0.00201 := by
  let t := s.filter (fun p => shift 32 p ∈ Ioc i j)
  have h (p : ℕ) (hp : p ∈ t) :
      p.Prime ∧ exp (153/32) < (p:ℝ) ∧ exp ((i:ℝ)/(32:ℕ)) < (p:ℝ) ∧
        (p:ℝ) ≤ exp ((j:ℝ)/(32:ℕ)) := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp he
    have ht := hs p hp
    rw [← not_le,shift_le (by decide) ht.pos,not_le] at hl
    rw [shift_le (by decide) ht.pos] at hr
    have hi' : (416:ℝ) ≤ i := by exact_mod_cast hi
    exact ⟨ht,(exp_lt_exp.mpr (by norm_num;linarith)).trans hl,hl,hr⟩
  have hh := Grid.grid_bound g (by decide : 32 ∣ 32) (by decide) (by omega : 32*153/32 ≤ i)
    hj t h
  have ha (p : ℕ) (hp : p ∈ t) : 1/(p:ℝ) ≤ 1/((p:ℝ)-2) :=
    one_div_le_one_div_of_le (by linarith only [(h p hp).2.1,add_one_le_exp (153/32)]) (by linarith)
  have he : (∑ k ∈ Ioc i j, Grid.tick 32 k) = ∑ k ∈ Ioc i j, price k := by
    refine sum_congr rfl (fun k hk => ?_)
    have := (mem_Ioc.mp hk).1
    rw [price,Grid.tick,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [he,Nat.cast_add,Nat.cast_sum] at hh
  unfold delta
  rw [sum_sub_distrib,bucket_sum,← sum_div]
  change (∑ p ∈ t, 1/(p:ℝ)) - _ ≤ _
  linarith only [hh,sum_le_sum ha,err_le (hi.trans hj)]

theorem interval (g : GRH) (hs : ∀ p ∈ s, p.Prime) (hi : 80 ≤ i) (hj : i ≤ j)
    {m : ℕ} (hm : j ≤ m) :
    (∑ k ∈ Ioc i j, delta s k) ≤ (E m:ℝ)/100000 := by
  rcases le_or_gt j 416 with h|h
  · exact (early hs hi h).trans (by positivity)
  rw [E,ite_eq_left (h.trans_le hm)]
  have hh : (↑(201:ℕ):ℝ)/100000 = 0.00201 := by norm_num
  rw [hh]
  rcases le_total 416 i with ha|ha
  · exact suffix g hs ha hj
  rw [← sum_Ioc_consecutive (delta s) ha h.le]
  linarith only [early hs hi (le_refl 416),suffix g hs (le_refl 416) h.le]

theorem weighted (g : GRH) (hs : ∀ p ∈ s, p.Prime) (hi : 80 ≤ i) (hj : i ≤ j)
    (w : ℕ → ℕ) :
    (∑ k ∈ Ioc i j, bucket s k * (w k:ℝ)) ≤
      (↑(∑ k ∈ Ioc i j, price k * w k):ℝ)/2^52 +
      (E j:ℝ)/100000 * (↑(w j + ∑ k ∈ Ioc i j, (w (k-1) - w k)):ℝ) := by
  have ht := abel (delta s) (fun k => (w k:ℝ)) (fun k => by positivity) hj
    (fun k l hk hl hm => interval g hs (hi.trans hk) hl hm)
  have he (k : ℕ) : max 0 ((w (k-1):ℝ)-w k) = (↑(w (k-1)-w k:ℕ):ℝ) := by
    rcases le_total (w k) (w (k-1)) with h|h
    · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  simp only [delta,sub_mul,div_mul_eq_mul_div,sum_sub_distrib,← sum_div,he] at ht
  rw [Nat.cast_sum,Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_mul]
  linarith only [ht]

end SpectralChen.Intervals.Rows.Ordered.Shell
