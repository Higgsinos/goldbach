import SpectralChen.Reflection.GlobalOrderedReflection

/-! Multiplicities on the enlarged lattice, including repeated prime factors. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real
variable (c : Cell) {N q r s a d e u : ℕ}

theorem prime_orders (ha : a.Prime) (hd : d.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (he : a*d*e = q*r*s) :
    (a,d,e) ∈ six q r s := by
  have hp : a ∣ q*r*s := by rw [← he,mul_assoc]; exact dvd_mul_right _ _
  rw [ha.dvd_mul,ha.dvd_mul,Nat.prime_dvd_prime_iff_eq ha hq,
    Nat.prime_dvd_prime_iff_eq ha hr,Nat.prime_dvd_prime_iff_eq ha hs] at hp
  have aux {v w : ℕ} (hv : v.Prime) (hw : w.Prime) (h : a*d*e = a*v*w) :
      (a,d,e) ∈ pair a v w := by
    rw [mul_assoc,mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left ha.pos h
    have hdiv : d ∣ v*w := by rw [← h']; exact dvd_mul_right _ _
    rw [hd.dvd_mul,Nat.prime_dvd_prime_iff_eq hd hv,Nat.prime_dvd_prime_iff_eq hd hw] at hdiv
    rcases hdiv with rfl | rfl
    · simp [pair,Nat.eq_of_mul_eq_mul_left hd.pos h']
    rw [mul_comm v d] at h'
    simp [pair,Nat.eq_of_mul_eq_mul_left hd.pos h']
  rcases hp with (rfl|rfl)|rfl
  · exact mem_union_left _ (mem_union_left _ (aux hr hs he))
  · exact mem_union_left _ (mem_union_right _ (aux hq hs (by rw [he]; ac_rfl)))
  exact mem_union_right _ (aux hq hr (by rw [he]; ac_rfl))

theorem fiber_primes (hi : (q,r,s) ∈ c.fiber N u) :
    q.Prime ∧ r.Prime ∧ s.Prime ∧ q*r*s=u := by
  obtain ⟨h,he⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₂
  exact ⟨(mem_filter.mp h₁).2.1,(mem_filter.mp h₃).2.1,(mem_filter.mp h₄).2.1,he⟩

theorem fiber_subset (hi : (q,r,s) ∈ c.fiber N u) : c.fiber N u ⊆ six q r s := by
  obtain ⟨hq,hr,hs,he⟩ := c.fiber_primes hi
  rintro ⟨a,d,e⟩ h
  obtain ⟨ha,hd,_,he'⟩ := c.fiber_primes h
  exact prime_orders ha hd hq hr hs (he'.trans he.symm)

theorem pair_le (q r s : ℕ) : (pair q r s).card ≤ 2 := by
  unfold pair
  exact (card_insert_le _ _).trans (by simp)

theorem fiber_six (N u : ℕ) : (c.fiber N u).card ≤ 6 := by
  rcases (c.fiber N u).eq_empty_or_nonempty with h|⟨⟨q,r,s⟩,hi⟩
  · simp [h]
  refine (card_le_card (c.fiber_subset hi)).trans ?_
  unfold six
  exact (card_union_le _ _).trans (add_le_add
    ((card_union_le _ _).trans (add_le_add (pair_le _ _ _) (pair_le _ _ _))) (pair_le _ _ _))

theorem separated (h : c.b - 2*c.Y ≤ c.Y-c.h) (hi : (q,r,s) ∈ c.fiber N u) :
    q < r ∧ q < s := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
  have hq : q ≤ c.Q := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp h₁).1)
  have hq' : (q:ℝ) ≤ exp (c.Y-c.h) :=
    ((Nat.le_floor_iff (exp_pos _).le).mp hq).trans (exp_le_exp.mpr h)
  have aux (p : ℕ) (hp : p ∈ c.long) : q < p := by
    obtain ⟨_,hpr,hl,_⟩ := mem_filter.mp hp
    have he := (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : 0 < (p:ℝ))).mp hl
    exact_mod_cast hq'.trans_lt he
  exact ⟨aux _ (mem_product.mp h₂).1,aux _ (mem_product.mp h₂).2⟩

theorem fiber_two (h : c.b - 2*c.Y ≤ c.Y-c.h) (N u : ℕ) :
    (c.fiber N u).card ≤ 2 := by
  rcases (c.fiber N u).eq_empty_or_nonempty with he|⟨⟨q,r,s⟩,hi⟩
  · simp [he]
  refine le_trans (card_le_card ?_) (pair_le q r s)
  rintro ⟨a,d,e⟩ hj
  have hj' := c.fiber_subset hi hj
  obtain ⟨hqr,hqs⟩ := c.separated h hi
  obtain ⟨had,hae⟩ := c.separated h hj
  simp only [six,pair,mem_union,mem_insert,mem_singleton,Prod.mk.injEq] at hj' ⊢
  rcases hj' with (hj'|hj')|hj'
  · exact hj'
  all_goals rcases hj' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega

end SpectralChen.Intervals.Rows.Ordered.Cell
