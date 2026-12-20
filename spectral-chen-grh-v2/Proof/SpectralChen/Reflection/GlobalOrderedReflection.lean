import SpectralChen.Reflection.GlobalOrderedCover

/-! Ordered testing on the reflected integer u=qrs. The test may take either sign. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real
open scoped Classical
variable (c : Cell) {N t : ℕ} {D : ℝ} {F : ℕ → ℝ}

def density (N : ℕ) (i : Triple) : ℝ :=
  c.b / 4 * c.G (log i.2.1) * c.G (log i.2.2) * c.W ((prod i:ℝ)/N)

def L (N : ℕ) (F : ℕ → ℝ) : ℝ := ∑ i ∈ c.sample N, c.density N i * F (prod i)

theorem L_eq (N : ℕ) (F : ℕ → ℝ) :
    c.L N F = c.b / 4 * ∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long,
      c.G (log r) * c.G (log s) * c.W ((↑(q*r*s : ℕ):ℝ)/N) * F (q*r*s) := by
  simp only [L, sample, sum_product, density, prod, mul_sum, mul_assoc]

theorem density_nonneg (N : ℕ) (i : Triple) : 0 ≤ c.density N i :=
  mul_nonneg (mul_nonneg (mul_nonneg (by have := c.bpos; positivity) (c.G_bounds _).1)
    (c.G_bounds _).1) (c.W_bounds _).1

theorem density_le (N : ℕ) (i : Triple) :
    c.density N i ≤ c.b / 4 * w ((prod i:ℝ)/N) := by
  have hp : 0 ≤ c.b / 4 := by have := c.bpos; positivity
  exact mul_le_mul ((mul_le_of_le_one_right (mul_nonneg hp (c.G_bounds _).1)
    (c.G_bounds _).2).trans (mul_le_of_le_one_right hp (c.G_bounds _).2))
    (c.W_bounds _).2 (c.W_bounds _).1 hp

def fiber (N u : ℕ) := (c.sample N).filter fun i => prod i = u

def mass (N u : ℕ) := ∑ i ∈ c.fiber N u, c.density N i

theorem mass_nonneg (N u : ℕ) : 0 ≤ c.mass N u :=
  sum_nonneg fun i _ => c.density_nonneg N i

theorem covered_mass (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    {I : Finset Triple} (hi : ∀ i ∈ I, c.Covers N t i) :
    I.card * (weight .first N t / 4) ≤ c.mass N (N-t) := by
  obtain ⟨ht',hp,_⟩ := mem_rows.mp ht
  have hs : I ⊆ c.fiber N (N-t) := fun i h =>
    mem_filter.mpr ⟨(hi i h).1,(hi i h).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f := c.density N) (fun i _ _ => c.density_nonneg _ _))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i h => ?_
  obtain ⟨_,he,hr,hs⟩ := hi i h
  rw [density,hr,hs,he]
  linarith [c.weight_le hl ht' hp]

def charge (N t : ℕ) : ℝ := weight .first N t * triples c.y (N-t) / 2

theorem charge_le (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z) :
    c.charge N t ≤ c.mass N (N-t) := by
  unfold charge
  rw [triples_eq]
  by_cases h : NoMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.six_orders hl ht h
    have hm := c.covered_mass hl ht hi
    rw [he] at hm
    simp only [ite_eq_left h,ite_eq_right (c.exclusive h),add_zero]
    norm_num at hm ⊢
    linarith [weight_nonneg ht]
  rw [ite_eq_right h,zero_add]
  by_cases h1 : OneMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.two_orders hl ht h1
    have hm := c.covered_mass hl ht hi
    rw [he] at hm
    rw [ite_eq_left h1]
    norm_num at hm ⊢
    linarith
  simpa [h1] using c.mass_nonneg N (N-t)

theorem charge_small (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z) :
    c.charge N t ≤ c.b := by
  obtain ⟨ht',hp,_⟩ := mem_rows.mp ht
  have hh : (triples c.y (N-t):ℝ) ≤ 2 := by
    exact_mod_cast (show triples c.y (N-t) ≤ 2 by unfold triples; split <;> omega)
  unfold charge
  linarith [mul_le_mul_of_nonneg_left hh (weight_nonneg ht), c.weight_small hl ht' hp]

theorem small_rows (hD : 0 ≤ D) (N : ℕ) :
    (∑ t ∈ rows .first N c.z, if (t:ℝ) ≤ D then c.b else 0) ≤ c.b * D := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Nat.floor_le hD)) c.bpos.le
  have hs : ((rows .first N c.z).filter fun t : ℕ => (t:ℝ) ≤ D) ⊆ Icc 1 ⌊D⌋₊ := by
    intro t ht
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨(mem_rows.mp h).2.1.pos,Nat.le_floor h'⟩
  exact_mod_cast (show _ ≤ ⌊D⌋₊ from (card_le_card hs).trans (by simp))

/-- The change of index t ↦ N−t is injective on the rows. Each summand on
the right is used at most once even when many ordered triples give one u. -/
theorem sum_mass (hF : ∀ u, 0 ≤ F u) (N : ℕ) :
    (∑ t ∈ rows .first N c.z, c.mass N (N-t) * F (N-t)) ≤ c.L N F := by
  let R := rows .first N c.z
  let U := R.image (fun t => N-t)
  have he : (∑ u ∈ U, c.mass N u * F u) =
      ∑ t ∈ R, c.mass N (N-t) * F (N-t) := by
    refine sum_image ?_
    intro a ha b hb he
    have ha' := (mem_rows.mp ha).1
    have hb' := (mem_rows.mp hb).1
    dsimp at he
    omega
  rw [← he]
  let A := (c.sample N).filter fun i => prod i ∈ U
  have ha : ∀ i ∈ A, prod i ∈ U := fun _ hi => (mem_filter.mp hi).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show A ⊆ c.sample N from filter_subset _ _)
    (f := fun i => c.density N i * F (prod i))
    (fun i _ _ => mul_nonneg (c.density_nonneg N i) (hF _)))
  rw [← sum_fiberwise_of_maps_to ha]
  refine sum_le_sum fun u hu => ?_
  have hf : A.filter (fun i => prod i = u) = c.fiber N u := by
    ext i
    simp only [A,fiber,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hu⟩,h.2⟩⟩
  rw [hf,mass,sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

end SpectralChen.Intervals.Rows.Ordered.Cell
