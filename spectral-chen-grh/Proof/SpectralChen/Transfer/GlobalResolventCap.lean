import SpectralChen.Transfer.GlobalResolventMixed

noncomputable section
namespace SpectralChen.Resolvent

theorem g_product_pos {A : List ℕ} (ha : ∀ p ∈ A, 3 ≤ p) : 0 < (A.map g).prod := by
  induction A with
  | nil => simp
  | cons p A ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_pos (g_pos (ha p List.mem_cons_self)).1
      (ih fun a h => ha a (List.mem_cons_of_mem _ h))

theorem factor_cancel {A : List ℕ} (ha : ∀ p ∈ A, 3 ≤ p) :
    (A.map (fun p => (p:ℝ)-1)).prod * (A.map g).prod = 1 := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have hp : (3:ℝ) ≤ p := by exact_mod_cast ha p List.mem_cons_self
    have ht := ih fun a h => ha a (List.mem_cons_of_mem _ h)
    change ((p-1:ℝ)*(A.map (fun p => (p:ℝ)-1)).prod) * (g p * (A.map g).prod) = 1
    rw [mul_mul_mul_comm,ht]
    rw [show g p = 1/((p:ℝ)-1) from rfl]
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith]

namespace Sample

def unitMass (D : Sample) : ℝ := D.M / D.Q.totient

def mixed (N : ℕ) (I J : List ℕ) (ω : Outcome) :=
  prefixMask N (I ++ seven) ω * bits N J ω

variable {D : Sample} {I A : List ℕ} {k : ℝ}

structure LatticeBounds (D : Sample) (I A : List ℕ) (k : ℝ) : Prop where
  large : 1 ≤ D.L
  scale : 1 ≤ D.C
  conductor : 0 < D.Q
  primes : ∀ p ∈ A, 9 ≤ p
  budget : 1 ≤ k
  small : 2.5*D.lam 1*k ≤ 0.005*v (I ++ seven)
  actual : ∀ J : List ℕ, J.Sublist A →
    0 ≤ D.μ (mixed D.N I J) ∧ D.μ (mixed D.N I J) ≤ k * D.unitMass * (J.map g).prod
  reference : ∀ J : List ℕ, J.Sublist A →
    0 ≤ D.μ₀ (mixed D.N I J) ∧ D.μ₀ (mixed D.N I J) ≤ D.unitMass * (J.map g).prod
  main : D.μ₀ (mixed D.N I A) ≤ D.C * v (I ++ seven) * D.unitMass * (A.map g).prod

theorem LatticeBounds.lattice (h : LatticeBounds D I A k) :
    -D.E I A ≤ 1.005 * v (I ++ seven) := by
  have hc : 0 < D.C := lt_of_lt_of_le zero_lt_one h.scale
  have hq := Nat.totient_pos.mpr h.conductor
  have hm : 0 < D.M := by unfold M; split <;> norm_num
  have hu : 0 < D.unitMass := by unfold unitMass; positivity
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.budget
  have ha : ∀ p ∈ A, 3 ≤ p := fun p hp => le_trans (by decide) (h.primes p hp)
  have hG := g_product_pos ha
  have hcancel : D.factor A * (D.unitMass * (A.map g).prod) = 1 / D.C := by
    unfold factor unitMass
    rw [mul_mul_mul_comm, factor_cancel ha]
    field_simp
  have hf : 0 ≤ D.factor A :=
    nonneg_of_mul_nonneg_left (le_trans (by positivity) hcancel.ge) (mul_pos hu hG)
  have hbound : HitsBound D.N
      (restrictBy (D.μ - D.μ₀) (prefixMask D.N (I ++ seven))) A (k * D.unitMass) := by
    intro J hj
    have hJ := g_product_pos (A:=J) fun p hp => ha p (hj.subset hp)
    obtain ⟨a,b⟩ := h.actual J hj
    obtain ⟨c,d⟩ := h.reference J hj
    have hd := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.le h.budget) hJ.le
    change |D.μ (mixed D.N I J) - D.μ₀ (mixed D.N I J)| ≤ _
    exact abs_le.mpr ⟨by linarith only [a,d,hd],by linarith only [b,c]⟩
  refine (packet_estimate h.large h.primes (mul_pos hk hu).le hbound hf).trans ?_
  change D.factor A * (-(D.μ (mixed D.N I A) - D.μ₀ (mixed D.N I A)) + _) ≤ _
  have ha₀ := (h.actual A (List.Sublist.refl A)).1
  have hM : D.factor A * D.μ₀ (mixed D.N I A) ≤ v (I ++ seven) := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h.main hf
    _ = (D.C * v (I ++ seven)) * (D.factor A * (D.unitMass * (A.map g).prod)) := by ring
    _ = _ := by rw [hcancel]; field_simp
  have he : D.factor A * (2.5*D.lam 1*(k*D.unitMass*(A.map g).prod)) ≤
      0.005 * v (I ++ seven) := calc
    _ = (2.5*D.lam 1*k) * (D.factor A * (D.unitMass * (A.map g).prod)) := by ring
    _ ≤ 2.5*D.lam 1*k := by
      rw [hcancel]
      have := (lam_small h.large 1).1
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hc).mpr h.scale)
    _ ≤ _ := h.small
  linarith only [he,hM,mul_nonneg hf ha₀]

end Sample
end SpectralChen.Resolvent
#print axioms SpectralChen.Resolvent.Sample.LatticeBounds.lattice
