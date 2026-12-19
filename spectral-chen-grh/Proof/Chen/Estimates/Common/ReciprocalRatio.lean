import Chen.Estimates.Common.ReciprocalTheta
import Chen.Estimates.Common.ReciprocalPrimes

/-! Lower reciprocal mass after deleting the prime factors of N,
and the resulting reflected-to-ordinary product ratio. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset MeasureTheory Clock SpectralChen.Intervals.Rows
set_option maxHeartbeats 800000
variable {N : ℕ} {u v : ℝ}

def active (N : ℕ) (u : ℝ) := (range (⌊exp u⌋₊+1)).filter
  (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N)

lemma active_mem {p : ℕ} : p ∈ active N u ↔
    (p:ℝ) ≤ exp u ∧ Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ N := by
  rw [active,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos u).le]

lemma active_diff (N : ℕ) (hu : 400 ≤ u) (v : ℝ) :
    active N v \ active N u = (Ioc ⌊exp u⌋₊ ⌊exp v⌋₊).filter
        (fun p : ℕ => p.Prime ∧ ¬ p ∣ N) := by
  ext p
  rw [mem_sdiff,active_mem,active_mem,mem_filter,mem_Ioc,Nat.floor_lt (exp_pos _).le,
    Nat.le_floor_iff (exp_pos _).le]
  have hh : exp u < (p:ℝ) → 3 ≤ p := by
    intro h
    exact_mod_cast (show (3:ℝ) ≤ p by linarith only [h,hu,add_one_le_exp u])
  grind

lemma partial_lower (g : GRH) (hn : 0 < N) (hu : 400 ≤ u) (hN : log N ≤ 12*u)
    (huv : u ≤ v) :
    0.999999 * log (v/u) - 0.000002 / u ≤
      ∑ p ∈ active N v \ active N u, 1/(p:ℝ) := by
  let a := exp u
  let b := exp v
  have ha : 1 < a := one_lt_exp_iff.mpr (by linarith)
  have hab : a ≤ b := exp_le_exp.mpr huv
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < b := by linarith
  have hd : Set.EqOn (deriv F) (fun t => -G t) (Set.Icc a b) :=
    fun _ hx => (derivF (ha.trans_le hx.1)).deriv
  have he : (∑ p ∈ active N v \ active N u, 1/(p:ℝ)) =
      F b * thetaN N b - F a * thetaN N a +
      ∫ t in Set.Ioc a b, G t * thetaN N t := by
    have h := sum_mul_eq_sub_sub_integral_mul (thetaWeight N) h₀.le hab
      (fun _ hx => (derivF (ha.trans_le hx.1)).differentiableAt)
      ((contG ha).neg.congr hd).integrableOn_Icc
    have hi : (∫ t in Set.Ioc a b, deriv F t * thetaN N t) =
        ∫ t in Set.Ioc a b, -(G t * thetaN N t) := by
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [hd (Set.Ioc_subset_Icc_self ht),neg_mul]
    rw [integral_neg] at hi
    rw [← sub_neg_eq_add,← hi]
    apply Eq.trans _ h
    rw [active_diff N hu, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold thetaWeight
    split
    · rename_i hp
      have : (0:ℝ) < p := by exact_mod_cast hp.1.pos
      have : 0 < log p := log_pos (by exact_mod_cast hp.1.one_lt)
      unfold F
      field_simp
    · simp
  have hgi : IntegrableOn (fun t => G t * thetaN N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (thetaWeight N) h₀.le (contG ha).integrableOn_Icc
  have hi : (∫ t in Set.Ioc a b, -(G t * thetaN N t)) ≤
      -0.999999 * M b - -0.999999 * M a := by
    refine integral_le_diff (W := fun t => -0.999999 * M t)
      (V := fun t => -0.999999 * (G t*t)) hab hgi.neg
      (continuousOn_const.mul ((contG ha).mul (continuousOn_id' _)))
      (fun _ ht => (derivM (ha.trans_le ht.1)).const_mul _) ?_
    intro t ht
    linarith only [mul_le_mul_of_nonneg_left (theta_bounds g N hn hu hN ht.1).1
      (posG (ha.trans_le ht.1)).le]
  have hleft : F a * thetaN N a ≤ 1.000001/u := by
    have h := (theta_bounds g N hn hu hN (le_refl a)).2
    rw [F,show log a = u from log_exp u]
    have hu' : 0 < u := by linarith
    field_simp
    linarith only [h]
  have hright : 0.999999/v ≤ F b * thetaN N b := by
    have h := (theta_bounds g N hn hu hN hab).1
    rw [F,show log b = v from log_exp v]
    have hv : 0 < v := by linarith
    field_simp
    linarith only [h]
  rw [integral_neg,M,M,show log a = u from log_exp u,show log b = v from log_exp v] at hi
  rw [he,log_div (by linarith) (by linarith)]
  simp only [div_eq_mul_inv] at hi hleft hright ⊢
  linarith only [hi,hleft,hright]

lemma log_W_upper (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p) :
    log (W s) ≤ -(∑ p ∈ s, 1/(p:ℝ)) := by
  have he : ∀ p ∈ s, 0 < 1-1/((p:ℝ)-1) := fun p hp =>
    sub_pos.mpr (SpectralChen.Resolvent.g_pos (hs p hp)).2
  rw [W,log_prod (fun p hp => (he p hp).ne'),← sum_neg_distrib]
  refine sum_le_sum fun p hp => ?_
  have h : (3:ℝ) ≤ p := by exact_mod_cast hs p hp
  linarith only [log_le_sub_one_of_pos (he p hp),
    one_div_le_one_div_of_le (by linarith : 0 < (p:ℝ)-1) (by linarith : (p:ℝ)-1 ≤ p)]

theorem V_ratio_general (g : GRH) {L : ℝ} (hL : 4600 ≤ L) (hn : 0 < N) (hlog : log N ≤ L) :
    V N (exp (0.19 * L)) ≤ (0.743*0.089)/(0.738*0.19) * V N (exp (0.089 * L)) := by
  let u := 0.089 * L
  let v := 0.19 * L
  have hu : 400 ≤ u := by unfold u; linarith
  have hv : 0 < v := by unfold v; linarith
  have huv : u ≤ v := by unfold u v; linarith
  have hN : log N ≤ 12*u := by unfold u; linarith
  let s := active N v \ active N u
  have hsub : active N u ⊆ active N v := by
    intro p hp
    obtain ⟨hx,hp'⟩ := active_mem.mp hp
    exact active_mem.mpr ⟨hx.trans (exp_le_exp.mpr huv),hp'⟩
  have hs : ∀ p ∈ s, 3 ≤ p := fun _ hp => (active_mem.mp (mem_sdiff.mp hp).1).2.2.1
  have h₁ := partial_lower g hn hu hN huv
  have h₂ := log_W_upper s hs
  have hu₀ : 0 < u := by linarith
  have h₃ : v/u ≤ 3 := (div_le_iff₀ hu₀).mpr (by unfold v u; linarith)
  have h₄ : 0.000002 / u ≤ 0.000001 := (div_le_iff₀ hu₀).mpr (by linarith)
  have hlog : log (W s) + log (v/u) ≤ 0.001 := by
    change 0.999999 * log (v/u) - 0.000002/u ≤ ∑ p ∈ s, 1/(p:ℝ) at h₁
    linarith only [h₁,h₂,h₃,h₄,log_le_sub_one_of_pos (div_pos hv hu₀)]
  rw [← log_mul (W_pos hs).ne' (div_pos hv hu₀).ne'] at hlog
  have h₅ := (log_le_iff_le_exp (mul_pos (W_pos hs) (div_pos hv hu₀))).mp hlog
  have h₆ : exp 0.001 ≤ 1.002 := by
    have he := add_one_le_exp (-0.001)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
    linarith only [he, exp_pos 0.001]
  have he : v/u = 0.19/0.089 := by
    unfold v u
    have : 0 < L := by linarith
    field_simp
  rw [he] at h₅
  have hw : W s ≤ (0.743*0.089)/(0.738*0.19) := by linarith only [h₅,h₆]
  have hz : W s * V N (exp u) = V N (exp v) := prod_sdiff hsub
  exact hz.symm.le.trans (mul_le_mul_of_nonneg_right hw (V_pos N _).le)

theorem V_ratio (g : GRH) (hL : 4600 ≤ log N) :
    V N (exp (0.19 * log N)) ≤ (0.743*0.089)/(0.738*0.19) * V N (exp (0.089 * log N)) := by
  apply V_ratio_general g hL _ le_rfl
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hL
  norm_num at hL

namespace Clock
open SpectralChen.Resolvent

theorem v_one {r : ℝ} (hr : 15 ≤ r) : SpectralChen.Resolvent.v (P r ++ seven) = V 1 (exp r) := by
  rw [v_eq_W]
  have h : (P r ++ seven).toFinset = active 1 r := by
    ext p
    rw [List.mem_toFinset,mem_P_seven hr,active_mem]
    simp only [Nat.dvd_one]
    constructor
    · rintro ⟨hp,ha,hb⟩; exact ⟨hb,hp,ha,by omega⟩
    · rintro ⟨hb,hp,ha,-⟩; exact ⟨hp,ha,hb⟩
  rw [h]
  rfl

theorem v_ratio (g : GRH) {L : ℝ} (hL : 4600 ≤ L) :
    1.001 * 0.2814 * SpectralChen.Resolvent.v (P (0.19*L) ++ seven) ≤ 0.134 * SpectralChen.Resolvent.v (P (0.089*L) ++ seven) := by
  rw [v_one (by linarith),v_one (by linarith)]
  have h := V_ratio_general g hL (by decide : 0 < 1) (by norm_num; linarith)
  linarith only [h,V_pos 1 (exp (0.089*L))]

#print axioms v_ratio
end Clock

#print axioms V_ratio
end SignedReflection.Reciprocal
