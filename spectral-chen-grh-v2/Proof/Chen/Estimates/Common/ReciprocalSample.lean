import Chen.Estimates.Common.ReciprocalClock
import SpectralChen.Transfer.GlobalResolventSample

/-! The relative clock for descending lists of primes, with the seven
smallest odd primes kept in the base of the recursion. -/
noncomputable section
namespace SignedReflection.Reciprocal.Clock
open Targets Real SpectralChen.Resolvent

def key (r : ℝ) (J : List ℕ) := 1.005 * r * v (J ++ seven)

theorem v_product (J I : List ℕ) (hJ : J.Nodup) :
    v (J ++ I) = W J.toFinset * v I := by
  induction J with
  | nil => simp [W]
  | cons p J ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hJ
    rw [List.cons_append,v,ih hd,List.toFinset_cons,W,W,
      Finset.prod_insert (by simpa using hn)]
    unfold SpectralChen.Resolvent.g
    ring

variable {r : ℝ} {J : List ℕ}

theorem key_base (g : GRH) (hr : 200 ≤ r) (hd : J.Nodup)
    (hs : ∀ p ∈ J, Nat.Prime p ∧ 21 ≤ p ∧ (p:ℝ) ≤ exp r) :
    3 * (935/4096) < key r J := by
  have h₀ : log (19:ℕ) ≤ r := by
    norm_num
    linarith only [hr, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 19)]
  have h := bound g hr (t := 19) (Or.inl rfl) h₀ J.toFinset (by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := hs p (List.mem_toFinset.mp hp)
    exact ⟨ha,hb,by omega,hc⟩)
  rw [key, v_product J seven hd, v_seven]
  rw [weight,ite_eq_left rfl] at h
  linarith only [h]

theorem key_scale (g : GRH) (hr : 200 ≤ r) (hd : J.Pairwise (· > ·))
    (hs : ∀ p ∈ J, Nat.Prime p ∧ 21 ≤ p ∧ (p:ℝ) ≤ exp r)
    (A : List ℕ) (p : ℕ) (I : List ℕ) (he : J = A ++ p :: I) :
    log p ≤ key r J / v (I ++ seven) ∧ log p ≤ r := by
  subst J
  obtain ⟨hp,h₂,h₃⟩ := hs p (by simp)
  have hl := (log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr h₃
  have hv : 0 < v (I ++ seven) := v_pos fun q hq => by
    have := (hs q (List.mem_append_right _ (List.mem_cons_of_mem p hq))).2.1
    omega
  have hJ : (A ++ [p]).Nodup := by
    have hu : (A ++ [p] ++ I).Pairwise (· > ·) := by simpa
    exact (List.pairwise_append.mp hu).1.imp (fun hab => ne_of_gt hab)
  have hsmall := bound g hr (t := p) (Or.inr ⟨hp,h₂⟩) hl (A ++ [p]).toFinset (by
    intro q hq
    have hq' := List.mem_toFinset.mp hq
    obtain ⟨h₄,h₅,h₆⟩ := hs q (by simpa using (List.mem_append_left I hq'))
    refine ⟨h₄,h₅,?_,h₆⟩
    rcases List.mem_append.mp hq' with h | h
    · exact ((List.pairwise_append.mp hd).2.2 q h p (List.mem_cons_self ..)).le
    · exact (List.mem_singleton.mp h).ge)
  rw [weight, ite_eq_right (by omega : p ≠ 19)] at hsmall
  refine ⟨(le_div_iff₀ hv).mpr ?_,hl⟩
  unfold key
  rw [show A ++ p :: I ++ seven = (A ++ [p]) ++ (I ++ seven) by simp,
    v_product _ _ hJ]
  linarith only [mul_lt_mul_of_pos_right hsmall hv]

theorem key_root (_hr : 200 ≤ r) (hs : ∀ p ∈ J, 3 ≤ p) :
    key r J / v (J ++ seven) = 1.005 * r :=
  mul_div_cancel_right₀ _ (v_pos hs).ne'

#print axioms key_scale
#print axioms key_base
end SignedReflection.Reciprocal.Clock
