import SpectralChen.Reflection.GlobalOrderedEarlyRoot
import SpectralChen.Prime.GlobalMicroMod
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
set_option maxHeartbeats 2400000
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

structure Premise (N : ℕ) : Prop where
  hn : 4 ≤ N
  even : Even N
  hl : 14 ≤ log N
  hu : log N ≤ 21

theorem Premise.pos (h : Premise N) : 0 < N := (by decide : 0 < 4).trans_le h.hn

theorem Premise.root (h : Premise N) : 1090 ≤ √N := by
  have ht := log_bound (a:=14) (b:=2) (x:=1090) (by decide) (by decide) (by decide +kernel)
  norm_num at ht
  have := h.pos
  rw [← log_le_log_iff (by norm_num) (by positivity),log_sqrt (Nat.cast_nonneg _)]
  linarith only [h.hl,ht]

theorem Premise.main (h : Premise N) (G : GRH) :
    B .first N Z * (1-rate 1 P 0.558 (√N)) ≤ starred N Z 1 := by
  have u := plain G h.hl h.hu Z_bounds.2 h.pos
  have hr := reading h.pos Nat.one_pos (List.Subset.refl P) (by simp) nodup
    (by norm_num [P]; linarith only [h.root]) u
  rw [←equal h.even (Nat.coprime_one_right _) (dvd_refl _),probP,Nat.totient_one,
    Nat.cast_one,div_one] at hr
  have hv := mul_le_mul_of_nonneg_right (density N) (rate_pos (I:=P) u)
  rw [←vP] at hv
  unfold B
  linarith only [(abs_le.mp hr).1,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) N)]

def price (q : ℕ) (I : List ℕ) (R : ℝ) :=
    v I / (5/16) * (1/(q.totient:ℝ)+rate q I (-0.205) R)

theorem Premise.hit (h : Premise N) (G : GRH)
    (hp : b.Prime) (hb : 11 ≤ b) (he : q=b ∨ q=b^2)
    (hi : P = J ++ I) (hm : ((q*I.prod:ℕ):ℝ) ≤ √N) :
    S .first N Z q ≤ B .first N Z * price q I (√N) := by
  have hq : 0 < q := by rcases he with rfl|rfl <;> positivity
  have hsub : I ⊆ P := by rw [hi]; exact List.subset_append_right _ _
  have hd := nodup
  have ho := odd
  rw [hi] at hd ho
  have hid := (List.nodup_append.mp hd).2.1
  have hv := (prob_range (N:=N) hid (fun p hp => odd p (hsub hp))).2.2
  by_cases hc : N.Coprime q
  · have hu := marked G h.hl h.hu Z_bounds.2 hp hb he hc
    have hs : ∀ p ∈ P, q.Coprime p := by
      intro p h'
      have hx := (cover p).mp h'
      have ht : p < b := by exact_mod_cast hx.2.2.trans_lt (Z_bounds.2.trans_le (show 11 ≤ (b:ℝ) by exact_mod_cast hb))
      have h' := hp.coprime_iff_not_dvd.mpr
        (show ¬b ∣ p from fun hh => ht.not_ge (Nat.le_of_dvd hx.1.pos hh))
      rcases he with he|he <;> rw [he]
      · exact h'
      exact h'.pow_left 2
    have hh := reading h.pos hq hsub hs hid hm hu
    apply (marked_short N q (by linarith only [Z_bounds.2] : Z ≤ 53)).trans
    rw [equal h.even hc (show b ∣ q by rcases he with rfl|rfl; exact dvd_refl _; exact dvd_pow_self _ (by decide))]
    apply (mono hsub).trans
    refine (sub_le_iff_le_add'.mp (abs_le.mp hh).2).trans ?_
    have ht := prob_prefix (N:=N) hd ho
    rw [← hi,probP,vP] at ht
    have hvel := mul_le_mul_of_nonneg_right (density N)
      (mul_nonneg hv.le (rate_pos (I:=I) hu))
    have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    unfold B price
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left hvel (show 0 ≤ (N:ℝ)*q.totient by positivity),ht,
      mul_le_mul_of_nonneg_left hvel hφ.le]
  have hn : S .first N Z q = 0 := by
    apply sum_eq_zero
    intro t ht
    apply ite_eq_right
    intro hq'
    have ht' := mem_rows.mp ht
    have hn' : (N-t).Coprime N := by
      exact (Nat.coprime_self_sub_left ht'.1.le).mpr ht'.2.2.1
    exact hc (hn'.of_dvd_left hq').symm
  rw [hn]
  apply mul_nonneg (B_pos h.hn .first Z).le
  have hh : 1 ≤ log q := by
    have h₁ : b ≤ q := by
      rcases he with he|he <;> rw [he]
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ hp.pos
    rw [←exp_le_exp,exp_log (by positivity)]
    have : (11:ℝ) ≤ q := by exact_mod_cast hb.trans h₁
    linarith only [this,exp_one_lt_d9]
  have hh' : 0 ≤ eta*(log q + log I.prod/2)+ -0.205 := by
    unfold eta
    linarith only [hh,log_natCast_nonneg I.prod]
  unfold price rate
  positivity

end SpectralChen.Resolvent.Finite.Early
