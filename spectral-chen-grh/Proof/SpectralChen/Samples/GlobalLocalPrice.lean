import SpectralChen.Samples.GlobalLocalSample
import SpectralChen.Samples.GlobalSevenScale

/-! Lifting a common modulus price to every signed packet at a finite
prefix, before propagating the price through the remaining shifts. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep Real
variable {N q : ℕ} {D : Sample} {A I : List ℕ} {ε : ℝ}

theorem packet_price (hL : 42 ≤ D.L) (hd : A.Nodup) (ho : ∀ p ∈ A, 3 ≤ p)
    (hp : ∀ J, J.Nodup → J ⊆ A → (∀ p ∈ J, ¬p ∣ D.N) →
        |(D.μ - D.μ₀) (joint D.N I J)| ≤ ε) (he : 0 ≤ ε) :
    |(D.μ-D.μ₀) (fun ω => prefixMask D.N I ω * packet (hit D.N) g D.lam 1 A ω)| ≤
      1.00001 * ε := by
  have hf : ModulusCost (fun _ => ε) :=
    ⟨fun _ => he,fun _ _ _ => le_rfl,fun _ _ h =>
      mul_le_of_le_one_left he (g_pos h).2.le⟩
  have h : ProductBound D.N (restrictBy (D.μ-D.μ₀) (prefixMask D.N I)) A
      (fun _ => ε) := hp
  have h' := h.packet_bound (I:=[]) (J:=[]) hf D (by linarith) (by simp) ho
    (by simpa using hd) (by simp) 1
  simp only [prefixMask,bits,List.map_nil,List.prod_nil,mul_one,List.length_nil,
    pow_zero,one_mul,restrictBy_apply] at h'
  have hlam : D.lam 1 ≤ 0.0000025 := by
    have h1 : 0 < D.L := by linarith only [hL]
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL]
  exact h'.trans (mul_le_mul_of_nonneg_right (by linarith only [hlam]) he)

theorem shift_scale {t x : ℝ} {m : ℕ} (hn : 0 < N) (hm : 0 < m)
    (ht : t ≤ log N / 2) (hs : x ≤ t - log m) :
    (m:ℝ) / √N ≤ exp (-x) := by
  have h : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,
    log_div hh.ne' (by positivity),log_sqrt h.le]
  linarith only [hs,ht]

theorem lift_price {x B : ℝ} (hN : 0 < D.N) (hC : 1 ≤ D.C * D.M)
    (hp : ∀ p ∈ A, Nat.Prime p) (hv : 0 < v I)
    (hs : ((D.Q*A.prod:ℕ):ℝ) / √D.N ≤ exp (-x)) (hb : 0 ≤ B)
    (h : |(D.μ-D.μ₀) (fun ω => prefixMask D.N I ω * packet (hit D.N) g D.lam 1 A ω)| ≤
      1.00001 * (2^I.length * v I * (6/√D.N * B))) :
    |value D 1 I A| ≤ 6 * 1.00001 * 2^I.length * B * exp (-x) := by
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hC]) hp
  have hf : D.factor A ≤ ((D.Q*A.prod:ℕ):ℝ) :=
    hfc.trans (div_le_self (by positivity) hC)
  rw [value,mul_one,abs_div,abs_of_pos hv,E,SignedStep.measure,abs_mul,abs_of_nonneg hfn]
  apply (div_le_div_of_nonneg_right (mul_le_mul hf h (abs_nonneg _) (by positivity)) hv.le).trans
  rw [show ((D.Q*A.prod:ℕ):ℝ) * (1.00001 * (2^I.length * v I * (6/√D.N * B))) / v I =
      6 * 1.00001 * 2^I.length * B * (((D.Q*A.prod:ℕ):ℝ) / √D.N) by
        have ht : 0 < √D.N := by positivity
        field_simp]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

#print axioms packet_price
#print axioms lift_price
end SpectralChen.Resolvent.Finite
