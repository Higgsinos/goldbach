import SpectralChen.Transfer.GlobalResolventFiniteReflect

/-! Spectral prices on any initial prime segment, including the empty
one. We retain the minimum of this price and the incoming enclosure. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open Real SignedStep

namespace ReflectInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : ReflectInput c N P C M)
include h

theorem amplitude (hL : 42 ≤ log N)
    (hb : ProductBound N (reflection c N - reflectedRef c N P) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ I) (ha : A.Sublist J) :
    |value (reflectedSample c N P key C) (M / 0.2814) I A| ≤
      1.00001 * 2 ^ I.length / v I * (A.prod * F A.prod / M) := by
  let D := reflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist (P ++ seven) := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v I := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=I) (J:=[]) hf D h.large ho
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hs) (by simp) 1
  simp only [bits,List.map_nil,List.prod_nil,mul_one] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 42 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / 0.2814 := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith only [h.scale]))
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v I * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mul_comm (prefixMask _ _ _)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ 2 ^ I.length * F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)

theorem price {B : Bounds}
    (hL : 42 ≤ log N)
    (hb : ∀ A : List ℕ, A.Sublist J → log A.prod + log I.prod ≤ t →
      ProductBound N (reflection c N - reflectedRef c N P) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ I)
    (hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * F d / M) ≤ Min.min (B k).1 (B k).2) :
    ∀ A : List ℕ, A.Sublist J → ∀ k, log I.prod ≤ (k:ℕ)*w →
      Fits (reflectedSample c N P key C) t w A k →
      Encloses (B k) (value (reflectedSample c N P key C) (M/0.2814) I A) := by
  intro A ha k hi hk
  have hA : A.Sublist (P ++ seven) := by
    rw [he]
    exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have hbd := (h.amplitude (key:=key) hL (hb A ha (by linarith)) hf he ha).trans
    (hp A.prod hpos k hi hk)
  exact ⟨(le_abs_self _).trans ((le_min_iff.mp hbd).1),
    (neg_le_abs _).trans ((le_min_iff.mp hbd).2)⟩

end ReflectInput
end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.ReflectInput.price
