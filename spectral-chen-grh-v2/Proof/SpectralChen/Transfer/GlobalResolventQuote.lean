import SpectralChen.Transfer.GlobalResolventRates
import SpectralChen.Clocks.GlobalLaneQuote

/-! A single integer quotation, read as a real spectral bound.
Both exponent sequences use 60 fractional bits. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real Lanes

structure Tables (K n fast slow : ℕ) : Prop where
  main : ∃ L r, K = 2*L ∧ ExpTable L n r fast
  aux : ∃ r, ExpTable K n r slow
  fast_max : ∀ k < n, lane fast k ≤ Lanes.E
  slow_max : ∀ k < n, lane slow k ≤ Lanes.E

abbrev Rule := List ℕ → ℕ → ℕ → Prop

def Major (K : ℕ) (price : Price) (pay : Rule) : Prop :=
  ∀ I A B, (∀ p ∈ I, 3 ≤ p) → pay I A B → ∀ k : ℕ, price I k ≤
    (A/(S:ℝ))*exp (-(k*(1/(K:ℝ)))) + (B/(S:ℝ))*exp (-(k*(1/(K:ℝ)))/2)

variable {n K k fast slow H A B m a b g₀ d : ℕ} {I : List ℕ} {G σ μ : ℝ}
    {price : Price} {pay : Rule}

theorem Tables.pos (h : Tables K n fast slow) : 0 < K := by
  obtain ⟨_,ht⟩ := h.aux
  exact ht.pos

theorem major_prime (K H : ℕ) :
    Major K (primePrice (1/K) H) (PrimePay H) := by
  intro I A B _ h k
  exact (mul_le_mul_of_nonneg_right (prime_factor h) (exp_pos _).le).trans
    (le_add_of_nonneg_right (by positivity))

theorem major_product (K H : ℕ) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ) (hσ : σ * (S:ℝ)^2 ≤ (a:ℝ)^2)
    (hd : 0 < d) (hg : g₀/(d:ℝ) ≤ G)
    (hb : 2*(S*prec)^2 ≤ (b*lower g₀ (2*d))^2) :
    Major K (productPrice (1/K) H σ G μ) (ProductPay H m a b) := by
  intro I A B ho hp k
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  obtain ⟨hn,hd',hv⟩ := ratio ho
  have hnn : 0 ≤ prefactor H μ I := by
    have hM := moment_nonneg (show 0 ≤ (H:ℝ) by positivity)
    unfold prefactor
    rw [hv]
    positivity
  have hx : √σ ≤ a/(S:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow]
    exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr hσ⟩
  have hA := (mul_le_mul_of_nonneg_left hx hnn).trans (product_factor ho hm hμ hp.1)
  have hB := (mul_le_mul_of_nonneg_left (gap_factor hd hg hb) hnn).trans
    (product_factor ho hm hμ hp.2)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hA (exp_pos _).le)
    (mul_le_mul_of_nonneg_right hB (exp_pos _).le))
  unfold productPrice debit prefactor
  rw [show -(G+ k*(1/(K:ℝ)))/2 = -G/2 + -(k*(1/(K:ℝ)))/2 by ring,exp_add]
  exact le_of_eq (by ring)

theorem rounded_ratio (a : ℕ) :
    (a:ℝ)/expUnit ≤ (↑((a+(expUnit-1))/expUnit:ℕ):ℝ) := by
  rw [div_le_iff₀ expUnit_pos]
  have h : a ≤ (a+(expUnit-1))/expUnit * expUnit := by
    have := Nat.mod_add_div (a+(expUnit-1)) expUnit
    have hh := Nat.mod_lt (a+(expUnit-1)) (show 0 < expUnit by decide)
    rw [Nat.mul_comm _ expUnit]
    omega
  exact_mod_cast h

theorem Major.quote_bound (h : Major K price pay) (ht : Tables K n fast slow)
    (ho : ∀ p ∈ I, 3 ≤ p) (hp : pay I A B)
    (ha : A < 2^98) (hb : B < 2^98) (hk : k < n) :
    price I k ≤ lane (quote n A B fast slow) k / (S:ℝ) := by
  have hs := scale_pos
  obtain ⟨L,r,hK,hf⟩ := ht.main
  obtain ⟨_,ht'⟩ := ht.aux
  have h₁ : exp (-(k*(1/(K:ℝ)))) ≤ lane fast k / (expUnit:ℝ) := by
    rw [hK,Nat.cast_mul,Nat.cast_ofNat,
      show -(k*(1/(2*(L:ℝ)))) = -(k*(1/(L:ℝ)))/2 by ring]
    exact hf.half hk
  have h₂ := ht'.half hk
  rw [lane_quote hk ha hb ht.fast_max ht.slow_max]
  apply (h I A B ho hp k).trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  apply le_trans _ (div_le_div_of_nonneg_right
    (rounded_ratio (A*lane fast k + B*lane slow k)) hs.le)
  push_cast
  exact le_of_eq (by ring)

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.Major.quote_bound
#print axioms SpectralChen.Resolvent.Finite.major_product
