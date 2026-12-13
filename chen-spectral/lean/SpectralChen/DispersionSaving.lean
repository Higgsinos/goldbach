import SpectralChen.DispersionProduct

/-!
# Power saving from the balanced conductor range
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real

theorem cross_root {M K N Z : ℝ}
    (hm : 0 ≤ M) (hk : 0 ≤ K) (hn : 0 ≤ N)
    (hp : M*K ≤ 2*N) (hM : Z^80*M ≤ 2*N) :
    Z^40*√M*(√M*√K) ≤ 2*N := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt hm, sq_sqrt hk,
    ← pow_mul, show 40*2=80 by rfl, sq (2*N)]
  exact mul_le_mul hM hp (by positivity) (by positivity)

theorem saving_numeric {M K N R Z : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K)
    (hn : 0 ≤ N) (hr : 0 < R) (hp : M*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*R^2 ≤ N) (hl : Z^40 ≤ 2*R) :
    Z^40*(√M+R)*(√K+R)*(√M*√K) ≤ 10*N*R := by
  have h₁ := cross_root hm hk hn hp hM
  have h₂ := cross_root hk hm hn ((mul_comm K M).le.trans hp) hK
  have h₃ : Z^40*R*(√M*√K) ≤ 2*N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hm, sq_sqrt hk,
      ← pow_mul, show 40*2=80 by rfl, sq (2*N)]
    exact mul_le_mul (hR.trans (by linarith)) hp (by positivity) (by positivity)
  have h₄ := mul_le_mul hl hp (by positivity) (by positivity)
  calc
    _ = Z^40*(M*K) + R*(Z^40*√M*(√M*√K) + Z^40*√K*(√K*√M) +
        Z^40*R*(√M*√K)) := by
      conv_rhs => lhs; rhs; rw [← sq_sqrt hm, ← sq_sqrt hk]
      ring
    _ ≤ 2*R*(2*N) + R*(2*N+2*N+2*N) := by gcongr
    _ = _ := by ring

theorem product_power {T : Finset ℕ+} {R l : ℕ} (hr : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ Z) (hb : ∀ j, ‖b j‖ ≤ 1)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K)
    {N : ℝ} (hn : 0 ≤ N) (hp : (M:ℝ)*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    (hlog : ((Nat.log 2 K:ℕ):ℝ)+2 ≤ Z) :
    blockCost T l (productWindow s a b x y) ≤
      (1/(l.totient:ℝ)) * (320*Z^2*N/Z^40) := by
  have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have h := saving_numeric (by positivity : 0 ≤ (M:ℝ)) (by positivity : 0 ≤ (K:ℝ))
    hn hr' hp hM hK hR hL
  refine (product_sieve hr hl hT s a b hm hk hs hz.le ha hb x y hxy).trans ?_
  unfold sieveConstant
  calc
    _ = 32*Z*(((Nat.log 2 K:ℕ):ℝ)+2) *
        (Z^40*(√(M:ℝ)+R)*(√(K:ℝ)+R)*(√(M:ℝ)*√(K:ℝ))) /
        (Z^40*R*l.totient) := by field_simp; ring
    _ ≤ 32*Z*Z*(10*N*R)/(Z^40*R*l.totient) := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hlog (by positivity)) h (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

end SpectralChen.LargeSieve