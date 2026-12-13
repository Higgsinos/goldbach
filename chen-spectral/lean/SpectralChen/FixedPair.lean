import SpectralChen.FixedSubpower

/-!
# A separated divisor and interval on one conductor

On replacing the interval endpoint by the endpoint at a fixed divisor,
the character transform factors. The same primitive character appears
in the polynomial and interval factors. Cauchy--Schwarz is therefore
applied at this one modulus.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Filter Real

def separatedTerm (s : Finset ℕ) (a : ℕ → ℂ) (N m n : ℕ)
    {r : ℕ} (χ : DirichletCharacter ℂ r) :=
  twisted s a χ * ∑ i ∈ Ioc m n with i.Coprime N, χ i

theorem separated_cauchy {r : ℕ} [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    (N m n : ℕ) :
    (∑ χ ∈ primitiveChars r, ‖separatedTerm s a N m n χ‖^2)^2 ≤
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) *
      ∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4 := by
  have h := sum_mul_sq_le_sq_mul_sq (primitiveChars r) (fun χ => ‖twisted s a χ‖^2)
    (fun χ => ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^2)
  simpa only [separatedTerm, norm_mul, mul_pow, ← pow_mul] using h

theorem paired_scale {N D X r : ℝ} (hN : 0 < N) (hD : 0 < D) (hX : 0 < X)
    (hr : 0 < r) (hD₂ : D^2 ≤ N) (hrN : r ≤ N) (hDX : D*X ≤ 2*N)
    {δ ε : ℝ} (hδ : r ≤ N^(1-δ)) :
    ((r+D^2)*D^2*N^(ε/2)) * (320*r*X^2*N^(ε/2)) ≤ 2560*N^(4-δ+ε) := by
  calc
    _ = 320*(r+D^2)*r*(D*X)^2*(N^(ε/2)*N^(ε/2)) := by ring
    _ ≤ 320*(2*N)*N^(1-δ)*(2*N)^2*(N^(ε/2)*N^(ε/2)) := by
      have : r+D^2 ≤ 2*N := by linarith
      gcongr
    _ = 2560*(N^3*N^(1-δ)*(N^(ε/2)*N^(ε/2))) := by ring
    _ = _ := by
      rw [← rpow_natCast _ 3, ← rpow_add hN, ← rpow_add hN, ← rpow_add hN]
      congr 2
      push_cast
      ring

/-- Fourth power of the second norm on a separated subinterval.
The product condition permits a factor two at dyadic endpoints. -/
theorem separated_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (δ : ℝ) (r : ℕ) [NeZero r] (D X m n : ℕ)
      (s : Finset ℕ) (a : ℕ → ℂ), 1 < r → r ≤ N → (r:ℝ) ≤ (N:ℝ)^(1-δ) →
      1 ≤ D → D^2 ≤ N → 0 < X → D*X ≤ 2*N → m ≤ n → n ≤ X →
      s ⊆ Icc 1 D → (∀ i ∈ s, ‖a i‖ ≤ (N:ℝ)^(ε/16)) →
      (∑ χ ∈ primitiveChars r, ‖separatedTerm s a N m n χ‖^2)^2 ≤
        2560*(N:ℝ)^(4-δ+ε) := by
  filter_upwards [fourpoly_subpower (show 0 < ε/2 by positivity),
    fourint_subpower (show 0 < ε/2 by positivity), eventually_ge_atTop 1] with N hp hi hN
  intro δ r _ D X m n s a hr hrN hδ hD hD₂ hX hDX hmn hn hs ha
  have hDN : D ≤ 2*N := by nlinarith
  rw [show ε/16 = (ε/2)/8 by ring] at ha
  have h₁ := hp r D s a hD hDN hs ha
  have h₂ := hi r hr hrN m n X hmn hn hX
  refine (separated_cauchy s a N m n).trans ((mul_le_mul h₁ h₂
    (by positivity) (by positivity)).trans ?_)
  exact paired_scale (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hD₂) (by exact_mod_cast hrN) (by exact_mod_cast hDX) hδ

end SpectralChen.LargeSieve