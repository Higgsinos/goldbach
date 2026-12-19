import SpectralChen.Samples.GlobalProductAmplitude

/-! Modulus-independent prices on the prime samples. -/
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.SignedStep

def MonomialBound (N : ℕ) (Δ : Average) (K : List ℕ) (ε : ℝ) : Prop :=
  ∀ J : List ℕ, J.Nodup → J ⊆ K → (∀ p ∈ J, ¬p ∣ N) → |Δ (bits N J)| ≤ ε

namespace MonomialBound
variable {N : ℕ} {Δ : Average} {K A : List ℕ} {ε : ℝ}

theorem seven_bound (h : MonomialBound N Δ K ε) (hε : 0 ≤ ε)
    (D : Sample) (hL : 4600 ≤ D.L) (hp : ∀ p ∈ A, 3 ≤ p)
    (hd : (A ++ seven).Nodup) (hs : A ++ seven ⊆ K) :
    |Δ (fun ω => prefixMask N seven ω * packet (hit N) g D.lam 1 A ω)| ≤
      128 * 1.001 * ε := by
  have hF : ModulusCost (fun _ => ε) :=
    ⟨fun _ => hε,fun _ _ _ => le_rfl,fun _ _ hp =>
      mul_le_of_le_one_left hε (g_pos hp).2.le⟩
  exact ProductBound.seven_bound (F:=fun _ => ε) h hF D hL hp hd hs

#print axioms seven_bound
end MonomialBound
end SpectralChen.Resolvent
