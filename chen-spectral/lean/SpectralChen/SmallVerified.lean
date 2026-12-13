import SpectralChen.SmallTransfer
import SpectralChen.CharacterLogRange

/-!
# The unconditional small-conductor input

The proved conductor estimate is stronger than the version allowing
one exceptional character. The unused slot has level N+1.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Filter
open scoped Classical

theorem character_estimate : AbscissaBound := by
  intro A B hA hB
  obtain ⟨M,hM,x₀,h₀,h⟩ := OAI.LargePrimeGaps.siegelWalfisz A B hA hB
  refine ⟨M,hM,x₀,h₀,?_⟩
  intro x hx d hd hq χ hχ hne
  have hh := h x hx d hd hq χ hχ
  simpa only [OAI.LargePrimeGaps.primeCharacterError,
    OAI.LargePrimeGaps.primeCharacterPrefix,ite_eq_right hne,sub_zero,mul_comm] using hh

theorem small_verified : SmallInput :=
  small_of_log (log_input character_estimate)

end SpectralChen.Boxes
