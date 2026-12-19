import SpectralChen.Reflection.GlobalOrderedBasis

/-! No scalar inversion hypotheses remain in the real product identity. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory Fourier.Signed
variable (c : Cell) {N : ℕ}

theorem polynomial : Decay (fun x => (c.W x:ℂ)) := by
  have h1 := basis_decay (show 1 ≤ 1 by decide)
  have h2 := (basis_decay (show 1 ≤ 2 by decide)).mul (1 / (c.b:ℂ))
  have h3 := (basis_decay (show 1 ≤ 3 by decide)).mul (1 / (2 * (c.b:ℂ)))
  have h4 := (basis_decay (show 1 ≤ 4 by decide)).mul (1 / (3 * (c.b:ℂ)))
  have h5 := (basis_decay (show 1 ≤ 5 by decide)).mul (1 / (4 * (c.b:ℂ)))
  convert ((((h1.sub h2).sub h3).sub h4).sub h5) using 1
  funext x
  by_cases hx : x ∈ Set.Ioc (0:ℝ) 1
  · simp only [W,w,ite_eq_left (show 0 ≤ x ∧ x ≤ 1 from ⟨hx.1.le,hx.2⟩),
      correction,basis,mode,Set.indicator_of_mem hx]
    push_cast
    ring
  have hw : w x = 0 := by
    unfold w
    split
    · rename_i h
      have he : x = 0 := le_antisymm (not_lt.mp (fun ht => hx ⟨ht,h.2⟩)) h.1
      rw [he,zero_mul]
    rfl
  simp [basis,mode,hx,W,hw]

theorem convergence (hn : 0 < N) : c.Convergence N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hd : Decay (c.scaled N) := by
    convert c.polynomial.scale (inv_pos.mpr hn') using 1
    funext x
    simp [scaled,div_eq_inv_mul]
  constructor
  · simpa [line] using hd.direct 0
  · unfold Complex.VerticalIntegrable
    exact hd.vertical

def spectralMass (N : ℕ) (D : ℝ) : ℝ :=
  (((c.b / 4:ℝ):ℂ) * ((1 / (2*π) : ℝ) • ∫ τ,
    (∑ d ∈ (P D).divisors, monomial ∅ 0 d * (c.rectangle N τ).original N d)
      * c.transform N τ)).re

theorem spectralMass_eq (hn : 0 < N) (D : ℝ) :
    c.spectralMass N D = c.L N (avoid N D) := by
  unfold spectralMass
  rw [← c.L_projected (c.convergence hn),Complex.ofReal_re]

theorem F1_spectrum (hn : 4 ≤ N) {ξ a : ℝ} (ha : 106 ≤ a)
    (ha' : a ≤ log N) (hl : log N ≤ c.b) (hb : c.b ≤ 4600)
    (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5) :
    tripleWeight .first N c.z c.y ≤
      (1/10^9) * B .first N c.z + c.spectralMass N (exp ξ) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := (div_le_iff₀ (B_pos hn .first c.z)).mp
    (c.F1_finite hn ha ha' hl hb hz hZ hx (show (0:ℝ) < 1 by norm_num))
  rw [c.spectralMass_eq (by omega)]
  refine h.trans_eq ?_
  rw [add_mul,one_mul,μ,B]
  congr 1
  have := V_pos N c.z
  field_simp

end SpectralChen.Intervals.Rows.Ordered.Cell
