import Linnik.Bridge
import Linnik.Checkpoints
import Linnik.DirichletGRH
import Linnik.Enclosures
import Linnik.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From coefficient estimates to the three all-range statements

`SlabEnclosure` states the analytic connection from a bound to the
numerical tables. The kernel checks table lookup, the finite/tail cover,
the margin, the signed cutoff, and composition with the binary bridge.
-/

namespace Linnik

open Checkpoints MeasureTheory

noncomputable section

def firstN : Family → ℕ
  | .secondMoment18 => 2 ^ 79
  | .direct17 => bridgeEnd 17 + 1
  | .direct12 => bridgeEnd 12 + 1

theorem firstN_pos (family : Family) : 0 < firstN family := by
  cases family <;> decide

def rowValue (row : Row) : ℝ := (row.budgetMillionths : ℝ) / 1000000

def InSlab (family : Family) (row : Row) (N : ℕ) : Prop :=
  boundary family row.slab ≤ scaleNumerator family * N ∧
  scaleNumerator family * N < boundary family (row.slab + 1)

/-- The bounds on a real expression from the analytic and numerical enclosures. -/
structure SlabEnclosure (family : Family) (cost : ℕ → ℝ) : Prop where
  finite : ∀ row ∈ finiteRows family, ∀ N, firstN family ≤ N → Even N →
    InSlab family row N → cost N ≤ rowValue row
  tail : ∀ N, firstN family ≤ N → Even N →
    boundary family (tailRow family).slab ≤ scaleNumerator family * N →
    cost N ≤ rowValue (tailRow family)

def cellValue (family : Family) (row : Row) (index : ℕ) : ℝ :=
  (cellMillionths family row index : ℝ) / 1000000

def tailIndex (family : Family) (N : ℕ) : ℕ :=
  ((scaleNumerator family * N) / scaleDenominator family).log2 - tailStart

/-- Inputs to the grid argument: pointwise analytic estimates in the
profile form, endpoint certificates from interval arithmetic, and a
tail majorant compared with its anchor. The slab bounds are deduced below. -/
structure CellEnclosure (family : Family) (cost : ℕ → ℝ) where
  profile : Row → ℕ → CellProfile
  pointwise : ∀ row ∈ finiteRows family, ∀ j < cellCount family row.slab, ∀ N,
    Even N → cellLower family (firstN family) row.slab j ≤ N →
    N < cellLower family (firstN family) row.slab (j + 1) → cost N ≤ (profile row j).atN N
  endpoint : ∀ row ∈ finiteRows family, ∀ j < cellCount family row.slab,
    (profile row j).endpoints (cellLower family (firstN family) row.slab j)
        (cellLower family (firstN family) row.slab (j + 1)) ≤ cellValue family row j
  tailMajorant : ℕ → ℝ
  tail_bound : ∀ N, firstN family ≤ N → Even N →
    boundary family (tailRow family).slab ≤ scaleNumerator family * N →
    cost N ≤ tailMajorant (tailIndex family N)
  tail_step : ∀ j, tailMajorant (j + 1) ≤ tailMajorant j
  tail_anchor : tailMajorant 0 ≤ rowValue (tailRow family)

theorem CellEnclosure.toSlab {family : Family} {cost : ℕ → ℝ}
    (input : CellEnclosure family cost) : SlabEnclosure family cost := by
  constructor
  · intro row hr N hN he hslab
    obtain ⟨j, hj, hlo, hhi⟩ := cell_cover family hN hslab.1 hslab.2
    have hp : 1 ≤ cellLower family (firstN family) row.slab j :=
      (firstN_pos family).trans_le (le_max_left _ _)
    have hEndpoints := (input.profile row j).atN_le_endpoints
      (show (1 : ℝ) ≤ (cellLower family (firstN family) row.slab j : ℝ) by exact_mod_cast hp)
      (show (cellLower family (firstN family) row.slab j : ℝ) ≤ N by exact_mod_cast hlo)
      (show (N : ℝ) ≤ cellLower family (firstN family) row.slab (j + 1) by exact_mod_cast hhi.le)
    have hTable : cellValue family row j ≤ rowValue row :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (cell_millionths_le family hr hj)) (by norm_num)
    exact (input.pointwise row hr j hj N he hlo hhi).trans
      (hEndpoints.trans ((input.endpoint row hr j hj).trans hTable))
  · intro N hN he hlarge
    have anchor (j : ℕ) : input.tailMajorant j ≤ input.tailMajorant 0 := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact (input.tail_step j).trans ih
    exact (input.tail_bound N hN he hlarge).trans
      ((anchor (tailIndex family N)).trans input.tail_anchor)

theorem rowValue_le {a b : Row} (h : a.budgetMillionths ≤ b.budgetMillionths) :
    rowValue a ≤ rowValue b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem peak_value_lt_one (family : Family) : rowValue (peakRow family) < 1 := by
  unfold rowValue
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000000), one_mul]
  have h : (peakRow family).budgetMillionths < 1000000 := peak_lt_one family
  exact_mod_cast h

theorem enclosed_cost (family : Family) (cost : ℕ → ℝ)
    (h : SlabEnclosure family cost) {N : ℕ} (hN : firstN family ≤ N)
    (he : Even N) : cost N ≤ rowValue (peakRow family) := by
  have head : boundary family (firstSlab family) ≤ scaleNumerator family * firstN family := by
    cases family <;> decide
  have hStart := head.trans (Nat.mul_le_mul_left (scaleNumerator family) hN)
  rcases interval_cover family N hStart with ⟨row, hrow, hl, hu, _⟩ | ⟨ht, _⟩
  · exact (h.finite row hrow N hN he ⟨hl, hu⟩).trans
      (rowValue_le (finite_row_le_peak family row hrow))
  · exact (h.tail N hN he ht).trans (rowValue_le (tail_row_le_peak family))

structure MomentCosts where
  major18 : ℝ
  pair : ℝ
  major2 : ℝ
  h : ℝ
  exception : ℝ

def MomentCosts.highMomentUpper (a : MomentCosts) : ℝ :=
  a.major18 + a.h * (a.pair - a.major2) + a.exception

def MomentCosts.budget (a : MomentCosts) (eps : ℝ) : ℝ :=
  a.highMomentUpper + 4 * eps - 1

/-- The integral bounds on a minor region, with the quadratic subtraction and
positive-part correction both expressed in the prime-weighted measure. -/
structure MinorBounds (N : ℕ) (major : Set ℝ) (z : ℝ → ℂ) (f : ℝ → ℝ)
    (h pair major2 exception : ℝ) : Prop where
  major_meas : MeasurableSet major
  f_integrable : IntegrableOn f majorᶜ (primeMeasure N)
  quadratic_integrable : Integrable (fun a => ‖z a‖ ^ 2) (primeMeasure N)
  h_nonneg : 0 ≤ h
  pair_upper : (∫ a, ‖z a‖ ^ 2 ∂primeMeasure N) ≤ pair
  major_lower : major2 ≤ ∫ a in major, ‖z a‖ ^ 2 ∂primeMeasure N
  exception_upper : (∫ a in majorᶜ, max (f a - h * ‖z a‖ ^ 2) 0 ∂primeMeasure N) ≤ exception

theorem MinorBounds.integral_bound {N : ℕ} {major : Set ℝ} {z : ℝ → ℂ} {f : ℝ → ℝ}
    {h pair major2 exception : ℝ}
    (A : MinorBounds N major z f h pair major2 exception) :
    (∫ a in majorᶜ, f a ∂primeMeasure N) ≤ minorCost h pair major2 exception :=
  minor_integral_le A.major_meas A.f_integrable A.quadratic_integrable A.h_nonneg
    A.pair_upper A.major_lower A.exception_upper

/-- Arc and sieve inequalities for the actual weighted eighteenth moment. -/
structure Moment18Input where
  costs : ℕ → MomentCosts
  major : ℕ → Set ℝ
  moment_integrable : ∀ N, firstN .secondMoment18 ≤ N → Even N →
    Integrable (fun a => ‖dyadicAverage N a‖ ^ 18) (primeMeasure N)
  major_upper : ∀ N, firstN .secondMoment18 ≤ N → Even N →
    (∫ a in major N, ‖dyadicAverage N a‖ ^ 18 ∂primeMeasure N) ≤ (costs N).major18
  minor_data : ∀ N, firstN .secondMoment18 ≤ N → Even N →
    MinorBounds N (major N) (dyadicAverage N) (fun a => ‖dyadicAverage N a‖ ^ 18)
      (costs N).h (costs N).pair (costs N).major2 (costs N).exception
  enclosure : CellEnclosure .secondMoment18
    (fun N => (costs N).budget (firstMomentLoss N))

theorem Moment18Input.circle (A : Moment18Input) (N : ℕ) (hN : firstN .secondMoment18 ≤ N)
    (he : Even N) : weightedMoment9 N ≤ (A.costs N).highMomentUpper := by
  have M := A.minor_data N hN he
  simpa only [weightedMoment9, MomentCosts.highMomentUpper, minorCost, add_assoc] using
    normalizedM9_major_minor periodMeasure (primeSum N) (dyadicAverage N) (energy N)
      M.major_meas M.h_nonneg (A.moment_integrable N hN he) M.quadratic_integrable
      (A.major_upper N hN he) M.pair_upper M.major_lower M.exception_upper

theorem moment9_gap (A : Moment18Input) {N : ℕ}
    (hN : firstN .secondMoment18 ≤ N) (he : Even N) :
    weightedMoment9 N ≤ 2 * (1 - firstMomentLoss N) ^ 2 - 241267 / 1000000 := by
  have hm := A.circle N hN he
  have hb := enclosed_cost .secondMoment18 _ A.enclosure.toSlab hN he
  change (A.costs N).highMomentUpper + 4 * firstMomentLoss N - 1 ≤
    rowValue (peakRow .secondMoment18) at hb
  norm_num [rowValue, peakRow, peak18] at hb
  nlinarith [sq_nonneg (firstMomentLoss N)]

/-- The reflection inequality from the eighteen-power reduction, in contrapositive form. -/
def Reflection18 : Prop :=
  ∀ N, bridgeEnd 18 < N → Even N → ¬ ExactRepresentation 18 N →
    2 * (1 - firstMomentLoss N) ^ 2 ≤ weightedMoment9 N

theorem above_bridge18 (A : Moment18Input) (reflect : Reflection18) {N : ℕ}
    (hN : bridgeEnd 18 < N) (he : Even N) : ExactRepresentation 18 N := by
  have hb : firstN .secondMoment18 ≤ bridgeEnd 18 := by decide
  have hg := moment9_gap A (hb.trans hN.le) he
  by_contra noRep
  have := reflect N hN he noRep
  linarith

/-- One term from the finite Fourier expansion at the integer `N`. -/
structure FourierTerm (r N : ℕ) where
  p : ℕ
  q : ℕ
  primeP : p.Prime
  primeQ : q.Prime
  powers : List ℕ
  length_le : powers.length ≤ r
  positive : ∀ j ∈ powers, 1 ≤ j
  adds_up : N = p + q + powerSum powers
  value : ℝ

theorem FourierTerm.small_of_no_rep {r N : ℕ} (t : FourierTerm r N)
    (noRep : ¬ ExactRepresentation r N) : powerSum t.powers < 2 * r := by
  by_contra h
  have hs := Nat.le_of_not_gt h
  obtain ⟨ts, hlen, hpos, hval⟩ := power_splitting r t.powers t.positive t.length_le hs
  exact noRep ⟨t.p, t.q, t.primeP, t.primeQ, ts, hlen, hpos, by rw [hval]; exact t.adds_up⟩

def signedTotal {r N : ℕ} (terms : List (FourierTerm r N)) : ℝ :=
  (terms.map FourierTerm.value).sum

def smallTotal {r N : ℕ} (terms : List (FourierTerm r N)) : ℝ :=
  ((terms.filter fun t => decide (powerSum t.powers < 2 * r)).map fun t => |t.value|).sum

theorem cutoff_bounds_signed_total {r N : ℕ} (terms : List (FourierTerm r N))
    (noRep : ¬ ExactRepresentation r N) : signedTotal terms ≤ smallTotal terms := by
  have keep : (terms.filter fun t => decide (powerSum t.powers < 2 * r)) = terms :=
    List.filter_eq_self.mpr fun t _ => decide_eq_true (t.small_of_no_rep noRep)
  unfold signedTotal smallTotal
  rw [keep]
  clear keep noRep
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (le_abs_self t.value) ih

structure DirectCosts where
  principalLoss : ℝ
  otherMajor : ℝ
  h : ℝ
  pair : ℝ
  major2 : ℝ
  exceptional : ℝ
  unsplittable : ℝ

def DirectCosts.minor (c : DirectCosts) : ℝ :=
  minorCost c.h c.pair c.major2 c.exceptional

def DirectCosts.total (c : DirectCosts) : ℝ :=
  c.principalLoss + c.otherMajor + c.minor + c.unsplittable

/--
Analytic inputs for the real part of a direct coefficient. The splitting
and signed cutoff are conclusions, not fields of this structure.
-/
structure DirectInput (r : ℕ) (family : Family) (target : ℕ → ℝ) where
  terms : (N : ℕ) → List (FourierTerm r N)
  costs : ℕ → DirectCosts
  model : ℕ → ℝ → ℂ
  z : ℕ → ℝ → ℂ
  major : ℕ → Set ℝ
  principal : ℕ → ℝ
  majorRest : ℕ → ℝ
  target_model : ∀ N, firstN family ≤ N → Even N → target N = coefficient N (model N)
  fourier : ∀ N, firstN family ≤ N → Even N → target N = signedTotal (terms N)
  prime_meas : ∀ N, firstN family ≤ N → Even N → Measurable (primeSum N)
  coefficient_integrable : ∀ N, firstN family ≤ N → Even N →
    Integrable (coefficientDensity N (model N)) periodMeasure
  major_split : ∀ N, firstN family ≤ N → Even N →
    coefficientOn N (model N) (major N) = principal N + majorRest N
  minor_data : ∀ N, firstN family ≤ N → Even N →
    MinorBounds N (major N) (z N) (fun a => ‖model N a‖)
      (costs N).h (costs N).pair (costs N).major2 (costs N).exceptional
  principalBound : ∀ N, firstN family ≤ N → Even N →
    1 - (costs N).principalLoss ≤ principal N
  majorBound : ∀ N, firstN family ≤ N → Even N → |majorRest N| ≤ (costs N).otherMajor
  exceptionBound : ∀ N, firstN family ≤ N → Even N →
    smallTotal (terms N) ≤ (costs N).unsplittable
  enclosure : CellEnclosure family fun N => (costs N).total

theorem direct_above_range {r : ℕ} {family : Family} {target : ℕ → ℝ}
    (A : DirectInput r family target) {N : ℕ} (hN : firstN family ≤ N) (he : Even N) :
    ExactRepresentation r N := by
  by_contra noRep
  have hcut := cutoff_bounds_signed_total (A.terms N) noRep
  have hFourier := A.fourier N hN he
  have M := A.minor_data N hN he
  have hSplit :
      target N = A.principal N + A.majorRest N + coefficientOn N (A.model N) (A.major N)ᶜ := by
    rw [A.target_model N hN he, coefficient_split_compl M.major_meas
      (A.coefficient_integrable N hN he), A.major_split N hN he]
  have hPrincipal := A.principalBound N hN he
  have hMajor := (neg_le_abs (A.majorRest N)).trans (A.majorBound N hN he)
  have hPos : 0 < N := Nat.lt_of_lt_of_le (firstN_pos family) hN
  have hMinorBound :
      |coefficientOn N (A.model N) (A.major N)ᶜ| ≤ (A.costs N).minor :=
    (normalizedCoefficientOn_abs_le periodMeasure (primeSum N) (A.model N)
      (phaseAt N) (energy_pos hPos) (A.prime_meas N hN he) M.major_meas.compl
      (fun a => fourierPhase_norm _)).trans M.integral_bound
  have hMinor := (neg_le_abs _).trans hMinorBound
  have hException := A.exceptionBound N hN he
  have hBudget := (enclosed_cost family _ A.enclosure.toSlab hN he).trans_lt
    (peak_value_lt_one family)
  unfold DirectCosts.total at hBudget
  linarith

theorem assemble_exact {r : ℕ} (base : EmpiricalGoldbachBase) (hr : r ≤ 61)
    (high : ∀ N, bridgeEnd r < N → Even N → ExactRepresentation r N) :
    ∀ N, 2 * r + 4 ≤ N → Even N → ExactRepresentation r N := by
  intro N hN he
  by_cases hBridge : N ≤ bridgeEnd r
  · exact binary_bridge base hr hN he hBridge
  · exact high N (Nat.lt_of_not_ge hBridge) he

theorem assemble_at_most {r : ℕ} (base : EmpiricalGoldbachBase)
    (hr : r ≤ 61) (high : ∀ N, bridgeEnd r < N → Even N → ExactRepresentation r N) :
    ∀ N, 4 ≤ N → Even N → BoundedRepresentation r N := by
  intro N h4 he
  by_cases hN : 2 * r + 4 ≤ N
  · exact exact_implies_bounded (assemble_exact base hr high N hN he)
  · have h61 : 126 ≤ baseBound := by decide
    exact bounded_of_binary base h4 (by omega) he

theorem all_even_exact18 (grh : DirichletGRH) (base : EmpiricalGoldbachBase)
    (enclosures : DirichletGRH → Moment18Input) (reflect : Reflection18) :
    ∀ N, 40 ≤ N → Even N → ExactRepresentation 18 N :=
  assemble_exact base (by decide) fun _ hN he => above_bridge18 (enclosures grh) reflect hN he

theorem all_even_exact17 (grh : DirichletGRH) (base : EmpiricalGoldbachBase)
    (enclosures : DirichletGRH → DirectInput 17 .direct17 coefficient17) :
    ∀ N, 38 ≤ N → Even N → ExactRepresentation 17 N :=
  assemble_exact base (by decide) fun _ hN he =>
    direct_above_range (enclosures grh) (Nat.succ_le_of_lt hN) he

theorem all_even_exact12 (grh : DirichletGRH) (base : EmpiricalGoldbachBase)
    (choice : ℕ → Fin 3)
    (enclosures : DirichletGRH → DirectInput 12 .direct12
      (fun N => coefficient12 N (8 + (choice N).val))) :
    ∀ N, 28 ≤ N → Even N → ExactRepresentation 12 N :=
  assemble_exact base (by decide) fun _ hN he =>
    direct_above_range (enclosures grh) (Nat.succ_le_of_lt hN) he

theorem all_even_at_most12 (grh : DirichletGRH) (base : EmpiricalGoldbachBase)
    (choice : ℕ → Fin 3)
    (enclosures : DirichletGRH → DirectInput 12 .direct12
      (fun N => coefficient12 N (8 + (choice N).val))) :
    ∀ N, 4 ≤ N → Even N → BoundedRepresentation 12 N :=
  assemble_at_most base (by decide) fun _ hN he =>
    direct_above_range (enclosures grh) (Nat.succ_le_of_lt hN) he

end

end Linnik
