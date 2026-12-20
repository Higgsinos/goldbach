import Lean.Replay
import Lean.Util.FoldConsts

/-!
# Replay the constants used by the Chen count in an empty environment

Run from the repository root with the same Lean toolchain as the proof.

    lake env python -B scripts/replay.py --kernel

For the dependency and axiom check alone, use --scan in place of --kernel.

The input environment supplies declaration data only. Its extensions
are disabled. Lean's kernel checks every used declaration, starting
from an empty environment. The comparison includes the recursors and
constructors reconstructed by the kernel.
-/
open Lean

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def origin (env : Environment) (n : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
  return env.header.moduleNames[idx.toNat]!

def collect (env : Environment) (roots : List Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules : Std.HashSet Name := {}
  let mut axioms : List Name := []
  let mut thms := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if decls.contains n then continue
    let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"cannot replay unsafe or partial constant {n}"
    modules := modules.insert (← origin env n)
    decls := decls.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !decls.contains dep then todo := dep :: todo
    match ci with
    | .axiomInfo _ => axioms := n :: axioms
    | .thmInfo _ => thms := thms + 1
    | .inductInfo v => todo := v.all ++ todo
    | .recInfo v =>
      for rule in v.rules do
        todo := rule.ctor :: todo
        for dep in rule.rhs.getUsedConstantsAsSet do
          if !decls.contains dep then todo := dep :: todo
    | .quotInfo _ => todo := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] ++ todo
    | _ => pure ()
  IO.println s!"Dependency union: {decls.size} declarations, {thms} theorems, {modules.size} modules"
  IO.println s!"Axioms: {axioms}"
  for n in axioms do
    unless allowedAxioms.contains n do throw <| IO.userError s!"forbidden axiom {n}"
  return decls

/-- Search only bodies of theorems and definitions. A reference in the
statement of a theorem is not an edge on its own. Each parent is the
first constant that led to the current vertex. -/
def proofParents (env : Environment) (root : Name) :
    IO (Std.HashMap Name Name) := do
  let mut parents : Std.HashMap Name Name := {}
  let mut nodes := #[root]
  let mut i := 0
  parents := parents.insert root root
  let kenv := env.toKernelEnv
  while i < nodes.size do
    let n := nodes[i]!
    i := i + 1
    let some ci := kenv.find? n | throw (IO.userError s!"unknown constant: {n}")
    let body? := match ci with
      | .thmInfo t => some t.value
      | .defnInfo t => some t.value
      | .opaqueInfo t => some t.value
      | _ => none
    if let some body := body? then
      for d in body.getUsedConstantsAsSet do
        unless parents.contains d do
          parents := parents.insert d n
          nodes := nodes.push d
  return parents

def proofPath (parents : Std.HashMap Name Name) (target : Name) : IO (List Name) := do
  let mut x := target
  let mut out := []
  repeat
    out := x :: out
    let some p := parents[x]? | throw (IO.userError s!"missing body dependency: {x}")
    if x == p then break
    x := p
  return out

def checkPaths (env : Environment) (root : Name) (targets : List Name) : IO Unit := do
  let parents ← proofParents env root
  IO.println s!"Body graph of {root}: {parents.size} vertices"
  for target in targets do
    let route ← proofPath parents target
    IO.println ("Proof terms: " ++ String.intercalate " -> " (route.map toString))

def verify (decls : Std.HashMap Name ConstantInfo) : IO Unit := do
  -- One quotient declaration generates all four primitives.
  let input := [`Quot.mk, `Quot.lift, `Quot.ind].foldl (init := decls) (·.erase ·)
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay input
  for (n, ci) in decls do
    let some ci' := checked.find? n | throw <| IO.userError s!"not replayed: {n}"
    if ci != ci' then throw <| IO.userError s!"kernel output mismatch for {n}"

def auditRoots : List (Name × Name) :=
  [(`Second.all_even_positive, `Second.AllEvenGRH),
   (`Second.all_even_represents, `Second.AllEvenGRH),
   (`Second.all_even_omega, `Second.Statement),
   (`Second.all_even_chen, `Second.Statement),
   (`Second.Rows.ModeRow.two_high_factors, `Second.Operators.TwoFactors),
   (`Second.Rows.ModeRow.one_middle_factor, `Second.Operators.TwoFactors),
   (`Second.Frames.ModulusAudit.exact_modulus_bound, `Second.Frames.ModulusAudit),
   (`Second.Frames.ModulusAudit.tail_modulus_bound, `Second.Frames.ModulusAudit),
   (`Second.Frames.ModulusAudit.fixed105_bound, `Second.Frames.ModulusAudit),
   (`Second.Frames.ModulusAudit.short_modulus_bound, `Second.Frames.ModulusAudit),
   (`Second.Frames.ModulusAudit.low_modulus_bound, `Second.Frames.ModulusAudit),
   (`Second.Operators.highSample_value_eq, `Second.Operators.Realization),
   (`Second.Operators.residueSample_value_eq, `Second.Operators.Realization),
   (`Second.Operators.delta_pencil_posDef_of_pair, `Second.Operators.Positive),
   (`Second.Operators.epsilon_pencil_posDef, `Second.Operators.Positive),
   (`Second.Early.LowAblation.cell_margin_sign_change_with_packet, `Second.Early.LowAblation),
   (`Second.Early.LowAblation.higher_absolute_price_fails, `Second.Early.LowAblation),
   (`Second.Early.LowAblation.signed_margin_read, `Second.Early.LowAblationBudget),
   (`Second.Early.LowAblation.lower_margin_read, `Second.Early.LowAblationBudget),
   (`Second.Early.LowAblation.cell_margin_sign_change, `Second.Early.LowAblation),
   (`Second.Flow.Compact.ResponseTest.contraction_changes_sign, `Second.Sensitivity)]

def spectralTargets : List Name :=
  [`Second.binary_small_positive,
   `Second.Early.low_true_mass_le_gram,
   `Second.Early.tensorCancellation105,
   `Second.Early.lowLocalSpectrum,
   `Second.Early.checked02,
   `Second.Early.checked03,
   `Second.Early.checked45,
   `Second.Early.late03_reflected_fee,
   `Second.Early.ShortBesselRows.checked,
   `Second.Frames.short_reflected_read,
   `Second.Frames.forty_reflected_fee,
   `Second.Frames.forty_exact_lookup,
   `Second.Frames.bessel_diagonal,
   `Second.Frames.joint_gram_expansion,
   `Second.Frames.ExactMiddleRow.exact_reflected_row,
   `Second.Frames.ExactMiddleRow.allLowRows_checked,
   `Second.Frames.ExactMiddleRow.allMidRows_checked,
   `Second.Frames.ExactMiddleRow.good_of_modes,
   `Second.Frames.ExactMiddleRow.four_append,
   `Second.Frames.MiddlePrefixHigh.read_allHigh,
   `Second.Frames.QuotientBlock.price_read,
   `Second.Frames.MiddleSourceRow.longRows_valid,
   `Second.Frames.TailMiddleRow.allTailRows_checked,
   `Second.Frames.TailMiddleRow.reflected_row,
   `Second.Frames.middle_exact_lookup,
   `Second.Frames.mid_reflected_fee,
   `Second.Rows.Cell.comparison,
   `Second.Rows.Cell.short_positive_count,
   `Second.Flow.Compact.compact_high_positive,
   `Second.Flow.Compact.compact_mid_positive_of_reflection,
   `Second.Flow.Compact.cell_prices,
   `Second.Flow.Compact.Data09.verified,
   `Second.Flow.infinite_positive,
   `Second.Frames.halfF_row_bound,
   `Second.Frames.halfG_row_bound,
   `Second.Operators.inverse_formula,
   `Second.Operators.star_cube,
   `Second.Operators.star_trace_sq,
   `Second.Operators.relative_formula,
   `Second.Operators.readC_eq,
   `Second.Operators.readB_eq,
   `Second.Rows.ModeRow.EC_eval,
   `Second.Rows.ModeRow.EB_eval,
   `Second.Rows.row_price,
   `Second.Rows.ModeRow.positive_illegal,
   `Second.Frames.CompactPrincipal.NumericRow.reflected_F3,
   `Second.Frames.AsymFrame.joint_gram_expansion,
   `Second.Frames.hilbertSchmidt_gram,
   `Second.Frequencies.three_measurement,
   `Second.Frequencies.mellin_discrepancy,
   `Second.Frequencies.cumulative_mellin,
   `Second.Flow.actual_star_modulus,
   `Second.Flow.transition_eig,
   `Second.Early.atom_spectral_bound,
   `Second.Early.lowSpectral_mass_bound,
   `Second.Early.low_inner,
   `Second.Early.low_integral,
   `Second.Flow.Compact.Data02.segment014,
   `Second.Flow.Compact.Data02.verified,
   `Second.Flow.actual_compact_box,
   `Second.Flow.actual_infinite_box,
   `Second.Flow.infinite_cell_positive,
   `Second.Frames.complete_group_price,
   `Second.Frames.coprimeH_lower,
   `Second.Frames.half_modulus_bound,
   `Second.Frequencies.activeSignal_cap,
   `Second.Frequencies.highMode,
   `Second.Rows.ActualDensity.high_band_price,
   `Second.Rows.Cell.diagonal_restore,
   `Second.Rows.Cell.lower_observed,
   `Second.Rows.Cell.pair_restore_lower,
   `Second.Rows.HighRows.actual_high_pair,
   `Second.Rows.ModeRow.lower_value,
   `Second.Rows.residueMode,
   `Second.Rows.true_star_error,
   `Second.Rows.zeroMode,
   `SignedReflection.FiniteBits.below14,
   `SignedReflection.FiniteBits.single,
   `SignedReflection.Targets.GRH.primitive,
   `SignedReflection.Targets.GRH.quadratic,
   `SignedReflection.Targets.induced_star,
   `SpectralChen.Intervals.Rows.Ordered.Cell.weak_survival,
   `SpectralChen.Intervals.Rows.Ordered.Moment.T8,
   `SpectralChen.Intervals.Fourier.mellin,
   `Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCircleMajorant.dir_zero_count_all,
   `Second.Flow.observable_damped]

private def kindName : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def bodyExpr : ConstantInfo → Option Expr
  | .thmInfo t => some t.value
  | .defnInfo t => some t.value
  | .opaqueInfo t => some t.value
  | _ => none

private def cleanField (n : Name) : String :=
  ((n.toString.replace "\t" "\\t").replace "\r" "\\r").replace "\n" "\\n"

private def edgeIds (ix : Std.HashMap Name Nat) (ns : List Name) : IO String := do
  let mut out := #[]
  for d in ns do
    let some k := ix[d]? | throw <| IO.userError s!"missing dependency {d}"
    out := out.push k
  return String.intercalate "," ((out.qsort (· < ·)).toList.map toString)

/-- A separate traversal with the public disjunction as its sole root.
The last two columns distinguish kernel prerequisites from constants
referenced by an actual proof or definition body. -/
def mainTable (env : Environment) (root : Name) (path : System.FilePath) : IO Unit := do
  IO.println s!"Single-root audit: {root}"
  let ds ← collect env [root]
  let names := (ds.toArray.map (·.1)).qsort Name.quickLt
  let mut ix : Std.HashMap Name Nat := {}
  for i in [:names.size] do ix := ix.insert names[i]! i
  let output ← IO.FS.Handle.mk path .write
  output.putStrLn "id\tkind\tmodule\tname\tkernel\tbody"
  for n in names do
    let some ci := ds[n]? | throw <| IO.userError s!"missing declaration {n}"
    let mut deps := ci.getUsedConstantsAsSet.toList
    match ci with
    | .inductInfo v => deps := v.all ++ deps
    | .recInfo v =>
      for rule in v.rules do
        deps := rule.ctor :: (rule.rhs.getUsedConstantsAsSet.toList ++ deps)
    | .quotInfo _ => deps := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] ++ deps
    | _ => pure ()
    let mut body := ""
    if let some e := bodyExpr ci then
      body ← edgeIds ix e.getUsedConstantsAsSet.toList
    let dep ← edgeIds ix deps
    let m ← origin env n
    output.putStrLn s!"{ix[n]!}\t{kindName ci}\t{cleanField m}\t{cleanField n}\t{dep}\t{body}"
  output.flush
  IO.println s!"Single-root table: {names.size} rows, {path}"

def main (args : List String) : IO Unit := do
  let (flags, paths) := args.partition (·.startsWith "--")
  unless flags.all (fun f => f == "--scan" || f == "--main-table") do
    throw <| IO.userError "accepted options: --scan, --main-table"
  let [path] := paths | throw <| IO.userError "expected the replay cache directory"
  initSearchPath (← findSysroot)
  let cache ← IO.FS.realPath path
  searchPathRef.modify (cache :: ·)
  let m := `Second.Statement
  let start ← IO.monoMsNow
  let file ← findOLean m
  unless (← IO.FS.realPath file) == (← IO.FS.realPath (cache / "Second" / "Statement.olean")) do
    throw <| IO.userError s!"unexpected entry point {file}"
  IO.println s!"Loading {m} from {file}"
  if flags.contains "--main-table" then
    let env ← importModules #[{module := m}] {} (loadExts := false) (level := .private)
    let entry := `Second.all_even_chen
    unless (← origin env entry) == m do throw <| IO.userError "incorrect public statement module"
    mainTable env entry (cache / "main-root.tsv")
    checkPaths env entry spectralTargets
    return
  let aux := `Second.Checks
  let auxFile ← findOLean aux
  unless (← IO.FS.realPath auxFile) == (← IO.FS.realPath (cache / "Second" / "Checks.olean")) do
    throw <| IO.userError s!"unexpected diagnostic entry {auxFile}"
  let env ← importModules #[{module := m}, {module := aux}] {} (loadExts := false) (level := .private)
  let loaded ← IO.monoMsNow
  IO.println s!"Loaded {env.header.moduleNames.size} modules in {loaded-start} ms"
  for (n, expected) in auditRoots do
    let some (.thmInfo _) := env.toKernelEnv.find? n | throw <| IO.userError s!"not a theorem: {n}"
    unless (← origin env n) == expected do throw <| IO.userError s!"unexpected module for {n}"
    IO.println s!"Root: {n}"
  let decls ← collect env (auditRoots.map Prod.fst)
  for n in [`SignedReflection.quantitative_all, `SignedReflection.chen_grh,
            `SignedReflection.all_even_grh, `SignedReflection.count_positive,
            `SignedReflection.chen_statement, `Second.all_even_positive_of_public,
            `Second.all_even_represents_of_public, `SignedReflection.Reciprocal.Micro.reflected,
            `SignedReflection.Reciprocal.Micro.actual, `Second.Early.reflectedPrime_le_test105,
            `Second.Early.frame_F3_test105, `SpectralChen.Resolvent.prefixMask,
            `Second.Frames.ordered_diagonal_bound] do
    if decls.contains n then throw <| IO.userError s!"unexpected prerequisite: {n}"
  checkPaths env `Second.all_even_positive spectralTargets
  checkPaths env `Second.all_even_omega [`Second.all_even_positive, `Second.layer_eq_omega]
  checkPaths env `Second.all_even_chen [`Second.all_even_positive, `Second.joint_layers,
    `Second.binary_layer, `Second.product_layer]
  checkPaths env `Second.Flow.Compact.ResponseTest.contraction_changes_sign
    [`Second.Flow.Compact.ResponseTest.measured_margin,
     `Second.Flow.Compact.ResponseTest.unattenuated_margin,
     `Second.Flow.Compact.Data02.regular006]
  checkPaths env `Second.Early.LowAblation.cell_margin_sign_change_with_packet
    [`Second.Early.LowAblation.packet_key, `Second.Early.LowAblation.partial_lower_price]
  checkPaths env `Second.Operators.highSample_value_eq
    [`Second.Operators.radial_read, `Second.Operators.squareMass_highVector]
  checkPaths env `Second.Operators.residueSample_value_eq
    [`Second.Operators.radial_read, `Second.Operators.squareMass_residueVector]
  checkPaths env `Second.Operators.pencil_star_posDef [`Second.Operators.star_orthogonal_decomposition]
  let scanned ← IO.monoMsNow
  IO.println s!"Scanned in {scanned-loaded} ms"
  if flags.contains "--scan" then
    IO.println "Scan only. No kernel replay."
    return
  (← IO.getStdout).flush
  verify decls
  IO.println s!"Kernel replay from empty environment passed in {(← IO.monoMsNow)-scanned} ms"
