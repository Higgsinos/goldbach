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

/-- Verify direct uses in the proof terms, excluding their statements.
    Here the ordered reflection splits into a short character sum, the
    change of conductor for the long sums and the Mellin integral. -/
def checkSpectrum (decls : Std.HashMap Name ConstantInfo) : IO Unit := do
  let ordered := `SpectralChen.Intervals.Rows.Ordered
  let cell := ordered ++ `Cell
  let f := `SpectralChen.Intervals.Fourier
  let rect := f ++ `Rectangle
  let chains : List (List Name) := [
    [cell ++ `T8_T9, cell ++ `integrated, cell ++ `actual, rect ++ `actual_bound,
     rect ++ `centered_bound, f ++ `nonprincipal_mean, f ++ `nonprincipal_parseval,
     f ++ `residue_parseval, f ++ `raw_pairs],
    [rect ++ `centered_bound, rect ++ `twist_changeLevel],
    [rect ++ `actual_bound, f ++ `centeredEnergy_le, f ++ `second_moment, f ++ `collision_bound],
    [cell ++ `T8_T9, ordered ++ `Moment.T8]]
  for chain in chains do
    for (a, b) in chain.zip chain.tail do
      let some (.thmInfo t) := decls[a]? | throw <| IO.userError s!"missing theorem {a}"
      unless t.value.getUsedConstantsAsSet.contains b do
        throw <| IO.userError s!"missing proof step from {a} to {b}"
    IO.println <| "Proof terms: " ++ String.intercalate " -> " (chain.map toString)

def verify (decls : Std.HashMap Name ConstantInfo) : IO Unit := do
  -- One quotient declaration generates all four primitives.
  let input := [`Quot.mk, `Quot.lift, `Quot.ind].foldl (init := decls) (·.erase ·)
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay input
  for (n, ci) in decls do
    let some ci' := checked.find? n | throw <| IO.userError s!"not replayed: {n}"
    if ci != ci' then throw <| IO.userError s!"kernel output mismatch for {n}"

def rootNames : List Name :=
  [`SignedReflection.quantitative_all, `SignedReflection.chen_grh,
   `SignedReflection.count_positive, `SignedReflection.all_even_grh,
   `SignedReflection.chen_statement]

def countNames : List Name :=
  [`SignedReflection.by_intervals, `SignedReflection.omega_positive_iff, `SignedReflection.chen_omega, `SignedReflection.if_no_binary]

def main (args : List String) : IO Unit := do
  let (flags, paths) := args.partition (·.startsWith "--")
  unless flags.all (fun f => f == "--scan" || f == "--counts") do
    throw <| IO.userError "accepted options: --scan --counts"
  let [path] := paths | throw <| IO.userError "expected the replay cache directory"
  initSearchPath (← findSysroot)
  let cache ← IO.FS.realPath path
  searchPathRef.modify (cache :: ·)
  let counts := flags.contains "--counts"
  let m := if counts then `CheckCounts else `AllEvenGRH
  let start ← IO.monoMsNow
  let file ← findOLean m
  unless (← IO.FS.realPath file) == (← IO.FS.realPath (cache / s!"{m}.olean")) do
    throw <| IO.userError s!"unexpected entry point {file}"
  IO.println s!"Loading {m} from {file}"
  let env ← importModules #[{module := m}] {} (loadExts := false) (level := .private)
  let loaded ← IO.monoMsNow
  IO.println s!"Loaded {env.header.moduleNames.size} modules in {loaded-start} ms"
  let roots := rootNames ++ (if counts then countNames else [])
  for n in roots do
    let some (.thmInfo _) := env.toKernelEnv.find? n | throw <| IO.userError s!"not a theorem: {n}"
    let expected := if rootNames.contains n then `AllEvenGRH else `CheckCounts
    unless (← origin env n) == expected do throw <| IO.userError s!"unexpected module for {n}"
    IO.println s!"Root: {n}"
  let decls ← collect env roots
  -- Trace the argument of the quantitative theorem, independently of the
  -- other entry points. Each name below must be used in that proof.
  let core ← collect env [`SignedReflection.quantitative_all]
  for n in [`SpectralChen.Intervals.Fourier.residue_parseval,
            `SpectralChen.Intervals.Fourier.nonprincipal_parseval,
            `SpectralChen.Intervals.Fourier.Rectangle.centered_bound,
            `SpectralChen.Intervals.Rows.Ordered.Cell.T8_T9,
            `SignedReflection.Packets.HalfLine.quantitative,
            `SignedReflection.FiniteBits.finite_count] do
    unless core.contains n do throw <| IO.userError s!"not used by quantitative_all: {n}"
    IO.println s!"Used by quantitative_all: {n}"
  checkSpectrum core
  let scanned ← IO.monoMsNow
  IO.println s!"Scanned in {scanned-loaded} ms"
  if flags.contains "--scan" then
    IO.println "Scan only. No kernel replay."
    return
  (← IO.getStdout).flush
  verify decls
  IO.println s!"Kernel replay from empty environment passed in {(← IO.monoMsNow)-scanned} ms"
