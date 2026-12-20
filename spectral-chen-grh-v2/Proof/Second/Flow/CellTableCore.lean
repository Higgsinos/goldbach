import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace Second.Flow.Compact

structure CellData where
  lo : ℕ
  hi : ℕ
  iz : ℕ
  iy : ℕ
  H : ℕ
  K : ℕ
  k : ℕ
  endpoint : ℕ
  root : ℕ
  markM : ℕ
  markY : ℕ
  pairCut : ℕ
  neg : ℕ
  pairNeg : ℕ
  posY : ℕ
  posSq1 : ℕ
  posSq2 : ℕ
  tagM : ℕ
  tagY : ℕ
  group : ℕ
  row : ℕ
  deriving DecidableEq

end Second.Flow.Compact
