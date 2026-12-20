import Lean

/-! Dense hexadecimal notation for the integer witnesses. The elaborator
returns a natural-number literal; all arithmetic identities involving
these literals are independently checked by the kernel. -/
namespace Second.Flow.Compact

open Lean Elab Term

private def hexDigit (c : Char) : Nat :=
  if '0'≤c ∧ c≤'9' then c.toNat-'0'.toNat else c.toNat-'a'.toNat+10

private def validHex (c : Char) : Bool :=
  decide (('0'≤c ∧ c≤'9')∨('a'≤c ∧ c≤'f'))

private def decode160 (width : Nat) (s : String) : Nat :=
  let ans := s.foldl (fun (state : Nat×Nat×Nat) c =>
    let u := state.2.1*16+hexDigit c
    if state.1+1=width then (0,0,(state.2.2 <<< 160)+u)
    else (state.1+1,u,state.2.2)) (0,0,0)
  ans.2.2

elab "packed160%" width:num s:str : term => do
  let w := width.getNat
  let digits := s.getString
  if decide (w=0 ∨ w>40 ∨ digits.length%w≠0) || !(digits.toList.all validHex) then
    throwError "invalid packed hexadecimal literal"
  return Lean.mkNatLit (decode160 w digits)

end Second.Flow.Compact

