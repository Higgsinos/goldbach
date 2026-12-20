import SpectralChen.Transfer.GlobalResolventOpeningCheck

/-! The middle windows use six nested thresholds at each repricing. -/
namespace SpectralChen.Resolvent.Finite.Middle
open Lanes OpeningGroup

def groups : ℕ → OpeningGroup
  | 0 => ⟨67,68,32,1089,854334482142483,5332403510047408,3360,256,4900511244843608,2203397539168⟩
  | 1 => ⟨68,70,32,1121,848094280584209,5340167199127939,3424,256,4904077386021630,1944491503479⟩
  | 2 => ⟨70,74,32,1185,858682751009062,5326317443689402,3520,256,4897713880440198,1612040076438⟩
  | 3 => ⟨74,80,32,1281,859108492214612,5338108035717376,3712,256,4903131791061733,1107937861518⟩
  | 4 => ⟨80,89,32,1425,859689088956101,5309714037858945,4032,256,4890074249164879,593036402467⟩
  | 5 => ⟨89,99,32,1585,867440724569445,5302677278410909,4480,256,4886832861385519,247214352476⟩
  | _ => ⟨99,106,32,1697,868864333064218,5303634283268704,4992,256,4887273818995447,90945077839⟩

def poly (u : ℕ) := 259*(962+223*u)^2 + 1296*(962+223*u)*446 + 1884*446^2

def saves : List ℕ := [0,3,6,9,12,15]
variable (z : OpeningGroup) (ref : Bool) (x y : ℕ)

def coeff (s : ℕ) (I : List ℕ) : ℕ × ℕ :=
  let u := z.H-2*s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    (ceilQuot (f*z.a) d,ceilQuot (f*z.b) d)
  else (ceilQuot (S*6*100001*2^I.length*(25000*u+601*193)) (100000*193000),0)

def readjust (I : List ℕ) (X : Pair) : List ℕ → Pair
  | [] => X
  | s::l =>
    let P := coeff z ref s I
    refresh z.n (z.gate I + s*z.K) P.1 P.2 x y (readjust I X l)

def replay : List ℕ → Pair
  | [] => readjust z ref x y [] (Lanes.start z.n (capInt ref) (z.seed ref)) saves
  | p::I =>
    let Y := z.next ref p (replay I)
    if p ≤ 19 then readjust z ref x y (p::I) Y saves else Y

def first := replay z ref x y opening
def initial := first z ref (fast z.K z.n) (slow z.K z.n)

end SpectralChen.Resolvent.Finite.Middle
