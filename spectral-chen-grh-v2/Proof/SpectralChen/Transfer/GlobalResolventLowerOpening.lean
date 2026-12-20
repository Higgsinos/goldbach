import SpectralChen.Transfer.GlobalResolventLowerPrice
import SpectralChen.Transfer.GlobalResolventLowerRows

/-! S04–S05. The logarithmic savings advance by half-units.
A marked sample uses half the prefix log in the character budget. -/
namespace SpectralChen.Resolvent.Finite.Lower
open Lanes
open OpeningGroup (rate)

def groups : ℕ → OpeningGroup
  | 0 => ⟨5411,43,32,689,646396346478271,4811320773640100,2352,256,4654918092010373,21366374620842⟩
  | 1 => ⟨5440,43,32,689,682114754389361,4995166693957771,2288,256,4743019171536390,24211274349254⟩
  | 2 => ⟨5504,44,32,705,733168294638035,5084349800175126,2288,256,4785172501121560,24211274349254⟩
  | 3 => ⟨5632,45,32,721,748822259220866,5171801086755788,2352,256,4826149753908151,21366374620842⟩
  | 4 => ⟨5760,47,32,753,764649645902756,5299874168567118,2416,256,4885541047895249,18855759422356⟩
  | 5 => ⟨5920,48,32,769,709790226588301,5081901876923859,2496,256,4784020422118590,16128185714745⟩
  | 6 => ⟨6144,50,32,801,733597514169034,5242761858794917,2608,256,4859146051896470,12959361294447⟩
  | 7 => ⟨6400,53,32,849,642789775185768,4980742462124204,2784,256,4736166160139548,9189563214333⟩
  | _ => ⟨6784,56,32,897,691554359521320,5238161448418286,2960,256,4857013686124747,6516376089183⟩

def count (i : ℕ) := if i < 5 then 15 else if i < 7 then 20 else 29
def segment (r : ℕ) := opening.drop (29-r)
def floor8 (I : List ℕ) := [0,8,21,37,56,76,99,123][I.length]?.getD 0
def reduction (u : ℕ) (I : List ℕ) := 25000*(8*u)-(25000*floor8 I+8*193*61)
def poly (u : ℕ) := 259*(961+246*u)^2 + 1296*(961+246*u)*492 + 1884*492^2

def saves : List ℕ := List.range 31
variable (z : OpeningGroup) (ref mark : Bool) (x y : ℕ)

def capInt := if ref then ceilQuot (101*S) 100 else ceilQuot (10005*S) 10000
def seed := (if ref then 17 else 2)*z.H*S
def next (p : ℕ) (X : Pair) := move z.n (capInt ref) (OpeningGroup.rate p) (z.shift p) X

def coeff (s : ℕ) (I : List ℕ) : ℕ × ℕ :=
  let u := z.H-s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    (ceilQuot (f*z.a) d,ceilQuot (f*z.b) d)
  else if mark then (ceilQuot (S*6*100001*2^I.length*reduction u I) (100000*8*193000),0)
  else (ceilQuot (S*6*100001*2^I.length*(25000*u+601*193)) (100000*193000),0)

def readjust (I : List ℕ) (X : Pair) : List ℕ → Pair
  | [] => X
  | s::l =>
    let P := coeff z ref mark s I
    refresh z.n (z.gate I + ceilQuot (s*z.K) 2) P.1 P.2 x y (readjust I X l)

def replay : List ℕ → Pair
  | [] => readjust z ref mark x y [] (Lanes.start z.n (capInt ref) (seed z ref)) saves
  | p::I =>
    let Y := next z ref p (replay I)
    if p ≤ 19 then readjust z ref mark x y (p::I) Y saves else Y

def first (r : ℕ) := replay z ref mark x y (segment r)
def initial (r : ℕ) := first z ref mark (fast z.K z.n) (slow z.K z.n) r

end SpectralChen.Resolvent.Finite.Lower
