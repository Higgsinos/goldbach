import SpectralChen.Transfer.GlobalResolventMicroAmplitude
import SpectralChen.Reflection.GlobalOrderedMicroBand

namespace SpectralChen.Resolvent.Finite.Micro
open Lanes
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
open Middle (rest)

def Million := 1000000
def Grid := 32000000

def pair : ℕ → ℕ × ℕ
  | 3 => (1098613,577351)
  | 5 => (1609438,447214)
  | 7 => (1945911,377965)
  | 11 => (2397896,301512)
  | 13 => (2564950,277351)
  | 17 => (2833214,242536)
  | 19 => (2944439,229416)
  | 23 => (3135495,208515)
  | _ => (0,0)

def shift0 (a b c p r : ℕ) :=
  ceilQuot ((a*Grid^2+b*p*Grid+c*p^2)*r) (Grid^2*Million)
def shift1 (b c p r : ℕ) :=
  ceilQuot ((b*Grid+2*c*p)*r) (Grid*Million)
def shift2 (c r : ℕ) := ceilQuot (c*r) Million
def Fee.shift (F : Fee) (p : ℕ) : Fee :=
  let l := (pair p).1
  let r := (pair p).2
  ⟨shift0 F.a F.c F.e l Million,shift0 F.b F.d F.f l r,
   shift1 F.c F.e l Million,shift1 F.d F.f l r,
   shift2 F.e Million,shift2 F.f r⟩
def Fee.add (F G : Fee) : Fee :=
  ⟨F.a+G.a,F.b+G.b,F.c+G.c,F.d+G.d,F.e+G.e,F.f+G.f⟩
def Fee.iterate (F : Fee) : List ℕ → Fee
  | [] => F
  | p::I =>
    let G := F.iterate I
    G.add (G.shift p)

def gap (p : Row) := p.lo + 100*p.iy - 2*p.hi
def short (p : Row) := Nat.sqrt (p.s*S^2 / 10^9)+1
def space (p : Row) := Nat.sqrt (p.o*(S*prec)^2 / (10^9*(lower (gap p) 1600)^2))+1

def poly0 (b j : ℕ) := 259*b^2 + 1296*b*j + 1884*j^2
def poly1 (b j : ℕ) := (518*b*j+1296*j^2)*32
def poly2 (j : ℕ) := 259*j^2*32^2

def startFee (p : Row) (m : ℕ) (I : List ℕ) : Fee :=
  let f := 100001*3*p.hi*vDen I*S
  let d := 100000*2*400*vNum I*m*10^21
  let x := f*short p
  let y := f*space p
  let a := poly0 p.deficit p.t
  let c := poly1 p.deficit p.t
  let e := poly2 p.t
  ⟨ceilQuot (x*a) d,ceilQuot (y*a) d,ceilQuot (x*c) d,ceilQuot (y*c) d,
    ceilQuot (x*e) d,ceilQuot (y*e) d⟩

def refFee (p : Row) (m : ℕ) (I : List ℕ) : Fee :=
  let F := (startFee p m I).iterate (if I = I.dropLast ++ [3] then I.dropLast else I)
  if I = I.dropLast ++ [3] then F.shift 3 else F

def reflected (p : Row) (m : ℕ) : Table :=
  ⟨p.hi*2/25,count p.iz,true,false,(List.range 9).map (fun i => refFee p m (Lower.segment i))⟩

def coeffCheck (p : Row) : Bool :=
  decide (2*p.hi ≤ p.lo+100*p.iy ∧
     p.s*S^2 ≤ (short p)^2 * 10^9 ∧
     p.o*(S*prec)^2 ≤ (space p*lower (gap p) 1600)^2*10^9)

end SpectralChen.Resolvent.Finite.Micro
