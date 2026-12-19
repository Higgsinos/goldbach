import SpectralChen.Transfer.GlobalResolventMiddleReplay

namespace SpectralChen.Resolvent.Finite.Earlier
open Lanes
open OpeningGroup (capInt)
open Middle (coeff checkPrice valid valid_spec)
def groups : ℕ → OpeningGroup
  | 0 => ⟨56,57,32,913,679809640936312,4152385720401415,2960,256,4324428607700490,4812662691598⟩
  | 1 => ⟨57,58,32,929,696975785851861,4201826541233244,3016,256,4350097061603742,4314042955238⟩
  | 2 => ⟨58,59,32,945,690288106131612,4185568827178192,3072,256,4341673204009404,3867083112251⟩
  | 3 => ⟨59,60,32,961,706998432009636,4245269849241686,3120,256,4372527382548001,3521019242022⟩
  | 4 => ⟨60,61,32,977,696071724654972,4186061538074315,3176,256,4341928739975066,3156221250000⟩
  | 5 => ⟨61,62,32,993,708630122321487,4243900095912045,3232,256,4371821918896870,2829218443359⟩
  | 6 => ⟨62,64,32,1025,684877906959200,4191544458643243,3280,256,4344771347499496,2576032707286⟩
  | _ => ⟨64,67,32,1073,693662566495436,4214596319655240,3376,256,4356702240768402,2135606123725⟩

def saves : List ℕ := List.range 16
variable (z : OpeningGroup) (ref : Bool) (x y : ℕ)

def replay : List ℕ → Pair
  | [] => Middle.readjust z ref x y [] (Lanes.start z.n (capInt ref) (z.seed ref)) saves
  | p::I =>
    let Y := z.next ref p (replay I)
    if p ≤ 19 then Middle.readjust z ref x y (p::I) Y saves else Y

def first := replay z ref x y opening
def initial := first z ref (fast z.K z.n) (slow z.K z.n)

def check : List ℕ → Bool
  | [] => saves.all (checkPrice z ref [])
  | p::I =>
    check I && (replay z ref x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then saves.all (checkPrice z ref (p::I)) else true)

def verified :=
  check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening &&
    (initial z ref).check z.n && antiCheck z.n (initial z ref)

def certificate := checkTables z.K z.n && verified z true && verified z false

variable {z ref} {cap : ℝ}
theorem tables (h : certificate z = true) :
    Tables z.K z.n (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) := by
  simp only [certificate,Bool.and_eq_true] at h
  exact tables_spec h.1.1

theorem head_ok (h : certificate z = true) (ref : Bool) :
    check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening = true ∧
    (initial z ref).check z.n = true ∧ antiCheck z.n (initial z ref) = true := by
  simp only [certificate,verified,Bool.and_eq_true] at h
  cases ref
  · exact ⟨h.2.1.1,h.2.1.2,h.2.2⟩
  · exact ⟨h.1.2.1.1,h.1.2.1.2,h.1.2.2⟩

theorem bounded (h : certificate z = true) (ref : Bool) :
    (initial z ref).bounded z.n :=
  Pair.check_spec (head_ok h ref).2.1

theorem antitone (h : certificate z = true) (ref : Bool) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref)) :=
  anti_spec hc (head_ok h ref).2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_valid (i : ℕ) (hi : i < 8) : valid (groups i) = true := by
  interval_cases i <;> decide +kernel

end SpectralChen.Resolvent.Finite.Earlier
