import Chen.Intervals.S09.S09Replay

/-! Kernel certificates for 502 ≤ log N < 900. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000
set_option Elab.async false
namespace Part7
def z := s09Group 7
def p := job z false
def p0 := p.x
theorem hp0 : p.Point 0 p0 := p.start (by decide +kernel)

def p48 : Pair := lane_pair% (p.n) (p.run 0 p0 48)
theorem hp48 : p.Point 48 p48 :=
  hp0.next 48 (y:=p48) (by decide +kernel)

def p96 : Pair := lane_pair% (p.n) (p.run 48 p48 48)
theorem hp96 : p.Point 96 p96 :=
  hp48.next 48 (y:=p96) (by decide +kernel)

def p144 : Pair := lane_pair% (p.n) (p.run 96 p96 48)
theorem hp144 : p.Point 144 p144 :=
  hp96.next 48 (y:=p144) (by decide +kernel)

def p192 : Pair := lane_pair% (p.n) (p.run 144 p144 48)
theorem hp192 : p.Point 192 p192 :=
  hp144.next 48 (y:=p192) (by decide +kernel)

def p240 : Pair := lane_pair% (p.n) (p.run 192 p192 48)
theorem hp240 : p.Point 240 p240 :=
  hp192.next 48 (y:=p240) (by decide +kernel)

def p288 : Pair := lane_pair% (p.n) (p.run 240 p240 48)
theorem hp288 : p.Point 288 p288 :=
  hp240.next 48 (y:=p288) (by decide +kernel)

def p336 : Pair := lane_pair% (p.n) (p.run 288 p288 48)
theorem hp336 : p.Point 336 p336 :=
  hp288.next 48 (y:=p336) (by decide +kernel)

def p384 : Pair := lane_pair% (p.n) (p.run 336 p336 48)
theorem hp384 : p.Point 384 p384 :=
  hp336.next 48 (y:=p384) (by decide +kernel)

def p432 : Pair := lane_pair% (p.n) (p.run 384 p384 48)
theorem hp432 : p.Point 432 p432 :=
  hp384.next 48 (y:=p432) (by decide +kernel)

def p480 : Pair := lane_pair% (p.n) (p.run 432 p432 48)
theorem hp480 : p.Point 480 p480 :=
  hp432.next 48 (y:=p480) (by decide +kernel)

def p528 : Pair := lane_pair% (p.n) (p.run 480 p480 48)
theorem hp528 : p.Point 528 p528 :=
  hp480.next 48 (y:=p528) (by decide +kernel)

def p576 : Pair := lane_pair% (p.n) (p.run 528 p528 48)
theorem hp576 : p.Point 576 p576 :=
  hp528.next 48 (y:=p576) (by decide +kernel)

def p624 : Pair := lane_pair% (p.n) (p.run 576 p576 48)
theorem hp624 : p.Point 624 p624 :=
  hp576.next 48 (y:=p624) (by decide +kernel)

def p672 : Pair := lane_pair% (p.n) (p.run 624 p624 48)
theorem hp672 : p.Point 672 p672 :=
  hp624.next 48 (y:=p672) (by decide +kernel)

def p682 : Pair := lane_pair% (p.n) (p.run 672 p672 10)
theorem hp682 : p.Point 682 p682 :=
  hp672.next 10 (y:=p682) (by decide +kernel)

def q := job z true
def q0 := q.x
theorem hq0 : q.Point 0 q0 := q.start (by decide +kernel)

def q48 : Pair := lane_pair% (q.n) (q.run 0 q0 48)
theorem hq48 : q.Point 48 q48 :=
  hq0.next 48 (y:=q48) (by decide +kernel)

def q96 : Pair := lane_pair% (q.n) (q.run 48 q48 48)
theorem hq96 : q.Point 96 q96 :=
  hq48.next 48 (y:=q96) (by decide +kernel)

def q144 : Pair := lane_pair% (q.n) (q.run 96 q96 48)
theorem hq144 : q.Point 144 q144 :=
  hq96.next 48 (y:=q144) (by decide +kernel)

def q192 : Pair := lane_pair% (q.n) (q.run 144 q144 48)
theorem hq192 : q.Point 192 q192 :=
  hq144.next 48 (y:=q192) (by decide +kernel)

def q240 : Pair := lane_pair% (q.n) (q.run 192 q192 48)
theorem hq240 : q.Point 240 q240 :=
  hq192.next 48 (y:=q240) (by decide +kernel)

def q288 : Pair := lane_pair% (q.n) (q.run 240 q240 48)
theorem hq288 : q.Point 288 q288 :=
  hq240.next 48 (y:=q288) (by decide +kernel)

def q336 : Pair := lane_pair% (q.n) (q.run 288 q288 48)
theorem hq336 : q.Point 336 q336 :=
  hq288.next 48 (y:=q336) (by decide +kernel)

def q384 : Pair := lane_pair% (q.n) (q.run 336 q336 48)
theorem hq384 : q.Point 384 q384 :=
  hq336.next 48 (y:=q384) (by decide +kernel)

def q432 : Pair := lane_pair% (q.n) (q.run 384 q384 48)
theorem hq432 : q.Point 432 q432 :=
  hq384.next 48 (y:=q432) (by decide +kernel)

def q480 : Pair := lane_pair% (q.n) (q.run 432 q432 48)
theorem hq480 : q.Point 480 q480 :=
  hq432.next 48 (y:=q480) (by decide +kernel)

def q528 : Pair := lane_pair% (q.n) (q.run 480 q480 48)
theorem hq528 : q.Point 528 q528 :=
  hq480.next 48 (y:=q528) (by decide +kernel)

def q576 : Pair := lane_pair% (q.n) (q.run 528 q528 48)
theorem hq576 : q.Point 576 q576 :=
  hq528.next 48 (y:=q576) (by decide +kernel)

def q624 : Pair := lane_pair% (q.n) (q.run 576 q576 48)
theorem hq624 : q.Point 624 q624 :=
  hq576.next 48 (y:=q624) (by decide +kernel)

def q672 : Pair := lane_pair% (q.n) (q.run 624 q624 48)
theorem hq672 : q.Point 672 q672 :=
  hq624.next 48 (y:=q672) (by decide +kernel)

def q720 : Pair := lane_pair% (q.n) (q.run 672 q672 48)
theorem hq720 : q.Point 720 q720 :=
  hq672.next 48 (y:=q720) (by decide +kernel)

def q768 : Pair := lane_pair% (q.n) (q.run 720 q720 48)
theorem hq768 : q.Point 768 q768 :=
  hq720.next 48 (y:=q768) (by decide +kernel)

def q816 : Pair := lane_pair% (q.n) (q.run 768 q768 48)
theorem hq816 : q.Point 816 q816 :=
  hq768.next 48 (y:=q816) (by decide +kernel)

def q864 : Pair := lane_pair% (q.n) (q.run 816 q816 48)
theorem hq864 : q.Point 864 q864 :=
  hq816.next 48 (y:=q864) (by decide +kernel)

def q912 : Pair := lane_pair% (q.n) (q.run 864 q864 48)
theorem hq912 : q.Point 912 q912 :=
  hq864.next 48 (y:=q912) (by decide +kernel)

def q960 : Pair := lane_pair% (q.n) (q.run 912 q912 48)
theorem hq960 : q.Point 960 q960 :=
  hq912.next 48 (y:=q960) (by decide +kernel)

def q1008 : Pair := lane_pair% (q.n) (q.run 960 q960 48)
theorem hq1008 : q.Point 1008 q1008 :=
  hq960.next 48 (y:=q1008) (by decide +kernel)

def q1056 : Pair := lane_pair% (q.n) (q.run 1008 q1008 48)
theorem hq1056 : q.Point 1056 q1056 :=
  hq1008.next 48 (y:=q1056) (by decide +kernel)

def q1104 : Pair := lane_pair% (q.n) (q.run 1056 q1056 48)
theorem hq1104 : q.Point 1104 q1104 :=
  hq1056.next 48 (y:=q1104) (by decide +kernel)

def q1152 : Pair := lane_pair% (q.n) (q.run 1104 q1104 48)
theorem hq1152 : q.Point 1152 q1152 :=
  hq1104.next 48 (y:=q1152) (by decide +kernel)

def q1200 : Pair := lane_pair% (q.n) (q.run 1152 q1152 48)
theorem hq1200 : q.Point 1200 q1200 :=
  hq1152.next 48 (y:=q1200) (by decide +kernel)

def q1248 : Pair := lane_pair% (q.n) (q.run 1200 q1200 48)
theorem hq1248 : q.Point 1248 q1248 :=
  hq1200.next 48 (y:=q1248) (by decide +kernel)

def q1296 : Pair := lane_pair% (q.n) (q.run 1248 q1248 48)
theorem hq1296 : q.Point 1296 q1296 :=
  hq1248.next 48 (y:=q1296) (by decide +kernel)

def q1330 : Pair := lane_pair% (q.n) (q.run 1296 q1296 34)
theorem hq1330 : q.Point 1330 q1330 :=
  hq1296.next 34 (y:=q1330) (by decide +kernel)

theorem b0 : Part z 64256 69376 := restarted hp336 hq720 (by decide +kernel)
theorem b1 : Part z 69376 71680 := restarted hp336 hq768 (by decide +kernel)
theorem b2 : Part z 71680 72960 := restarted hp384 hq768 (by decide +kernel)
theorem b3 : Part z 72960 75520 := restarted hp384 hq816 (by decide +kernel)
theorem b4 : Part z 75520 78080 := restarted hp384 hq816 (by decide +kernel)
theorem b5 : Part z 78080 79360 := restarted hp384 hq864 (by decide +kernel)
theorem b6 : Part z 79360 81920 := restarted hp432 hq864 (by decide +kernel)
theorem b7 : Part z 81920 84480 := restarted hp432 hq912 (by decide +kernel)
theorem b8 : Part z 84480 88320 := restarted hp432 hq960 (by decide +kernel)
theorem b9 : Part z 88320 90880 := restarted hp480 hq1008 (by decide +kernel)
theorem b10 : Part z 90880 92160 := restarted hp480 hq1008 (by decide +kernel)
theorem b11 : Part z 92160 94720 := restarted hp480 hq1056 (by decide +kernel)
theorem b12 : Part z 94720 97280 := restarted hp528 hq1056 (by decide +kernel)
theorem b13 : Part z 97280 101120 := restarted hp528 hq1104 (by decide +kernel)
theorem b14 : Part z 101120 103680 := restarted hp528 hq1152 (by decide +kernel)
theorem b15 : Part z 103680 107520 := restarted hp576 hq1152 (by decide +kernel)
theorem b16 : Part z 107520 108800 := restarted hp576 hq1200 (by decide +kernel)
theorem b17 : Part z 108800 111360 := restarted hp576 hq1248 (by decide +kernel)
theorem b18 : Part z 111360 115200 := restarted hp624 hq1248 (by decide +kernel)

theorem checked : verify z = true :=
  ((((b0.join b1).join (b2.join b3)).join ((b4.join b5).join (b6.join (b7.join b8)))).join (((b9.join b10).join (b11.join (b12.join b13))).join ((b14.join b15).join (b16.join (b17.join b18))))).whole hp682 hq1330 (by decide)
end Part7

theorem cert7 : Verify 7 = true := Part7.checked
#print axioms cert7
end SignedReflection.Reciprocal.S09
