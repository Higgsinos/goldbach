import Chen.Intervals.S09.S09Replay

/-! Kernel certificates for 160 ≤ log N < 228. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000
set_option Elab.async false
namespace Part4
def z := s09Group 4
def p := job z false
def p0 := p.x
theorem hp0 : p.Point 0 p0 := p.start (by decide +kernel)

def p60 : Pair := lane_pair% (p.n) (p.run 0 p0 60)
theorem hp60 : p.Point 60 p60 :=
  hp0.next 60 (y:=p60) (by decide +kernel)

def p120 : Pair := lane_pair% (p.n) (p.run 60 p60 60)
theorem hp120 : p.Point 120 p120 :=
  hp60.next 60 (y:=p120) (by decide +kernel)

def p180 : Pair := lane_pair% (p.n) (p.run 120 p120 60)
theorem hp180 : p.Point 180 p180 :=
  hp120.next 60 (y:=p180) (by decide +kernel)

def p240 : Pair := lane_pair% (p.n) (p.run 180 p180 60)
theorem hp240 : p.Point 240 p240 :=
  hp180.next 60 (y:=p240) (by decide +kernel)

def p300 : Pair := lane_pair% (p.n) (p.run 240 p240 60)
theorem hp300 : p.Point 300 p300 :=
  hp240.next 60 (y:=p300) (by decide +kernel)

def p360 : Pair := lane_pair% (p.n) (p.run 300 p300 60)
theorem hp360 : p.Point 360 p360 :=
  hp300.next 60 (y:=p360) (by decide +kernel)

def p420 : Pair := lane_pair% (p.n) (p.run 360 p360 60)
theorem hp420 : p.Point 420 p420 :=
  hp360.next 60 (y:=p420) (by decide +kernel)

def p480 : Pair := lane_pair% (p.n) (p.run 420 p420 60)
theorem hp480 : p.Point 480 p480 :=
  hp420.next 60 (y:=p480) (by decide +kernel)

def p540 : Pair := lane_pair% (p.n) (p.run 480 p480 60)
theorem hp540 : p.Point 540 p540 :=
  hp480.next 60 (y:=p540) (by decide +kernel)

def p576 : Pair := lane_pair% (p.n) (p.run 540 p540 36)
theorem hp576 : p.Point 576 p576 :=
  hp540.next 36 (y:=p576) (by decide +kernel)

def q := job z true
def q0 := q.x
theorem hq0 : q.Point 0 q0 := q.start (by decide +kernel)

def q60 : Pair := lane_pair% (q.n) (q.run 0 q0 60)
theorem hq60 : q.Point 60 q60 :=
  hq0.next 60 (y:=q60) (by decide +kernel)

def q120 : Pair := lane_pair% (q.n) (q.run 60 q60 60)
theorem hq120 : q.Point 120 q120 :=
  hq60.next 60 (y:=q120) (by decide +kernel)

def q180 : Pair := lane_pair% (q.n) (q.run 120 q120 60)
theorem hq180 : q.Point 180 q180 :=
  hq120.next 60 (y:=q180) (by decide +kernel)

def q240 : Pair := lane_pair% (q.n) (q.run 180 q180 60)
theorem hq240 : q.Point 240 q240 :=
  hq180.next 60 (y:=q240) (by decide +kernel)

def q300 : Pair := lane_pair% (q.n) (q.run 240 q240 60)
theorem hq300 : q.Point 300 q300 :=
  hq240.next 60 (y:=q300) (by decide +kernel)

def q360 : Pair := lane_pair% (q.n) (q.run 300 q300 60)
theorem hq360 : q.Point 360 q360 :=
  hq300.next 60 (y:=q360) (by decide +kernel)

def q420 : Pair := lane_pair% (q.n) (q.run 360 q360 60)
theorem hq420 : q.Point 420 q420 :=
  hq360.next 60 (y:=q420) (by decide +kernel)

def q480 : Pair := lane_pair% (q.n) (q.run 420 q420 60)
theorem hq480 : q.Point 480 q480 :=
  hq420.next 60 (y:=q480) (by decide +kernel)

def q540 : Pair := lane_pair% (q.n) (q.run 480 q480 60)
theorem hq540 : q.Point 540 q540 :=
  hq480.next 60 (y:=q540) (by decide +kernel)

def q600 : Pair := lane_pair% (q.n) (q.run 540 q540 60)
theorem hq600 : q.Point 600 q600 :=
  hq540.next 60 (y:=q600) (by decide +kernel)

def q660 : Pair := lane_pair% (q.n) (q.run 600 q600 60)
theorem hq660 : q.Point 660 q660 :=
  hq600.next 60 (y:=q660) (by decide +kernel)

def q720 : Pair := lane_pair% (q.n) (q.run 660 q660 60)
theorem hq720 : q.Point 720 q720 :=
  hq660.next 60 (y:=q720) (by decide +kernel)

def q780 : Pair := lane_pair% (q.n) (q.run 720 q720 60)
theorem hq780 : q.Point 780 q780 :=
  hq720.next 60 (y:=q780) (by decide +kernel)

def q840 : Pair := lane_pair% (q.n) (q.run 780 q780 60)
theorem hq840 : q.Point 840 q840 :=
  hq780.next 60 (y:=q840) (by decide +kernel)

def q900 : Pair := lane_pair% (q.n) (q.run 840 q840 60)
theorem hq900 : q.Point 900 q900 :=
  hq840.next 60 (y:=q900) (by decide +kernel)

def q960 : Pair := lane_pair% (q.n) (q.run 900 q900 60)
theorem hq960 : q.Point 960 q960 :=
  hq900.next 60 (y:=q960) (by decide +kernel)

def q1020 : Pair := lane_pair% (q.n) (q.run 960 q960 60)
theorem hq1020 : q.Point 1020 q1020 :=
  hq960.next 60 (y:=q1020) (by decide +kernel)

def q1080 : Pair := lane_pair% (q.n) (q.run 1020 q1020 60)
theorem hq1080 : q.Point 1080 q1080 :=
  hq1020.next 60 (y:=q1080) (by decide +kernel)

def q1140 : Pair := lane_pair% (q.n) (q.run 1080 q1080 60)
theorem hq1140 : q.Point 1140 q1140 :=
  hq1080.next 60 (y:=q1140) (by decide +kernel)

def q1200 : Pair := lane_pair% (q.n) (q.run 1140 q1140 60)
theorem hq1200 : q.Point 1200 q1200 :=
  hq1140.next 60 (y:=q1200) (by decide +kernel)

def q1233 : Pair := lane_pair% (q.n) (q.run 1200 q1200 33)
theorem hq1233 : q.Point 1233 q1233 :=
  hq1200.next 33 (y:=q1233) (by decide +kernel)

theorem b0 : Part z 20480 20928 := restarted hp300 hq780 (by decide +kernel)
theorem b1 : Part z 20928 21376 := restarted hp300 hq840 (by decide +kernel)
theorem b2 : Part z 21376 21584 := restarted hp300 hq840 (by decide +kernel)
theorem b3 : Part z 21584 21696 := restarted hp360 hq840 (by decide +kernel)
theorem b4 : Part z 21696 21808 := restarted hp360 hq840 (by decide +kernel)
theorem b5 : Part z 21808 21920 := restarted hp360 hq840 (by decide +kernel)
theorem b6 : Part z 21920 22032 := restarted hp360 hq840 (by decide +kernel)
theorem b7 : Part z 22032 22144 := restarted hp360 hq840 (by decide +kernel)
theorem b8 : Part z 22144 22256 := restarted hp360 hq840 (by decide +kernel)
theorem b9 : Part z 22256 22464 := restarted hp360 hq900 (by decide +kernel)
theorem b10 : Part z 22464 22688 := restarted hp360 hq900 (by decide +kernel)
theorem b11 : Part z 22688 22912 := restarted hp360 hq900 (by decide +kernel)
theorem b12 : Part z 22912 23136 := restarted hp360 hq900 (by decide +kernel)
theorem b13 : Part z 23136 23552 := restarted hp360 hq900 (by decide +kernel)
theorem b14 : Part z 23552 24000 := restarted hp360 hq960 (by decide +kernel)
theorem b15 : Part z 24000 24256 := restarted hp420 hq960 (by decide +kernel)
theorem b16 : Part z 24256 24368 := restarted hp420 hq960 (by decide +kernel)
theorem b17 : Part z 24368 24480 := restarted hp420 hq960 (by decide +kernel)
theorem b18 : Part z 24480 24592 := restarted hp420 hq960 (by decide +kernel)
theorem b19 : Part z 24592 24704 := restarted hp420 hq960 (by decide +kernel)
theorem b20 : Part z 24704 24928 := restarted hp420 hq1020 (by decide +kernel)
theorem b21 : Part z 24928 25152 := restarted hp420 hq1020 (by decide +kernel)
theorem b22 : Part z 25152 25376 := restarted hp420 hq1020 (by decide +kernel)
theorem b23 : Part z 25376 25600 := restarted hp420 hq1020 (by decide +kernel)
theorem b24 : Part z 25600 26048 := restarted hp420 hq1020 (by decide +kernel)
theorem b25 : Part z 26048 26496 := restarted hp420 hq1080 (by decide +kernel)
theorem b26 : Part z 26496 26944 := restarted hp420 hq1080 (by decide +kernel)
theorem b27 : Part z 26944 27392 := restarted hp480 hq1080 (by decide +kernel)
theorem b28 : Part z 27392 27840 := restarted hp480 hq1140 (by decide +kernel)
theorem b29 : Part z 27840 28288 := restarted hp480 hq1140 (by decide +kernel)
theorem b30 : Part z 28288 28480 := restarted hp480 hq1140 (by decide +kernel)
theorem b31 : Part z 28480 28608 := restarted hp480 hq1140 (by decide +kernel)
theorem b32 : Part z 28608 28736 := restarted hp480 hq1200 (by decide +kernel)
theorem b33 : Part z 28736 29184 := restarted hp480 hq1200 (by decide +kernel)

theorem checked : verify z = true :=
  (((((b0.join b1).join (b2.join b3)).join ((b4.join b5).join (b6.join b7))).join (((b8.join b9).join (b10.join b11)).join ((b12.join b13).join (b14.join (b15.join b16))))).join ((((b17.join b18).join (b19.join b20)).join ((b21.join b22).join (b23.join b24))).join (((b25.join b26).join (b27.join b28)).join ((b29.join b30).join (b31.join (b32.join b33)))))).whole hp576 hq1233 (by decide)
end Part4

theorem cert4 : Verify 4 = true := Part4.checked
#print axioms cert4
end SignedReflection.Reciprocal.S09
