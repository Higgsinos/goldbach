import Chen.Intervals.S09.S09Replay

/-! Kernel certificates for 132 ≤ log N < 160. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000
set_option Elab.async false
namespace Part3
def z := s09Group 3
def p := job z false
def p0 := p.x
theorem hp0 : p.Point 0 p0 := p.start (by decide +kernel)

def p80 : Pair := lane_pair% (p.n) (p.run 0 p0 80)
theorem hp80 : p.Point 80 p80 :=
  hp0.next 80 (y:=p80) (by decide +kernel)

def p160 : Pair := lane_pair% (p.n) (p.run 80 p80 80)
theorem hp160 : p.Point 160 p160 :=
  hp80.next 80 (y:=p160) (by decide +kernel)

def p240 : Pair := lane_pair% (p.n) (p.run 160 p160 80)
theorem hp240 : p.Point 240 p240 :=
  hp160.next 80 (y:=p240) (by decide +kernel)

def p320 : Pair := lane_pair% (p.n) (p.run 240 p240 80)
theorem hp320 : p.Point 320 p320 :=
  hp240.next 80 (y:=p320) (by decide +kernel)

def p359 : Pair := lane_pair% (p.n) (p.run 320 p320 39)
theorem hp359 : p.Point 359 p359 :=
  hp320.next 39 (y:=p359) (by decide +kernel)

def q := job z true
def q0 := q.x
theorem hq0 : q.Point 0 q0 := q.start (by decide +kernel)

def q80 : Pair := lane_pair% (q.n) (q.run 0 q0 80)
theorem hq80 : q.Point 80 q80 :=
  hq0.next 80 (y:=q80) (by decide +kernel)

def q160 : Pair := lane_pair% (q.n) (q.run 80 q80 80)
theorem hq160 : q.Point 160 q160 :=
  hq80.next 80 (y:=q160) (by decide +kernel)

def q240 : Pair := lane_pair% (q.n) (q.run 160 q160 80)
theorem hq240 : q.Point 240 q240 :=
  hq160.next 80 (y:=q240) (by decide +kernel)

def q320 : Pair := lane_pair% (q.n) (q.run 240 q240 80)
theorem hq320 : q.Point 320 q320 :=
  hq240.next 80 (y:=q320) (by decide +kernel)

def q400 : Pair := lane_pair% (q.n) (q.run 320 q320 80)
theorem hq400 : q.Point 400 q400 :=
  hq320.next 80 (y:=q400) (by decide +kernel)

def q480 : Pair := lane_pair% (q.n) (q.run 400 q400 80)
theorem hq480 : q.Point 480 q480 :=
  hq400.next 80 (y:=q480) (by decide +kernel)

def q560 : Pair := lane_pair% (q.n) (q.run 480 q480 80)
theorem hq560 : q.Point 560 q560 :=
  hq480.next 80 (y:=q560) (by decide +kernel)

def q640 : Pair := lane_pair% (q.n) (q.run 560 q560 80)
theorem hq640 : q.Point 640 q640 :=
  hq560.next 80 (y:=q640) (by decide +kernel)

def q720 : Pair := lane_pair% (q.n) (q.run 640 q640 80)
theorem hq720 : q.Point 720 q720 :=
  hq640.next 80 (y:=q720) (by decide +kernel)

def q800 : Pair := lane_pair% (q.n) (q.run 720 q720 80)
theorem hq800 : q.Point 800 q800 :=
  hq720.next 80 (y:=q800) (by decide +kernel)

def q819 : Pair := lane_pair% (q.n) (q.run 800 q800 19)
theorem hq819 : q.Point 819 q819 :=
  hq800.next 19 (y:=q819) (by decide +kernel)

theorem b0 : Part z 16896 17136 := restarted hp240 hq640 (by decide +kernel)
theorem b1 : Part z 17136 17392 := restarted hp240 hq640 (by decide +kernel)
theorem b2 : Part z 17392 17648 := restarted hp240 hq640 (by decide +kernel)
theorem b3 : Part z 17648 17904 := restarted hp240 hq640 (by decide +kernel)
theorem b4 : Part z 17904 18368 := restarted hp240 hq640 (by decide +kernel)
theorem b5 : Part z 18368 18624 := restarted hp240 hq640 (by decide +kernel)
theorem b6 : Part z 18624 18880 := restarted hp240 hq720 (by decide +kernel)
theorem b7 : Part z 18880 19456 := restarted hp240 hq720 (by decide +kernel)
theorem b8 : Part z 19456 19968 := restarted hp240 hq720 (by decide +kernel)
theorem b9 : Part z 19968 20480 := restarted hp320 hq720 (by decide +kernel)

theorem checked : verify z = true :=
  (((b0.join b1).join (b2.join (b3.join b4))).join ((b5.join b6).join (b7.join (b8.join b9)))).whole hp359 hq819 (by decide)
end Part3

theorem cert3 : Verify 3 = true := Part3.checked
#print axioms cert3
end SignedReflection.Reciprocal.S09
