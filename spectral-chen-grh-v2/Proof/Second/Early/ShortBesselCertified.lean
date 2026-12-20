import Second.Early.ShortBesselCert.G0
import Second.Early.ShortBesselCert.G1
import Second.Early.ShortBesselCert.G2
import Second.Early.ShortBesselCert.G3
import Second.Early.ShortBesselCert.G4
import Second.Early.ShortBesselCert.G5
import Second.Early.ShortBesselCert.G6
import Second.Early.ShortBesselCert.G7
import Second.Early.ShortBesselCert.G8
import Second.Early.ShortBesselCert.G9
import Second.Early.ShortBesselCert.G10
import Second.Early.ShortBesselCert.G11
import Second.Early.ShortBesselCert.G12
import Second.Early.ShortBesselCert.G13

namespace Second.Early.ShortBesselRows
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem all_checked : rows.all (fun r=>decide r.good)=true := by
  change (G0.rows ++ G1.rows ++ G2.rows ++ G3.rows ++ G4.rows ++ G5.rows ++ G6.rows ++ G7.rows ++ G8.rows ++ G9.rows ++ G10.rows ++ G11.rows ++ G12.rows ++ G13.rows).all (fun r=>decide r.good)=true
  simp only [List.all_append,G0.checked,G1.checked,G2.checked,G3.checked,G4.checked,G5.checked,G6.checked,G7.checked,G8.checked,G9.checked,G10.checked,G11.checked,G12.checked,G13.checked,Bool.true_and]

theorem checked {r : ShortBesselRow} (hr : r∈rows) : r.good := of_decide_eq_true ((List.all_eq_true.mp all_checked) r hr)

end Second.Early.ShortBesselRows
