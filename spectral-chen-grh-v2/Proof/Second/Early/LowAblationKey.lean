import Second.Early.Cert02.G0
import Chen.Estimates.Early.ReciprocalMicroPackets

namespace Second.Early.LowAblation
open SignedReflection.Reciprocal.Micro

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- The actual packet data use the same row, cut, height, endpoint,
window type and directed lower value of N as the comparison. -/
theorem packet_key :
    (packets[33]?).map (fun p=>(p.r.lo,p.r.hi,p.z,p.y,p.d,p.r.m,p.minN,p.c)) =
      some (25*Cert02.G0.row1.left,25*(Cert02.G0.row1.left+1),
        152,303,904,Cert02.G0.row1.reflection,1280165,24) := by rfl

theorem chosen_phase_score : score 67=15 := by decide +kernel

theorem chosen_window_zero : lane32 w24 0=0 := by decide +kernel

end Second.Early.LowAblation
