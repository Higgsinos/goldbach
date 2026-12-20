import Second.Flow.ProfileData09Part00Sub05

namespace Second.Flow.Compact.Data09
open Second.Early
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def checkpoint000 : BlockGrid := ⟨headGrid010.up,headGrid010.down⟩
theorem head_last : (headGrid010).ok 2301=true := by decide +kernel
theorem head_ok : headChecked 4600 1 29=(true,⟨checkpoint000.up,checkpoint000.down⟩) := by
  apply headChecked_of_segments 4600 1 headGrid000 headGrid010 head_initial
  change HeadVerified (config 4600 1) 0 (headChunk000 ++ (headChunk001 ++ (headChunk002 ++ (headChunk003 ++ (headChunk004 ++ (headChunk005 ++ (headChunk006 ++ (headChunk007 ++ (headChunk008 ++ (headChunk009 ++ ([]))))))))))) headGrid000 headGrid010
  refine HeadVerified.step 0 headChunk000 _ headGrid000 headGrid001 headGrid010 headSegment000 ?_
  refine HeadVerified.step 3 headChunk001 _ headGrid001 headGrid002 headGrid010 headSegment001 ?_
  refine HeadVerified.step 6 headChunk002 _ headGrid002 headGrid003 headGrid010 headSegment002 ?_
  refine HeadVerified.step 9 headChunk003 _ headGrid003 headGrid004 headGrid010 headSegment003 ?_
  refine HeadVerified.step 12 headChunk004 _ headGrid004 headGrid005 headGrid010 headSegment004 ?_
  refine HeadVerified.step 15 headChunk005 _ headGrid005 headGrid006 headGrid010 headSegment005 ?_
  refine HeadVerified.step 18 headChunk006 _ headGrid006 headGrid007 headGrid010 headSegment006 ?_
  refine HeadVerified.step 21 headChunk007 _ headGrid007 headGrid008 headGrid010 headSegment007 ?_
  refine HeadVerified.step 24 headChunk008 _ headGrid008 headGrid009 headGrid010 headSegment008 ?_
  refine HeadVerified.step 27 headChunk009 _ headGrid009 headGrid010 headGrid010 headSegment009 ?_
  exact HeadVerified.last 29 headGrid010 head_last
theorem fast_ok : fastCheck 4600 1=true := by decide +kernel

end Second.Flow.Compact.Data09
