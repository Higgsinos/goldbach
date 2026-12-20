import Second.Flow.ProfileData05Part09

namespace Second.Flow.Compact.Data05
open Second.Early
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem verified : compactGroupCheck 350 16 8 29 528 requests=true := by
  apply compactGroup_of_segments 350 16 8 528 requests ⟨checkpoint000.up,checkpoint000.down⟩ head_ok fast_ok
  refine ScanVerified.step 76 8 444 checkpoint000 checkpoint001 segment000 ?_
  refine ScanVerified.step 84 8 436 checkpoint001 checkpoint002 segment001 ?_
  refine ScanVerified.step 92 8 428 checkpoint002 checkpoint003 segment002 ?_
  refine ScanVerified.step 100 8 420 checkpoint003 checkpoint004 segment003 ?_
  refine ScanVerified.step 108 8 412 checkpoint004 checkpoint005 segment004 ?_
  refine ScanVerified.step 116 8 404 checkpoint005 checkpoint006 segment005 ?_
  refine ScanVerified.step 124 8 396 checkpoint006 checkpoint007 segment006 ?_
  refine ScanVerified.step 132 8 388 checkpoint007 checkpoint008 segment007 ?_
  refine ScanVerified.step 140 8 380 checkpoint008 checkpoint009 segment008 ?_
  refine ScanVerified.step 148 8 372 checkpoint009 checkpoint010 segment009 ?_
  refine ScanVerified.step 156 8 364 checkpoint010 checkpoint011 segment010 ?_
  refine ScanVerified.step 164 8 356 checkpoint011 checkpoint012 segment011 ?_
  refine ScanVerified.step 172 8 348 checkpoint012 checkpoint013 segment012 ?_
  refine ScanVerified.step 180 8 340 checkpoint013 checkpoint014 segment013 ?_
  refine ScanVerified.step 188 8 332 checkpoint014 checkpoint015 segment014 ?_
  refine ScanVerified.step 196 8 324 checkpoint015 checkpoint016 segment015 ?_
  refine ScanVerified.step 204 8 316 checkpoint016 checkpoint017 segment016 ?_
  refine ScanVerified.step 212 8 308 checkpoint017 checkpoint018 segment017 ?_
  refine ScanVerified.step 220 8 300 checkpoint018 checkpoint019 segment018 ?_
  refine ScanVerified.step 228 8 292 checkpoint019 checkpoint020 segment019 ?_
  refine ScanVerified.step 236 8 284 checkpoint020 checkpoint021 segment020 ?_
  refine ScanVerified.step 244 8 276 checkpoint021 checkpoint022 segment021 ?_
  refine ScanVerified.step 252 8 268 checkpoint022 checkpoint023 segment022 ?_
  refine ScanVerified.step 260 8 260 checkpoint023 checkpoint024 segment023 ?_
  refine ScanVerified.step 268 8 252 checkpoint024 checkpoint025 segment024 ?_
  refine ScanVerified.step 276 8 244 checkpoint025 checkpoint026 segment025 ?_
  refine ScanVerified.step 284 8 236 checkpoint026 checkpoint027 segment026 ?_
  refine ScanVerified.step 292 8 228 checkpoint027 checkpoint028 segment027 ?_
  refine ScanVerified.step 300 8 220 checkpoint028 checkpoint029 segment028 ?_
  refine ScanVerified.step 308 8 212 checkpoint029 checkpoint030 segment029 ?_
  refine ScanVerified.step 316 8 204 checkpoint030 checkpoint031 segment030 ?_
  refine ScanVerified.step 324 8 196 checkpoint031 checkpoint032 segment031 ?_
  refine ScanVerified.step 332 8 188 checkpoint032 checkpoint033 segment032 ?_
  refine ScanVerified.step 340 8 180 checkpoint033 checkpoint034 segment033 ?_
  refine ScanVerified.step 348 4 176 checkpoint034 checkpoint035 segment034 ?_
  refine ScanVerified.step 352 4 172 checkpoint035 checkpoint036 segment035 ?_
  refine ScanVerified.step 356 4 168 checkpoint036 checkpoint037 segment036 ?_
  refine ScanVerified.step 360 4 164 checkpoint037 checkpoint038 segment037 ?_
  refine ScanVerified.step 364 4 160 checkpoint038 checkpoint039 segment038 ?_
  refine ScanVerified.step 368 4 156 checkpoint039 checkpoint040 segment039 ?_
  refine ScanVerified.step 372 4 152 checkpoint040 checkpoint041 segment040 ?_
  refine ScanVerified.step 376 4 148 checkpoint041 checkpoint042 segment041 ?_
  refine ScanVerified.step 380 4 144 checkpoint042 checkpoint043 segment042 ?_
  refine ScanVerified.step 384 4 140 checkpoint043 checkpoint044 segment043 ?_
  refine ScanVerified.step 388 4 136 checkpoint044 checkpoint045 segment044 ?_
  refine ScanVerified.step 392 4 132 checkpoint045 checkpoint046 segment045 ?_
  refine ScanVerified.step 396 4 128 checkpoint046 checkpoint047 segment046 ?_
  refine ScanVerified.step 400 4 124 checkpoint047 checkpoint048 segment047 ?_
  refine ScanVerified.step 404 4 120 checkpoint048 checkpoint049 segment048 ?_
  refine ScanVerified.step 408 4 116 checkpoint049 checkpoint050 segment049 ?_
  refine ScanVerified.step 412 4 112 checkpoint050 checkpoint051 segment050 ?_
  refine ScanVerified.step 416 4 108 checkpoint051 checkpoint052 segment051 ?_
  refine ScanVerified.step 420 4 104 checkpoint052 checkpoint053 segment052 ?_
  refine ScanVerified.step 424 4 100 checkpoint053 checkpoint054 segment053 ?_
  refine ScanVerified.step 428 4 96 checkpoint054 checkpoint055 segment054 ?_
  refine ScanVerified.step 432 4 92 checkpoint055 checkpoint056 segment055 ?_
  refine ScanVerified.step 436 4 88 checkpoint056 checkpoint057 segment056 ?_
  refine ScanVerified.step 440 4 84 checkpoint057 checkpoint058 segment057 ?_
  refine ScanVerified.step 444 4 80 checkpoint058 checkpoint059 segment058 ?_
  refine ScanVerified.step 448 4 76 checkpoint059 checkpoint060 segment059 ?_
  refine ScanVerified.step 452 4 72 checkpoint060 checkpoint061 segment060 ?_
  refine ScanVerified.step 456 4 68 checkpoint061 checkpoint062 segment061 ?_
  refine ScanVerified.step 460 4 64 checkpoint062 checkpoint063 segment062 ?_
  refine ScanVerified.step 464 4 60 checkpoint063 checkpoint064 segment063 ?_
  refine ScanVerified.step 468 4 56 checkpoint064 checkpoint065 segment064 ?_
  refine ScanVerified.step 472 4 52 checkpoint065 checkpoint066 segment065 ?_
  refine ScanVerified.step 476 4 48 checkpoint066 checkpoint067 segment066 ?_
  refine ScanVerified.step 480 8 40 checkpoint067 checkpoint068 segment067 ?_
  refine ScanVerified.step 488 8 32 checkpoint068 checkpoint069 segment068 ?_
  refine ScanVerified.step 496 8 24 checkpoint069 checkpoint070 segment069 ?_
  refine ScanVerified.step 504 8 16 checkpoint070 checkpoint071 segment070 ?_
  refine ScanVerified.step 512 8 8 checkpoint071 checkpoint072 segment071 ?_
  refine ScanVerified.step 520 8 0 checkpoint072 checkpoint073 segment072 ?_
  exact ScanVerified.last 528 checkpoint073 last_ok

end Second.Flow.Compact.Data05
