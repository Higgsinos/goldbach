import Second.Flow.ProfileData07Part22

namespace Second.Flow.Compact.Data07
open Second.Early
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem verified : compactGroupCheck 900 8 2 29 680 requests=true := by
  apply compactGroup_of_segments 900 8 2 680 requests ⟨checkpoint000.up,checkpoint000.down⟩ head_ok fast_ok
  refine ScanVerified.step 38 8 634 checkpoint000 checkpoint001 segment000 ?_
  refine ScanVerified.step 46 8 626 checkpoint001 checkpoint002 segment001 ?_
  refine ScanVerified.step 54 8 618 checkpoint002 checkpoint003 segment002 ?_
  refine ScanVerified.step 62 8 610 checkpoint003 checkpoint004 segment003 ?_
  refine ScanVerified.step 70 8 602 checkpoint004 checkpoint005 segment004 ?_
  refine ScanVerified.step 78 8 594 checkpoint005 checkpoint006 segment005 ?_
  refine ScanVerified.step 86 8 586 checkpoint006 checkpoint007 segment006 ?_
  refine ScanVerified.step 94 8 578 checkpoint007 checkpoint008 segment007 ?_
  refine ScanVerified.step 102 8 570 checkpoint008 checkpoint009 segment008 ?_
  refine ScanVerified.step 110 8 562 checkpoint009 checkpoint010 segment009 ?_
  refine ScanVerified.step 118 8 554 checkpoint010 checkpoint011 segment010 ?_
  refine ScanVerified.step 126 8 546 checkpoint011 checkpoint012 segment011 ?_
  refine ScanVerified.step 134 8 538 checkpoint012 checkpoint013 segment012 ?_
  refine ScanVerified.step 142 8 530 checkpoint013 checkpoint014 segment013 ?_
  refine ScanVerified.step 150 8 522 checkpoint014 checkpoint015 segment014 ?_
  refine ScanVerified.step 158 8 514 checkpoint015 checkpoint016 segment015 ?_
  refine ScanVerified.step 166 8 506 checkpoint016 checkpoint017 segment016 ?_
  refine ScanVerified.step 174 8 498 checkpoint017 checkpoint018 segment017 ?_
  refine ScanVerified.step 182 8 490 checkpoint018 checkpoint019 segment018 ?_
  refine ScanVerified.step 190 8 482 checkpoint019 checkpoint020 segment019 ?_
  refine ScanVerified.step 198 8 474 checkpoint020 checkpoint021 segment020 ?_
  refine ScanVerified.step 206 8 466 checkpoint021 checkpoint022 segment021 ?_
  refine ScanVerified.step 214 8 458 checkpoint022 checkpoint023 segment022 ?_
  refine ScanVerified.step 222 8 450 checkpoint023 checkpoint024 segment023 ?_
  refine ScanVerified.step 230 8 442 checkpoint024 checkpoint025 segment024 ?_
  refine ScanVerified.step 238 8 434 checkpoint025 checkpoint026 segment025 ?_
  refine ScanVerified.step 246 8 426 checkpoint026 checkpoint027 segment026 ?_
  refine ScanVerified.step 254 8 418 checkpoint027 checkpoint028 segment027 ?_
  refine ScanVerified.step 262 8 410 checkpoint028 checkpoint029 segment028 ?_
  refine ScanVerified.step 270 8 402 checkpoint029 checkpoint030 segment029 ?_
  refine ScanVerified.step 278 8 394 checkpoint030 checkpoint031 segment030 ?_
  refine ScanVerified.step 286 8 386 checkpoint031 checkpoint032 segment031 ?_
  refine ScanVerified.step 294 8 378 checkpoint032 checkpoint033 segment032 ?_
  refine ScanVerified.step 302 8 370 checkpoint033 checkpoint034 segment033 ?_
  refine ScanVerified.step 310 8 362 checkpoint034 checkpoint035 segment034 ?_
  refine ScanVerified.step 318 8 354 checkpoint035 checkpoint036 segment035 ?_
  refine ScanVerified.step 326 8 346 checkpoint036 checkpoint037 segment036 ?_
  refine ScanVerified.step 334 8 338 checkpoint037 checkpoint038 segment037 ?_
  refine ScanVerified.step 342 8 330 checkpoint038 checkpoint039 segment038 ?_
  refine ScanVerified.step 350 8 322 checkpoint039 checkpoint040 segment039 ?_
  refine ScanVerified.step 358 8 314 checkpoint040 checkpoint041 segment040 ?_
  refine ScanVerified.step 366 8 306 checkpoint041 checkpoint042 segment041 ?_
  refine ScanVerified.step 374 8 298 checkpoint042 checkpoint043 segment042 ?_
  refine ScanVerified.step 382 2 296 checkpoint043 checkpoint044 segment043 ?_
  refine ScanVerified.step 384 4 292 checkpoint044 checkpoint045 segment044 ?_
  refine ScanVerified.step 388 8 284 checkpoint045 checkpoint046 segment045 ?_
  refine ScanVerified.step 396 4 280 checkpoint046 checkpoint047 segment046 ?_
  refine ScanVerified.step 400 8 272 checkpoint047 checkpoint048 segment047 ?_
  refine ScanVerified.step 408 8 264 checkpoint048 checkpoint049 segment048 ?_
  refine ScanVerified.step 416 4 260 checkpoint049 checkpoint050 segment049 ?_
  refine ScanVerified.step 420 8 252 checkpoint050 checkpoint051 segment050 ?_
  refine ScanVerified.step 428 8 244 checkpoint051 checkpoint052 segment051 ?_
  refine ScanVerified.step 436 8 236 checkpoint052 checkpoint053 segment052 ?_
  refine ScanVerified.step 444 8 228 checkpoint053 checkpoint054 segment053 ?_
  refine ScanVerified.step 452 8 220 checkpoint054 checkpoint055 segment054 ?_
  refine ScanVerified.step 460 8 212 checkpoint055 checkpoint056 segment055 ?_
  refine ScanVerified.step 468 8 204 checkpoint056 checkpoint057 segment056 ?_
  refine ScanVerified.step 476 4 200 checkpoint057 checkpoint058 segment057 ?_
  refine ScanVerified.step 480 8 192 checkpoint058 checkpoint059 segment058 ?_
  refine ScanVerified.step 488 8 184 checkpoint059 checkpoint060 segment059 ?_
  refine ScanVerified.step 496 8 176 checkpoint060 checkpoint061 segment060 ?_
  refine ScanVerified.step 504 8 168 checkpoint061 checkpoint062 segment061 ?_
  refine ScanVerified.step 512 8 160 checkpoint062 checkpoint063 segment062 ?_
  refine ScanVerified.step 520 8 152 checkpoint063 checkpoint064 segment063 ?_
  refine ScanVerified.step 528 8 144 checkpoint064 checkpoint065 segment064 ?_
  refine ScanVerified.step 536 8 136 checkpoint065 checkpoint066 segment065 ?_
  refine ScanVerified.step 544 8 128 checkpoint066 checkpoint067 segment066 ?_
  refine ScanVerified.step 552 8 120 checkpoint067 checkpoint068 segment067 ?_
  refine ScanVerified.step 560 8 112 checkpoint068 checkpoint069 segment068 ?_
  refine ScanVerified.step 568 8 104 checkpoint069 checkpoint070 segment069 ?_
  refine ScanVerified.step 576 4 100 checkpoint070 checkpoint071 segment070 ?_
  refine ScanVerified.step 580 8 92 checkpoint071 checkpoint072 segment071 ?_
  refine ScanVerified.step 588 8 84 checkpoint072 checkpoint073 segment072 ?_
  refine ScanVerified.step 596 8 76 checkpoint073 checkpoint074 segment073 ?_
  refine ScanVerified.step 604 8 68 checkpoint074 checkpoint075 segment074 ?_
  refine ScanVerified.step 612 8 60 checkpoint075 checkpoint076 segment075 ?_
  refine ScanVerified.step 620 8 52 checkpoint076 checkpoint077 segment076 ?_
  refine ScanVerified.step 628 8 44 checkpoint077 checkpoint078 segment077 ?_
  refine ScanVerified.step 636 8 36 checkpoint078 checkpoint079 segment078 ?_
  refine ScanVerified.step 644 8 28 checkpoint079 checkpoint080 segment079 ?_
  refine ScanVerified.step 652 8 20 checkpoint080 checkpoint081 segment080 ?_
  refine ScanVerified.step 660 8 12 checkpoint081 checkpoint082 segment081 ?_
  refine ScanVerified.step 668 4 8 checkpoint082 checkpoint083 segment082 ?_
  refine ScanVerified.step 672 8 0 checkpoint083 checkpoint084 segment083 ?_
  exact ScanVerified.last 680 checkpoint084 last_ok

end Second.Flow.Compact.Data07
