import Second.Flow.ProfileData04Part09

namespace Second.Flow.Compact.Data04
open Second.Early
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem verified : compactGroupCheck 228 32 8 29 696 requests=true := by
  apply compactGroup_of_segments 228 32 8 696 requests ⟨checkpoint000.up,checkpoint000.down⟩ head_ok fast_ok
  refine ScanVerified.step 153 16 527 checkpoint000 checkpoint001 segment000 ?_
  refine ScanVerified.step 169 16 511 checkpoint001 checkpoint002 segment001 ?_
  refine ScanVerified.step 185 16 495 checkpoint002 checkpoint003 segment002 ?_
  refine ScanVerified.step 201 16 479 checkpoint003 checkpoint004 segment003 ?_
  refine ScanVerified.step 217 16 463 checkpoint004 checkpoint005 segment004 ?_
  refine ScanVerified.step 233 16 447 checkpoint005 checkpoint006 segment005 ?_
  refine ScanVerified.step 249 16 431 checkpoint006 checkpoint007 segment006 ?_
  refine ScanVerified.step 265 16 415 checkpoint007 checkpoint008 segment007 ?_
  refine ScanVerified.step 281 16 399 checkpoint008 checkpoint009 segment008 ?_
  refine ScanVerified.step 297 16 383 checkpoint009 checkpoint010 segment009 ?_
  refine ScanVerified.step 313 16 367 checkpoint010 checkpoint011 segment010 ?_
  refine ScanVerified.step 329 16 351 checkpoint011 checkpoint012 segment011 ?_
  refine ScanVerified.step 345 16 335 checkpoint012 checkpoint013 segment012 ?_
  refine ScanVerified.step 361 16 319 checkpoint013 checkpoint014 segment013 ?_
  refine ScanVerified.step 377 16 303 checkpoint014 checkpoint015 segment014 ?_
  refine ScanVerified.step 393 16 287 checkpoint015 checkpoint016 segment015 ?_
  refine ScanVerified.step 409 16 271 checkpoint016 checkpoint017 segment016 ?_
  refine ScanVerified.step 425 16 255 checkpoint017 checkpoint018 segment017 ?_
  refine ScanVerified.step 441 16 239 checkpoint018 checkpoint019 segment018 ?_
  refine ScanVerified.step 457 16 223 checkpoint019 checkpoint020 segment019 ?_
  refine ScanVerified.step 473 15 208 checkpoint020 checkpoint021 segment020 ?_
  refine ScanVerified.step 488 4 204 checkpoint021 checkpoint022 segment021 ?_
  refine ScanVerified.step 492 4 200 checkpoint022 checkpoint023 segment022 ?_
  refine ScanVerified.step 496 4 196 checkpoint023 checkpoint024 segment023 ?_
  refine ScanVerified.step 500 4 192 checkpoint024 checkpoint025 segment024 ?_
  refine ScanVerified.step 504 4 188 checkpoint025 checkpoint026 segment025 ?_
  refine ScanVerified.step 508 4 184 checkpoint026 checkpoint027 segment026 ?_
  refine ScanVerified.step 512 4 180 checkpoint027 checkpoint028 segment027 ?_
  refine ScanVerified.step 516 4 176 checkpoint028 checkpoint029 segment028 ?_
  refine ScanVerified.step 520 4 172 checkpoint029 checkpoint030 segment029 ?_
  refine ScanVerified.step 524 4 168 checkpoint030 checkpoint031 segment030 ?_
  refine ScanVerified.step 528 4 164 checkpoint031 checkpoint032 segment031 ?_
  refine ScanVerified.step 532 4 160 checkpoint032 checkpoint033 segment032 ?_
  refine ScanVerified.step 536 4 156 checkpoint033 checkpoint034 segment033 ?_
  refine ScanVerified.step 540 4 152 checkpoint034 checkpoint035 segment034 ?_
  refine ScanVerified.step 544 4 148 checkpoint035 checkpoint036 segment035 ?_
  refine ScanVerified.step 548 4 144 checkpoint036 checkpoint037 segment036 ?_
  refine ScanVerified.step 552 4 140 checkpoint037 checkpoint038 segment037 ?_
  refine ScanVerified.step 556 4 136 checkpoint038 checkpoint039 segment038 ?_
  refine ScanVerified.step 560 4 132 checkpoint039 checkpoint040 segment039 ?_
  refine ScanVerified.step 564 4 128 checkpoint040 checkpoint041 segment040 ?_
  refine ScanVerified.step 568 4 124 checkpoint041 checkpoint042 segment041 ?_
  refine ScanVerified.step 572 4 120 checkpoint042 checkpoint043 segment042 ?_
  refine ScanVerified.step 576 4 116 checkpoint043 checkpoint044 segment043 ?_
  refine ScanVerified.step 580 4 112 checkpoint044 checkpoint045 segment044 ?_
  refine ScanVerified.step 584 4 108 checkpoint045 checkpoint046 segment045 ?_
  refine ScanVerified.step 588 4 104 checkpoint046 checkpoint047 segment046 ?_
  refine ScanVerified.step 592 4 100 checkpoint047 checkpoint048 segment047 ?_
  refine ScanVerified.step 596 4 96 checkpoint048 checkpoint049 segment048 ?_
  refine ScanVerified.step 600 4 92 checkpoint049 checkpoint050 segment049 ?_
  refine ScanVerified.step 604 4 88 checkpoint050 checkpoint051 segment050 ?_
  refine ScanVerified.step 608 4 84 checkpoint051 checkpoint052 segment051 ?_
  refine ScanVerified.step 612 4 80 checkpoint052 checkpoint053 segment052 ?_
  refine ScanVerified.step 616 4 76 checkpoint053 checkpoint054 segment053 ?_
  refine ScanVerified.step 620 4 72 checkpoint054 checkpoint055 segment054 ?_
  refine ScanVerified.step 624 4 68 checkpoint055 checkpoint056 segment055 ?_
  refine ScanVerified.step 628 4 64 checkpoint056 checkpoint057 segment056 ?_
  refine ScanVerified.step 632 4 60 checkpoint057 checkpoint058 segment057 ?_
  refine ScanVerified.step 636 4 56 checkpoint058 checkpoint059 segment058 ?_
  refine ScanVerified.step 640 4 52 checkpoint059 checkpoint060 segment059 ?_
  refine ScanVerified.step 644 4 48 checkpoint060 checkpoint061 segment060 ?_
  refine ScanVerified.step 648 4 44 checkpoint061 checkpoint062 segment061 ?_
  refine ScanVerified.step 652 4 40 checkpoint062 checkpoint063 segment062 ?_
  refine ScanVerified.step 656 4 36 checkpoint063 checkpoint064 segment063 ?_
  refine ScanVerified.step 660 4 32 checkpoint064 checkpoint065 segment064 ?_
  refine ScanVerified.step 664 4 28 checkpoint065 checkpoint066 segment065 ?_
  refine ScanVerified.step 668 4 24 checkpoint066 checkpoint067 segment066 ?_
  refine ScanVerified.step 672 4 20 checkpoint067 checkpoint068 segment067 ?_
  refine ScanVerified.step 676 4 16 checkpoint068 checkpoint069 segment068 ?_
  refine ScanVerified.step 680 4 12 checkpoint069 checkpoint070 segment069 ?_
  refine ScanVerified.step 684 4 8 checkpoint070 checkpoint071 segment070 ?_
  refine ScanVerified.step 688 4 4 checkpoint071 checkpoint072 segment071 ?_
  refine ScanVerified.step 692 4 0 checkpoint072 checkpoint073 segment072 ?_
  exact ScanVerified.last 696 checkpoint073 last_ok

end Second.Flow.Compact.Data04
