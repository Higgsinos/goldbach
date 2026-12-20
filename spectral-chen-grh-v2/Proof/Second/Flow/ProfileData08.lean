import Second.Flow.ProfileData08Part20

namespace Second.Flow.Compact.Data08
open Second.Early
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem verified : compactGroupCheck 1600 4 2 29 604 requests=true := by
  apply compactGroup_of_segments 1600 4 2 604 requests ⟨checkpoint000.up,checkpoint000.down⟩ head_ok fast_ok
  refine ScanVerified.step 19 8 577 checkpoint000 checkpoint001 segment000 ?_
  refine ScanVerified.step 27 8 569 checkpoint001 checkpoint002 segment001 ?_
  refine ScanVerified.step 35 8 561 checkpoint002 checkpoint003 segment002 ?_
  refine ScanVerified.step 43 8 553 checkpoint003 checkpoint004 segment003 ?_
  refine ScanVerified.step 51 8 545 checkpoint004 checkpoint005 segment004 ?_
  refine ScanVerified.step 59 8 537 checkpoint005 checkpoint006 segment005 ?_
  refine ScanVerified.step 67 8 529 checkpoint006 checkpoint007 segment006 ?_
  refine ScanVerified.step 75 8 521 checkpoint007 checkpoint008 segment007 ?_
  refine ScanVerified.step 83 8 513 checkpoint008 checkpoint009 segment008 ?_
  refine ScanVerified.step 91 8 505 checkpoint009 checkpoint010 segment009 ?_
  refine ScanVerified.step 99 8 497 checkpoint010 checkpoint011 segment010 ?_
  refine ScanVerified.step 107 8 489 checkpoint011 checkpoint012 segment011 ?_
  refine ScanVerified.step 115 8 481 checkpoint012 checkpoint013 segment012 ?_
  refine ScanVerified.step 123 8 473 checkpoint013 checkpoint014 segment013 ?_
  refine ScanVerified.step 131 8 465 checkpoint014 checkpoint015 segment014 ?_
  refine ScanVerified.step 139 8 457 checkpoint015 checkpoint016 segment015 ?_
  refine ScanVerified.step 147 8 449 checkpoint016 checkpoint017 segment016 ?_
  refine ScanVerified.step 155 8 441 checkpoint017 checkpoint018 segment017 ?_
  refine ScanVerified.step 163 8 433 checkpoint018 checkpoint019 segment018 ?_
  refine ScanVerified.step 171 8 425 checkpoint019 checkpoint020 segment019 ?_
  refine ScanVerified.step 179 8 417 checkpoint020 checkpoint021 segment020 ?_
  refine ScanVerified.step 187 8 409 checkpoint021 checkpoint022 segment021 ?_
  refine ScanVerified.step 195 8 401 checkpoint022 checkpoint023 segment022 ?_
  refine ScanVerified.step 203 8 393 checkpoint023 checkpoint024 segment023 ?_
  refine ScanVerified.step 211 8 385 checkpoint024 checkpoint025 segment024 ?_
  refine ScanVerified.step 219 8 377 checkpoint025 checkpoint026 segment025 ?_
  refine ScanVerified.step 227 8 369 checkpoint026 checkpoint027 segment026 ?_
  refine ScanVerified.step 235 8 361 checkpoint027 checkpoint028 segment027 ?_
  refine ScanVerified.step 243 8 353 checkpoint028 checkpoint029 segment028 ?_
  refine ScanVerified.step 251 8 345 checkpoint029 checkpoint030 segment029 ?_
  refine ScanVerified.step 259 8 337 checkpoint030 checkpoint031 segment030 ?_
  refine ScanVerified.step 267 8 329 checkpoint031 checkpoint032 segment031 ?_
  refine ScanVerified.step 275 8 321 checkpoint032 checkpoint033 segment032 ?_
  refine ScanVerified.step 283 8 313 checkpoint033 checkpoint034 segment033 ?_
  refine ScanVerified.step 291 8 305 checkpoint034 checkpoint035 segment034 ?_
  refine ScanVerified.step 299 8 297 checkpoint035 checkpoint036 segment035 ?_
  refine ScanVerified.step 307 8 289 checkpoint036 checkpoint037 segment036 ?_
  refine ScanVerified.step 315 8 281 checkpoint037 checkpoint038 segment037 ?_
  refine ScanVerified.step 323 8 273 checkpoint038 checkpoint039 segment038 ?_
  refine ScanVerified.step 331 8 265 checkpoint039 checkpoint040 segment039 ?_
  refine ScanVerified.step 339 5 260 checkpoint040 checkpoint041 segment040 ?_
  refine ScanVerified.step 344 4 256 checkpoint041 checkpoint042 segment041 ?_
  refine ScanVerified.step 348 4 252 checkpoint042 checkpoint043 segment042 ?_
  refine ScanVerified.step 352 4 248 checkpoint043 checkpoint044 segment043 ?_
  refine ScanVerified.step 356 4 244 checkpoint044 checkpoint045 segment044 ?_
  refine ScanVerified.step 360 4 240 checkpoint045 checkpoint046 segment045 ?_
  refine ScanVerified.step 364 4 236 checkpoint046 checkpoint047 segment046 ?_
  refine ScanVerified.step 368 4 232 checkpoint047 checkpoint048 segment047 ?_
  refine ScanVerified.step 372 4 228 checkpoint048 checkpoint049 segment048 ?_
  refine ScanVerified.step 376 8 220 checkpoint049 checkpoint050 segment049 ?_
  refine ScanVerified.step 384 4 216 checkpoint050 checkpoint051 segment050 ?_
  refine ScanVerified.step 388 8 208 checkpoint051 checkpoint052 segment051 ?_
  refine ScanVerified.step 396 8 200 checkpoint052 checkpoint053 segment052 ?_
  refine ScanVerified.step 404 8 192 checkpoint053 checkpoint054 segment053 ?_
  refine ScanVerified.step 412 8 184 checkpoint054 checkpoint055 segment054 ?_
  refine ScanVerified.step 420 8 176 checkpoint055 checkpoint056 segment055 ?_
  refine ScanVerified.step 428 8 168 checkpoint056 checkpoint057 segment056 ?_
  refine ScanVerified.step 436 8 160 checkpoint057 checkpoint058 segment057 ?_
  refine ScanVerified.step 444 8 152 checkpoint058 checkpoint059 segment058 ?_
  refine ScanVerified.step 452 8 144 checkpoint059 checkpoint060 segment059 ?_
  refine ScanVerified.step 460 8 136 checkpoint060 checkpoint061 segment060 ?_
  refine ScanVerified.step 468 8 128 checkpoint061 checkpoint062 segment061 ?_
  refine ScanVerified.step 476 4 124 checkpoint062 checkpoint063 segment062 ?_
  refine ScanVerified.step 480 8 116 checkpoint063 checkpoint064 segment063 ?_
  refine ScanVerified.step 488 8 108 checkpoint064 checkpoint065 segment064 ?_
  refine ScanVerified.step 496 8 100 checkpoint065 checkpoint066 segment065 ?_
  refine ScanVerified.step 504 8 92 checkpoint066 checkpoint067 segment066 ?_
  refine ScanVerified.step 512 8 84 checkpoint067 checkpoint068 segment067 ?_
  refine ScanVerified.step 520 8 76 checkpoint068 checkpoint069 segment068 ?_
  refine ScanVerified.step 528 8 68 checkpoint069 checkpoint070 segment069 ?_
  refine ScanVerified.step 536 8 60 checkpoint070 checkpoint071 segment070 ?_
  refine ScanVerified.step 544 8 52 checkpoint071 checkpoint072 segment071 ?_
  refine ScanVerified.step 552 8 44 checkpoint072 checkpoint073 segment072 ?_
  refine ScanVerified.step 560 8 36 checkpoint073 checkpoint074 segment073 ?_
  refine ScanVerified.step 568 8 28 checkpoint074 checkpoint075 segment074 ?_
  refine ScanVerified.step 576 4 24 checkpoint075 checkpoint076 segment075 ?_
  refine ScanVerified.step 580 8 16 checkpoint076 checkpoint077 segment076 ?_
  refine ScanVerified.step 588 8 8 checkpoint077 checkpoint078 segment077 ?_
  refine ScanVerified.step 596 8 0 checkpoint078 checkpoint079 segment078 ?_
  exact ScanVerified.last 604 checkpoint079 last_ok

end Second.Flow.Compact.Data08
