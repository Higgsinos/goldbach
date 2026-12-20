import Second.Flow.ProfileData06Part06

namespace Second.Flow.Compact.Data06
open Second.Early
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem verified : compactGroupCheck 502 8 8 29 376 requests=true := by
  apply compactGroup_of_segments 502 8 8 376 requests ⟨checkpoint000.up,checkpoint000.down⟩ head_ok fast_ok
  refine ScanVerified.step 38 8 330 checkpoint000 checkpoint001 segment000 ?_
  refine ScanVerified.step 46 8 322 checkpoint001 checkpoint002 segment001 ?_
  refine ScanVerified.step 54 8 314 checkpoint002 checkpoint003 segment002 ?_
  refine ScanVerified.step 62 8 306 checkpoint003 checkpoint004 segment003 ?_
  refine ScanVerified.step 70 8 298 checkpoint004 checkpoint005 segment004 ?_
  refine ScanVerified.step 78 8 290 checkpoint005 checkpoint006 segment005 ?_
  refine ScanVerified.step 86 8 282 checkpoint006 checkpoint007 segment006 ?_
  refine ScanVerified.step 94 8 274 checkpoint007 checkpoint008 segment007 ?_
  refine ScanVerified.step 102 8 266 checkpoint008 checkpoint009 segment008 ?_
  refine ScanVerified.step 110 8 258 checkpoint009 checkpoint010 segment009 ?_
  refine ScanVerified.step 118 8 250 checkpoint010 checkpoint011 segment010 ?_
  refine ScanVerified.step 126 8 242 checkpoint011 checkpoint012 segment011 ?_
  refine ScanVerified.step 134 8 234 checkpoint012 checkpoint013 segment012 ?_
  refine ScanVerified.step 142 8 226 checkpoint013 checkpoint014 segment013 ?_
  refine ScanVerified.step 150 8 218 checkpoint014 checkpoint015 segment014 ?_
  refine ScanVerified.step 158 8 210 checkpoint015 checkpoint016 segment015 ?_
  refine ScanVerified.step 166 8 202 checkpoint016 checkpoint017 segment016 ?_
  refine ScanVerified.step 174 8 194 checkpoint017 checkpoint018 segment017 ?_
  refine ScanVerified.step 182 8 186 checkpoint018 checkpoint019 segment018 ?_
  refine ScanVerified.step 190 8 178 checkpoint019 checkpoint020 segment019 ?_
  refine ScanVerified.step 198 8 170 checkpoint020 checkpoint021 segment020 ?_
  refine ScanVerified.step 206 8 162 checkpoint021 checkpoint022 segment021 ?_
  refine ScanVerified.step 214 8 154 checkpoint022 checkpoint023 segment022 ?_
  refine ScanVerified.step 222 8 146 checkpoint023 checkpoint024 segment023 ?_
  refine ScanVerified.step 230 8 138 checkpoint024 checkpoint025 segment024 ?_
  refine ScanVerified.step 238 8 130 checkpoint025 checkpoint026 segment025 ?_
  refine ScanVerified.step 246 8 122 checkpoint026 checkpoint027 segment026 ?_
  refine ScanVerified.step 254 8 114 checkpoint027 checkpoint028 segment027 ?_
  refine ScanVerified.step 262 6 108 checkpoint028 checkpoint029 segment028 ?_
  refine ScanVerified.step 268 4 104 checkpoint029 checkpoint030 segment029 ?_
  refine ScanVerified.step 272 4 100 checkpoint030 checkpoint031 segment030 ?_
  refine ScanVerified.step 276 4 96 checkpoint031 checkpoint032 segment031 ?_
  refine ScanVerified.step 280 4 92 checkpoint032 checkpoint033 segment032 ?_
  refine ScanVerified.step 284 4 88 checkpoint033 checkpoint034 segment033 ?_
  refine ScanVerified.step 288 4 84 checkpoint034 checkpoint035 segment034 ?_
  refine ScanVerified.step 292 4 80 checkpoint035 checkpoint036 segment035 ?_
  refine ScanVerified.step 296 4 76 checkpoint036 checkpoint037 segment036 ?_
  refine ScanVerified.step 300 4 72 checkpoint037 checkpoint038 segment037 ?_
  refine ScanVerified.step 304 4 68 checkpoint038 checkpoint039 segment038 ?_
  refine ScanVerified.step 308 4 64 checkpoint039 checkpoint040 segment039 ?_
  refine ScanVerified.step 312 4 60 checkpoint040 checkpoint041 segment040 ?_
  refine ScanVerified.step 316 4 56 checkpoint041 checkpoint042 segment041 ?_
  refine ScanVerified.step 320 4 52 checkpoint042 checkpoint043 segment042 ?_
  refine ScanVerified.step 324 4 48 checkpoint043 checkpoint044 segment043 ?_
  refine ScanVerified.step 328 8 40 checkpoint044 checkpoint045 segment044 ?_
  refine ScanVerified.step 336 4 36 checkpoint045 checkpoint046 segment045 ?_
  refine ScanVerified.step 340 8 28 checkpoint046 checkpoint047 segment046 ?_
  refine ScanVerified.step 348 4 24 checkpoint047 checkpoint048 segment047 ?_
  refine ScanVerified.step 352 8 16 checkpoint048 checkpoint049 segment048 ?_
  refine ScanVerified.step 360 4 12 checkpoint049 checkpoint050 segment049 ?_
  refine ScanVerified.step 364 8 4 checkpoint050 checkpoint051 segment050 ?_
  refine ScanVerified.step 372 4 0 checkpoint051 checkpoint052 segment051 ?_
  exact ScanVerified.last 376 checkpoint052 last_ok

end Second.Flow.Compact.Data06
