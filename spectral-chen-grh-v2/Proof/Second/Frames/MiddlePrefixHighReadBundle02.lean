import Second.Frames.MiddlePrefixHighData16
import Second.Frames.MiddlePrefixHighData17
import Second.Frames.MiddlePrefixHighData18
import Second.Frames.MiddlePrefixHighData19
import Second.Frames.MiddlePrefixHighData20
import Second.Frames.MiddlePrefixHighData21
import Second.Frames.MiddlePrefixHighData22
import Second.Frames.MiddlePrefixHighData23
import Second.Frames.MiddlePrefixHighReadBundle01
namespace Second.Frames.MiddlePrefixHigh
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000


theorem seed384_valid : seed384.valid := by
  have h : seed384=block383.getLastD seed383 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed383_valid checked383_ordinary
theorem checked384_ordinary : PrefixTicket.check seed384 block384=true := PrefixTicket.fastVectorCheck_implies checked384
theorem block384_valid : ∀ r∈block384,r.valid := PrefixTicket.checked_valid seed384_valid checked384_ordinary

theorem seed385_valid : seed385.valid := by
  have h : seed385=block384.getLastD seed384 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed384_valid checked384_ordinary
theorem checked385_ordinary : PrefixTicket.check seed385 block385=true := PrefixTicket.fastVectorCheck_implies checked385
theorem block385_valid : ∀ r∈block385,r.valid := PrefixTicket.checked_valid seed385_valid checked385_ordinary

theorem seed386_valid : seed386.valid := by
  have h : seed386=block385.getLastD seed385 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed385_valid checked385_ordinary
theorem checked386_ordinary : PrefixTicket.check seed386 block386=true := PrefixTicket.fastVectorCheck_implies checked386
theorem block386_valid : ∀ r∈block386,r.valid := PrefixTicket.checked_valid seed386_valid checked386_ordinary

theorem seed387_valid : seed387.valid := by
  have h : seed387=block386.getLastD seed386 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed386_valid checked386_ordinary
theorem checked387_ordinary : PrefixTicket.check seed387 block387=true := PrefixTicket.fastVectorCheck_implies checked387
theorem block387_valid : ∀ r∈block387,r.valid := PrefixTicket.checked_valid seed387_valid checked387_ordinary

theorem seed388_valid : seed388.valid := by
  have h : seed388=block387.getLastD seed387 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed387_valid checked387_ordinary
theorem checked388_ordinary : PrefixTicket.check seed388 block388=true := PrefixTicket.fastVectorCheck_implies checked388
theorem block388_valid : ∀ r∈block388,r.valid := PrefixTicket.checked_valid seed388_valid checked388_ordinary

theorem seed389_valid : seed389.valid := by
  have h : seed389=block388.getLastD seed388 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed388_valid checked388_ordinary
theorem checked389_ordinary : PrefixTicket.check seed389 block389=true := PrefixTicket.fastVectorCheck_implies checked389
theorem block389_valid : ∀ r∈block389,r.valid := PrefixTicket.checked_valid seed389_valid checked389_ordinary

theorem seed390_valid : seed390.valid := by
  have h : seed390=block389.getLastD seed389 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed389_valid checked389_ordinary
theorem checked390_ordinary : PrefixTicket.check seed390 block390=true := PrefixTicket.fastVectorCheck_implies checked390
theorem block390_valid : ∀ r∈block390,r.valid := PrefixTicket.checked_valid seed390_valid checked390_ordinary

theorem seed391_valid : seed391.valid := by
  have h : seed391=block390.getLastD seed390 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed390_valid checked390_ordinary
theorem checked391_ordinary : PrefixTicket.check seed391 block391=true := PrefixTicket.fastVectorCheck_implies checked391
theorem block391_valid : ∀ r∈block391,r.valid := PrefixTicket.checked_valid seed391_valid checked391_ordinary

theorem seed392_valid : seed392.valid := by
  have h : seed392=block391.getLastD seed391 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed391_valid checked391_ordinary
theorem checked392_ordinary : PrefixTicket.check seed392 block392=true := PrefixTicket.fastVectorCheck_implies checked392
theorem block392_valid : ∀ r∈block392,r.valid := PrefixTicket.checked_valid seed392_valid checked392_ordinary

theorem seed393_valid : seed393.valid := by
  have h : seed393=block392.getLastD seed392 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed392_valid checked392_ordinary
theorem checked393_ordinary : PrefixTicket.check seed393 block393=true := PrefixTicket.fastVectorCheck_implies checked393
theorem block393_valid : ∀ r∈block393,r.valid := PrefixTicket.checked_valid seed393_valid checked393_ordinary

theorem seed394_valid : seed394.valid := by
  have h : seed394=block393.getLastD seed393 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed393_valid checked393_ordinary
theorem checked394_ordinary : PrefixTicket.check seed394 block394=true := PrefixTicket.fastVectorCheck_implies checked394
theorem block394_valid : ∀ r∈block394,r.valid := PrefixTicket.checked_valid seed394_valid checked394_ordinary

theorem seed395_valid : seed395.valid := by
  have h : seed395=block394.getLastD seed394 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed394_valid checked394_ordinary
theorem checked395_ordinary : PrefixTicket.check seed395 block395=true := PrefixTicket.fastVectorCheck_implies checked395
theorem block395_valid : ∀ r∈block395,r.valid := PrefixTicket.checked_valid seed395_valid checked395_ordinary

theorem seed396_valid : seed396.valid := by
  have h : seed396=block395.getLastD seed395 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed395_valid checked395_ordinary
theorem checked396_ordinary : PrefixTicket.check seed396 block396=true := PrefixTicket.fastVectorCheck_implies checked396
theorem block396_valid : ∀ r∈block396,r.valid := PrefixTicket.checked_valid seed396_valid checked396_ordinary

theorem seed397_valid : seed397.valid := by
  have h : seed397=block396.getLastD seed396 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed396_valid checked396_ordinary
theorem checked397_ordinary : PrefixTicket.check seed397 block397=true := PrefixTicket.fastVectorCheck_implies checked397
theorem block397_valid : ∀ r∈block397,r.valid := PrefixTicket.checked_valid seed397_valid checked397_ordinary

theorem seed398_valid : seed398.valid := by
  have h : seed398=block397.getLastD seed397 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed397_valid checked397_ordinary
theorem checked398_ordinary : PrefixTicket.check seed398 block398=true := PrefixTicket.fastVectorCheck_implies checked398
theorem block398_valid : ∀ r∈block398,r.valid := PrefixTicket.checked_valid seed398_valid checked398_ordinary

theorem seed399_valid : seed399.valid := by
  have h : seed399=block398.getLastD seed398 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed398_valid checked398_ordinary
theorem checked399_ordinary : PrefixTicket.check seed399 block399=true := PrefixTicket.fastVectorCheck_implies checked399
theorem block399_valid : ∀ r∈block399,r.valid := PrefixTicket.checked_valid seed399_valid checked399_ordinary

theorem seed400_valid : seed400.valid := by
  have h : seed400=block399.getLastD seed399 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed399_valid checked399_ordinary
theorem checked400_ordinary : PrefixTicket.check seed400 block400=true := PrefixTicket.fastVectorCheck_implies checked400
theorem block400_valid : ∀ r∈block400,r.valid := PrefixTicket.checked_valid seed400_valid checked400_ordinary

theorem seed401_valid : seed401.valid := by
  have h : seed401=block400.getLastD seed400 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed400_valid checked400_ordinary
theorem checked401_ordinary : PrefixTicket.check seed401 block401=true := PrefixTicket.fastVectorCheck_implies checked401
theorem block401_valid : ∀ r∈block401,r.valid := PrefixTicket.checked_valid seed401_valid checked401_ordinary

theorem seed402_valid : seed402.valid := by
  have h : seed402=block401.getLastD seed401 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed401_valid checked401_ordinary
theorem checked402_ordinary : PrefixTicket.check seed402 block402=true := PrefixTicket.fastVectorCheck_implies checked402
theorem block402_valid : ∀ r∈block402,r.valid := PrefixTicket.checked_valid seed402_valid checked402_ordinary

theorem seed403_valid : seed403.valid := by
  have h : seed403=block402.getLastD seed402 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed402_valid checked402_ordinary
theorem checked403_ordinary : PrefixTicket.check seed403 block403=true := PrefixTicket.fastVectorCheck_implies checked403
theorem block403_valid : ∀ r∈block403,r.valid := PrefixTicket.checked_valid seed403_valid checked403_ordinary

theorem seed404_valid : seed404.valid := by
  have h : seed404=block403.getLastD seed403 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed403_valid checked403_ordinary
theorem checked404_ordinary : PrefixTicket.check seed404 block404=true := PrefixTicket.fastVectorCheck_implies checked404
theorem block404_valid : ∀ r∈block404,r.valid := PrefixTicket.checked_valid seed404_valid checked404_ordinary

theorem seed405_valid : seed405.valid := by
  have h : seed405=block404.getLastD seed404 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed404_valid checked404_ordinary
theorem checked405_ordinary : PrefixTicket.check seed405 block405=true := PrefixTicket.fastVectorCheck_implies checked405
theorem block405_valid : ∀ r∈block405,r.valid := PrefixTicket.checked_valid seed405_valid checked405_ordinary

theorem seed406_valid : seed406.valid := by
  have h : seed406=block405.getLastD seed405 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed405_valid checked405_ordinary
theorem checked406_ordinary : PrefixTicket.check seed406 block406=true := PrefixTicket.fastVectorCheck_implies checked406
theorem block406_valid : ∀ r∈block406,r.valid := PrefixTicket.checked_valid seed406_valid checked406_ordinary

theorem seed407_valid : seed407.valid := by
  have h : seed407=block406.getLastD seed406 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed406_valid checked406_ordinary
theorem checked407_ordinary : PrefixTicket.check seed407 block407=true := PrefixTicket.fastVectorCheck_implies checked407
theorem block407_valid : ∀ r∈block407,r.valid := PrefixTicket.checked_valid seed407_valid checked407_ordinary

def group16 : List PrefixTicket := (block384 ++ (block385 ++ (block386 ++ (block387 ++ (block388 ++ (block389 ++ (block390 ++ (block391 ++ (block392 ++ (block393 ++ (block394 ++ (block395 ++ (block396 ++ (block397 ++ (block398 ++ (block399 ++ (block400 ++ (block401 ++ (block402 ++ (block403 ++ (block404 ++ (block405 ++ (block406 ++ block407)))))))))))))))))))))))
theorem group16_valid : ∀ r∈group16,r.valid := appendValid block384_valid (appendValid block385_valid (appendValid block386_valid (appendValid block387_valid (appendValid block388_valid (appendValid block389_valid (appendValid block390_valid (appendValid block391_valid (appendValid block392_valid (appendValid block393_valid (appendValid block394_valid (appendValid block395_valid (appendValid block396_valid (appendValid block397_valid (appendValid block398_valid (appendValid block399_valid (appendValid block400_valid (appendValid block401_valid (appendValid block402_valid (appendValid block403_valid (appendValid block404_valid (appendValid block405_valid (appendValid block406_valid (block407_valid)))))))))))))))))))))))



theorem seed408_valid : seed408.valid := by
  have h : seed408=block407.getLastD seed407 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed407_valid checked407_ordinary
theorem checked408_ordinary : PrefixTicket.check seed408 block408=true := PrefixTicket.fastVectorCheck_implies checked408
theorem block408_valid : ∀ r∈block408,r.valid := PrefixTicket.checked_valid seed408_valid checked408_ordinary

theorem seed409_valid : seed409.valid := by
  have h : seed409=block408.getLastD seed408 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed408_valid checked408_ordinary
theorem checked409_ordinary : PrefixTicket.check seed409 block409=true := PrefixTicket.fastVectorCheck_implies checked409
theorem block409_valid : ∀ r∈block409,r.valid := PrefixTicket.checked_valid seed409_valid checked409_ordinary

theorem seed410_valid : seed410.valid := by
  have h : seed410=block409.getLastD seed409 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed409_valid checked409_ordinary
theorem checked410_ordinary : PrefixTicket.check seed410 block410=true := PrefixTicket.fastVectorCheck_implies checked410
theorem block410_valid : ∀ r∈block410,r.valid := PrefixTicket.checked_valid seed410_valid checked410_ordinary

theorem seed411_valid : seed411.valid := by
  have h : seed411=block410.getLastD seed410 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed410_valid checked410_ordinary
theorem checked411_ordinary : PrefixTicket.check seed411 block411=true := PrefixTicket.fastVectorCheck_implies checked411
theorem block411_valid : ∀ r∈block411,r.valid := PrefixTicket.checked_valid seed411_valid checked411_ordinary

theorem seed412_valid : seed412.valid := by
  have h : seed412=block411.getLastD seed411 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed411_valid checked411_ordinary
theorem checked412_ordinary : PrefixTicket.check seed412 block412=true := PrefixTicket.fastVectorCheck_implies checked412
theorem block412_valid : ∀ r∈block412,r.valid := PrefixTicket.checked_valid seed412_valid checked412_ordinary

theorem seed413_valid : seed413.valid := by
  have h : seed413=block412.getLastD seed412 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed412_valid checked412_ordinary
theorem checked413_ordinary : PrefixTicket.check seed413 block413=true := PrefixTicket.fastVectorCheck_implies checked413
theorem block413_valid : ∀ r∈block413,r.valid := PrefixTicket.checked_valid seed413_valid checked413_ordinary

theorem seed414_valid : seed414.valid := by
  have h : seed414=block413.getLastD seed413 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed413_valid checked413_ordinary
theorem checked414_ordinary : PrefixTicket.check seed414 block414=true := PrefixTicket.fastVectorCheck_implies checked414
theorem block414_valid : ∀ r∈block414,r.valid := PrefixTicket.checked_valid seed414_valid checked414_ordinary

theorem seed415_valid : seed415.valid := by
  have h : seed415=block414.getLastD seed414 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed414_valid checked414_ordinary
theorem checked415_ordinary : PrefixTicket.check seed415 block415=true := PrefixTicket.fastVectorCheck_implies checked415
theorem block415_valid : ∀ r∈block415,r.valid := PrefixTicket.checked_valid seed415_valid checked415_ordinary

theorem seed416_valid : seed416.valid := by
  have h : seed416=block415.getLastD seed415 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed415_valid checked415_ordinary
theorem checked416_ordinary : PrefixTicket.check seed416 block416=true := PrefixTicket.fastVectorCheck_implies checked416
theorem block416_valid : ∀ r∈block416,r.valid := PrefixTicket.checked_valid seed416_valid checked416_ordinary

theorem seed417_valid : seed417.valid := by
  have h : seed417=block416.getLastD seed416 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed416_valid checked416_ordinary
theorem checked417_ordinary : PrefixTicket.check seed417 block417=true := PrefixTicket.fastVectorCheck_implies checked417
theorem block417_valid : ∀ r∈block417,r.valid := PrefixTicket.checked_valid seed417_valid checked417_ordinary

theorem seed418_valid : seed418.valid := by
  have h : seed418=block417.getLastD seed417 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed417_valid checked417_ordinary
theorem checked418_ordinary : PrefixTicket.check seed418 block418=true := PrefixTicket.fastVectorCheck_implies checked418
theorem block418_valid : ∀ r∈block418,r.valid := PrefixTicket.checked_valid seed418_valid checked418_ordinary

theorem seed419_valid : seed419.valid := by
  have h : seed419=block418.getLastD seed418 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed418_valid checked418_ordinary
theorem checked419_ordinary : PrefixTicket.check seed419 block419=true := PrefixTicket.fastVectorCheck_implies checked419
theorem block419_valid : ∀ r∈block419,r.valid := PrefixTicket.checked_valid seed419_valid checked419_ordinary

theorem seed420_valid : seed420.valid := by
  have h : seed420=block419.getLastD seed419 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed419_valid checked419_ordinary
theorem checked420_ordinary : PrefixTicket.check seed420 block420=true := PrefixTicket.fastVectorCheck_implies checked420
theorem block420_valid : ∀ r∈block420,r.valid := PrefixTicket.checked_valid seed420_valid checked420_ordinary

theorem seed421_valid : seed421.valid := by
  have h : seed421=block420.getLastD seed420 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed420_valid checked420_ordinary
theorem checked421_ordinary : PrefixTicket.check seed421 block421=true := PrefixTicket.fastVectorCheck_implies checked421
theorem block421_valid : ∀ r∈block421,r.valid := PrefixTicket.checked_valid seed421_valid checked421_ordinary

theorem seed422_valid : seed422.valid := by
  have h : seed422=block421.getLastD seed421 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed421_valid checked421_ordinary
theorem checked422_ordinary : PrefixTicket.check seed422 block422=true := PrefixTicket.fastVectorCheck_implies checked422
theorem block422_valid : ∀ r∈block422,r.valid := PrefixTicket.checked_valid seed422_valid checked422_ordinary

theorem seed423_valid : seed423.valid := by
  have h : seed423=block422.getLastD seed422 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed422_valid checked422_ordinary
theorem checked423_ordinary : PrefixTicket.check seed423 block423=true := PrefixTicket.fastVectorCheck_implies checked423
theorem block423_valid : ∀ r∈block423,r.valid := PrefixTicket.checked_valid seed423_valid checked423_ordinary

theorem seed424_valid : seed424.valid := by
  have h : seed424=block423.getLastD seed423 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed423_valid checked423_ordinary
theorem checked424_ordinary : PrefixTicket.check seed424 block424=true := PrefixTicket.fastVectorCheck_implies checked424
theorem block424_valid : ∀ r∈block424,r.valid := PrefixTicket.checked_valid seed424_valid checked424_ordinary

theorem seed425_valid : seed425.valid := by
  have h : seed425=block424.getLastD seed424 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed424_valid checked424_ordinary
theorem checked425_ordinary : PrefixTicket.check seed425 block425=true := PrefixTicket.fastVectorCheck_implies checked425
theorem block425_valid : ∀ r∈block425,r.valid := PrefixTicket.checked_valid seed425_valid checked425_ordinary

theorem seed426_valid : seed426.valid := by
  have h : seed426=block425.getLastD seed425 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed425_valid checked425_ordinary
theorem checked426_ordinary : PrefixTicket.check seed426 block426=true := PrefixTicket.fastVectorCheck_implies checked426
theorem block426_valid : ∀ r∈block426,r.valid := PrefixTicket.checked_valid seed426_valid checked426_ordinary

theorem seed427_valid : seed427.valid := by
  have h : seed427=block426.getLastD seed426 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed426_valid checked426_ordinary
theorem checked427_ordinary : PrefixTicket.check seed427 block427=true := PrefixTicket.fastVectorCheck_implies checked427
theorem block427_valid : ∀ r∈block427,r.valid := PrefixTicket.checked_valid seed427_valid checked427_ordinary

theorem seed428_valid : seed428.valid := by
  have h : seed428=block427.getLastD seed427 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed427_valid checked427_ordinary
theorem checked428_ordinary : PrefixTicket.check seed428 block428=true := PrefixTicket.fastVectorCheck_implies checked428
theorem block428_valid : ∀ r∈block428,r.valid := PrefixTicket.checked_valid seed428_valid checked428_ordinary

theorem seed429_valid : seed429.valid := by
  have h : seed429=block428.getLastD seed428 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed428_valid checked428_ordinary
theorem checked429_ordinary : PrefixTicket.check seed429 block429=true := PrefixTicket.fastVectorCheck_implies checked429
theorem block429_valid : ∀ r∈block429,r.valid := PrefixTicket.checked_valid seed429_valid checked429_ordinary

theorem seed430_valid : seed430.valid := by
  have h : seed430=block429.getLastD seed429 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed429_valid checked429_ordinary
theorem checked430_ordinary : PrefixTicket.check seed430 block430=true := PrefixTicket.fastVectorCheck_implies checked430
theorem block430_valid : ∀ r∈block430,r.valid := PrefixTicket.checked_valid seed430_valid checked430_ordinary

theorem seed431_valid : seed431.valid := by
  have h : seed431=block430.getLastD seed430 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed430_valid checked430_ordinary
theorem checked431_ordinary : PrefixTicket.check seed431 block431=true := PrefixTicket.fastVectorCheck_implies checked431
theorem block431_valid : ∀ r∈block431,r.valid := PrefixTicket.checked_valid seed431_valid checked431_ordinary

def group17 : List PrefixTicket := (block408 ++ (block409 ++ (block410 ++ (block411 ++ (block412 ++ (block413 ++ (block414 ++ (block415 ++ (block416 ++ (block417 ++ (block418 ++ (block419 ++ (block420 ++ (block421 ++ (block422 ++ (block423 ++ (block424 ++ (block425 ++ (block426 ++ (block427 ++ (block428 ++ (block429 ++ (block430 ++ block431)))))))))))))))))))))))
theorem group17_valid : ∀ r∈group17,r.valid := appendValid block408_valid (appendValid block409_valid (appendValid block410_valid (appendValid block411_valid (appendValid block412_valid (appendValid block413_valid (appendValid block414_valid (appendValid block415_valid (appendValid block416_valid (appendValid block417_valid (appendValid block418_valid (appendValid block419_valid (appendValid block420_valid (appendValid block421_valid (appendValid block422_valid (appendValid block423_valid (appendValid block424_valid (appendValid block425_valid (appendValid block426_valid (appendValid block427_valid (appendValid block428_valid (appendValid block429_valid (appendValid block430_valid (block431_valid)))))))))))))))))))))))



theorem seed432_valid : seed432.valid := by
  have h : seed432=block431.getLastD seed431 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed431_valid checked431_ordinary
theorem checked432_ordinary : PrefixTicket.check seed432 block432=true := PrefixTicket.fastVectorCheck_implies checked432
theorem block432_valid : ∀ r∈block432,r.valid := PrefixTicket.checked_valid seed432_valid checked432_ordinary

theorem seed433_valid : seed433.valid := by
  have h : seed433=block432.getLastD seed432 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed432_valid checked432_ordinary
theorem checked433_ordinary : PrefixTicket.check seed433 block433=true := PrefixTicket.fastVectorCheck_implies checked433
theorem block433_valid : ∀ r∈block433,r.valid := PrefixTicket.checked_valid seed433_valid checked433_ordinary

theorem seed434_valid : seed434.valid := by
  have h : seed434=block433.getLastD seed433 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed433_valid checked433_ordinary
theorem checked434_ordinary : PrefixTicket.check seed434 block434=true := PrefixTicket.fastVectorCheck_implies checked434
theorem block434_valid : ∀ r∈block434,r.valid := PrefixTicket.checked_valid seed434_valid checked434_ordinary

theorem seed435_valid : seed435.valid := by
  have h : seed435=block434.getLastD seed434 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed434_valid checked434_ordinary
theorem checked435_ordinary : PrefixTicket.check seed435 block435=true := PrefixTicket.fastVectorCheck_implies checked435
theorem block435_valid : ∀ r∈block435,r.valid := PrefixTicket.checked_valid seed435_valid checked435_ordinary

theorem seed436_valid : seed436.valid := by
  have h : seed436=block435.getLastD seed435 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed435_valid checked435_ordinary
theorem checked436_ordinary : PrefixTicket.check seed436 block436=true := PrefixTicket.fastVectorCheck_implies checked436
theorem block436_valid : ∀ r∈block436,r.valid := PrefixTicket.checked_valid seed436_valid checked436_ordinary

theorem seed437_valid : seed437.valid := by
  have h : seed437=block436.getLastD seed436 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed436_valid checked436_ordinary
theorem checked437_ordinary : PrefixTicket.check seed437 block437=true := PrefixTicket.fastVectorCheck_implies checked437
theorem block437_valid : ∀ r∈block437,r.valid := PrefixTicket.checked_valid seed437_valid checked437_ordinary

theorem seed438_valid : seed438.valid := by
  have h : seed438=block437.getLastD seed437 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed437_valid checked437_ordinary
theorem checked438_ordinary : PrefixTicket.check seed438 block438=true := PrefixTicket.fastVectorCheck_implies checked438
theorem block438_valid : ∀ r∈block438,r.valid := PrefixTicket.checked_valid seed438_valid checked438_ordinary

theorem seed439_valid : seed439.valid := by
  have h : seed439=block438.getLastD seed438 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed438_valid checked438_ordinary
theorem checked439_ordinary : PrefixTicket.check seed439 block439=true := PrefixTicket.fastVectorCheck_implies checked439
theorem block439_valid : ∀ r∈block439,r.valid := PrefixTicket.checked_valid seed439_valid checked439_ordinary

theorem seed440_valid : seed440.valid := by
  have h : seed440=block439.getLastD seed439 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed439_valid checked439_ordinary
theorem checked440_ordinary : PrefixTicket.check seed440 block440=true := PrefixTicket.fastVectorCheck_implies checked440
theorem block440_valid : ∀ r∈block440,r.valid := PrefixTicket.checked_valid seed440_valid checked440_ordinary

theorem seed441_valid : seed441.valid := by
  have h : seed441=block440.getLastD seed440 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed440_valid checked440_ordinary
theorem checked441_ordinary : PrefixTicket.check seed441 block441=true := PrefixTicket.fastVectorCheck_implies checked441
theorem block441_valid : ∀ r∈block441,r.valid := PrefixTicket.checked_valid seed441_valid checked441_ordinary

theorem seed442_valid : seed442.valid := by
  have h : seed442=block441.getLastD seed441 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed441_valid checked441_ordinary
theorem checked442_ordinary : PrefixTicket.check seed442 block442=true := PrefixTicket.fastVectorCheck_implies checked442
theorem block442_valid : ∀ r∈block442,r.valid := PrefixTicket.checked_valid seed442_valid checked442_ordinary

theorem seed443_valid : seed443.valid := by
  have h : seed443=block442.getLastD seed442 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed442_valid checked442_ordinary
theorem checked443_ordinary : PrefixTicket.check seed443 block443=true := PrefixTicket.fastVectorCheck_implies checked443
theorem block443_valid : ∀ r∈block443,r.valid := PrefixTicket.checked_valid seed443_valid checked443_ordinary

theorem seed444_valid : seed444.valid := by
  have h : seed444=block443.getLastD seed443 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed443_valid checked443_ordinary
theorem checked444_ordinary : PrefixTicket.check seed444 block444=true := PrefixTicket.fastVectorCheck_implies checked444
theorem block444_valid : ∀ r∈block444,r.valid := PrefixTicket.checked_valid seed444_valid checked444_ordinary

theorem seed445_valid : seed445.valid := by
  have h : seed445=block444.getLastD seed444 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed444_valid checked444_ordinary
theorem checked445_ordinary : PrefixTicket.check seed445 block445=true := PrefixTicket.fastVectorCheck_implies checked445
theorem block445_valid : ∀ r∈block445,r.valid := PrefixTicket.checked_valid seed445_valid checked445_ordinary

theorem seed446_valid : seed446.valid := by
  have h : seed446=block445.getLastD seed445 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed445_valid checked445_ordinary
theorem checked446_ordinary : PrefixTicket.check seed446 block446=true := PrefixTicket.fastVectorCheck_implies checked446
theorem block446_valid : ∀ r∈block446,r.valid := PrefixTicket.checked_valid seed446_valid checked446_ordinary

theorem seed447_valid : seed447.valid := by
  have h : seed447=block446.getLastD seed446 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed446_valid checked446_ordinary
theorem checked447_ordinary : PrefixTicket.check seed447 block447=true := PrefixTicket.fastVectorCheck_implies checked447
theorem block447_valid : ∀ r∈block447,r.valid := PrefixTicket.checked_valid seed447_valid checked447_ordinary

theorem seed448_valid : seed448.valid := by
  have h : seed448=block447.getLastD seed447 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed447_valid checked447_ordinary
theorem checked448_ordinary : PrefixTicket.check seed448 block448=true := PrefixTicket.fastVectorCheck_implies checked448
theorem block448_valid : ∀ r∈block448,r.valid := PrefixTicket.checked_valid seed448_valid checked448_ordinary

theorem seed449_valid : seed449.valid := by
  have h : seed449=block448.getLastD seed448 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed448_valid checked448_ordinary
theorem checked449_ordinary : PrefixTicket.check seed449 block449=true := PrefixTicket.fastVectorCheck_implies checked449
theorem block449_valid : ∀ r∈block449,r.valid := PrefixTicket.checked_valid seed449_valid checked449_ordinary

theorem seed450_valid : seed450.valid := by
  have h : seed450=block449.getLastD seed449 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed449_valid checked449_ordinary
theorem checked450_ordinary : PrefixTicket.check seed450 block450=true := PrefixTicket.fastVectorCheck_implies checked450
theorem block450_valid : ∀ r∈block450,r.valid := PrefixTicket.checked_valid seed450_valid checked450_ordinary

theorem seed451_valid : seed451.valid := by
  have h : seed451=block450.getLastD seed450 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed450_valid checked450_ordinary
theorem checked451_ordinary : PrefixTicket.check seed451 block451=true := PrefixTicket.fastVectorCheck_implies checked451
theorem block451_valid : ∀ r∈block451,r.valid := PrefixTicket.checked_valid seed451_valid checked451_ordinary

theorem seed452_valid : seed452.valid := by
  have h : seed452=block451.getLastD seed451 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed451_valid checked451_ordinary
theorem checked452_ordinary : PrefixTicket.check seed452 block452=true := PrefixTicket.fastVectorCheck_implies checked452
theorem block452_valid : ∀ r∈block452,r.valid := PrefixTicket.checked_valid seed452_valid checked452_ordinary

theorem seed453_valid : seed453.valid := by
  have h : seed453=block452.getLastD seed452 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed452_valid checked452_ordinary
theorem checked453_ordinary : PrefixTicket.check seed453 block453=true := PrefixTicket.fastVectorCheck_implies checked453
theorem block453_valid : ∀ r∈block453,r.valid := PrefixTicket.checked_valid seed453_valid checked453_ordinary

theorem seed454_valid : seed454.valid := by
  have h : seed454=block453.getLastD seed453 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed453_valid checked453_ordinary
theorem checked454_ordinary : PrefixTicket.check seed454 block454=true := PrefixTicket.fastVectorCheck_implies checked454
theorem block454_valid : ∀ r∈block454,r.valid := PrefixTicket.checked_valid seed454_valid checked454_ordinary

theorem seed455_valid : seed455.valid := by
  have h : seed455=block454.getLastD seed454 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed454_valid checked454_ordinary
theorem checked455_ordinary : PrefixTicket.check seed455 block455=true := PrefixTicket.fastVectorCheck_implies checked455
theorem block455_valid : ∀ r∈block455,r.valid := PrefixTicket.checked_valid seed455_valid checked455_ordinary

def group18 : List PrefixTicket := (block432 ++ (block433 ++ (block434 ++ (block435 ++ (block436 ++ (block437 ++ (block438 ++ (block439 ++ (block440 ++ (block441 ++ (block442 ++ (block443 ++ (block444 ++ (block445 ++ (block446 ++ (block447 ++ (block448 ++ (block449 ++ (block450 ++ (block451 ++ (block452 ++ (block453 ++ (block454 ++ block455)))))))))))))))))))))))
theorem group18_valid : ∀ r∈group18,r.valid := appendValid block432_valid (appendValid block433_valid (appendValid block434_valid (appendValid block435_valid (appendValid block436_valid (appendValid block437_valid (appendValid block438_valid (appendValid block439_valid (appendValid block440_valid (appendValid block441_valid (appendValid block442_valid (appendValid block443_valid (appendValid block444_valid (appendValid block445_valid (appendValid block446_valid (appendValid block447_valid (appendValid block448_valid (appendValid block449_valid (appendValid block450_valid (appendValid block451_valid (appendValid block452_valid (appendValid block453_valid (appendValid block454_valid (block455_valid)))))))))))))))))))))))



theorem seed456_valid : seed456.valid := by
  have h : seed456=block455.getLastD seed455 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed455_valid checked455_ordinary
theorem checked456_ordinary : PrefixTicket.check seed456 block456=true := PrefixTicket.fastVectorCheck_implies checked456
theorem block456_valid : ∀ r∈block456,r.valid := PrefixTicket.checked_valid seed456_valid checked456_ordinary

theorem seed457_valid : seed457.valid := by
  have h : seed457=block456.getLastD seed456 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed456_valid checked456_ordinary
theorem checked457_ordinary : PrefixTicket.check seed457 block457=true := PrefixTicket.fastVectorCheck_implies checked457
theorem block457_valid : ∀ r∈block457,r.valid := PrefixTicket.checked_valid seed457_valid checked457_ordinary

theorem seed458_valid : seed458.valid := by
  have h : seed458=block457.getLastD seed457 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed457_valid checked457_ordinary
theorem checked458_ordinary : PrefixTicket.check seed458 block458=true := PrefixTicket.fastVectorCheck_implies checked458
theorem block458_valid : ∀ r∈block458,r.valid := PrefixTicket.checked_valid seed458_valid checked458_ordinary

theorem seed459_valid : seed459.valid := by
  have h : seed459=block458.getLastD seed458 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed458_valid checked458_ordinary
theorem checked459_ordinary : PrefixTicket.check seed459 block459=true := PrefixTicket.fastVectorCheck_implies checked459
theorem block459_valid : ∀ r∈block459,r.valid := PrefixTicket.checked_valid seed459_valid checked459_ordinary

theorem seed460_valid : seed460.valid := by
  have h : seed460=block459.getLastD seed459 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed459_valid checked459_ordinary
theorem checked460_ordinary : PrefixTicket.check seed460 block460=true := PrefixTicket.fastVectorCheck_implies checked460
theorem block460_valid : ∀ r∈block460,r.valid := PrefixTicket.checked_valid seed460_valid checked460_ordinary

theorem seed461_valid : seed461.valid := by
  have h : seed461=block460.getLastD seed460 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed460_valid checked460_ordinary
theorem checked461_ordinary : PrefixTicket.check seed461 block461=true := PrefixTicket.fastVectorCheck_implies checked461
theorem block461_valid : ∀ r∈block461,r.valid := PrefixTicket.checked_valid seed461_valid checked461_ordinary

theorem seed462_valid : seed462.valid := by
  have h : seed462=block461.getLastD seed461 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed461_valid checked461_ordinary
theorem checked462_ordinary : PrefixTicket.check seed462 block462=true := PrefixTicket.fastVectorCheck_implies checked462
theorem block462_valid : ∀ r∈block462,r.valid := PrefixTicket.checked_valid seed462_valid checked462_ordinary

theorem seed463_valid : seed463.valid := by
  have h : seed463=block462.getLastD seed462 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed462_valid checked462_ordinary
theorem checked463_ordinary : PrefixTicket.check seed463 block463=true := PrefixTicket.fastVectorCheck_implies checked463
theorem block463_valid : ∀ r∈block463,r.valid := PrefixTicket.checked_valid seed463_valid checked463_ordinary

theorem seed464_valid : seed464.valid := by
  have h : seed464=block463.getLastD seed463 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed463_valid checked463_ordinary
theorem checked464_ordinary : PrefixTicket.check seed464 block464=true := PrefixTicket.fastVectorCheck_implies checked464
theorem block464_valid : ∀ r∈block464,r.valid := PrefixTicket.checked_valid seed464_valid checked464_ordinary

theorem seed465_valid : seed465.valid := by
  have h : seed465=block464.getLastD seed464 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed464_valid checked464_ordinary
theorem checked465_ordinary : PrefixTicket.check seed465 block465=true := PrefixTicket.fastVectorCheck_implies checked465
theorem block465_valid : ∀ r∈block465,r.valid := PrefixTicket.checked_valid seed465_valid checked465_ordinary

theorem seed466_valid : seed466.valid := by
  have h : seed466=block465.getLastD seed465 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed465_valid checked465_ordinary
theorem checked466_ordinary : PrefixTicket.check seed466 block466=true := PrefixTicket.fastVectorCheck_implies checked466
theorem block466_valid : ∀ r∈block466,r.valid := PrefixTicket.checked_valid seed466_valid checked466_ordinary

theorem seed467_valid : seed467.valid := by
  have h : seed467=block466.getLastD seed466 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed466_valid checked466_ordinary
theorem checked467_ordinary : PrefixTicket.check seed467 block467=true := PrefixTicket.fastVectorCheck_implies checked467
theorem block467_valid : ∀ r∈block467,r.valid := PrefixTicket.checked_valid seed467_valid checked467_ordinary

theorem seed468_valid : seed468.valid := by
  have h : seed468=block467.getLastD seed467 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed467_valid checked467_ordinary
theorem checked468_ordinary : PrefixTicket.check seed468 block468=true := PrefixTicket.fastVectorCheck_implies checked468
theorem block468_valid : ∀ r∈block468,r.valid := PrefixTicket.checked_valid seed468_valid checked468_ordinary

theorem seed469_valid : seed469.valid := by
  have h : seed469=block468.getLastD seed468 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed468_valid checked468_ordinary
theorem checked469_ordinary : PrefixTicket.check seed469 block469=true := PrefixTicket.fastVectorCheck_implies checked469
theorem block469_valid : ∀ r∈block469,r.valid := PrefixTicket.checked_valid seed469_valid checked469_ordinary

theorem seed470_valid : seed470.valid := by
  have h : seed470=block469.getLastD seed469 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed469_valid checked469_ordinary
theorem checked470_ordinary : PrefixTicket.check seed470 block470=true := PrefixTicket.fastVectorCheck_implies checked470
theorem block470_valid : ∀ r∈block470,r.valid := PrefixTicket.checked_valid seed470_valid checked470_ordinary

theorem seed471_valid : seed471.valid := by
  have h : seed471=block470.getLastD seed470 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed470_valid checked470_ordinary
theorem checked471_ordinary : PrefixTicket.check seed471 block471=true := PrefixTicket.fastVectorCheck_implies checked471
theorem block471_valid : ∀ r∈block471,r.valid := PrefixTicket.checked_valid seed471_valid checked471_ordinary

theorem seed472_valid : seed472.valid := by
  have h : seed472=block471.getLastD seed471 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed471_valid checked471_ordinary
theorem checked472_ordinary : PrefixTicket.check seed472 block472=true := PrefixTicket.fastVectorCheck_implies checked472
theorem block472_valid : ∀ r∈block472,r.valid := PrefixTicket.checked_valid seed472_valid checked472_ordinary

theorem seed473_valid : seed473.valid := by
  have h : seed473=block472.getLastD seed472 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed472_valid checked472_ordinary
theorem checked473_ordinary : PrefixTicket.check seed473 block473=true := PrefixTicket.fastVectorCheck_implies checked473
theorem block473_valid : ∀ r∈block473,r.valid := PrefixTicket.checked_valid seed473_valid checked473_ordinary

theorem seed474_valid : seed474.valid := by
  have h : seed474=block473.getLastD seed473 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed473_valid checked473_ordinary
theorem checked474_ordinary : PrefixTicket.check seed474 block474=true := PrefixTicket.fastVectorCheck_implies checked474
theorem block474_valid : ∀ r∈block474,r.valid := PrefixTicket.checked_valid seed474_valid checked474_ordinary

theorem seed475_valid : seed475.valid := by
  have h : seed475=block474.getLastD seed474 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed474_valid checked474_ordinary
theorem checked475_ordinary : PrefixTicket.check seed475 block475=true := PrefixTicket.fastVectorCheck_implies checked475
theorem block475_valid : ∀ r∈block475,r.valid := PrefixTicket.checked_valid seed475_valid checked475_ordinary

theorem seed476_valid : seed476.valid := by
  have h : seed476=block475.getLastD seed475 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed475_valid checked475_ordinary
theorem checked476_ordinary : PrefixTicket.check seed476 block476=true := PrefixTicket.fastVectorCheck_implies checked476
theorem block476_valid : ∀ r∈block476,r.valid := PrefixTicket.checked_valid seed476_valid checked476_ordinary

theorem seed477_valid : seed477.valid := by
  have h : seed477=block476.getLastD seed476 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed476_valid checked476_ordinary
theorem checked477_ordinary : PrefixTicket.check seed477 block477=true := PrefixTicket.fastVectorCheck_implies checked477
theorem block477_valid : ∀ r∈block477,r.valid := PrefixTicket.checked_valid seed477_valid checked477_ordinary

theorem seed478_valid : seed478.valid := by
  have h : seed478=block477.getLastD seed477 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed477_valid checked477_ordinary
theorem checked478_ordinary : PrefixTicket.check seed478 block478=true := PrefixTicket.fastVectorCheck_implies checked478
theorem block478_valid : ∀ r∈block478,r.valid := PrefixTicket.checked_valid seed478_valid checked478_ordinary

theorem seed479_valid : seed479.valid := by
  have h : seed479=block478.getLastD seed478 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed478_valid checked478_ordinary
theorem checked479_ordinary : PrefixTicket.check seed479 block479=true := PrefixTicket.fastVectorCheck_implies checked479
theorem block479_valid : ∀ r∈block479,r.valid := PrefixTicket.checked_valid seed479_valid checked479_ordinary

def group19 : List PrefixTicket := (block456 ++ (block457 ++ (block458 ++ (block459 ++ (block460 ++ (block461 ++ (block462 ++ (block463 ++ (block464 ++ (block465 ++ (block466 ++ (block467 ++ (block468 ++ (block469 ++ (block470 ++ (block471 ++ (block472 ++ (block473 ++ (block474 ++ (block475 ++ (block476 ++ (block477 ++ (block478 ++ block479)))))))))))))))))))))))
theorem group19_valid : ∀ r∈group19,r.valid := appendValid block456_valid (appendValid block457_valid (appendValid block458_valid (appendValid block459_valid (appendValid block460_valid (appendValid block461_valid (appendValid block462_valid (appendValid block463_valid (appendValid block464_valid (appendValid block465_valid (appendValid block466_valid (appendValid block467_valid (appendValid block468_valid (appendValid block469_valid (appendValid block470_valid (appendValid block471_valid (appendValid block472_valid (appendValid block473_valid (appendValid block474_valid (appendValid block475_valid (appendValid block476_valid (appendValid block477_valid (appendValid block478_valid (block479_valid)))))))))))))))))))))))



theorem seed480_valid : seed480.valid := by
  have h : seed480=block479.getLastD seed479 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed479_valid checked479_ordinary
theorem checked480_ordinary : PrefixTicket.check seed480 block480=true := PrefixTicket.fastVectorCheck_implies checked480
theorem block480_valid : ∀ r∈block480,r.valid := PrefixTicket.checked_valid seed480_valid checked480_ordinary

theorem seed481_valid : seed481.valid := by
  have h : seed481=block480.getLastD seed480 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed480_valid checked480_ordinary
theorem checked481_ordinary : PrefixTicket.check seed481 block481=true := PrefixTicket.fastVectorCheck_implies checked481
theorem block481_valid : ∀ r∈block481,r.valid := PrefixTicket.checked_valid seed481_valid checked481_ordinary

theorem seed482_valid : seed482.valid := by
  have h : seed482=block481.getLastD seed481 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed481_valid checked481_ordinary
theorem checked482_ordinary : PrefixTicket.check seed482 block482=true := PrefixTicket.fastVectorCheck_implies checked482
theorem block482_valid : ∀ r∈block482,r.valid := PrefixTicket.checked_valid seed482_valid checked482_ordinary

theorem seed483_valid : seed483.valid := by
  have h : seed483=block482.getLastD seed482 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed482_valid checked482_ordinary
theorem checked483_ordinary : PrefixTicket.check seed483 block483=true := PrefixTicket.fastVectorCheck_implies checked483
theorem block483_valid : ∀ r∈block483,r.valid := PrefixTicket.checked_valid seed483_valid checked483_ordinary

theorem seed484_valid : seed484.valid := by
  have h : seed484=block483.getLastD seed483 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed483_valid checked483_ordinary
theorem checked484_ordinary : PrefixTicket.check seed484 block484=true := PrefixTicket.fastVectorCheck_implies checked484
theorem block484_valid : ∀ r∈block484,r.valid := PrefixTicket.checked_valid seed484_valid checked484_ordinary

theorem seed485_valid : seed485.valid := by
  have h : seed485=block484.getLastD seed484 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed484_valid checked484_ordinary
theorem checked485_ordinary : PrefixTicket.check seed485 block485=true := PrefixTicket.fastVectorCheck_implies checked485
theorem block485_valid : ∀ r∈block485,r.valid := PrefixTicket.checked_valid seed485_valid checked485_ordinary

theorem seed486_valid : seed486.valid := by
  have h : seed486=block485.getLastD seed485 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed485_valid checked485_ordinary
theorem checked486_ordinary : PrefixTicket.check seed486 block486=true := PrefixTicket.fastVectorCheck_implies checked486
theorem block486_valid : ∀ r∈block486,r.valid := PrefixTicket.checked_valid seed486_valid checked486_ordinary

theorem seed487_valid : seed487.valid := by
  have h : seed487=block486.getLastD seed486 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed486_valid checked486_ordinary
theorem checked487_ordinary : PrefixTicket.check seed487 block487=true := PrefixTicket.fastVectorCheck_implies checked487
theorem block487_valid : ∀ r∈block487,r.valid := PrefixTicket.checked_valid seed487_valid checked487_ordinary

theorem seed488_valid : seed488.valid := by
  have h : seed488=block487.getLastD seed487 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed487_valid checked487_ordinary
theorem checked488_ordinary : PrefixTicket.check seed488 block488=true := PrefixTicket.fastVectorCheck_implies checked488
theorem block488_valid : ∀ r∈block488,r.valid := PrefixTicket.checked_valid seed488_valid checked488_ordinary

theorem seed489_valid : seed489.valid := by
  have h : seed489=block488.getLastD seed488 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed488_valid checked488_ordinary
theorem checked489_ordinary : PrefixTicket.check seed489 block489=true := PrefixTicket.fastVectorCheck_implies checked489
theorem block489_valid : ∀ r∈block489,r.valid := PrefixTicket.checked_valid seed489_valid checked489_ordinary

theorem seed490_valid : seed490.valid := by
  have h : seed490=block489.getLastD seed489 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed489_valid checked489_ordinary
theorem checked490_ordinary : PrefixTicket.check seed490 block490=true := PrefixTicket.fastVectorCheck_implies checked490
theorem block490_valid : ∀ r∈block490,r.valid := PrefixTicket.checked_valid seed490_valid checked490_ordinary

theorem seed491_valid : seed491.valid := by
  have h : seed491=block490.getLastD seed490 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed490_valid checked490_ordinary
theorem checked491_ordinary : PrefixTicket.check seed491 block491=true := PrefixTicket.fastVectorCheck_implies checked491
theorem block491_valid : ∀ r∈block491,r.valid := PrefixTicket.checked_valid seed491_valid checked491_ordinary

theorem seed492_valid : seed492.valid := by
  have h : seed492=block491.getLastD seed491 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed491_valid checked491_ordinary
theorem checked492_ordinary : PrefixTicket.check seed492 block492=true := PrefixTicket.fastVectorCheck_implies checked492
theorem block492_valid : ∀ r∈block492,r.valid := PrefixTicket.checked_valid seed492_valid checked492_ordinary

theorem seed493_valid : seed493.valid := by
  have h : seed493=block492.getLastD seed492 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed492_valid checked492_ordinary
theorem checked493_ordinary : PrefixTicket.check seed493 block493=true := PrefixTicket.fastVectorCheck_implies checked493
theorem block493_valid : ∀ r∈block493,r.valid := PrefixTicket.checked_valid seed493_valid checked493_ordinary

theorem seed494_valid : seed494.valid := by
  have h : seed494=block493.getLastD seed493 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed493_valid checked493_ordinary
theorem checked494_ordinary : PrefixTicket.check seed494 block494=true := PrefixTicket.fastVectorCheck_implies checked494
theorem block494_valid : ∀ r∈block494,r.valid := PrefixTicket.checked_valid seed494_valid checked494_ordinary

theorem seed495_valid : seed495.valid := by
  have h : seed495=block494.getLastD seed494 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed494_valid checked494_ordinary
theorem checked495_ordinary : PrefixTicket.check seed495 block495=true := PrefixTicket.fastVectorCheck_implies checked495
theorem block495_valid : ∀ r∈block495,r.valid := PrefixTicket.checked_valid seed495_valid checked495_ordinary

theorem seed496_valid : seed496.valid := by
  have h : seed496=block495.getLastD seed495 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed495_valid checked495_ordinary
theorem checked496_ordinary : PrefixTicket.check seed496 block496=true := PrefixTicket.fastVectorCheck_implies checked496
theorem block496_valid : ∀ r∈block496,r.valid := PrefixTicket.checked_valid seed496_valid checked496_ordinary

theorem seed497_valid : seed497.valid := by
  have h : seed497=block496.getLastD seed496 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed496_valid checked496_ordinary
theorem checked497_ordinary : PrefixTicket.check seed497 block497=true := PrefixTicket.fastVectorCheck_implies checked497
theorem block497_valid : ∀ r∈block497,r.valid := PrefixTicket.checked_valid seed497_valid checked497_ordinary

theorem seed498_valid : seed498.valid := by
  have h : seed498=block497.getLastD seed497 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed497_valid checked497_ordinary
theorem checked498_ordinary : PrefixTicket.check seed498 block498=true := PrefixTicket.fastVectorCheck_implies checked498
theorem block498_valid : ∀ r∈block498,r.valid := PrefixTicket.checked_valid seed498_valid checked498_ordinary

theorem seed499_valid : seed499.valid := by
  have h : seed499=block498.getLastD seed498 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed498_valid checked498_ordinary
theorem checked499_ordinary : PrefixTicket.check seed499 block499=true := PrefixTicket.fastVectorCheck_implies checked499
theorem block499_valid : ∀ r∈block499,r.valid := PrefixTicket.checked_valid seed499_valid checked499_ordinary

theorem seed500_valid : seed500.valid := by
  have h : seed500=block499.getLastD seed499 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed499_valid checked499_ordinary
theorem checked500_ordinary : PrefixTicket.check seed500 block500=true := PrefixTicket.fastVectorCheck_implies checked500
theorem block500_valid : ∀ r∈block500,r.valid := PrefixTicket.checked_valid seed500_valid checked500_ordinary

theorem seed501_valid : seed501.valid := by
  have h : seed501=block500.getLastD seed500 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed500_valid checked500_ordinary
theorem checked501_ordinary : PrefixTicket.check seed501 block501=true := PrefixTicket.fastVectorCheck_implies checked501
theorem block501_valid : ∀ r∈block501,r.valid := PrefixTicket.checked_valid seed501_valid checked501_ordinary

theorem seed502_valid : seed502.valid := by
  have h : seed502=block501.getLastD seed501 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed501_valid checked501_ordinary
theorem checked502_ordinary : PrefixTicket.check seed502 block502=true := PrefixTicket.fastVectorCheck_implies checked502
theorem block502_valid : ∀ r∈block502,r.valid := PrefixTicket.checked_valid seed502_valid checked502_ordinary

theorem seed503_valid : seed503.valid := by
  have h : seed503=block502.getLastD seed502 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed502_valid checked502_ordinary
theorem checked503_ordinary : PrefixTicket.check seed503 block503=true := PrefixTicket.fastVectorCheck_implies checked503
theorem block503_valid : ∀ r∈block503,r.valid := PrefixTicket.checked_valid seed503_valid checked503_ordinary

def group20 : List PrefixTicket := (block480 ++ (block481 ++ (block482 ++ (block483 ++ (block484 ++ (block485 ++ (block486 ++ (block487 ++ (block488 ++ (block489 ++ (block490 ++ (block491 ++ (block492 ++ (block493 ++ (block494 ++ (block495 ++ (block496 ++ (block497 ++ (block498 ++ (block499 ++ (block500 ++ (block501 ++ (block502 ++ block503)))))))))))))))))))))))
theorem group20_valid : ∀ r∈group20,r.valid := appendValid block480_valid (appendValid block481_valid (appendValid block482_valid (appendValid block483_valid (appendValid block484_valid (appendValid block485_valid (appendValid block486_valid (appendValid block487_valid (appendValid block488_valid (appendValid block489_valid (appendValid block490_valid (appendValid block491_valid (appendValid block492_valid (appendValid block493_valid (appendValid block494_valid (appendValid block495_valid (appendValid block496_valid (appendValid block497_valid (appendValid block498_valid (appendValid block499_valid (appendValid block500_valid (appendValid block501_valid (appendValid block502_valid (block503_valid)))))))))))))))))))))))



theorem seed504_valid : seed504.valid := by
  have h : seed504=block503.getLastD seed503 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed503_valid checked503_ordinary
theorem checked504_ordinary : PrefixTicket.check seed504 block504=true := PrefixTicket.fastVectorCheck_implies checked504
theorem block504_valid : ∀ r∈block504,r.valid := PrefixTicket.checked_valid seed504_valid checked504_ordinary

theorem seed505_valid : seed505.valid := by
  have h : seed505=block504.getLastD seed504 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed504_valid checked504_ordinary
theorem checked505_ordinary : PrefixTicket.check seed505 block505=true := PrefixTicket.fastVectorCheck_implies checked505
theorem block505_valid : ∀ r∈block505,r.valid := PrefixTicket.checked_valid seed505_valid checked505_ordinary

theorem seed506_valid : seed506.valid := by
  have h : seed506=block505.getLastD seed505 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed505_valid checked505_ordinary
theorem checked506_ordinary : PrefixTicket.check seed506 block506=true := PrefixTicket.fastVectorCheck_implies checked506
theorem block506_valid : ∀ r∈block506,r.valid := PrefixTicket.checked_valid seed506_valid checked506_ordinary

theorem seed507_valid : seed507.valid := by
  have h : seed507=block506.getLastD seed506 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed506_valid checked506_ordinary
theorem checked507_ordinary : PrefixTicket.check seed507 block507=true := PrefixTicket.fastVectorCheck_implies checked507
theorem block507_valid : ∀ r∈block507,r.valid := PrefixTicket.checked_valid seed507_valid checked507_ordinary

theorem seed508_valid : seed508.valid := by
  have h : seed508=block507.getLastD seed507 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed507_valid checked507_ordinary
theorem checked508_ordinary : PrefixTicket.check seed508 block508=true := PrefixTicket.fastVectorCheck_implies checked508
theorem block508_valid : ∀ r∈block508,r.valid := PrefixTicket.checked_valid seed508_valid checked508_ordinary

theorem seed509_valid : seed509.valid := by
  have h : seed509=block508.getLastD seed508 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed508_valid checked508_ordinary
theorem checked509_ordinary : PrefixTicket.check seed509 block509=true := PrefixTicket.fastVectorCheck_implies checked509
theorem block509_valid : ∀ r∈block509,r.valid := PrefixTicket.checked_valid seed509_valid checked509_ordinary

theorem seed510_valid : seed510.valid := by
  have h : seed510=block509.getLastD seed509 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed509_valid checked509_ordinary
theorem checked510_ordinary : PrefixTicket.check seed510 block510=true := PrefixTicket.fastVectorCheck_implies checked510
theorem block510_valid : ∀ r∈block510,r.valid := PrefixTicket.checked_valid seed510_valid checked510_ordinary

theorem seed511_valid : seed511.valid := by
  have h : seed511=block510.getLastD seed510 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed510_valid checked510_ordinary
theorem checked511_ordinary : PrefixTicket.check seed511 block511=true := PrefixTicket.fastVectorCheck_implies checked511
theorem block511_valid : ∀ r∈block511,r.valid := PrefixTicket.checked_valid seed511_valid checked511_ordinary

theorem seed512_valid : seed512.valid := by
  have h : seed512=block511.getLastD seed511 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed511_valid checked511_ordinary
theorem checked512_ordinary : PrefixTicket.check seed512 block512=true := PrefixTicket.fastVectorCheck_implies checked512
theorem block512_valid : ∀ r∈block512,r.valid := PrefixTicket.checked_valid seed512_valid checked512_ordinary

theorem seed513_valid : seed513.valid := by
  have h : seed513=block512.getLastD seed512 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed512_valid checked512_ordinary
theorem checked513_ordinary : PrefixTicket.check seed513 block513=true := PrefixTicket.fastVectorCheck_implies checked513
theorem block513_valid : ∀ r∈block513,r.valid := PrefixTicket.checked_valid seed513_valid checked513_ordinary

theorem seed514_valid : seed514.valid := by
  have h : seed514=block513.getLastD seed513 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed513_valid checked513_ordinary
theorem checked514_ordinary : PrefixTicket.check seed514 block514=true := PrefixTicket.fastVectorCheck_implies checked514
theorem block514_valid : ∀ r∈block514,r.valid := PrefixTicket.checked_valid seed514_valid checked514_ordinary

theorem seed515_valid : seed515.valid := by
  have h : seed515=block514.getLastD seed514 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed514_valid checked514_ordinary
theorem checked515_ordinary : PrefixTicket.check seed515 block515=true := PrefixTicket.fastVectorCheck_implies checked515
theorem block515_valid : ∀ r∈block515,r.valid := PrefixTicket.checked_valid seed515_valid checked515_ordinary

theorem seed516_valid : seed516.valid := by
  have h : seed516=block515.getLastD seed515 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed515_valid checked515_ordinary
theorem checked516_ordinary : PrefixTicket.check seed516 block516=true := PrefixTicket.fastVectorCheck_implies checked516
theorem block516_valid : ∀ r∈block516,r.valid := PrefixTicket.checked_valid seed516_valid checked516_ordinary

theorem seed517_valid : seed517.valid := by
  have h : seed517=block516.getLastD seed516 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed516_valid checked516_ordinary
theorem checked517_ordinary : PrefixTicket.check seed517 block517=true := PrefixTicket.fastVectorCheck_implies checked517
theorem block517_valid : ∀ r∈block517,r.valid := PrefixTicket.checked_valid seed517_valid checked517_ordinary

theorem seed518_valid : seed518.valid := by
  have h : seed518=block517.getLastD seed517 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed517_valid checked517_ordinary
theorem checked518_ordinary : PrefixTicket.check seed518 block518=true := PrefixTicket.fastVectorCheck_implies checked518
theorem block518_valid : ∀ r∈block518,r.valid := PrefixTicket.checked_valid seed518_valid checked518_ordinary

theorem seed519_valid : seed519.valid := by
  have h : seed519=block518.getLastD seed518 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed518_valid checked518_ordinary
theorem checked519_ordinary : PrefixTicket.check seed519 block519=true := PrefixTicket.fastVectorCheck_implies checked519
theorem block519_valid : ∀ r∈block519,r.valid := PrefixTicket.checked_valid seed519_valid checked519_ordinary

theorem seed520_valid : seed520.valid := by
  have h : seed520=block519.getLastD seed519 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed519_valid checked519_ordinary
theorem checked520_ordinary : PrefixTicket.check seed520 block520=true := PrefixTicket.fastVectorCheck_implies checked520
theorem block520_valid : ∀ r∈block520,r.valid := PrefixTicket.checked_valid seed520_valid checked520_ordinary

theorem seed521_valid : seed521.valid := by
  have h : seed521=block520.getLastD seed520 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed520_valid checked520_ordinary
theorem checked521_ordinary : PrefixTicket.check seed521 block521=true := PrefixTicket.fastVectorCheck_implies checked521
theorem block521_valid : ∀ r∈block521,r.valid := PrefixTicket.checked_valid seed521_valid checked521_ordinary

theorem seed522_valid : seed522.valid := by
  have h : seed522=block521.getLastD seed521 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed521_valid checked521_ordinary
theorem checked522_ordinary : PrefixTicket.check seed522 block522=true := PrefixTicket.fastVectorCheck_implies checked522
theorem block522_valid : ∀ r∈block522,r.valid := PrefixTicket.checked_valid seed522_valid checked522_ordinary

theorem seed523_valid : seed523.valid := by
  have h : seed523=block522.getLastD seed522 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed522_valid checked522_ordinary
theorem checked523_ordinary : PrefixTicket.check seed523 block523=true := PrefixTicket.fastVectorCheck_implies checked523
theorem block523_valid : ∀ r∈block523,r.valid := PrefixTicket.checked_valid seed523_valid checked523_ordinary

theorem seed524_valid : seed524.valid := by
  have h : seed524=block523.getLastD seed523 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed523_valid checked523_ordinary
theorem checked524_ordinary : PrefixTicket.check seed524 block524=true := PrefixTicket.fastVectorCheck_implies checked524
theorem block524_valid : ∀ r∈block524,r.valid := PrefixTicket.checked_valid seed524_valid checked524_ordinary

theorem seed525_valid : seed525.valid := by
  have h : seed525=block524.getLastD seed524 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed524_valid checked524_ordinary
theorem checked525_ordinary : PrefixTicket.check seed525 block525=true := PrefixTicket.fastVectorCheck_implies checked525
theorem block525_valid : ∀ r∈block525,r.valid := PrefixTicket.checked_valid seed525_valid checked525_ordinary

theorem seed526_valid : seed526.valid := by
  have h : seed526=block525.getLastD seed525 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed525_valid checked525_ordinary
theorem checked526_ordinary : PrefixTicket.check seed526 block526=true := PrefixTicket.fastVectorCheck_implies checked526
theorem block526_valid : ∀ r∈block526,r.valid := PrefixTicket.checked_valid seed526_valid checked526_ordinary

theorem seed527_valid : seed527.valid := by
  have h : seed527=block526.getLastD seed526 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed526_valid checked526_ordinary
theorem checked527_ordinary : PrefixTicket.check seed527 block527=true := PrefixTicket.fastVectorCheck_implies checked527
theorem block527_valid : ∀ r∈block527,r.valid := PrefixTicket.checked_valid seed527_valid checked527_ordinary

def group21 : List PrefixTicket := (block504 ++ (block505 ++ (block506 ++ (block507 ++ (block508 ++ (block509 ++ (block510 ++ (block511 ++ (block512 ++ (block513 ++ (block514 ++ (block515 ++ (block516 ++ (block517 ++ (block518 ++ (block519 ++ (block520 ++ (block521 ++ (block522 ++ (block523 ++ (block524 ++ (block525 ++ (block526 ++ block527)))))))))))))))))))))))
theorem group21_valid : ∀ r∈group21,r.valid := appendValid block504_valid (appendValid block505_valid (appendValid block506_valid (appendValid block507_valid (appendValid block508_valid (appendValid block509_valid (appendValid block510_valid (appendValid block511_valid (appendValid block512_valid (appendValid block513_valid (appendValid block514_valid (appendValid block515_valid (appendValid block516_valid (appendValid block517_valid (appendValid block518_valid (appendValid block519_valid (appendValid block520_valid (appendValid block521_valid (appendValid block522_valid (appendValid block523_valid (appendValid block524_valid (appendValid block525_valid (appendValid block526_valid (block527_valid)))))))))))))))))))))))



theorem seed528_valid : seed528.valid := by
  have h : seed528=block527.getLastD seed527 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed527_valid checked527_ordinary
theorem checked528_ordinary : PrefixTicket.check seed528 block528=true := PrefixTicket.fastVectorCheck_implies checked528
theorem block528_valid : ∀ r∈block528,r.valid := PrefixTicket.checked_valid seed528_valid checked528_ordinary

theorem seed529_valid : seed529.valid := by
  have h : seed529=block528.getLastD seed528 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed528_valid checked528_ordinary
theorem checked529_ordinary : PrefixTicket.check seed529 block529=true := PrefixTicket.fastVectorCheck_implies checked529
theorem block529_valid : ∀ r∈block529,r.valid := PrefixTicket.checked_valid seed529_valid checked529_ordinary

theorem seed530_valid : seed530.valid := by
  have h : seed530=block529.getLastD seed529 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed529_valid checked529_ordinary
theorem checked530_ordinary : PrefixTicket.check seed530 block530=true := PrefixTicket.fastVectorCheck_implies checked530
theorem block530_valid : ∀ r∈block530,r.valid := PrefixTicket.checked_valid seed530_valid checked530_ordinary

theorem seed531_valid : seed531.valid := by
  have h : seed531=block530.getLastD seed530 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed530_valid checked530_ordinary
theorem checked531_ordinary : PrefixTicket.check seed531 block531=true := PrefixTicket.fastVectorCheck_implies checked531
theorem block531_valid : ∀ r∈block531,r.valid := PrefixTicket.checked_valid seed531_valid checked531_ordinary

theorem seed532_valid : seed532.valid := by
  have h : seed532=block531.getLastD seed531 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed531_valid checked531_ordinary
theorem checked532_ordinary : PrefixTicket.check seed532 block532=true := PrefixTicket.fastVectorCheck_implies checked532
theorem block532_valid : ∀ r∈block532,r.valid := PrefixTicket.checked_valid seed532_valid checked532_ordinary

theorem seed533_valid : seed533.valid := by
  have h : seed533=block532.getLastD seed532 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed532_valid checked532_ordinary
theorem checked533_ordinary : PrefixTicket.check seed533 block533=true := PrefixTicket.fastVectorCheck_implies checked533
theorem block533_valid : ∀ r∈block533,r.valid := PrefixTicket.checked_valid seed533_valid checked533_ordinary

theorem seed534_valid : seed534.valid := by
  have h : seed534=block533.getLastD seed533 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed533_valid checked533_ordinary
theorem checked534_ordinary : PrefixTicket.check seed534 block534=true := PrefixTicket.fastVectorCheck_implies checked534
theorem block534_valid : ∀ r∈block534,r.valid := PrefixTicket.checked_valid seed534_valid checked534_ordinary

theorem seed535_valid : seed535.valid := by
  have h : seed535=block534.getLastD seed534 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed534_valid checked534_ordinary
theorem checked535_ordinary : PrefixTicket.check seed535 block535=true := PrefixTicket.fastVectorCheck_implies checked535
theorem block535_valid : ∀ r∈block535,r.valid := PrefixTicket.checked_valid seed535_valid checked535_ordinary

theorem seed536_valid : seed536.valid := by
  have h : seed536=block535.getLastD seed535 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed535_valid checked535_ordinary
theorem checked536_ordinary : PrefixTicket.check seed536 block536=true := PrefixTicket.fastVectorCheck_implies checked536
theorem block536_valid : ∀ r∈block536,r.valid := PrefixTicket.checked_valid seed536_valid checked536_ordinary

theorem seed537_valid : seed537.valid := by
  have h : seed537=block536.getLastD seed536 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed536_valid checked536_ordinary
theorem checked537_ordinary : PrefixTicket.check seed537 block537=true := PrefixTicket.fastVectorCheck_implies checked537
theorem block537_valid : ∀ r∈block537,r.valid := PrefixTicket.checked_valid seed537_valid checked537_ordinary

theorem seed538_valid : seed538.valid := by
  have h : seed538=block537.getLastD seed537 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed537_valid checked537_ordinary
theorem checked538_ordinary : PrefixTicket.check seed538 block538=true := PrefixTicket.fastVectorCheck_implies checked538
theorem block538_valid : ∀ r∈block538,r.valid := PrefixTicket.checked_valid seed538_valid checked538_ordinary

theorem seed539_valid : seed539.valid := by
  have h : seed539=block538.getLastD seed538 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed538_valid checked538_ordinary
theorem checked539_ordinary : PrefixTicket.check seed539 block539=true := PrefixTicket.fastVectorCheck_implies checked539
theorem block539_valid : ∀ r∈block539,r.valid := PrefixTicket.checked_valid seed539_valid checked539_ordinary

theorem seed540_valid : seed540.valid := by
  have h : seed540=block539.getLastD seed539 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed539_valid checked539_ordinary
theorem checked540_ordinary : PrefixTicket.check seed540 block540=true := PrefixTicket.fastVectorCheck_implies checked540
theorem block540_valid : ∀ r∈block540,r.valid := PrefixTicket.checked_valid seed540_valid checked540_ordinary

theorem seed541_valid : seed541.valid := by
  have h : seed541=block540.getLastD seed540 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed540_valid checked540_ordinary
theorem checked541_ordinary : PrefixTicket.check seed541 block541=true := PrefixTicket.fastVectorCheck_implies checked541
theorem block541_valid : ∀ r∈block541,r.valid := PrefixTicket.checked_valid seed541_valid checked541_ordinary

theorem seed542_valid : seed542.valid := by
  have h : seed542=block541.getLastD seed541 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed541_valid checked541_ordinary
theorem checked542_ordinary : PrefixTicket.check seed542 block542=true := PrefixTicket.fastVectorCheck_implies checked542
theorem block542_valid : ∀ r∈block542,r.valid := PrefixTicket.checked_valid seed542_valid checked542_ordinary

theorem seed543_valid : seed543.valid := by
  have h : seed543=block542.getLastD seed542 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed542_valid checked542_ordinary
theorem checked543_ordinary : PrefixTicket.check seed543 block543=true := PrefixTicket.fastVectorCheck_implies checked543
theorem block543_valid : ∀ r∈block543,r.valid := PrefixTicket.checked_valid seed543_valid checked543_ordinary

theorem seed544_valid : seed544.valid := by
  have h : seed544=block543.getLastD seed543 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed543_valid checked543_ordinary
theorem checked544_ordinary : PrefixTicket.check seed544 block544=true := PrefixTicket.fastVectorCheck_implies checked544
theorem block544_valid : ∀ r∈block544,r.valid := PrefixTicket.checked_valid seed544_valid checked544_ordinary

theorem seed545_valid : seed545.valid := by
  have h : seed545=block544.getLastD seed544 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed544_valid checked544_ordinary
theorem checked545_ordinary : PrefixTicket.check seed545 block545=true := PrefixTicket.fastVectorCheck_implies checked545
theorem block545_valid : ∀ r∈block545,r.valid := PrefixTicket.checked_valid seed545_valid checked545_ordinary

theorem seed546_valid : seed546.valid := by
  have h : seed546=block545.getLastD seed545 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed545_valid checked545_ordinary
theorem checked546_ordinary : PrefixTicket.check seed546 block546=true := PrefixTicket.fastVectorCheck_implies checked546
theorem block546_valid : ∀ r∈block546,r.valid := PrefixTicket.checked_valid seed546_valid checked546_ordinary

theorem seed547_valid : seed547.valid := by
  have h : seed547=block546.getLastD seed546 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed546_valid checked546_ordinary
theorem checked547_ordinary : PrefixTicket.check seed547 block547=true := PrefixTicket.fastVectorCheck_implies checked547
theorem block547_valid : ∀ r∈block547,r.valid := PrefixTicket.checked_valid seed547_valid checked547_ordinary

theorem seed548_valid : seed548.valid := by
  have h : seed548=block547.getLastD seed547 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed547_valid checked547_ordinary
theorem checked548_ordinary : PrefixTicket.check seed548 block548=true := PrefixTicket.fastVectorCheck_implies checked548
theorem block548_valid : ∀ r∈block548,r.valid := PrefixTicket.checked_valid seed548_valid checked548_ordinary

theorem seed549_valid : seed549.valid := by
  have h : seed549=block548.getLastD seed548 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed548_valid checked548_ordinary
theorem checked549_ordinary : PrefixTicket.check seed549 block549=true := PrefixTicket.fastVectorCheck_implies checked549
theorem block549_valid : ∀ r∈block549,r.valid := PrefixTicket.checked_valid seed549_valid checked549_ordinary

theorem seed550_valid : seed550.valid := by
  have h : seed550=block549.getLastD seed549 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed549_valid checked549_ordinary
theorem checked550_ordinary : PrefixTicket.check seed550 block550=true := PrefixTicket.fastVectorCheck_implies checked550
theorem block550_valid : ∀ r∈block550,r.valid := PrefixTicket.checked_valid seed550_valid checked550_ordinary

theorem seed551_valid : seed551.valid := by
  have h : seed551=block550.getLastD seed550 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed550_valid checked550_ordinary
theorem checked551_ordinary : PrefixTicket.check seed551 block551=true := PrefixTicket.fastVectorCheck_implies checked551
theorem block551_valid : ∀ r∈block551,r.valid := PrefixTicket.checked_valid seed551_valid checked551_ordinary

def group22 : List PrefixTicket := (block528 ++ (block529 ++ (block530 ++ (block531 ++ (block532 ++ (block533 ++ (block534 ++ (block535 ++ (block536 ++ (block537 ++ (block538 ++ (block539 ++ (block540 ++ (block541 ++ (block542 ++ (block543 ++ (block544 ++ (block545 ++ (block546 ++ (block547 ++ (block548 ++ (block549 ++ (block550 ++ block551)))))))))))))))))))))))
theorem group22_valid : ∀ r∈group22,r.valid := appendValid block528_valid (appendValid block529_valid (appendValid block530_valid (appendValid block531_valid (appendValid block532_valid (appendValid block533_valid (appendValid block534_valid (appendValid block535_valid (appendValid block536_valid (appendValid block537_valid (appendValid block538_valid (appendValid block539_valid (appendValid block540_valid (appendValid block541_valid (appendValid block542_valid (appendValid block543_valid (appendValid block544_valid (appendValid block545_valid (appendValid block546_valid (appendValid block547_valid (appendValid block548_valid (appendValid block549_valid (appendValid block550_valid (block551_valid)))))))))))))))))))))))



theorem seed552_valid : seed552.valid := by
  have h : seed552=block551.getLastD seed551 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed551_valid checked551_ordinary
theorem checked552_ordinary : PrefixTicket.check seed552 block552=true := PrefixTicket.fastVectorCheck_implies checked552
theorem block552_valid : ∀ r∈block552,r.valid := PrefixTicket.checked_valid seed552_valid checked552_ordinary

theorem seed553_valid : seed553.valid := by
  have h : seed553=block552.getLastD seed552 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed552_valid checked552_ordinary
theorem checked553_ordinary : PrefixTicket.check seed553 block553=true := PrefixTicket.fastVectorCheck_implies checked553
theorem block553_valid : ∀ r∈block553,r.valid := PrefixTicket.checked_valid seed553_valid checked553_ordinary

theorem seed554_valid : seed554.valid := by
  have h : seed554=block553.getLastD seed553 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed553_valid checked553_ordinary
theorem checked554_ordinary : PrefixTicket.check seed554 block554=true := PrefixTicket.fastVectorCheck_implies checked554
theorem block554_valid : ∀ r∈block554,r.valid := PrefixTicket.checked_valid seed554_valid checked554_ordinary

theorem seed555_valid : seed555.valid := by
  have h : seed555=block554.getLastD seed554 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed554_valid checked554_ordinary
theorem checked555_ordinary : PrefixTicket.check seed555 block555=true := PrefixTicket.fastVectorCheck_implies checked555
theorem block555_valid : ∀ r∈block555,r.valid := PrefixTicket.checked_valid seed555_valid checked555_ordinary

theorem seed556_valid : seed556.valid := by
  have h : seed556=block555.getLastD seed555 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed555_valid checked555_ordinary
theorem checked556_ordinary : PrefixTicket.check seed556 block556=true := PrefixTicket.fastVectorCheck_implies checked556
theorem block556_valid : ∀ r∈block556,r.valid := PrefixTicket.checked_valid seed556_valid checked556_ordinary

theorem seed557_valid : seed557.valid := by
  have h : seed557=block556.getLastD seed556 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed556_valid checked556_ordinary
theorem checked557_ordinary : PrefixTicket.check seed557 block557=true := PrefixTicket.fastVectorCheck_implies checked557
theorem block557_valid : ∀ r∈block557,r.valid := PrefixTicket.checked_valid seed557_valid checked557_ordinary

theorem seed558_valid : seed558.valid := by
  have h : seed558=block557.getLastD seed557 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed557_valid checked557_ordinary
theorem checked558_ordinary : PrefixTicket.check seed558 block558=true := PrefixTicket.fastVectorCheck_implies checked558
theorem block558_valid : ∀ r∈block558,r.valid := PrefixTicket.checked_valid seed558_valid checked558_ordinary

theorem seed559_valid : seed559.valid := by
  have h : seed559=block558.getLastD seed558 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed558_valid checked558_ordinary
theorem checked559_ordinary : PrefixTicket.check seed559 block559=true := PrefixTicket.fastVectorCheck_implies checked559
theorem block559_valid : ∀ r∈block559,r.valid := PrefixTicket.checked_valid seed559_valid checked559_ordinary

theorem seed560_valid : seed560.valid := by
  have h : seed560=block559.getLastD seed559 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed559_valid checked559_ordinary
theorem checked560_ordinary : PrefixTicket.check seed560 block560=true := PrefixTicket.fastVectorCheck_implies checked560
theorem block560_valid : ∀ r∈block560,r.valid := PrefixTicket.checked_valid seed560_valid checked560_ordinary

theorem seed561_valid : seed561.valid := by
  have h : seed561=block560.getLastD seed560 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed560_valid checked560_ordinary
theorem checked561_ordinary : PrefixTicket.check seed561 block561=true := PrefixTicket.fastVectorCheck_implies checked561
theorem block561_valid : ∀ r∈block561,r.valid := PrefixTicket.checked_valid seed561_valid checked561_ordinary

theorem seed562_valid : seed562.valid := by
  have h : seed562=block561.getLastD seed561 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed561_valid checked561_ordinary
theorem checked562_ordinary : PrefixTicket.check seed562 block562=true := PrefixTicket.fastVectorCheck_implies checked562
theorem block562_valid : ∀ r∈block562,r.valid := PrefixTicket.checked_valid seed562_valid checked562_ordinary

theorem seed563_valid : seed563.valid := by
  have h : seed563=block562.getLastD seed562 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed562_valid checked562_ordinary
theorem checked563_ordinary : PrefixTicket.check seed563 block563=true := PrefixTicket.fastVectorCheck_implies checked563
theorem block563_valid : ∀ r∈block563,r.valid := PrefixTicket.checked_valid seed563_valid checked563_ordinary

theorem seed564_valid : seed564.valid := by
  have h : seed564=block563.getLastD seed563 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed563_valid checked563_ordinary
theorem checked564_ordinary : PrefixTicket.check seed564 block564=true := PrefixTicket.fastVectorCheck_implies checked564
theorem block564_valid : ∀ r∈block564,r.valid := PrefixTicket.checked_valid seed564_valid checked564_ordinary

theorem seed565_valid : seed565.valid := by
  have h : seed565=block564.getLastD seed564 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed564_valid checked564_ordinary
theorem checked565_ordinary : PrefixTicket.check seed565 block565=true := PrefixTicket.fastVectorCheck_implies checked565
theorem block565_valid : ∀ r∈block565,r.valid := PrefixTicket.checked_valid seed565_valid checked565_ordinary

theorem seed566_valid : seed566.valid := by
  have h : seed566=block565.getLastD seed565 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed565_valid checked565_ordinary
theorem checked566_ordinary : PrefixTicket.check seed566 block566=true := PrefixTicket.fastVectorCheck_implies checked566
theorem block566_valid : ∀ r∈block566,r.valid := PrefixTicket.checked_valid seed566_valid checked566_ordinary

theorem seed567_valid : seed567.valid := by
  have h : seed567=block566.getLastD seed566 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed566_valid checked566_ordinary
theorem checked567_ordinary : PrefixTicket.check seed567 block567=true := PrefixTicket.fastVectorCheck_implies checked567
theorem block567_valid : ∀ r∈block567,r.valid := PrefixTicket.checked_valid seed567_valid checked567_ordinary

theorem seed568_valid : seed568.valid := by
  have h : seed568=block567.getLastD seed567 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed567_valid checked567_ordinary
theorem checked568_ordinary : PrefixTicket.check seed568 block568=true := PrefixTicket.fastVectorCheck_implies checked568
theorem block568_valid : ∀ r∈block568,r.valid := PrefixTicket.checked_valid seed568_valid checked568_ordinary

theorem seed569_valid : seed569.valid := by
  have h : seed569=block568.getLastD seed568 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed568_valid checked568_ordinary
theorem checked569_ordinary : PrefixTicket.check seed569 block569=true := PrefixTicket.fastVectorCheck_implies checked569
theorem block569_valid : ∀ r∈block569,r.valid := PrefixTicket.checked_valid seed569_valid checked569_ordinary

theorem seed570_valid : seed570.valid := by
  have h : seed570=block569.getLastD seed569 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed569_valid checked569_ordinary
theorem checked570_ordinary : PrefixTicket.check seed570 block570=true := PrefixTicket.fastVectorCheck_implies checked570
theorem block570_valid : ∀ r∈block570,r.valid := PrefixTicket.checked_valid seed570_valid checked570_ordinary

theorem seed571_valid : seed571.valid := by
  have h : seed571=block570.getLastD seed570 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed570_valid checked570_ordinary
theorem checked571_ordinary : PrefixTicket.check seed571 block571=true := PrefixTicket.fastVectorCheck_implies checked571
theorem block571_valid : ∀ r∈block571,r.valid := PrefixTicket.checked_valid seed571_valid checked571_ordinary

theorem seed572_valid : seed572.valid := by
  have h : seed572=block571.getLastD seed571 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed571_valid checked571_ordinary
theorem checked572_ordinary : PrefixTicket.check seed572 block572=true := PrefixTicket.fastVectorCheck_implies checked572
theorem block572_valid : ∀ r∈block572,r.valid := PrefixTicket.checked_valid seed572_valid checked572_ordinary

theorem seed573_valid : seed573.valid := by
  have h : seed573=block572.getLastD seed572 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed572_valid checked572_ordinary
theorem checked573_ordinary : PrefixTicket.check seed573 block573=true := PrefixTicket.fastVectorCheck_implies checked573
theorem block573_valid : ∀ r∈block573,r.valid := PrefixTicket.checked_valid seed573_valid checked573_ordinary

theorem seed574_valid : seed574.valid := by
  have h : seed574=block573.getLastD seed573 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed573_valid checked573_ordinary
theorem checked574_ordinary : PrefixTicket.check seed574 block574=true := PrefixTicket.fastVectorCheck_implies checked574
theorem block574_valid : ∀ r∈block574,r.valid := PrefixTicket.checked_valid seed574_valid checked574_ordinary

theorem seed575_valid : seed575.valid := by
  have h : seed575=block574.getLastD seed574 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed574_valid checked574_ordinary
theorem checked575_ordinary : PrefixTicket.check seed575 block575=true := PrefixTicket.fastVectorCheck_implies checked575
theorem block575_valid : ∀ r∈block575,r.valid := PrefixTicket.checked_valid seed575_valid checked575_ordinary

def group23 : List PrefixTicket := (block552 ++ (block553 ++ (block554 ++ (block555 ++ (block556 ++ (block557 ++ (block558 ++ (block559 ++ (block560 ++ (block561 ++ (block562 ++ (block563 ++ (block564 ++ (block565 ++ (block566 ++ (block567 ++ (block568 ++ (block569 ++ (block570 ++ (block571 ++ (block572 ++ (block573 ++ (block574 ++ block575)))))))))))))))))))))))
theorem group23_valid : ∀ r∈group23,r.valid := appendValid block552_valid (appendValid block553_valid (appendValid block554_valid (appendValid block555_valid (appendValid block556_valid (appendValid block557_valid (appendValid block558_valid (appendValid block559_valid (appendValid block560_valid (appendValid block561_valid (appendValid block562_valid (appendValid block563_valid (appendValid block564_valid (appendValid block565_valid (appendValid block566_valid (appendValid block567_valid (appendValid block568_valid (appendValid block569_valid (appendValid block570_valid (appendValid block571_valid (appendValid block572_valid (appendValid block573_valid (appendValid block574_valid (block575_valid)))))))))))))))))))))))

end Second.Frames.MiddlePrefixHigh
