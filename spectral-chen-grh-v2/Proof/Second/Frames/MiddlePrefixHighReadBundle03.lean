import Second.Frames.MiddlePrefixHighData24
import Second.Frames.MiddlePrefixHighData25
import Second.Frames.MiddlePrefixHighData26
import Second.Frames.MiddlePrefixHighData27
import Second.Frames.MiddlePrefixHighData28
import Second.Frames.MiddlePrefixHighData29
import Second.Frames.MiddlePrefixHighData30
import Second.Frames.MiddlePrefixHighData31
import Second.Frames.MiddlePrefixHighReadBundle02
namespace Second.Frames.MiddlePrefixHigh
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000


theorem seed576_valid : seed576.valid := by
  have h : seed576=block575.getLastD seed575 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed575_valid checked575_ordinary
theorem checked576_ordinary : PrefixTicket.check seed576 block576=true := PrefixTicket.fastVectorCheck_implies checked576
theorem block576_valid : ∀ r∈block576,r.valid := PrefixTicket.checked_valid seed576_valid checked576_ordinary

theorem seed577_valid : seed577.valid := by
  have h : seed577=block576.getLastD seed576 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed576_valid checked576_ordinary
theorem checked577_ordinary : PrefixTicket.check seed577 block577=true := PrefixTicket.fastVectorCheck_implies checked577
theorem block577_valid : ∀ r∈block577,r.valid := PrefixTicket.checked_valid seed577_valid checked577_ordinary

theorem seed578_valid : seed578.valid := by
  have h : seed578=block577.getLastD seed577 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed577_valid checked577_ordinary
theorem checked578_ordinary : PrefixTicket.check seed578 block578=true := PrefixTicket.fastVectorCheck_implies checked578
theorem block578_valid : ∀ r∈block578,r.valid := PrefixTicket.checked_valid seed578_valid checked578_ordinary

theorem seed579_valid : seed579.valid := by
  have h : seed579=block578.getLastD seed578 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed578_valid checked578_ordinary
theorem checked579_ordinary : PrefixTicket.check seed579 block579=true := PrefixTicket.fastVectorCheck_implies checked579
theorem block579_valid : ∀ r∈block579,r.valid := PrefixTicket.checked_valid seed579_valid checked579_ordinary

theorem seed580_valid : seed580.valid := by
  have h : seed580=block579.getLastD seed579 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed579_valid checked579_ordinary
theorem checked580_ordinary : PrefixTicket.check seed580 block580=true := PrefixTicket.fastVectorCheck_implies checked580
theorem block580_valid : ∀ r∈block580,r.valid := PrefixTicket.checked_valid seed580_valid checked580_ordinary

theorem seed581_valid : seed581.valid := by
  have h : seed581=block580.getLastD seed580 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed580_valid checked580_ordinary
theorem checked581_ordinary : PrefixTicket.check seed581 block581=true := PrefixTicket.fastVectorCheck_implies checked581
theorem block581_valid : ∀ r∈block581,r.valid := PrefixTicket.checked_valid seed581_valid checked581_ordinary

theorem seed582_valid : seed582.valid := by
  have h : seed582=block581.getLastD seed581 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed581_valid checked581_ordinary
theorem checked582_ordinary : PrefixTicket.check seed582 block582=true := PrefixTicket.fastVectorCheck_implies checked582
theorem block582_valid : ∀ r∈block582,r.valid := PrefixTicket.checked_valid seed582_valid checked582_ordinary

theorem seed583_valid : seed583.valid := by
  have h : seed583=block582.getLastD seed582 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed582_valid checked582_ordinary
theorem checked583_ordinary : PrefixTicket.check seed583 block583=true := PrefixTicket.fastVectorCheck_implies checked583
theorem block583_valid : ∀ r∈block583,r.valid := PrefixTicket.checked_valid seed583_valid checked583_ordinary

theorem seed584_valid : seed584.valid := by
  have h : seed584=block583.getLastD seed583 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed583_valid checked583_ordinary
theorem checked584_ordinary : PrefixTicket.check seed584 block584=true := PrefixTicket.fastVectorCheck_implies checked584
theorem block584_valid : ∀ r∈block584,r.valid := PrefixTicket.checked_valid seed584_valid checked584_ordinary

theorem seed585_valid : seed585.valid := by
  have h : seed585=block584.getLastD seed584 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed584_valid checked584_ordinary
theorem checked585_ordinary : PrefixTicket.check seed585 block585=true := PrefixTicket.fastVectorCheck_implies checked585
theorem block585_valid : ∀ r∈block585,r.valid := PrefixTicket.checked_valid seed585_valid checked585_ordinary

theorem seed586_valid : seed586.valid := by
  have h : seed586=block585.getLastD seed585 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed585_valid checked585_ordinary
theorem checked586_ordinary : PrefixTicket.check seed586 block586=true := PrefixTicket.fastVectorCheck_implies checked586
theorem block586_valid : ∀ r∈block586,r.valid := PrefixTicket.checked_valid seed586_valid checked586_ordinary

theorem seed587_valid : seed587.valid := by
  have h : seed587=block586.getLastD seed586 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed586_valid checked586_ordinary
theorem checked587_ordinary : PrefixTicket.check seed587 block587=true := PrefixTicket.fastVectorCheck_implies checked587
theorem block587_valid : ∀ r∈block587,r.valid := PrefixTicket.checked_valid seed587_valid checked587_ordinary

theorem seed588_valid : seed588.valid := by
  have h : seed588=block587.getLastD seed587 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed587_valid checked587_ordinary
theorem checked588_ordinary : PrefixTicket.check seed588 block588=true := PrefixTicket.fastVectorCheck_implies checked588
theorem block588_valid : ∀ r∈block588,r.valid := PrefixTicket.checked_valid seed588_valid checked588_ordinary

theorem seed589_valid : seed589.valid := by
  have h : seed589=block588.getLastD seed588 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed588_valid checked588_ordinary
theorem checked589_ordinary : PrefixTicket.check seed589 block589=true := PrefixTicket.fastVectorCheck_implies checked589
theorem block589_valid : ∀ r∈block589,r.valid := PrefixTicket.checked_valid seed589_valid checked589_ordinary

theorem seed590_valid : seed590.valid := by
  have h : seed590=block589.getLastD seed589 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed589_valid checked589_ordinary
theorem checked590_ordinary : PrefixTicket.check seed590 block590=true := PrefixTicket.fastVectorCheck_implies checked590
theorem block590_valid : ∀ r∈block590,r.valid := PrefixTicket.checked_valid seed590_valid checked590_ordinary

theorem seed591_valid : seed591.valid := by
  have h : seed591=block590.getLastD seed590 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed590_valid checked590_ordinary
theorem checked591_ordinary : PrefixTicket.check seed591 block591=true := PrefixTicket.fastVectorCheck_implies checked591
theorem block591_valid : ∀ r∈block591,r.valid := PrefixTicket.checked_valid seed591_valid checked591_ordinary

theorem seed592_valid : seed592.valid := by
  have h : seed592=block591.getLastD seed591 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed591_valid checked591_ordinary
theorem checked592_ordinary : PrefixTicket.check seed592 block592=true := PrefixTicket.fastVectorCheck_implies checked592
theorem block592_valid : ∀ r∈block592,r.valid := PrefixTicket.checked_valid seed592_valid checked592_ordinary

theorem seed593_valid : seed593.valid := by
  have h : seed593=block592.getLastD seed592 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed592_valid checked592_ordinary
theorem checked593_ordinary : PrefixTicket.check seed593 block593=true := PrefixTicket.fastVectorCheck_implies checked593
theorem block593_valid : ∀ r∈block593,r.valid := PrefixTicket.checked_valid seed593_valid checked593_ordinary

theorem seed594_valid : seed594.valid := by
  have h : seed594=block593.getLastD seed593 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed593_valid checked593_ordinary
theorem checked594_ordinary : PrefixTicket.check seed594 block594=true := PrefixTicket.fastVectorCheck_implies checked594
theorem block594_valid : ∀ r∈block594,r.valid := PrefixTicket.checked_valid seed594_valid checked594_ordinary

theorem seed595_valid : seed595.valid := by
  have h : seed595=block594.getLastD seed594 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed594_valid checked594_ordinary
theorem checked595_ordinary : PrefixTicket.check seed595 block595=true := PrefixTicket.fastVectorCheck_implies checked595
theorem block595_valid : ∀ r∈block595,r.valid := PrefixTicket.checked_valid seed595_valid checked595_ordinary

theorem seed596_valid : seed596.valid := by
  have h : seed596=block595.getLastD seed595 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed595_valid checked595_ordinary
theorem checked596_ordinary : PrefixTicket.check seed596 block596=true := PrefixTicket.fastVectorCheck_implies checked596
theorem block596_valid : ∀ r∈block596,r.valid := PrefixTicket.checked_valid seed596_valid checked596_ordinary

theorem seed597_valid : seed597.valid := by
  have h : seed597=block596.getLastD seed596 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed596_valid checked596_ordinary
theorem checked597_ordinary : PrefixTicket.check seed597 block597=true := PrefixTicket.fastVectorCheck_implies checked597
theorem block597_valid : ∀ r∈block597,r.valid := PrefixTicket.checked_valid seed597_valid checked597_ordinary

theorem seed598_valid : seed598.valid := by
  have h : seed598=block597.getLastD seed597 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed597_valid checked597_ordinary
theorem checked598_ordinary : PrefixTicket.check seed598 block598=true := PrefixTicket.fastVectorCheck_implies checked598
theorem block598_valid : ∀ r∈block598,r.valid := PrefixTicket.checked_valid seed598_valid checked598_ordinary

theorem seed599_valid : seed599.valid := by
  have h : seed599=block598.getLastD seed598 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed598_valid checked598_ordinary
theorem checked599_ordinary : PrefixTicket.check seed599 block599=true := PrefixTicket.fastVectorCheck_implies checked599
theorem block599_valid : ∀ r∈block599,r.valid := PrefixTicket.checked_valid seed599_valid checked599_ordinary

def group24 : List PrefixTicket := (block576 ++ (block577 ++ (block578 ++ (block579 ++ (block580 ++ (block581 ++ (block582 ++ (block583 ++ (block584 ++ (block585 ++ (block586 ++ (block587 ++ (block588 ++ (block589 ++ (block590 ++ (block591 ++ (block592 ++ (block593 ++ (block594 ++ (block595 ++ (block596 ++ (block597 ++ (block598 ++ block599)))))))))))))))))))))))
theorem group24_valid : ∀ r∈group24,r.valid := appendValid block576_valid (appendValid block577_valid (appendValid block578_valid (appendValid block579_valid (appendValid block580_valid (appendValid block581_valid (appendValid block582_valid (appendValid block583_valid (appendValid block584_valid (appendValid block585_valid (appendValid block586_valid (appendValid block587_valid (appendValid block588_valid (appendValid block589_valid (appendValid block590_valid (appendValid block591_valid (appendValid block592_valid (appendValid block593_valid (appendValid block594_valid (appendValid block595_valid (appendValid block596_valid (appendValid block597_valid (appendValid block598_valid (block599_valid)))))))))))))))))))))))



theorem seed600_valid : seed600.valid := by
  have h : seed600=block599.getLastD seed599 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed599_valid checked599_ordinary
theorem checked600_ordinary : PrefixTicket.check seed600 block600=true := PrefixTicket.fastVectorCheck_implies checked600
theorem block600_valid : ∀ r∈block600,r.valid := PrefixTicket.checked_valid seed600_valid checked600_ordinary

theorem seed601_valid : seed601.valid := by
  have h : seed601=block600.getLastD seed600 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed600_valid checked600_ordinary
theorem checked601_ordinary : PrefixTicket.check seed601 block601=true := PrefixTicket.fastVectorCheck_implies checked601
theorem block601_valid : ∀ r∈block601,r.valid := PrefixTicket.checked_valid seed601_valid checked601_ordinary

theorem seed602_valid : seed602.valid := by
  have h : seed602=block601.getLastD seed601 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed601_valid checked601_ordinary
theorem checked602_ordinary : PrefixTicket.check seed602 block602=true := PrefixTicket.fastVectorCheck_implies checked602
theorem block602_valid : ∀ r∈block602,r.valid := PrefixTicket.checked_valid seed602_valid checked602_ordinary

theorem seed603_valid : seed603.valid := by
  have h : seed603=block602.getLastD seed602 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed602_valid checked602_ordinary
theorem checked603_ordinary : PrefixTicket.check seed603 block603=true := PrefixTicket.fastVectorCheck_implies checked603
theorem block603_valid : ∀ r∈block603,r.valid := PrefixTicket.checked_valid seed603_valid checked603_ordinary

theorem seed604_valid : seed604.valid := by
  have h : seed604=block603.getLastD seed603 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed603_valid checked603_ordinary
theorem checked604_ordinary : PrefixTicket.check seed604 block604=true := PrefixTicket.fastVectorCheck_implies checked604
theorem block604_valid : ∀ r∈block604,r.valid := PrefixTicket.checked_valid seed604_valid checked604_ordinary

theorem seed605_valid : seed605.valid := by
  have h : seed605=block604.getLastD seed604 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed604_valid checked604_ordinary
theorem checked605_ordinary : PrefixTicket.check seed605 block605=true := PrefixTicket.fastVectorCheck_implies checked605
theorem block605_valid : ∀ r∈block605,r.valid := PrefixTicket.checked_valid seed605_valid checked605_ordinary

theorem seed606_valid : seed606.valid := by
  have h : seed606=block605.getLastD seed605 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed605_valid checked605_ordinary
theorem checked606_ordinary : PrefixTicket.check seed606 block606=true := PrefixTicket.fastVectorCheck_implies checked606
theorem block606_valid : ∀ r∈block606,r.valid := PrefixTicket.checked_valid seed606_valid checked606_ordinary

theorem seed607_valid : seed607.valid := by
  have h : seed607=block606.getLastD seed606 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed606_valid checked606_ordinary
theorem checked607_ordinary : PrefixTicket.check seed607 block607=true := PrefixTicket.fastVectorCheck_implies checked607
theorem block607_valid : ∀ r∈block607,r.valid := PrefixTicket.checked_valid seed607_valid checked607_ordinary

theorem seed608_valid : seed608.valid := by
  have h : seed608=block607.getLastD seed607 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed607_valid checked607_ordinary
theorem checked608_ordinary : PrefixTicket.check seed608 block608=true := PrefixTicket.fastVectorCheck_implies checked608
theorem block608_valid : ∀ r∈block608,r.valid := PrefixTicket.checked_valid seed608_valid checked608_ordinary

theorem seed609_valid : seed609.valid := by
  have h : seed609=block608.getLastD seed608 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed608_valid checked608_ordinary
theorem checked609_ordinary : PrefixTicket.check seed609 block609=true := PrefixTicket.fastVectorCheck_implies checked609
theorem block609_valid : ∀ r∈block609,r.valid := PrefixTicket.checked_valid seed609_valid checked609_ordinary

theorem seed610_valid : seed610.valid := by
  have h : seed610=block609.getLastD seed609 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed609_valid checked609_ordinary
theorem checked610_ordinary : PrefixTicket.check seed610 block610=true := PrefixTicket.fastVectorCheck_implies checked610
theorem block610_valid : ∀ r∈block610,r.valid := PrefixTicket.checked_valid seed610_valid checked610_ordinary

theorem seed611_valid : seed611.valid := by
  have h : seed611=block610.getLastD seed610 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed610_valid checked610_ordinary
theorem checked611_ordinary : PrefixTicket.check seed611 block611=true := PrefixTicket.fastVectorCheck_implies checked611
theorem block611_valid : ∀ r∈block611,r.valid := PrefixTicket.checked_valid seed611_valid checked611_ordinary

theorem seed612_valid : seed612.valid := by
  have h : seed612=block611.getLastD seed611 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed611_valid checked611_ordinary
theorem checked612_ordinary : PrefixTicket.check seed612 block612=true := PrefixTicket.fastVectorCheck_implies checked612
theorem block612_valid : ∀ r∈block612,r.valid := PrefixTicket.checked_valid seed612_valid checked612_ordinary

theorem seed613_valid : seed613.valid := by
  have h : seed613=block612.getLastD seed612 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed612_valid checked612_ordinary
theorem checked613_ordinary : PrefixTicket.check seed613 block613=true := PrefixTicket.fastVectorCheck_implies checked613
theorem block613_valid : ∀ r∈block613,r.valid := PrefixTicket.checked_valid seed613_valid checked613_ordinary

theorem seed614_valid : seed614.valid := by
  have h : seed614=block613.getLastD seed613 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed613_valid checked613_ordinary
theorem checked614_ordinary : PrefixTicket.check seed614 block614=true := PrefixTicket.fastVectorCheck_implies checked614
theorem block614_valid : ∀ r∈block614,r.valid := PrefixTicket.checked_valid seed614_valid checked614_ordinary

theorem seed615_valid : seed615.valid := by
  have h : seed615=block614.getLastD seed614 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed614_valid checked614_ordinary
theorem checked615_ordinary : PrefixTicket.check seed615 block615=true := PrefixTicket.fastVectorCheck_implies checked615
theorem block615_valid : ∀ r∈block615,r.valid := PrefixTicket.checked_valid seed615_valid checked615_ordinary

theorem seed616_valid : seed616.valid := by
  have h : seed616=block615.getLastD seed615 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed615_valid checked615_ordinary
theorem checked616_ordinary : PrefixTicket.check seed616 block616=true := PrefixTicket.fastVectorCheck_implies checked616
theorem block616_valid : ∀ r∈block616,r.valid := PrefixTicket.checked_valid seed616_valid checked616_ordinary

theorem seed617_valid : seed617.valid := by
  have h : seed617=block616.getLastD seed616 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed616_valid checked616_ordinary
theorem checked617_ordinary : PrefixTicket.check seed617 block617=true := PrefixTicket.fastVectorCheck_implies checked617
theorem block617_valid : ∀ r∈block617,r.valid := PrefixTicket.checked_valid seed617_valid checked617_ordinary

theorem seed618_valid : seed618.valid := by
  have h : seed618=block617.getLastD seed617 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed617_valid checked617_ordinary
theorem checked618_ordinary : PrefixTicket.check seed618 block618=true := PrefixTicket.fastVectorCheck_implies checked618
theorem block618_valid : ∀ r∈block618,r.valid := PrefixTicket.checked_valid seed618_valid checked618_ordinary

theorem seed619_valid : seed619.valid := by
  have h : seed619=block618.getLastD seed618 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed618_valid checked618_ordinary
theorem checked619_ordinary : PrefixTicket.check seed619 block619=true := PrefixTicket.fastVectorCheck_implies checked619
theorem block619_valid : ∀ r∈block619,r.valid := PrefixTicket.checked_valid seed619_valid checked619_ordinary

theorem seed620_valid : seed620.valid := by
  have h : seed620=block619.getLastD seed619 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed619_valid checked619_ordinary
theorem checked620_ordinary : PrefixTicket.check seed620 block620=true := PrefixTicket.fastVectorCheck_implies checked620
theorem block620_valid : ∀ r∈block620,r.valid := PrefixTicket.checked_valid seed620_valid checked620_ordinary

theorem seed621_valid : seed621.valid := by
  have h : seed621=block620.getLastD seed620 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed620_valid checked620_ordinary
theorem checked621_ordinary : PrefixTicket.check seed621 block621=true := PrefixTicket.fastVectorCheck_implies checked621
theorem block621_valid : ∀ r∈block621,r.valid := PrefixTicket.checked_valid seed621_valid checked621_ordinary

theorem seed622_valid : seed622.valid := by
  have h : seed622=block621.getLastD seed621 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed621_valid checked621_ordinary
theorem checked622_ordinary : PrefixTicket.check seed622 block622=true := PrefixTicket.fastVectorCheck_implies checked622
theorem block622_valid : ∀ r∈block622,r.valid := PrefixTicket.checked_valid seed622_valid checked622_ordinary

theorem seed623_valid : seed623.valid := by
  have h : seed623=block622.getLastD seed622 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed622_valid checked622_ordinary
theorem checked623_ordinary : PrefixTicket.check seed623 block623=true := PrefixTicket.fastVectorCheck_implies checked623
theorem block623_valid : ∀ r∈block623,r.valid := PrefixTicket.checked_valid seed623_valid checked623_ordinary

def group25 : List PrefixTicket := (block600 ++ (block601 ++ (block602 ++ (block603 ++ (block604 ++ (block605 ++ (block606 ++ (block607 ++ (block608 ++ (block609 ++ (block610 ++ (block611 ++ (block612 ++ (block613 ++ (block614 ++ (block615 ++ (block616 ++ (block617 ++ (block618 ++ (block619 ++ (block620 ++ (block621 ++ (block622 ++ block623)))))))))))))))))))))))
theorem group25_valid : ∀ r∈group25,r.valid := appendValid block600_valid (appendValid block601_valid (appendValid block602_valid (appendValid block603_valid (appendValid block604_valid (appendValid block605_valid (appendValid block606_valid (appendValid block607_valid (appendValid block608_valid (appendValid block609_valid (appendValid block610_valid (appendValid block611_valid (appendValid block612_valid (appendValid block613_valid (appendValid block614_valid (appendValid block615_valid (appendValid block616_valid (appendValid block617_valid (appendValid block618_valid (appendValid block619_valid (appendValid block620_valid (appendValid block621_valid (appendValid block622_valid (block623_valid)))))))))))))))))))))))



theorem seed624_valid : seed624.valid := by
  have h : seed624=block623.getLastD seed623 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed623_valid checked623_ordinary
theorem checked624_ordinary : PrefixTicket.check seed624 block624=true := PrefixTicket.fastVectorCheck_implies checked624
theorem block624_valid : ∀ r∈block624,r.valid := PrefixTicket.checked_valid seed624_valid checked624_ordinary

theorem seed625_valid : seed625.valid := by
  have h : seed625=block624.getLastD seed624 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed624_valid checked624_ordinary
theorem checked625_ordinary : PrefixTicket.check seed625 block625=true := PrefixTicket.fastVectorCheck_implies checked625
theorem block625_valid : ∀ r∈block625,r.valid := PrefixTicket.checked_valid seed625_valid checked625_ordinary

theorem seed626_valid : seed626.valid := by
  have h : seed626=block625.getLastD seed625 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed625_valid checked625_ordinary
theorem checked626_ordinary : PrefixTicket.check seed626 block626=true := PrefixTicket.fastVectorCheck_implies checked626
theorem block626_valid : ∀ r∈block626,r.valid := PrefixTicket.checked_valid seed626_valid checked626_ordinary

theorem seed627_valid : seed627.valid := by
  have h : seed627=block626.getLastD seed626 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed626_valid checked626_ordinary
theorem checked627_ordinary : PrefixTicket.check seed627 block627=true := PrefixTicket.fastVectorCheck_implies checked627
theorem block627_valid : ∀ r∈block627,r.valid := PrefixTicket.checked_valid seed627_valid checked627_ordinary

theorem seed628_valid : seed628.valid := by
  have h : seed628=block627.getLastD seed627 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed627_valid checked627_ordinary
theorem checked628_ordinary : PrefixTicket.check seed628 block628=true := PrefixTicket.fastVectorCheck_implies checked628
theorem block628_valid : ∀ r∈block628,r.valid := PrefixTicket.checked_valid seed628_valid checked628_ordinary

theorem seed629_valid : seed629.valid := by
  have h : seed629=block628.getLastD seed628 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed628_valid checked628_ordinary
theorem checked629_ordinary : PrefixTicket.check seed629 block629=true := PrefixTicket.fastVectorCheck_implies checked629
theorem block629_valid : ∀ r∈block629,r.valid := PrefixTicket.checked_valid seed629_valid checked629_ordinary

theorem seed630_valid : seed630.valid := by
  have h : seed630=block629.getLastD seed629 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed629_valid checked629_ordinary
theorem checked630_ordinary : PrefixTicket.check seed630 block630=true := PrefixTicket.fastVectorCheck_implies checked630
theorem block630_valid : ∀ r∈block630,r.valid := PrefixTicket.checked_valid seed630_valid checked630_ordinary

theorem seed631_valid : seed631.valid := by
  have h : seed631=block630.getLastD seed630 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed630_valid checked630_ordinary
theorem checked631_ordinary : PrefixTicket.check seed631 block631=true := PrefixTicket.fastVectorCheck_implies checked631
theorem block631_valid : ∀ r∈block631,r.valid := PrefixTicket.checked_valid seed631_valid checked631_ordinary

theorem seed632_valid : seed632.valid := by
  have h : seed632=block631.getLastD seed631 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed631_valid checked631_ordinary
theorem checked632_ordinary : PrefixTicket.check seed632 block632=true := PrefixTicket.fastVectorCheck_implies checked632
theorem block632_valid : ∀ r∈block632,r.valid := PrefixTicket.checked_valid seed632_valid checked632_ordinary

theorem seed633_valid : seed633.valid := by
  have h : seed633=block632.getLastD seed632 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed632_valid checked632_ordinary
theorem checked633_ordinary : PrefixTicket.check seed633 block633=true := PrefixTicket.fastVectorCheck_implies checked633
theorem block633_valid : ∀ r∈block633,r.valid := PrefixTicket.checked_valid seed633_valid checked633_ordinary

theorem seed634_valid : seed634.valid := by
  have h : seed634=block633.getLastD seed633 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed633_valid checked633_ordinary
theorem checked634_ordinary : PrefixTicket.check seed634 block634=true := PrefixTicket.fastVectorCheck_implies checked634
theorem block634_valid : ∀ r∈block634,r.valid := PrefixTicket.checked_valid seed634_valid checked634_ordinary

theorem seed635_valid : seed635.valid := by
  have h : seed635=block634.getLastD seed634 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed634_valid checked634_ordinary
theorem checked635_ordinary : PrefixTicket.check seed635 block635=true := PrefixTicket.fastVectorCheck_implies checked635
theorem block635_valid : ∀ r∈block635,r.valid := PrefixTicket.checked_valid seed635_valid checked635_ordinary

theorem seed636_valid : seed636.valid := by
  have h : seed636=block635.getLastD seed635 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed635_valid checked635_ordinary
theorem checked636_ordinary : PrefixTicket.check seed636 block636=true := PrefixTicket.fastVectorCheck_implies checked636
theorem block636_valid : ∀ r∈block636,r.valid := PrefixTicket.checked_valid seed636_valid checked636_ordinary

theorem seed637_valid : seed637.valid := by
  have h : seed637=block636.getLastD seed636 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed636_valid checked636_ordinary
theorem checked637_ordinary : PrefixTicket.check seed637 block637=true := PrefixTicket.fastVectorCheck_implies checked637
theorem block637_valid : ∀ r∈block637,r.valid := PrefixTicket.checked_valid seed637_valid checked637_ordinary

theorem seed638_valid : seed638.valid := by
  have h : seed638=block637.getLastD seed637 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed637_valid checked637_ordinary
theorem checked638_ordinary : PrefixTicket.check seed638 block638=true := PrefixTicket.fastVectorCheck_implies checked638
theorem block638_valid : ∀ r∈block638,r.valid := PrefixTicket.checked_valid seed638_valid checked638_ordinary

theorem seed639_valid : seed639.valid := by
  have h : seed639=block638.getLastD seed638 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed638_valid checked638_ordinary
theorem checked639_ordinary : PrefixTicket.check seed639 block639=true := PrefixTicket.fastVectorCheck_implies checked639
theorem block639_valid : ∀ r∈block639,r.valid := PrefixTicket.checked_valid seed639_valid checked639_ordinary

theorem seed640_valid : seed640.valid := by
  have h : seed640=block639.getLastD seed639 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed639_valid checked639_ordinary
theorem checked640_ordinary : PrefixTicket.check seed640 block640=true := PrefixTicket.fastVectorCheck_implies checked640
theorem block640_valid : ∀ r∈block640,r.valid := PrefixTicket.checked_valid seed640_valid checked640_ordinary

theorem seed641_valid : seed641.valid := by
  have h : seed641=block640.getLastD seed640 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed640_valid checked640_ordinary
theorem checked641_ordinary : PrefixTicket.check seed641 block641=true := PrefixTicket.fastVectorCheck_implies checked641
theorem block641_valid : ∀ r∈block641,r.valid := PrefixTicket.checked_valid seed641_valid checked641_ordinary

theorem seed642_valid : seed642.valid := by
  have h : seed642=block641.getLastD seed641 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed641_valid checked641_ordinary
theorem checked642_ordinary : PrefixTicket.check seed642 block642=true := PrefixTicket.fastVectorCheck_implies checked642
theorem block642_valid : ∀ r∈block642,r.valid := PrefixTicket.checked_valid seed642_valid checked642_ordinary

theorem seed643_valid : seed643.valid := by
  have h : seed643=block642.getLastD seed642 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed642_valid checked642_ordinary
theorem checked643_ordinary : PrefixTicket.check seed643 block643=true := PrefixTicket.fastVectorCheck_implies checked643
theorem block643_valid : ∀ r∈block643,r.valid := PrefixTicket.checked_valid seed643_valid checked643_ordinary

theorem seed644_valid : seed644.valid := by
  have h : seed644=block643.getLastD seed643 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed643_valid checked643_ordinary
theorem checked644_ordinary : PrefixTicket.check seed644 block644=true := PrefixTicket.fastVectorCheck_implies checked644
theorem block644_valid : ∀ r∈block644,r.valid := PrefixTicket.checked_valid seed644_valid checked644_ordinary

theorem seed645_valid : seed645.valid := by
  have h : seed645=block644.getLastD seed644 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed644_valid checked644_ordinary
theorem checked645_ordinary : PrefixTicket.check seed645 block645=true := PrefixTicket.fastVectorCheck_implies checked645
theorem block645_valid : ∀ r∈block645,r.valid := PrefixTicket.checked_valid seed645_valid checked645_ordinary

theorem seed646_valid : seed646.valid := by
  have h : seed646=block645.getLastD seed645 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed645_valid checked645_ordinary
theorem checked646_ordinary : PrefixTicket.check seed646 block646=true := PrefixTicket.fastVectorCheck_implies checked646
theorem block646_valid : ∀ r∈block646,r.valid := PrefixTicket.checked_valid seed646_valid checked646_ordinary

theorem seed647_valid : seed647.valid := by
  have h : seed647=block646.getLastD seed646 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed646_valid checked646_ordinary
theorem checked647_ordinary : PrefixTicket.check seed647 block647=true := PrefixTicket.fastVectorCheck_implies checked647
theorem block647_valid : ∀ r∈block647,r.valid := PrefixTicket.checked_valid seed647_valid checked647_ordinary

def group26 : List PrefixTicket := (block624 ++ (block625 ++ (block626 ++ (block627 ++ (block628 ++ (block629 ++ (block630 ++ (block631 ++ (block632 ++ (block633 ++ (block634 ++ (block635 ++ (block636 ++ (block637 ++ (block638 ++ (block639 ++ (block640 ++ (block641 ++ (block642 ++ (block643 ++ (block644 ++ (block645 ++ (block646 ++ block647)))))))))))))))))))))))
theorem group26_valid : ∀ r∈group26,r.valid := appendValid block624_valid (appendValid block625_valid (appendValid block626_valid (appendValid block627_valid (appendValid block628_valid (appendValid block629_valid (appendValid block630_valid (appendValid block631_valid (appendValid block632_valid (appendValid block633_valid (appendValid block634_valid (appendValid block635_valid (appendValid block636_valid (appendValid block637_valid (appendValid block638_valid (appendValid block639_valid (appendValid block640_valid (appendValid block641_valid (appendValid block642_valid (appendValid block643_valid (appendValid block644_valid (appendValid block645_valid (appendValid block646_valid (block647_valid)))))))))))))))))))))))



theorem seed648_valid : seed648.valid := by
  have h : seed648=block647.getLastD seed647 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed647_valid checked647_ordinary
theorem checked648_ordinary : PrefixTicket.check seed648 block648=true := PrefixTicket.fastVectorCheck_implies checked648
theorem block648_valid : ∀ r∈block648,r.valid := PrefixTicket.checked_valid seed648_valid checked648_ordinary

theorem seed649_valid : seed649.valid := by
  have h : seed649=block648.getLastD seed648 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed648_valid checked648_ordinary
theorem checked649_ordinary : PrefixTicket.check seed649 block649=true := PrefixTicket.fastVectorCheck_implies checked649
theorem block649_valid : ∀ r∈block649,r.valid := PrefixTicket.checked_valid seed649_valid checked649_ordinary

theorem seed650_valid : seed650.valid := by
  have h : seed650=block649.getLastD seed649 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed649_valid checked649_ordinary
theorem checked650_ordinary : PrefixTicket.check seed650 block650=true := PrefixTicket.fastVectorCheck_implies checked650
theorem block650_valid : ∀ r∈block650,r.valid := PrefixTicket.checked_valid seed650_valid checked650_ordinary

theorem seed651_valid : seed651.valid := by
  have h : seed651=block650.getLastD seed650 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed650_valid checked650_ordinary
theorem checked651_ordinary : PrefixTicket.check seed651 block651=true := PrefixTicket.fastVectorCheck_implies checked651
theorem block651_valid : ∀ r∈block651,r.valid := PrefixTicket.checked_valid seed651_valid checked651_ordinary

theorem seed652_valid : seed652.valid := by
  have h : seed652=block651.getLastD seed651 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed651_valid checked651_ordinary
theorem checked652_ordinary : PrefixTicket.check seed652 block652=true := PrefixTicket.fastVectorCheck_implies checked652
theorem block652_valid : ∀ r∈block652,r.valid := PrefixTicket.checked_valid seed652_valid checked652_ordinary

theorem seed653_valid : seed653.valid := by
  have h : seed653=block652.getLastD seed652 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed652_valid checked652_ordinary
theorem checked653_ordinary : PrefixTicket.check seed653 block653=true := PrefixTicket.fastVectorCheck_implies checked653
theorem block653_valid : ∀ r∈block653,r.valid := PrefixTicket.checked_valid seed653_valid checked653_ordinary

theorem seed654_valid : seed654.valid := by
  have h : seed654=block653.getLastD seed653 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed653_valid checked653_ordinary
theorem checked654_ordinary : PrefixTicket.check seed654 block654=true := PrefixTicket.fastVectorCheck_implies checked654
theorem block654_valid : ∀ r∈block654,r.valid := PrefixTicket.checked_valid seed654_valid checked654_ordinary

theorem seed655_valid : seed655.valid := by
  have h : seed655=block654.getLastD seed654 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed654_valid checked654_ordinary
theorem checked655_ordinary : PrefixTicket.check seed655 block655=true := PrefixTicket.fastVectorCheck_implies checked655
theorem block655_valid : ∀ r∈block655,r.valid := PrefixTicket.checked_valid seed655_valid checked655_ordinary

theorem seed656_valid : seed656.valid := by
  have h : seed656=block655.getLastD seed655 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed655_valid checked655_ordinary
theorem checked656_ordinary : PrefixTicket.check seed656 block656=true := PrefixTicket.fastVectorCheck_implies checked656
theorem block656_valid : ∀ r∈block656,r.valid := PrefixTicket.checked_valid seed656_valid checked656_ordinary

theorem seed657_valid : seed657.valid := by
  have h : seed657=block656.getLastD seed656 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed656_valid checked656_ordinary
theorem checked657_ordinary : PrefixTicket.check seed657 block657=true := PrefixTicket.fastVectorCheck_implies checked657
theorem block657_valid : ∀ r∈block657,r.valid := PrefixTicket.checked_valid seed657_valid checked657_ordinary

theorem seed658_valid : seed658.valid := by
  have h : seed658=block657.getLastD seed657 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed657_valid checked657_ordinary
theorem checked658_ordinary : PrefixTicket.check seed658 block658=true := PrefixTicket.fastVectorCheck_implies checked658
theorem block658_valid : ∀ r∈block658,r.valid := PrefixTicket.checked_valid seed658_valid checked658_ordinary

theorem seed659_valid : seed659.valid := by
  have h : seed659=block658.getLastD seed658 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed658_valid checked658_ordinary
theorem checked659_ordinary : PrefixTicket.check seed659 block659=true := PrefixTicket.fastVectorCheck_implies checked659
theorem block659_valid : ∀ r∈block659,r.valid := PrefixTicket.checked_valid seed659_valid checked659_ordinary

theorem seed660_valid : seed660.valid := by
  have h : seed660=block659.getLastD seed659 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed659_valid checked659_ordinary
theorem checked660_ordinary : PrefixTicket.check seed660 block660=true := PrefixTicket.fastVectorCheck_implies checked660
theorem block660_valid : ∀ r∈block660,r.valid := PrefixTicket.checked_valid seed660_valid checked660_ordinary

theorem seed661_valid : seed661.valid := by
  have h : seed661=block660.getLastD seed660 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed660_valid checked660_ordinary
theorem checked661_ordinary : PrefixTicket.check seed661 block661=true := PrefixTicket.fastVectorCheck_implies checked661
theorem block661_valid : ∀ r∈block661,r.valid := PrefixTicket.checked_valid seed661_valid checked661_ordinary

theorem seed662_valid : seed662.valid := by
  have h : seed662=block661.getLastD seed661 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed661_valid checked661_ordinary
theorem checked662_ordinary : PrefixTicket.check seed662 block662=true := PrefixTicket.fastVectorCheck_implies checked662
theorem block662_valid : ∀ r∈block662,r.valid := PrefixTicket.checked_valid seed662_valid checked662_ordinary

theorem seed663_valid : seed663.valid := by
  have h : seed663=block662.getLastD seed662 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed662_valid checked662_ordinary
theorem checked663_ordinary : PrefixTicket.check seed663 block663=true := PrefixTicket.fastVectorCheck_implies checked663
theorem block663_valid : ∀ r∈block663,r.valid := PrefixTicket.checked_valid seed663_valid checked663_ordinary

theorem seed664_valid : seed664.valid := by
  have h : seed664=block663.getLastD seed663 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed663_valid checked663_ordinary
theorem checked664_ordinary : PrefixTicket.check seed664 block664=true := PrefixTicket.fastVectorCheck_implies checked664
theorem block664_valid : ∀ r∈block664,r.valid := PrefixTicket.checked_valid seed664_valid checked664_ordinary

theorem seed665_valid : seed665.valid := by
  have h : seed665=block664.getLastD seed664 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed664_valid checked664_ordinary
theorem checked665_ordinary : PrefixTicket.check seed665 block665=true := PrefixTicket.fastVectorCheck_implies checked665
theorem block665_valid : ∀ r∈block665,r.valid := PrefixTicket.checked_valid seed665_valid checked665_ordinary

theorem seed666_valid : seed666.valid := by
  have h : seed666=block665.getLastD seed665 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed665_valid checked665_ordinary
theorem checked666_ordinary : PrefixTicket.check seed666 block666=true := PrefixTicket.fastVectorCheck_implies checked666
theorem block666_valid : ∀ r∈block666,r.valid := PrefixTicket.checked_valid seed666_valid checked666_ordinary

theorem seed667_valid : seed667.valid := by
  have h : seed667=block666.getLastD seed666 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed666_valid checked666_ordinary
theorem checked667_ordinary : PrefixTicket.check seed667 block667=true := PrefixTicket.fastVectorCheck_implies checked667
theorem block667_valid : ∀ r∈block667,r.valid := PrefixTicket.checked_valid seed667_valid checked667_ordinary

theorem seed668_valid : seed668.valid := by
  have h : seed668=block667.getLastD seed667 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed667_valid checked667_ordinary
theorem checked668_ordinary : PrefixTicket.check seed668 block668=true := PrefixTicket.fastVectorCheck_implies checked668
theorem block668_valid : ∀ r∈block668,r.valid := PrefixTicket.checked_valid seed668_valid checked668_ordinary

theorem seed669_valid : seed669.valid := by
  have h : seed669=block668.getLastD seed668 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed668_valid checked668_ordinary
theorem checked669_ordinary : PrefixTicket.check seed669 block669=true := PrefixTicket.fastVectorCheck_implies checked669
theorem block669_valid : ∀ r∈block669,r.valid := PrefixTicket.checked_valid seed669_valid checked669_ordinary

theorem seed670_valid : seed670.valid := by
  have h : seed670=block669.getLastD seed669 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed669_valid checked669_ordinary
theorem checked670_ordinary : PrefixTicket.check seed670 block670=true := PrefixTicket.fastVectorCheck_implies checked670
theorem block670_valid : ∀ r∈block670,r.valid := PrefixTicket.checked_valid seed670_valid checked670_ordinary

theorem seed671_valid : seed671.valid := by
  have h : seed671=block670.getLastD seed670 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed670_valid checked670_ordinary
theorem checked671_ordinary : PrefixTicket.check seed671 block671=true := PrefixTicket.fastVectorCheck_implies checked671
theorem block671_valid : ∀ r∈block671,r.valid := PrefixTicket.checked_valid seed671_valid checked671_ordinary

def group27 : List PrefixTicket := (block648 ++ (block649 ++ (block650 ++ (block651 ++ (block652 ++ (block653 ++ (block654 ++ (block655 ++ (block656 ++ (block657 ++ (block658 ++ (block659 ++ (block660 ++ (block661 ++ (block662 ++ (block663 ++ (block664 ++ (block665 ++ (block666 ++ (block667 ++ (block668 ++ (block669 ++ (block670 ++ block671)))))))))))))))))))))))
theorem group27_valid : ∀ r∈group27,r.valid := appendValid block648_valid (appendValid block649_valid (appendValid block650_valid (appendValid block651_valid (appendValid block652_valid (appendValid block653_valid (appendValid block654_valid (appendValid block655_valid (appendValid block656_valid (appendValid block657_valid (appendValid block658_valid (appendValid block659_valid (appendValid block660_valid (appendValid block661_valid (appendValid block662_valid (appendValid block663_valid (appendValid block664_valid (appendValid block665_valid (appendValid block666_valid (appendValid block667_valid (appendValid block668_valid (appendValid block669_valid (appendValid block670_valid (block671_valid)))))))))))))))))))))))



theorem seed672_valid : seed672.valid := by
  have h : seed672=block671.getLastD seed671 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed671_valid checked671_ordinary
theorem checked672_ordinary : PrefixTicket.check seed672 block672=true := PrefixTicket.fastVectorCheck_implies checked672
theorem block672_valid : ∀ r∈block672,r.valid := PrefixTicket.checked_valid seed672_valid checked672_ordinary

theorem seed673_valid : seed673.valid := by
  have h : seed673=block672.getLastD seed672 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed672_valid checked672_ordinary
theorem checked673_ordinary : PrefixTicket.check seed673 block673=true := PrefixTicket.fastVectorCheck_implies checked673
theorem block673_valid : ∀ r∈block673,r.valid := PrefixTicket.checked_valid seed673_valid checked673_ordinary

theorem seed674_valid : seed674.valid := by
  have h : seed674=block673.getLastD seed673 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed673_valid checked673_ordinary
theorem checked674_ordinary : PrefixTicket.check seed674 block674=true := PrefixTicket.fastVectorCheck_implies checked674
theorem block674_valid : ∀ r∈block674,r.valid := PrefixTicket.checked_valid seed674_valid checked674_ordinary

theorem seed675_valid : seed675.valid := by
  have h : seed675=block674.getLastD seed674 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed674_valid checked674_ordinary
theorem checked675_ordinary : PrefixTicket.check seed675 block675=true := PrefixTicket.fastVectorCheck_implies checked675
theorem block675_valid : ∀ r∈block675,r.valid := PrefixTicket.checked_valid seed675_valid checked675_ordinary

theorem seed676_valid : seed676.valid := by
  have h : seed676=block675.getLastD seed675 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed675_valid checked675_ordinary
theorem checked676_ordinary : PrefixTicket.check seed676 block676=true := PrefixTicket.fastVectorCheck_implies checked676
theorem block676_valid : ∀ r∈block676,r.valid := PrefixTicket.checked_valid seed676_valid checked676_ordinary

theorem seed677_valid : seed677.valid := by
  have h : seed677=block676.getLastD seed676 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed676_valid checked676_ordinary
theorem checked677_ordinary : PrefixTicket.check seed677 block677=true := PrefixTicket.fastVectorCheck_implies checked677
theorem block677_valid : ∀ r∈block677,r.valid := PrefixTicket.checked_valid seed677_valid checked677_ordinary

theorem seed678_valid : seed678.valid := by
  have h : seed678=block677.getLastD seed677 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed677_valid checked677_ordinary
theorem checked678_ordinary : PrefixTicket.check seed678 block678=true := PrefixTicket.fastVectorCheck_implies checked678
theorem block678_valid : ∀ r∈block678,r.valid := PrefixTicket.checked_valid seed678_valid checked678_ordinary

theorem seed679_valid : seed679.valid := by
  have h : seed679=block678.getLastD seed678 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed678_valid checked678_ordinary
theorem checked679_ordinary : PrefixTicket.check seed679 block679=true := PrefixTicket.fastVectorCheck_implies checked679
theorem block679_valid : ∀ r∈block679,r.valid := PrefixTicket.checked_valid seed679_valid checked679_ordinary

theorem seed680_valid : seed680.valid := by
  have h : seed680=block679.getLastD seed679 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed679_valid checked679_ordinary
theorem checked680_ordinary : PrefixTicket.check seed680 block680=true := PrefixTicket.fastVectorCheck_implies checked680
theorem block680_valid : ∀ r∈block680,r.valid := PrefixTicket.checked_valid seed680_valid checked680_ordinary

theorem seed681_valid : seed681.valid := by
  have h : seed681=block680.getLastD seed680 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed680_valid checked680_ordinary
theorem checked681_ordinary : PrefixTicket.check seed681 block681=true := PrefixTicket.fastVectorCheck_implies checked681
theorem block681_valid : ∀ r∈block681,r.valid := PrefixTicket.checked_valid seed681_valid checked681_ordinary

theorem seed682_valid : seed682.valid := by
  have h : seed682=block681.getLastD seed681 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed681_valid checked681_ordinary
theorem checked682_ordinary : PrefixTicket.check seed682 block682=true := PrefixTicket.fastVectorCheck_implies checked682
theorem block682_valid : ∀ r∈block682,r.valid := PrefixTicket.checked_valid seed682_valid checked682_ordinary

theorem seed683_valid : seed683.valid := by
  have h : seed683=block682.getLastD seed682 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed682_valid checked682_ordinary
theorem checked683_ordinary : PrefixTicket.check seed683 block683=true := PrefixTicket.fastVectorCheck_implies checked683
theorem block683_valid : ∀ r∈block683,r.valid := PrefixTicket.checked_valid seed683_valid checked683_ordinary

theorem seed684_valid : seed684.valid := by
  have h : seed684=block683.getLastD seed683 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed683_valid checked683_ordinary
theorem checked684_ordinary : PrefixTicket.check seed684 block684=true := PrefixTicket.fastVectorCheck_implies checked684
theorem block684_valid : ∀ r∈block684,r.valid := PrefixTicket.checked_valid seed684_valid checked684_ordinary

theorem seed685_valid : seed685.valid := by
  have h : seed685=block684.getLastD seed684 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed684_valid checked684_ordinary
theorem checked685_ordinary : PrefixTicket.check seed685 block685=true := PrefixTicket.fastVectorCheck_implies checked685
theorem block685_valid : ∀ r∈block685,r.valid := PrefixTicket.checked_valid seed685_valid checked685_ordinary

theorem seed686_valid : seed686.valid := by
  have h : seed686=block685.getLastD seed685 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed685_valid checked685_ordinary
theorem checked686_ordinary : PrefixTicket.check seed686 block686=true := PrefixTicket.fastVectorCheck_implies checked686
theorem block686_valid : ∀ r∈block686,r.valid := PrefixTicket.checked_valid seed686_valid checked686_ordinary

theorem seed687_valid : seed687.valid := by
  have h : seed687=block686.getLastD seed686 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed686_valid checked686_ordinary
theorem checked687_ordinary : PrefixTicket.check seed687 block687=true := PrefixTicket.fastVectorCheck_implies checked687
theorem block687_valid : ∀ r∈block687,r.valid := PrefixTicket.checked_valid seed687_valid checked687_ordinary

theorem seed688_valid : seed688.valid := by
  have h : seed688=block687.getLastD seed687 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed687_valid checked687_ordinary
theorem checked688_ordinary : PrefixTicket.check seed688 block688=true := PrefixTicket.fastVectorCheck_implies checked688
theorem block688_valid : ∀ r∈block688,r.valid := PrefixTicket.checked_valid seed688_valid checked688_ordinary

theorem seed689_valid : seed689.valid := by
  have h : seed689=block688.getLastD seed688 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed688_valid checked688_ordinary
theorem checked689_ordinary : PrefixTicket.check seed689 block689=true := PrefixTicket.fastVectorCheck_implies checked689
theorem block689_valid : ∀ r∈block689,r.valid := PrefixTicket.checked_valid seed689_valid checked689_ordinary

theorem seed690_valid : seed690.valid := by
  have h : seed690=block689.getLastD seed689 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed689_valid checked689_ordinary
theorem checked690_ordinary : PrefixTicket.check seed690 block690=true := PrefixTicket.fastVectorCheck_implies checked690
theorem block690_valid : ∀ r∈block690,r.valid := PrefixTicket.checked_valid seed690_valid checked690_ordinary

theorem seed691_valid : seed691.valid := by
  have h : seed691=block690.getLastD seed690 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed690_valid checked690_ordinary
theorem checked691_ordinary : PrefixTicket.check seed691 block691=true := PrefixTicket.fastVectorCheck_implies checked691
theorem block691_valid : ∀ r∈block691,r.valid := PrefixTicket.checked_valid seed691_valid checked691_ordinary

theorem seed692_valid : seed692.valid := by
  have h : seed692=block691.getLastD seed691 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed691_valid checked691_ordinary
theorem checked692_ordinary : PrefixTicket.check seed692 block692=true := PrefixTicket.fastVectorCheck_implies checked692
theorem block692_valid : ∀ r∈block692,r.valid := PrefixTicket.checked_valid seed692_valid checked692_ordinary

theorem seed693_valid : seed693.valid := by
  have h : seed693=block692.getLastD seed692 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed692_valid checked692_ordinary
theorem checked693_ordinary : PrefixTicket.check seed693 block693=true := PrefixTicket.fastVectorCheck_implies checked693
theorem block693_valid : ∀ r∈block693,r.valid := PrefixTicket.checked_valid seed693_valid checked693_ordinary

theorem seed694_valid : seed694.valid := by
  have h : seed694=block693.getLastD seed693 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed693_valid checked693_ordinary
theorem checked694_ordinary : PrefixTicket.check seed694 block694=true := PrefixTicket.fastVectorCheck_implies checked694
theorem block694_valid : ∀ r∈block694,r.valid := PrefixTicket.checked_valid seed694_valid checked694_ordinary

theorem seed695_valid : seed695.valid := by
  have h : seed695=block694.getLastD seed694 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed694_valid checked694_ordinary
theorem checked695_ordinary : PrefixTicket.check seed695 block695=true := PrefixTicket.fastVectorCheck_implies checked695
theorem block695_valid : ∀ r∈block695,r.valid := PrefixTicket.checked_valid seed695_valid checked695_ordinary

def group28 : List PrefixTicket := (block672 ++ (block673 ++ (block674 ++ (block675 ++ (block676 ++ (block677 ++ (block678 ++ (block679 ++ (block680 ++ (block681 ++ (block682 ++ (block683 ++ (block684 ++ (block685 ++ (block686 ++ (block687 ++ (block688 ++ (block689 ++ (block690 ++ (block691 ++ (block692 ++ (block693 ++ (block694 ++ block695)))))))))))))))))))))))
theorem group28_valid : ∀ r∈group28,r.valid := appendValid block672_valid (appendValid block673_valid (appendValid block674_valid (appendValid block675_valid (appendValid block676_valid (appendValid block677_valid (appendValid block678_valid (appendValid block679_valid (appendValid block680_valid (appendValid block681_valid (appendValid block682_valid (appendValid block683_valid (appendValid block684_valid (appendValid block685_valid (appendValid block686_valid (appendValid block687_valid (appendValid block688_valid (appendValid block689_valid (appendValid block690_valid (appendValid block691_valid (appendValid block692_valid (appendValid block693_valid (appendValid block694_valid (block695_valid)))))))))))))))))))))))



theorem seed696_valid : seed696.valid := by
  have h : seed696=block695.getLastD seed695 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed695_valid checked695_ordinary
theorem checked696_ordinary : PrefixTicket.check seed696 block696=true := PrefixTicket.fastVectorCheck_implies checked696
theorem block696_valid : ∀ r∈block696,r.valid := PrefixTicket.checked_valid seed696_valid checked696_ordinary

theorem seed697_valid : seed697.valid := by
  have h : seed697=block696.getLastD seed696 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed696_valid checked696_ordinary
theorem checked697_ordinary : PrefixTicket.check seed697 block697=true := PrefixTicket.fastVectorCheck_implies checked697
theorem block697_valid : ∀ r∈block697,r.valid := PrefixTicket.checked_valid seed697_valid checked697_ordinary

theorem seed698_valid : seed698.valid := by
  have h : seed698=block697.getLastD seed697 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed697_valid checked697_ordinary
theorem checked698_ordinary : PrefixTicket.check seed698 block698=true := PrefixTicket.fastVectorCheck_implies checked698
theorem block698_valid : ∀ r∈block698,r.valid := PrefixTicket.checked_valid seed698_valid checked698_ordinary

theorem seed699_valid : seed699.valid := by
  have h : seed699=block698.getLastD seed698 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed698_valid checked698_ordinary
theorem checked699_ordinary : PrefixTicket.check seed699 block699=true := PrefixTicket.fastVectorCheck_implies checked699
theorem block699_valid : ∀ r∈block699,r.valid := PrefixTicket.checked_valid seed699_valid checked699_ordinary

theorem seed700_valid : seed700.valid := by
  have h : seed700=block699.getLastD seed699 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed699_valid checked699_ordinary
theorem checked700_ordinary : PrefixTicket.check seed700 block700=true := PrefixTicket.fastVectorCheck_implies checked700
theorem block700_valid : ∀ r∈block700,r.valid := PrefixTicket.checked_valid seed700_valid checked700_ordinary

theorem seed701_valid : seed701.valid := by
  have h : seed701=block700.getLastD seed700 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed700_valid checked700_ordinary
theorem checked701_ordinary : PrefixTicket.check seed701 block701=true := PrefixTicket.fastVectorCheck_implies checked701
theorem block701_valid : ∀ r∈block701,r.valid := PrefixTicket.checked_valid seed701_valid checked701_ordinary

theorem seed702_valid : seed702.valid := by
  have h : seed702=block701.getLastD seed701 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed701_valid checked701_ordinary
theorem checked702_ordinary : PrefixTicket.check seed702 block702=true := PrefixTicket.fastVectorCheck_implies checked702
theorem block702_valid : ∀ r∈block702,r.valid := PrefixTicket.checked_valid seed702_valid checked702_ordinary

theorem seed703_valid : seed703.valid := by
  have h : seed703=block702.getLastD seed702 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed702_valid checked702_ordinary
theorem checked703_ordinary : PrefixTicket.check seed703 block703=true := PrefixTicket.fastVectorCheck_implies checked703
theorem block703_valid : ∀ r∈block703,r.valid := PrefixTicket.checked_valid seed703_valid checked703_ordinary

theorem seed704_valid : seed704.valid := by
  have h : seed704=block703.getLastD seed703 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed703_valid checked703_ordinary
theorem checked704_ordinary : PrefixTicket.check seed704 block704=true := PrefixTicket.fastVectorCheck_implies checked704
theorem block704_valid : ∀ r∈block704,r.valid := PrefixTicket.checked_valid seed704_valid checked704_ordinary

theorem seed705_valid : seed705.valid := by
  have h : seed705=block704.getLastD seed704 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed704_valid checked704_ordinary
theorem checked705_ordinary : PrefixTicket.check seed705 block705=true := PrefixTicket.fastVectorCheck_implies checked705
theorem block705_valid : ∀ r∈block705,r.valid := PrefixTicket.checked_valid seed705_valid checked705_ordinary

theorem seed706_valid : seed706.valid := by
  have h : seed706=block705.getLastD seed705 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed705_valid checked705_ordinary
theorem checked706_ordinary : PrefixTicket.check seed706 block706=true := PrefixTicket.fastVectorCheck_implies checked706
theorem block706_valid : ∀ r∈block706,r.valid := PrefixTicket.checked_valid seed706_valid checked706_ordinary

theorem seed707_valid : seed707.valid := by
  have h : seed707=block706.getLastD seed706 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed706_valid checked706_ordinary
theorem checked707_ordinary : PrefixTicket.check seed707 block707=true := PrefixTicket.fastVectorCheck_implies checked707
theorem block707_valid : ∀ r∈block707,r.valid := PrefixTicket.checked_valid seed707_valid checked707_ordinary

theorem seed708_valid : seed708.valid := by
  have h : seed708=block707.getLastD seed707 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed707_valid checked707_ordinary
theorem checked708_ordinary : PrefixTicket.check seed708 block708=true := PrefixTicket.fastVectorCheck_implies checked708
theorem block708_valid : ∀ r∈block708,r.valid := PrefixTicket.checked_valid seed708_valid checked708_ordinary

theorem seed709_valid : seed709.valid := by
  have h : seed709=block708.getLastD seed708 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed708_valid checked708_ordinary
theorem checked709_ordinary : PrefixTicket.check seed709 block709=true := PrefixTicket.fastVectorCheck_implies checked709
theorem block709_valid : ∀ r∈block709,r.valid := PrefixTicket.checked_valid seed709_valid checked709_ordinary

theorem seed710_valid : seed710.valid := by
  have h : seed710=block709.getLastD seed709 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed709_valid checked709_ordinary
theorem checked710_ordinary : PrefixTicket.check seed710 block710=true := PrefixTicket.fastVectorCheck_implies checked710
theorem block710_valid : ∀ r∈block710,r.valid := PrefixTicket.checked_valid seed710_valid checked710_ordinary

theorem seed711_valid : seed711.valid := by
  have h : seed711=block710.getLastD seed710 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed710_valid checked710_ordinary
theorem checked711_ordinary : PrefixTicket.check seed711 block711=true := PrefixTicket.fastVectorCheck_implies checked711
theorem block711_valid : ∀ r∈block711,r.valid := PrefixTicket.checked_valid seed711_valid checked711_ordinary

theorem seed712_valid : seed712.valid := by
  have h : seed712=block711.getLastD seed711 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed711_valid checked711_ordinary
theorem checked712_ordinary : PrefixTicket.check seed712 block712=true := PrefixTicket.fastVectorCheck_implies checked712
theorem block712_valid : ∀ r∈block712,r.valid := PrefixTicket.checked_valid seed712_valid checked712_ordinary

theorem seed713_valid : seed713.valid := by
  have h : seed713=block712.getLastD seed712 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed712_valid checked712_ordinary
theorem checked713_ordinary : PrefixTicket.check seed713 block713=true := PrefixTicket.fastVectorCheck_implies checked713
theorem block713_valid : ∀ r∈block713,r.valid := PrefixTicket.checked_valid seed713_valid checked713_ordinary

theorem seed714_valid : seed714.valid := by
  have h : seed714=block713.getLastD seed713 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed713_valid checked713_ordinary
theorem checked714_ordinary : PrefixTicket.check seed714 block714=true := PrefixTicket.fastVectorCheck_implies checked714
theorem block714_valid : ∀ r∈block714,r.valid := PrefixTicket.checked_valid seed714_valid checked714_ordinary

theorem seed715_valid : seed715.valid := by
  have h : seed715=block714.getLastD seed714 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed714_valid checked714_ordinary
theorem checked715_ordinary : PrefixTicket.check seed715 block715=true := PrefixTicket.fastVectorCheck_implies checked715
theorem block715_valid : ∀ r∈block715,r.valid := PrefixTicket.checked_valid seed715_valid checked715_ordinary

theorem seed716_valid : seed716.valid := by
  have h : seed716=block715.getLastD seed715 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed715_valid checked715_ordinary
theorem checked716_ordinary : PrefixTicket.check seed716 block716=true := PrefixTicket.fastVectorCheck_implies checked716
theorem block716_valid : ∀ r∈block716,r.valid := PrefixTicket.checked_valid seed716_valid checked716_ordinary

theorem seed717_valid : seed717.valid := by
  have h : seed717=block716.getLastD seed716 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed716_valid checked716_ordinary
theorem checked717_ordinary : PrefixTicket.check seed717 block717=true := PrefixTicket.fastVectorCheck_implies checked717
theorem block717_valid : ∀ r∈block717,r.valid := PrefixTicket.checked_valid seed717_valid checked717_ordinary

theorem seed718_valid : seed718.valid := by
  have h : seed718=block717.getLastD seed717 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed717_valid checked717_ordinary
theorem checked718_ordinary : PrefixTicket.check seed718 block718=true := PrefixTicket.fastVectorCheck_implies checked718
theorem block718_valid : ∀ r∈block718,r.valid := PrefixTicket.checked_valid seed718_valid checked718_ordinary

theorem seed719_valid : seed719.valid := by
  have h : seed719=block718.getLastD seed718 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed718_valid checked718_ordinary
theorem checked719_ordinary : PrefixTicket.check seed719 block719=true := PrefixTicket.fastVectorCheck_implies checked719
theorem block719_valid : ∀ r∈block719,r.valid := PrefixTicket.checked_valid seed719_valid checked719_ordinary

def group29 : List PrefixTicket := (block696 ++ (block697 ++ (block698 ++ (block699 ++ (block700 ++ (block701 ++ (block702 ++ (block703 ++ (block704 ++ (block705 ++ (block706 ++ (block707 ++ (block708 ++ (block709 ++ (block710 ++ (block711 ++ (block712 ++ (block713 ++ (block714 ++ (block715 ++ (block716 ++ (block717 ++ (block718 ++ block719)))))))))))))))))))))))
theorem group29_valid : ∀ r∈group29,r.valid := appendValid block696_valid (appendValid block697_valid (appendValid block698_valid (appendValid block699_valid (appendValid block700_valid (appendValid block701_valid (appendValid block702_valid (appendValid block703_valid (appendValid block704_valid (appendValid block705_valid (appendValid block706_valid (appendValid block707_valid (appendValid block708_valid (appendValid block709_valid (appendValid block710_valid (appendValid block711_valid (appendValid block712_valid (appendValid block713_valid (appendValid block714_valid (appendValid block715_valid (appendValid block716_valid (appendValid block717_valid (appendValid block718_valid (block719_valid)))))))))))))))))))))))



theorem seed720_valid : seed720.valid := by
  have h : seed720=block719.getLastD seed719 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed719_valid checked719_ordinary
theorem checked720_ordinary : PrefixTicket.check seed720 block720=true := PrefixTicket.fastVectorCheck_implies checked720
theorem block720_valid : ∀ r∈block720,r.valid := PrefixTicket.checked_valid seed720_valid checked720_ordinary

theorem seed721_valid : seed721.valid := by
  have h : seed721=block720.getLastD seed720 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed720_valid checked720_ordinary
theorem checked721_ordinary : PrefixTicket.check seed721 block721=true := PrefixTicket.fastVectorCheck_implies checked721
theorem block721_valid : ∀ r∈block721,r.valid := PrefixTicket.checked_valid seed721_valid checked721_ordinary

theorem seed722_valid : seed722.valid := by
  have h : seed722=block721.getLastD seed721 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed721_valid checked721_ordinary
theorem checked722_ordinary : PrefixTicket.check seed722 block722=true := PrefixTicket.fastVectorCheck_implies checked722
theorem block722_valid : ∀ r∈block722,r.valid := PrefixTicket.checked_valid seed722_valid checked722_ordinary

theorem seed723_valid : seed723.valid := by
  have h : seed723=block722.getLastD seed722 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed722_valid checked722_ordinary
theorem checked723_ordinary : PrefixTicket.check seed723 block723=true := PrefixTicket.fastVectorCheck_implies checked723
theorem block723_valid : ∀ r∈block723,r.valid := PrefixTicket.checked_valid seed723_valid checked723_ordinary

theorem seed724_valid : seed724.valid := by
  have h : seed724=block723.getLastD seed723 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed723_valid checked723_ordinary
theorem checked724_ordinary : PrefixTicket.check seed724 block724=true := PrefixTicket.fastVectorCheck_implies checked724
theorem block724_valid : ∀ r∈block724,r.valid := PrefixTicket.checked_valid seed724_valid checked724_ordinary

theorem seed725_valid : seed725.valid := by
  have h : seed725=block724.getLastD seed724 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed724_valid checked724_ordinary
theorem checked725_ordinary : PrefixTicket.check seed725 block725=true := PrefixTicket.fastVectorCheck_implies checked725
theorem block725_valid : ∀ r∈block725,r.valid := PrefixTicket.checked_valid seed725_valid checked725_ordinary

theorem seed726_valid : seed726.valid := by
  have h : seed726=block725.getLastD seed725 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed725_valid checked725_ordinary
theorem checked726_ordinary : PrefixTicket.check seed726 block726=true := PrefixTicket.fastVectorCheck_implies checked726
theorem block726_valid : ∀ r∈block726,r.valid := PrefixTicket.checked_valid seed726_valid checked726_ordinary

theorem seed727_valid : seed727.valid := by
  have h : seed727=block726.getLastD seed726 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed726_valid checked726_ordinary
theorem checked727_ordinary : PrefixTicket.check seed727 block727=true := PrefixTicket.fastVectorCheck_implies checked727
theorem block727_valid : ∀ r∈block727,r.valid := PrefixTicket.checked_valid seed727_valid checked727_ordinary

theorem seed728_valid : seed728.valid := by
  have h : seed728=block727.getLastD seed727 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed727_valid checked727_ordinary
theorem checked728_ordinary : PrefixTicket.check seed728 block728=true := PrefixTicket.fastVectorCheck_implies checked728
theorem block728_valid : ∀ r∈block728,r.valid := PrefixTicket.checked_valid seed728_valid checked728_ordinary

theorem seed729_valid : seed729.valid := by
  have h : seed729=block728.getLastD seed728 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed728_valid checked728_ordinary
theorem checked729_ordinary : PrefixTicket.check seed729 block729=true := PrefixTicket.fastVectorCheck_implies checked729
theorem block729_valid : ∀ r∈block729,r.valid := PrefixTicket.checked_valid seed729_valid checked729_ordinary

theorem seed730_valid : seed730.valid := by
  have h : seed730=block729.getLastD seed729 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed729_valid checked729_ordinary
theorem checked730_ordinary : PrefixTicket.check seed730 block730=true := PrefixTicket.fastVectorCheck_implies checked730
theorem block730_valid : ∀ r∈block730,r.valid := PrefixTicket.checked_valid seed730_valid checked730_ordinary

theorem seed731_valid : seed731.valid := by
  have h : seed731=block730.getLastD seed730 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed730_valid checked730_ordinary
theorem checked731_ordinary : PrefixTicket.check seed731 block731=true := PrefixTicket.fastVectorCheck_implies checked731
theorem block731_valid : ∀ r∈block731,r.valid := PrefixTicket.checked_valid seed731_valid checked731_ordinary

theorem seed732_valid : seed732.valid := by
  have h : seed732=block731.getLastD seed731 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed731_valid checked731_ordinary
theorem checked732_ordinary : PrefixTicket.check seed732 block732=true := PrefixTicket.fastVectorCheck_implies checked732
theorem block732_valid : ∀ r∈block732,r.valid := PrefixTicket.checked_valid seed732_valid checked732_ordinary

theorem seed733_valid : seed733.valid := by
  have h : seed733=block732.getLastD seed732 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed732_valid checked732_ordinary
theorem checked733_ordinary : PrefixTicket.check seed733 block733=true := PrefixTicket.fastVectorCheck_implies checked733
theorem block733_valid : ∀ r∈block733,r.valid := PrefixTicket.checked_valid seed733_valid checked733_ordinary

theorem seed734_valid : seed734.valid := by
  have h : seed734=block733.getLastD seed733 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed733_valid checked733_ordinary
theorem checked734_ordinary : PrefixTicket.check seed734 block734=true := PrefixTicket.fastVectorCheck_implies checked734
theorem block734_valid : ∀ r∈block734,r.valid := PrefixTicket.checked_valid seed734_valid checked734_ordinary

theorem seed735_valid : seed735.valid := by
  have h : seed735=block734.getLastD seed734 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed734_valid checked734_ordinary
theorem checked735_ordinary : PrefixTicket.check seed735 block735=true := PrefixTicket.fastVectorCheck_implies checked735
theorem block735_valid : ∀ r∈block735,r.valid := PrefixTicket.checked_valid seed735_valid checked735_ordinary

theorem seed736_valid : seed736.valid := by
  have h : seed736=block735.getLastD seed735 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed735_valid checked735_ordinary
theorem checked736_ordinary : PrefixTicket.check seed736 block736=true := PrefixTicket.fastVectorCheck_implies checked736
theorem block736_valid : ∀ r∈block736,r.valid := PrefixTicket.checked_valid seed736_valid checked736_ordinary

theorem seed737_valid : seed737.valid := by
  have h : seed737=block736.getLastD seed736 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed736_valid checked736_ordinary
theorem checked737_ordinary : PrefixTicket.check seed737 block737=true := PrefixTicket.fastVectorCheck_implies checked737
theorem block737_valid : ∀ r∈block737,r.valid := PrefixTicket.checked_valid seed737_valid checked737_ordinary

theorem seed738_valid : seed738.valid := by
  have h : seed738=block737.getLastD seed737 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed737_valid checked737_ordinary
theorem checked738_ordinary : PrefixTicket.check seed738 block738=true := PrefixTicket.fastVectorCheck_implies checked738
theorem block738_valid : ∀ r∈block738,r.valid := PrefixTicket.checked_valid seed738_valid checked738_ordinary

theorem seed739_valid : seed739.valid := by
  have h : seed739=block738.getLastD seed738 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed738_valid checked738_ordinary
theorem checked739_ordinary : PrefixTicket.check seed739 block739=true := PrefixTicket.fastVectorCheck_implies checked739
theorem block739_valid : ∀ r∈block739,r.valid := PrefixTicket.checked_valid seed739_valid checked739_ordinary

theorem seed740_valid : seed740.valid := by
  have h : seed740=block739.getLastD seed739 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed739_valid checked739_ordinary
theorem checked740_ordinary : PrefixTicket.check seed740 block740=true := PrefixTicket.fastVectorCheck_implies checked740
theorem block740_valid : ∀ r∈block740,r.valid := PrefixTicket.checked_valid seed740_valid checked740_ordinary

theorem seed741_valid : seed741.valid := by
  have h : seed741=block740.getLastD seed740 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed740_valid checked740_ordinary
theorem checked741_ordinary : PrefixTicket.check seed741 block741=true := PrefixTicket.fastVectorCheck_implies checked741
theorem block741_valid : ∀ r∈block741,r.valid := PrefixTicket.checked_valid seed741_valid checked741_ordinary

theorem seed742_valid : seed742.valid := by
  have h : seed742=block741.getLastD seed741 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed741_valid checked741_ordinary
theorem checked742_ordinary : PrefixTicket.check seed742 block742=true := PrefixTicket.fastVectorCheck_implies checked742
theorem block742_valid : ∀ r∈block742,r.valid := PrefixTicket.checked_valid seed742_valid checked742_ordinary

theorem seed743_valid : seed743.valid := by
  have h : seed743=block742.getLastD seed742 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed742_valid checked742_ordinary
theorem checked743_ordinary : PrefixTicket.check seed743 block743=true := PrefixTicket.fastVectorCheck_implies checked743
theorem block743_valid : ∀ r∈block743,r.valid := PrefixTicket.checked_valid seed743_valid checked743_ordinary

def group30 : List PrefixTicket := (block720 ++ (block721 ++ (block722 ++ (block723 ++ (block724 ++ (block725 ++ (block726 ++ (block727 ++ (block728 ++ (block729 ++ (block730 ++ (block731 ++ (block732 ++ (block733 ++ (block734 ++ (block735 ++ (block736 ++ (block737 ++ (block738 ++ (block739 ++ (block740 ++ (block741 ++ (block742 ++ block743)))))))))))))))))))))))
theorem group30_valid : ∀ r∈group30,r.valid := appendValid block720_valid (appendValid block721_valid (appendValid block722_valid (appendValid block723_valid (appendValid block724_valid (appendValid block725_valid (appendValid block726_valid (appendValid block727_valid (appendValid block728_valid (appendValid block729_valid (appendValid block730_valid (appendValid block731_valid (appendValid block732_valid (appendValid block733_valid (appendValid block734_valid (appendValid block735_valid (appendValid block736_valid (appendValid block737_valid (appendValid block738_valid (appendValid block739_valid (appendValid block740_valid (appendValid block741_valid (appendValid block742_valid (block743_valid)))))))))))))))))))))))



theorem seed744_valid : seed744.valid := by
  have h : seed744=block743.getLastD seed743 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed743_valid checked743_ordinary
theorem checked744_ordinary : PrefixTicket.check seed744 block744=true := PrefixTicket.fastVectorCheck_implies checked744
theorem block744_valid : ∀ r∈block744,r.valid := PrefixTicket.checked_valid seed744_valid checked744_ordinary

theorem seed745_valid : seed745.valid := by
  have h : seed745=block744.getLastD seed744 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed744_valid checked744_ordinary
theorem checked745_ordinary : PrefixTicket.check seed745 block745=true := PrefixTicket.fastVectorCheck_implies checked745
theorem block745_valid : ∀ r∈block745,r.valid := PrefixTicket.checked_valid seed745_valid checked745_ordinary

theorem seed746_valid : seed746.valid := by
  have h : seed746=block745.getLastD seed745 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed745_valid checked745_ordinary
theorem checked746_ordinary : PrefixTicket.check seed746 block746=true := PrefixTicket.fastVectorCheck_implies checked746
theorem block746_valid : ∀ r∈block746,r.valid := PrefixTicket.checked_valid seed746_valid checked746_ordinary

theorem seed747_valid : seed747.valid := by
  have h : seed747=block746.getLastD seed746 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed746_valid checked746_ordinary
theorem checked747_ordinary : PrefixTicket.check seed747 block747=true := PrefixTicket.fastVectorCheck_implies checked747
theorem block747_valid : ∀ r∈block747,r.valid := PrefixTicket.checked_valid seed747_valid checked747_ordinary

theorem seed748_valid : seed748.valid := by
  have h : seed748=block747.getLastD seed747 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed747_valid checked747_ordinary
theorem checked748_ordinary : PrefixTicket.check seed748 block748=true := PrefixTicket.fastVectorCheck_implies checked748
theorem block748_valid : ∀ r∈block748,r.valid := PrefixTicket.checked_valid seed748_valid checked748_ordinary

theorem seed749_valid : seed749.valid := by
  have h : seed749=block748.getLastD seed748 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed748_valid checked748_ordinary
theorem checked749_ordinary : PrefixTicket.check seed749 block749=true := PrefixTicket.fastVectorCheck_implies checked749
theorem block749_valid : ∀ r∈block749,r.valid := PrefixTicket.checked_valid seed749_valid checked749_ordinary

theorem seed750_valid : seed750.valid := by
  have h : seed750=block749.getLastD seed749 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed749_valid checked749_ordinary
theorem checked750_ordinary : PrefixTicket.check seed750 block750=true := PrefixTicket.fastVectorCheck_implies checked750
theorem block750_valid : ∀ r∈block750,r.valid := PrefixTicket.checked_valid seed750_valid checked750_ordinary

theorem seed751_valid : seed751.valid := by
  have h : seed751=block750.getLastD seed750 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed750_valid checked750_ordinary
theorem checked751_ordinary : PrefixTicket.check seed751 block751=true := PrefixTicket.fastVectorCheck_implies checked751
theorem block751_valid : ∀ r∈block751,r.valid := PrefixTicket.checked_valid seed751_valid checked751_ordinary

theorem seed752_valid : seed752.valid := by
  have h : seed752=block751.getLastD seed751 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed751_valid checked751_ordinary
theorem checked752_ordinary : PrefixTicket.check seed752 block752=true := PrefixTicket.fastVectorCheck_implies checked752
theorem block752_valid : ∀ r∈block752,r.valid := PrefixTicket.checked_valid seed752_valid checked752_ordinary

theorem seed753_valid : seed753.valid := by
  have h : seed753=block752.getLastD seed752 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed752_valid checked752_ordinary
theorem checked753_ordinary : PrefixTicket.check seed753 block753=true := PrefixTicket.fastVectorCheck_implies checked753
theorem block753_valid : ∀ r∈block753,r.valid := PrefixTicket.checked_valid seed753_valid checked753_ordinary

theorem seed754_valid : seed754.valid := by
  have h : seed754=block753.getLastD seed753 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed753_valid checked753_ordinary
theorem checked754_ordinary : PrefixTicket.check seed754 block754=true := PrefixTicket.fastVectorCheck_implies checked754
theorem block754_valid : ∀ r∈block754,r.valid := PrefixTicket.checked_valid seed754_valid checked754_ordinary

theorem seed755_valid : seed755.valid := by
  have h : seed755=block754.getLastD seed754 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed754_valid checked754_ordinary
theorem checked755_ordinary : PrefixTicket.check seed755 block755=true := PrefixTicket.fastVectorCheck_implies checked755
theorem block755_valid : ∀ r∈block755,r.valid := PrefixTicket.checked_valid seed755_valid checked755_ordinary

theorem seed756_valid : seed756.valid := by
  have h : seed756=block755.getLastD seed755 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed755_valid checked755_ordinary
theorem checked756_ordinary : PrefixTicket.check seed756 block756=true := PrefixTicket.fastVectorCheck_implies checked756
theorem block756_valid : ∀ r∈block756,r.valid := PrefixTicket.checked_valid seed756_valid checked756_ordinary

theorem seed757_valid : seed757.valid := by
  have h : seed757=block756.getLastD seed756 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed756_valid checked756_ordinary
theorem checked757_ordinary : PrefixTicket.check seed757 block757=true := PrefixTicket.fastVectorCheck_implies checked757
theorem block757_valid : ∀ r∈block757,r.valid := PrefixTicket.checked_valid seed757_valid checked757_ordinary

theorem seed758_valid : seed758.valid := by
  have h : seed758=block757.getLastD seed757 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed757_valid checked757_ordinary
theorem checked758_ordinary : PrefixTicket.check seed758 block758=true := PrefixTicket.fastVectorCheck_implies checked758
theorem block758_valid : ∀ r∈block758,r.valid := PrefixTicket.checked_valid seed758_valid checked758_ordinary

theorem seed759_valid : seed759.valid := by
  have h : seed759=block758.getLastD seed758 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed758_valid checked758_ordinary
theorem checked759_ordinary : PrefixTicket.check seed759 block759=true := PrefixTicket.fastVectorCheck_implies checked759
theorem block759_valid : ∀ r∈block759,r.valid := PrefixTicket.checked_valid seed759_valid checked759_ordinary

theorem seed760_valid : seed760.valid := by
  have h : seed760=block759.getLastD seed759 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed759_valid checked759_ordinary
theorem checked760_ordinary : PrefixTicket.check seed760 block760=true := PrefixTicket.fastVectorCheck_implies checked760
theorem block760_valid : ∀ r∈block760,r.valid := PrefixTicket.checked_valid seed760_valid checked760_ordinary

theorem seed761_valid : seed761.valid := by
  have h : seed761=block760.getLastD seed760 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed760_valid checked760_ordinary
theorem checked761_ordinary : PrefixTicket.check seed761 block761=true := PrefixTicket.fastVectorCheck_implies checked761
theorem block761_valid : ∀ r∈block761,r.valid := PrefixTicket.checked_valid seed761_valid checked761_ordinary

theorem seed762_valid : seed762.valid := by
  have h : seed762=block761.getLastD seed761 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed761_valid checked761_ordinary
theorem checked762_ordinary : PrefixTicket.check seed762 block762=true := PrefixTicket.fastVectorCheck_implies checked762
theorem block762_valid : ∀ r∈block762,r.valid := PrefixTicket.checked_valid seed762_valid checked762_ordinary

theorem seed763_valid : seed763.valid := by
  have h : seed763=block762.getLastD seed762 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed762_valid checked762_ordinary
theorem checked763_ordinary : PrefixTicket.check seed763 block763=true := PrefixTicket.fastVectorCheck_implies checked763
theorem block763_valid : ∀ r∈block763,r.valid := PrefixTicket.checked_valid seed763_valid checked763_ordinary

theorem seed764_valid : seed764.valid := by
  have h : seed764=block763.getLastD seed763 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed763_valid checked763_ordinary
theorem checked764_ordinary : PrefixTicket.check seed764 block764=true := PrefixTicket.fastVectorCheck_implies checked764
theorem block764_valid : ∀ r∈block764,r.valid := PrefixTicket.checked_valid seed764_valid checked764_ordinary

theorem seed765_valid : seed765.valid := by
  have h : seed765=block764.getLastD seed764 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed764_valid checked764_ordinary
theorem checked765_ordinary : PrefixTicket.check seed765 block765=true := PrefixTicket.fastVectorCheck_implies checked765
theorem block765_valid : ∀ r∈block765,r.valid := PrefixTicket.checked_valid seed765_valid checked765_ordinary

theorem seed766_valid : seed766.valid := by
  have h : seed766=block765.getLastD seed765 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed765_valid checked765_ordinary
theorem checked766_ordinary : PrefixTicket.check seed766 block766=true := PrefixTicket.fastVectorCheck_implies checked766
theorem block766_valid : ∀ r∈block766,r.valid := PrefixTicket.checked_valid seed766_valid checked766_ordinary

theorem seed767_valid : seed767.valid := by
  have h : seed767=block766.getLastD seed766 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed766_valid checked766_ordinary
theorem checked767_ordinary : PrefixTicket.check seed767 block767=true := PrefixTicket.fastVectorCheck_implies checked767
theorem block767_valid : ∀ r∈block767,r.valid := PrefixTicket.checked_valid seed767_valid checked767_ordinary

def group31 : List PrefixTicket := (block744 ++ (block745 ++ (block746 ++ (block747 ++ (block748 ++ (block749 ++ (block750 ++ (block751 ++ (block752 ++ (block753 ++ (block754 ++ (block755 ++ (block756 ++ (block757 ++ (block758 ++ (block759 ++ (block760 ++ (block761 ++ (block762 ++ (block763 ++ (block764 ++ (block765 ++ (block766 ++ block767)))))))))))))))))))))))
theorem group31_valid : ∀ r∈group31,r.valid := appendValid block744_valid (appendValid block745_valid (appendValid block746_valid (appendValid block747_valid (appendValid block748_valid (appendValid block749_valid (appendValid block750_valid (appendValid block751_valid (appendValid block752_valid (appendValid block753_valid (appendValid block754_valid (appendValid block755_valid (appendValid block756_valid (appendValid block757_valid (appendValid block758_valid (appendValid block759_valid (appendValid block760_valid (appendValid block761_valid (appendValid block762_valid (appendValid block763_valid (appendValid block764_valid (appendValid block765_valid (appendValid block766_valid (block767_valid)))))))))))))))))))))))

end Second.Frames.MiddlePrefixHigh
