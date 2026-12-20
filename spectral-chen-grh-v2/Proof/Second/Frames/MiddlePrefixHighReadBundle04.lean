import Second.Frames.MiddlePrefixHighData32
import Second.Frames.MiddlePrefixHighData33
import Second.Frames.MiddlePrefixHighData34
import Second.Frames.MiddlePrefixHighData35
import Second.Frames.MiddlePrefixHighData36
import Second.Frames.MiddlePrefixHighData37
import Second.Frames.MiddlePrefixHighData38
import Second.Frames.MiddlePrefixHighData39
import Second.Frames.MiddlePrefixHighReadBundle03
namespace Second.Frames.MiddlePrefixHigh
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000


theorem seed768_valid : seed768.valid := by
  have h : seed768=block767.getLastD seed767 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed767_valid checked767_ordinary
theorem checked768_ordinary : PrefixTicket.check seed768 block768=true := PrefixTicket.fastVectorCheck_implies checked768
theorem block768_valid : ∀ r∈block768,r.valid := PrefixTicket.checked_valid seed768_valid checked768_ordinary

theorem seed769_valid : seed769.valid := by
  have h : seed769=block768.getLastD seed768 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed768_valid checked768_ordinary
theorem checked769_ordinary : PrefixTicket.check seed769 block769=true := PrefixTicket.fastVectorCheck_implies checked769
theorem block769_valid : ∀ r∈block769,r.valid := PrefixTicket.checked_valid seed769_valid checked769_ordinary

theorem seed770_valid : seed770.valid := by
  have h : seed770=block769.getLastD seed769 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed769_valid checked769_ordinary
theorem checked770_ordinary : PrefixTicket.check seed770 block770=true := PrefixTicket.fastVectorCheck_implies checked770
theorem block770_valid : ∀ r∈block770,r.valid := PrefixTicket.checked_valid seed770_valid checked770_ordinary

theorem seed771_valid : seed771.valid := by
  have h : seed771=block770.getLastD seed770 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed770_valid checked770_ordinary
theorem checked771_ordinary : PrefixTicket.check seed771 block771=true := PrefixTicket.fastVectorCheck_implies checked771
theorem block771_valid : ∀ r∈block771,r.valid := PrefixTicket.checked_valid seed771_valid checked771_ordinary

theorem seed772_valid : seed772.valid := by
  have h : seed772=block771.getLastD seed771 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed771_valid checked771_ordinary
theorem checked772_ordinary : PrefixTicket.check seed772 block772=true := PrefixTicket.fastVectorCheck_implies checked772
theorem block772_valid : ∀ r∈block772,r.valid := PrefixTicket.checked_valid seed772_valid checked772_ordinary

theorem seed773_valid : seed773.valid := by
  have h : seed773=block772.getLastD seed772 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed772_valid checked772_ordinary
theorem checked773_ordinary : PrefixTicket.check seed773 block773=true := PrefixTicket.fastVectorCheck_implies checked773
theorem block773_valid : ∀ r∈block773,r.valid := PrefixTicket.checked_valid seed773_valid checked773_ordinary

theorem seed774_valid : seed774.valid := by
  have h : seed774=block773.getLastD seed773 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed773_valid checked773_ordinary
theorem checked774_ordinary : PrefixTicket.check seed774 block774=true := PrefixTicket.fastVectorCheck_implies checked774
theorem block774_valid : ∀ r∈block774,r.valid := PrefixTicket.checked_valid seed774_valid checked774_ordinary

theorem seed775_valid : seed775.valid := by
  have h : seed775=block774.getLastD seed774 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed774_valid checked774_ordinary
theorem checked775_ordinary : PrefixTicket.check seed775 block775=true := PrefixTicket.fastVectorCheck_implies checked775
theorem block775_valid : ∀ r∈block775,r.valid := PrefixTicket.checked_valid seed775_valid checked775_ordinary

theorem seed776_valid : seed776.valid := by
  have h : seed776=block775.getLastD seed775 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed775_valid checked775_ordinary
theorem checked776_ordinary : PrefixTicket.check seed776 block776=true := PrefixTicket.fastVectorCheck_implies checked776
theorem block776_valid : ∀ r∈block776,r.valid := PrefixTicket.checked_valid seed776_valid checked776_ordinary

theorem seed777_valid : seed777.valid := by
  have h : seed777=block776.getLastD seed776 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed776_valid checked776_ordinary
theorem checked777_ordinary : PrefixTicket.check seed777 block777=true := PrefixTicket.fastVectorCheck_implies checked777
theorem block777_valid : ∀ r∈block777,r.valid := PrefixTicket.checked_valid seed777_valid checked777_ordinary

theorem seed778_valid : seed778.valid := by
  have h : seed778=block777.getLastD seed777 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed777_valid checked777_ordinary
theorem checked778_ordinary : PrefixTicket.check seed778 block778=true := PrefixTicket.fastVectorCheck_implies checked778
theorem block778_valid : ∀ r∈block778,r.valid := PrefixTicket.checked_valid seed778_valid checked778_ordinary

theorem seed779_valid : seed779.valid := by
  have h : seed779=block778.getLastD seed778 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed778_valid checked778_ordinary
theorem checked779_ordinary : PrefixTicket.check seed779 block779=true := PrefixTicket.fastVectorCheck_implies checked779
theorem block779_valid : ∀ r∈block779,r.valid := PrefixTicket.checked_valid seed779_valid checked779_ordinary

theorem seed780_valid : seed780.valid := by
  have h : seed780=block779.getLastD seed779 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed779_valid checked779_ordinary
theorem checked780_ordinary : PrefixTicket.check seed780 block780=true := PrefixTicket.fastVectorCheck_implies checked780
theorem block780_valid : ∀ r∈block780,r.valid := PrefixTicket.checked_valid seed780_valid checked780_ordinary

theorem seed781_valid : seed781.valid := by
  have h : seed781=block780.getLastD seed780 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed780_valid checked780_ordinary
theorem checked781_ordinary : PrefixTicket.check seed781 block781=true := PrefixTicket.fastVectorCheck_implies checked781
theorem block781_valid : ∀ r∈block781,r.valid := PrefixTicket.checked_valid seed781_valid checked781_ordinary

theorem seed782_valid : seed782.valid := by
  have h : seed782=block781.getLastD seed781 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed781_valid checked781_ordinary
theorem checked782_ordinary : PrefixTicket.check seed782 block782=true := PrefixTicket.fastVectorCheck_implies checked782
theorem block782_valid : ∀ r∈block782,r.valid := PrefixTicket.checked_valid seed782_valid checked782_ordinary

theorem seed783_valid : seed783.valid := by
  have h : seed783=block782.getLastD seed782 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed782_valid checked782_ordinary
theorem checked783_ordinary : PrefixTicket.check seed783 block783=true := PrefixTicket.fastVectorCheck_implies checked783
theorem block783_valid : ∀ r∈block783,r.valid := PrefixTicket.checked_valid seed783_valid checked783_ordinary

theorem seed784_valid : seed784.valid := by
  have h : seed784=block783.getLastD seed783 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed783_valid checked783_ordinary
theorem checked784_ordinary : PrefixTicket.check seed784 block784=true := PrefixTicket.fastVectorCheck_implies checked784
theorem block784_valid : ∀ r∈block784,r.valid := PrefixTicket.checked_valid seed784_valid checked784_ordinary

theorem seed785_valid : seed785.valid := by
  have h : seed785=block784.getLastD seed784 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed784_valid checked784_ordinary
theorem checked785_ordinary : PrefixTicket.check seed785 block785=true := PrefixTicket.fastVectorCheck_implies checked785
theorem block785_valid : ∀ r∈block785,r.valid := PrefixTicket.checked_valid seed785_valid checked785_ordinary

theorem seed786_valid : seed786.valid := by
  have h : seed786=block785.getLastD seed785 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed785_valid checked785_ordinary
theorem checked786_ordinary : PrefixTicket.check seed786 block786=true := PrefixTicket.fastVectorCheck_implies checked786
theorem block786_valid : ∀ r∈block786,r.valid := PrefixTicket.checked_valid seed786_valid checked786_ordinary

theorem seed787_valid : seed787.valid := by
  have h : seed787=block786.getLastD seed786 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed786_valid checked786_ordinary
theorem checked787_ordinary : PrefixTicket.check seed787 block787=true := PrefixTicket.fastVectorCheck_implies checked787
theorem block787_valid : ∀ r∈block787,r.valid := PrefixTicket.checked_valid seed787_valid checked787_ordinary

theorem seed788_valid : seed788.valid := by
  have h : seed788=block787.getLastD seed787 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed787_valid checked787_ordinary
theorem checked788_ordinary : PrefixTicket.check seed788 block788=true := PrefixTicket.fastVectorCheck_implies checked788
theorem block788_valid : ∀ r∈block788,r.valid := PrefixTicket.checked_valid seed788_valid checked788_ordinary

theorem seed789_valid : seed789.valid := by
  have h : seed789=block788.getLastD seed788 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed788_valid checked788_ordinary
theorem checked789_ordinary : PrefixTicket.check seed789 block789=true := PrefixTicket.fastVectorCheck_implies checked789
theorem block789_valid : ∀ r∈block789,r.valid := PrefixTicket.checked_valid seed789_valid checked789_ordinary

theorem seed790_valid : seed790.valid := by
  have h : seed790=block789.getLastD seed789 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed789_valid checked789_ordinary
theorem checked790_ordinary : PrefixTicket.check seed790 block790=true := PrefixTicket.fastVectorCheck_implies checked790
theorem block790_valid : ∀ r∈block790,r.valid := PrefixTicket.checked_valid seed790_valid checked790_ordinary

theorem seed791_valid : seed791.valid := by
  have h : seed791=block790.getLastD seed790 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed790_valid checked790_ordinary
theorem checked791_ordinary : PrefixTicket.check seed791 block791=true := PrefixTicket.fastVectorCheck_implies checked791
theorem block791_valid : ∀ r∈block791,r.valid := PrefixTicket.checked_valid seed791_valid checked791_ordinary

def group32 : List PrefixTicket := (block768 ++ (block769 ++ (block770 ++ (block771 ++ (block772 ++ (block773 ++ (block774 ++ (block775 ++ (block776 ++ (block777 ++ (block778 ++ (block779 ++ (block780 ++ (block781 ++ (block782 ++ (block783 ++ (block784 ++ (block785 ++ (block786 ++ (block787 ++ (block788 ++ (block789 ++ (block790 ++ block791)))))))))))))))))))))))
theorem group32_valid : ∀ r∈group32,r.valid := appendValid block768_valid (appendValid block769_valid (appendValid block770_valid (appendValid block771_valid (appendValid block772_valid (appendValid block773_valid (appendValid block774_valid (appendValid block775_valid (appendValid block776_valid (appendValid block777_valid (appendValid block778_valid (appendValid block779_valid (appendValid block780_valid (appendValid block781_valid (appendValid block782_valid (appendValid block783_valid (appendValid block784_valid (appendValid block785_valid (appendValid block786_valid (appendValid block787_valid (appendValid block788_valid (appendValid block789_valid (appendValid block790_valid (block791_valid)))))))))))))))))))))))



theorem seed792_valid : seed792.valid := by
  have h : seed792=block791.getLastD seed791 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed791_valid checked791_ordinary
theorem checked792_ordinary : PrefixTicket.check seed792 block792=true := PrefixTicket.fastVectorCheck_implies checked792
theorem block792_valid : ∀ r∈block792,r.valid := PrefixTicket.checked_valid seed792_valid checked792_ordinary

theorem seed793_valid : seed793.valid := by
  have h : seed793=block792.getLastD seed792 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed792_valid checked792_ordinary
theorem checked793_ordinary : PrefixTicket.check seed793 block793=true := PrefixTicket.fastVectorCheck_implies checked793
theorem block793_valid : ∀ r∈block793,r.valid := PrefixTicket.checked_valid seed793_valid checked793_ordinary

theorem seed794_valid : seed794.valid := by
  have h : seed794=block793.getLastD seed793 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed793_valid checked793_ordinary
theorem checked794_ordinary : PrefixTicket.check seed794 block794=true := PrefixTicket.fastVectorCheck_implies checked794
theorem block794_valid : ∀ r∈block794,r.valid := PrefixTicket.checked_valid seed794_valid checked794_ordinary

theorem seed795_valid : seed795.valid := by
  have h : seed795=block794.getLastD seed794 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed794_valid checked794_ordinary
theorem checked795_ordinary : PrefixTicket.check seed795 block795=true := PrefixTicket.fastVectorCheck_implies checked795
theorem block795_valid : ∀ r∈block795,r.valid := PrefixTicket.checked_valid seed795_valid checked795_ordinary

theorem seed796_valid : seed796.valid := by
  have h : seed796=block795.getLastD seed795 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed795_valid checked795_ordinary
theorem checked796_ordinary : PrefixTicket.check seed796 block796=true := PrefixTicket.fastVectorCheck_implies checked796
theorem block796_valid : ∀ r∈block796,r.valid := PrefixTicket.checked_valid seed796_valid checked796_ordinary

theorem seed797_valid : seed797.valid := by
  have h : seed797=block796.getLastD seed796 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed796_valid checked796_ordinary
theorem checked797_ordinary : PrefixTicket.check seed797 block797=true := PrefixTicket.fastVectorCheck_implies checked797
theorem block797_valid : ∀ r∈block797,r.valid := PrefixTicket.checked_valid seed797_valid checked797_ordinary

theorem seed798_valid : seed798.valid := by
  have h : seed798=block797.getLastD seed797 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed797_valid checked797_ordinary
theorem checked798_ordinary : PrefixTicket.check seed798 block798=true := PrefixTicket.fastVectorCheck_implies checked798
theorem block798_valid : ∀ r∈block798,r.valid := PrefixTicket.checked_valid seed798_valid checked798_ordinary

theorem seed799_valid : seed799.valid := by
  have h : seed799=block798.getLastD seed798 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed798_valid checked798_ordinary
theorem checked799_ordinary : PrefixTicket.check seed799 block799=true := PrefixTicket.fastVectorCheck_implies checked799
theorem block799_valid : ∀ r∈block799,r.valid := PrefixTicket.checked_valid seed799_valid checked799_ordinary

theorem seed800_valid : seed800.valid := by
  have h : seed800=block799.getLastD seed799 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed799_valid checked799_ordinary
theorem checked800_ordinary : PrefixTicket.check seed800 block800=true := PrefixTicket.fastVectorCheck_implies checked800
theorem block800_valid : ∀ r∈block800,r.valid := PrefixTicket.checked_valid seed800_valid checked800_ordinary

theorem seed801_valid : seed801.valid := by
  have h : seed801=block800.getLastD seed800 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed800_valid checked800_ordinary
theorem checked801_ordinary : PrefixTicket.check seed801 block801=true := PrefixTicket.fastVectorCheck_implies checked801
theorem block801_valid : ∀ r∈block801,r.valid := PrefixTicket.checked_valid seed801_valid checked801_ordinary

theorem seed802_valid : seed802.valid := by
  have h : seed802=block801.getLastD seed801 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed801_valid checked801_ordinary
theorem checked802_ordinary : PrefixTicket.check seed802 block802=true := PrefixTicket.fastVectorCheck_implies checked802
theorem block802_valid : ∀ r∈block802,r.valid := PrefixTicket.checked_valid seed802_valid checked802_ordinary

theorem seed803_valid : seed803.valid := by
  have h : seed803=block802.getLastD seed802 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed802_valid checked802_ordinary
theorem checked803_ordinary : PrefixTicket.check seed803 block803=true := PrefixTicket.fastVectorCheck_implies checked803
theorem block803_valid : ∀ r∈block803,r.valid := PrefixTicket.checked_valid seed803_valid checked803_ordinary

theorem seed804_valid : seed804.valid := by
  have h : seed804=block803.getLastD seed803 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed803_valid checked803_ordinary
theorem checked804_ordinary : PrefixTicket.check seed804 block804=true := PrefixTicket.fastVectorCheck_implies checked804
theorem block804_valid : ∀ r∈block804,r.valid := PrefixTicket.checked_valid seed804_valid checked804_ordinary

theorem seed805_valid : seed805.valid := by
  have h : seed805=block804.getLastD seed804 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed804_valid checked804_ordinary
theorem checked805_ordinary : PrefixTicket.check seed805 block805=true := PrefixTicket.fastVectorCheck_implies checked805
theorem block805_valid : ∀ r∈block805,r.valid := PrefixTicket.checked_valid seed805_valid checked805_ordinary

theorem seed806_valid : seed806.valid := by
  have h : seed806=block805.getLastD seed805 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed805_valid checked805_ordinary
theorem checked806_ordinary : PrefixTicket.check seed806 block806=true := PrefixTicket.fastVectorCheck_implies checked806
theorem block806_valid : ∀ r∈block806,r.valid := PrefixTicket.checked_valid seed806_valid checked806_ordinary

theorem seed807_valid : seed807.valid := by
  have h : seed807=block806.getLastD seed806 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed806_valid checked806_ordinary
theorem checked807_ordinary : PrefixTicket.check seed807 block807=true := PrefixTicket.fastVectorCheck_implies checked807
theorem block807_valid : ∀ r∈block807,r.valid := PrefixTicket.checked_valid seed807_valid checked807_ordinary

theorem seed808_valid : seed808.valid := by
  have h : seed808=block807.getLastD seed807 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed807_valid checked807_ordinary
theorem checked808_ordinary : PrefixTicket.check seed808 block808=true := PrefixTicket.fastVectorCheck_implies checked808
theorem block808_valid : ∀ r∈block808,r.valid := PrefixTicket.checked_valid seed808_valid checked808_ordinary

theorem seed809_valid : seed809.valid := by
  have h : seed809=block808.getLastD seed808 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed808_valid checked808_ordinary
theorem checked809_ordinary : PrefixTicket.check seed809 block809=true := PrefixTicket.fastVectorCheck_implies checked809
theorem block809_valid : ∀ r∈block809,r.valid := PrefixTicket.checked_valid seed809_valid checked809_ordinary

theorem seed810_valid : seed810.valid := by
  have h : seed810=block809.getLastD seed809 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed809_valid checked809_ordinary
theorem checked810_ordinary : PrefixTicket.check seed810 block810=true := PrefixTicket.fastVectorCheck_implies checked810
theorem block810_valid : ∀ r∈block810,r.valid := PrefixTicket.checked_valid seed810_valid checked810_ordinary

theorem seed811_valid : seed811.valid := by
  have h : seed811=block810.getLastD seed810 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed810_valid checked810_ordinary
theorem checked811_ordinary : PrefixTicket.check seed811 block811=true := PrefixTicket.fastVectorCheck_implies checked811
theorem block811_valid : ∀ r∈block811,r.valid := PrefixTicket.checked_valid seed811_valid checked811_ordinary

theorem seed812_valid : seed812.valid := by
  have h : seed812=block811.getLastD seed811 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed811_valid checked811_ordinary
theorem checked812_ordinary : PrefixTicket.check seed812 block812=true := PrefixTicket.fastVectorCheck_implies checked812
theorem block812_valid : ∀ r∈block812,r.valid := PrefixTicket.checked_valid seed812_valid checked812_ordinary

theorem seed813_valid : seed813.valid := by
  have h : seed813=block812.getLastD seed812 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed812_valid checked812_ordinary
theorem checked813_ordinary : PrefixTicket.check seed813 block813=true := PrefixTicket.fastVectorCheck_implies checked813
theorem block813_valid : ∀ r∈block813,r.valid := PrefixTicket.checked_valid seed813_valid checked813_ordinary

theorem seed814_valid : seed814.valid := by
  have h : seed814=block813.getLastD seed813 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed813_valid checked813_ordinary
theorem checked814_ordinary : PrefixTicket.check seed814 block814=true := PrefixTicket.fastVectorCheck_implies checked814
theorem block814_valid : ∀ r∈block814,r.valid := PrefixTicket.checked_valid seed814_valid checked814_ordinary

theorem seed815_valid : seed815.valid := by
  have h : seed815=block814.getLastD seed814 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed814_valid checked814_ordinary
theorem checked815_ordinary : PrefixTicket.check seed815 block815=true := PrefixTicket.fastVectorCheck_implies checked815
theorem block815_valid : ∀ r∈block815,r.valid := PrefixTicket.checked_valid seed815_valid checked815_ordinary

def group33 : List PrefixTicket := (block792 ++ (block793 ++ (block794 ++ (block795 ++ (block796 ++ (block797 ++ (block798 ++ (block799 ++ (block800 ++ (block801 ++ (block802 ++ (block803 ++ (block804 ++ (block805 ++ (block806 ++ (block807 ++ (block808 ++ (block809 ++ (block810 ++ (block811 ++ (block812 ++ (block813 ++ (block814 ++ block815)))))))))))))))))))))))
theorem group33_valid : ∀ r∈group33,r.valid := appendValid block792_valid (appendValid block793_valid (appendValid block794_valid (appendValid block795_valid (appendValid block796_valid (appendValid block797_valid (appendValid block798_valid (appendValid block799_valid (appendValid block800_valid (appendValid block801_valid (appendValid block802_valid (appendValid block803_valid (appendValid block804_valid (appendValid block805_valid (appendValid block806_valid (appendValid block807_valid (appendValid block808_valid (appendValid block809_valid (appendValid block810_valid (appendValid block811_valid (appendValid block812_valid (appendValid block813_valid (appendValid block814_valid (block815_valid)))))))))))))))))))))))



theorem seed816_valid : seed816.valid := by
  have h : seed816=block815.getLastD seed815 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed815_valid checked815_ordinary
theorem checked816_ordinary : PrefixTicket.check seed816 block816=true := PrefixTicket.fastVectorCheck_implies checked816
theorem block816_valid : ∀ r∈block816,r.valid := PrefixTicket.checked_valid seed816_valid checked816_ordinary

theorem seed817_valid : seed817.valid := by
  have h : seed817=block816.getLastD seed816 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed816_valid checked816_ordinary
theorem checked817_ordinary : PrefixTicket.check seed817 block817=true := PrefixTicket.fastVectorCheck_implies checked817
theorem block817_valid : ∀ r∈block817,r.valid := PrefixTicket.checked_valid seed817_valid checked817_ordinary

theorem seed818_valid : seed818.valid := by
  have h : seed818=block817.getLastD seed817 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed817_valid checked817_ordinary
theorem checked818_ordinary : PrefixTicket.check seed818 block818=true := PrefixTicket.fastVectorCheck_implies checked818
theorem block818_valid : ∀ r∈block818,r.valid := PrefixTicket.checked_valid seed818_valid checked818_ordinary

theorem seed819_valid : seed819.valid := by
  have h : seed819=block818.getLastD seed818 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed818_valid checked818_ordinary
theorem checked819_ordinary : PrefixTicket.check seed819 block819=true := PrefixTicket.fastVectorCheck_implies checked819
theorem block819_valid : ∀ r∈block819,r.valid := PrefixTicket.checked_valid seed819_valid checked819_ordinary

theorem seed820_valid : seed820.valid := by
  have h : seed820=block819.getLastD seed819 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed819_valid checked819_ordinary
theorem checked820_ordinary : PrefixTicket.check seed820 block820=true := PrefixTicket.fastVectorCheck_implies checked820
theorem block820_valid : ∀ r∈block820,r.valid := PrefixTicket.checked_valid seed820_valid checked820_ordinary

theorem seed821_valid : seed821.valid := by
  have h : seed821=block820.getLastD seed820 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed820_valid checked820_ordinary
theorem checked821_ordinary : PrefixTicket.check seed821 block821=true := PrefixTicket.fastVectorCheck_implies checked821
theorem block821_valid : ∀ r∈block821,r.valid := PrefixTicket.checked_valid seed821_valid checked821_ordinary

theorem seed822_valid : seed822.valid := by
  have h : seed822=block821.getLastD seed821 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed821_valid checked821_ordinary
theorem checked822_ordinary : PrefixTicket.check seed822 block822=true := PrefixTicket.fastVectorCheck_implies checked822
theorem block822_valid : ∀ r∈block822,r.valid := PrefixTicket.checked_valid seed822_valid checked822_ordinary

theorem seed823_valid : seed823.valid := by
  have h : seed823=block822.getLastD seed822 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed822_valid checked822_ordinary
theorem checked823_ordinary : PrefixTicket.check seed823 block823=true := PrefixTicket.fastVectorCheck_implies checked823
theorem block823_valid : ∀ r∈block823,r.valid := PrefixTicket.checked_valid seed823_valid checked823_ordinary

theorem seed824_valid : seed824.valid := by
  have h : seed824=block823.getLastD seed823 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed823_valid checked823_ordinary
theorem checked824_ordinary : PrefixTicket.check seed824 block824=true := PrefixTicket.fastVectorCheck_implies checked824
theorem block824_valid : ∀ r∈block824,r.valid := PrefixTicket.checked_valid seed824_valid checked824_ordinary

theorem seed825_valid : seed825.valid := by
  have h : seed825=block824.getLastD seed824 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed824_valid checked824_ordinary
theorem checked825_ordinary : PrefixTicket.check seed825 block825=true := PrefixTicket.fastVectorCheck_implies checked825
theorem block825_valid : ∀ r∈block825,r.valid := PrefixTicket.checked_valid seed825_valid checked825_ordinary

theorem seed826_valid : seed826.valid := by
  have h : seed826=block825.getLastD seed825 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed825_valid checked825_ordinary
theorem checked826_ordinary : PrefixTicket.check seed826 block826=true := PrefixTicket.fastVectorCheck_implies checked826
theorem block826_valid : ∀ r∈block826,r.valid := PrefixTicket.checked_valid seed826_valid checked826_ordinary

theorem seed827_valid : seed827.valid := by
  have h : seed827=block826.getLastD seed826 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed826_valid checked826_ordinary
theorem checked827_ordinary : PrefixTicket.check seed827 block827=true := PrefixTicket.fastVectorCheck_implies checked827
theorem block827_valid : ∀ r∈block827,r.valid := PrefixTicket.checked_valid seed827_valid checked827_ordinary

theorem seed828_valid : seed828.valid := by
  have h : seed828=block827.getLastD seed827 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed827_valid checked827_ordinary
theorem checked828_ordinary : PrefixTicket.check seed828 block828=true := PrefixTicket.fastVectorCheck_implies checked828
theorem block828_valid : ∀ r∈block828,r.valid := PrefixTicket.checked_valid seed828_valid checked828_ordinary

theorem seed829_valid : seed829.valid := by
  have h : seed829=block828.getLastD seed828 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed828_valid checked828_ordinary
theorem checked829_ordinary : PrefixTicket.check seed829 block829=true := PrefixTicket.fastVectorCheck_implies checked829
theorem block829_valid : ∀ r∈block829,r.valid := PrefixTicket.checked_valid seed829_valid checked829_ordinary

theorem seed830_valid : seed830.valid := by
  have h : seed830=block829.getLastD seed829 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed829_valid checked829_ordinary
theorem checked830_ordinary : PrefixTicket.check seed830 block830=true := PrefixTicket.fastVectorCheck_implies checked830
theorem block830_valid : ∀ r∈block830,r.valid := PrefixTicket.checked_valid seed830_valid checked830_ordinary

theorem seed831_valid : seed831.valid := by
  have h : seed831=block830.getLastD seed830 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed830_valid checked830_ordinary
theorem checked831_ordinary : PrefixTicket.check seed831 block831=true := PrefixTicket.fastVectorCheck_implies checked831
theorem block831_valid : ∀ r∈block831,r.valid := PrefixTicket.checked_valid seed831_valid checked831_ordinary

theorem seed832_valid : seed832.valid := by
  have h : seed832=block831.getLastD seed831 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed831_valid checked831_ordinary
theorem checked832_ordinary : PrefixTicket.check seed832 block832=true := PrefixTicket.fastVectorCheck_implies checked832
theorem block832_valid : ∀ r∈block832,r.valid := PrefixTicket.checked_valid seed832_valid checked832_ordinary

theorem seed833_valid : seed833.valid := by
  have h : seed833=block832.getLastD seed832 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed832_valid checked832_ordinary
theorem checked833_ordinary : PrefixTicket.check seed833 block833=true := PrefixTicket.fastVectorCheck_implies checked833
theorem block833_valid : ∀ r∈block833,r.valid := PrefixTicket.checked_valid seed833_valid checked833_ordinary

theorem seed834_valid : seed834.valid := by
  have h : seed834=block833.getLastD seed833 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed833_valid checked833_ordinary
theorem checked834_ordinary : PrefixTicket.check seed834 block834=true := PrefixTicket.fastVectorCheck_implies checked834
theorem block834_valid : ∀ r∈block834,r.valid := PrefixTicket.checked_valid seed834_valid checked834_ordinary

theorem seed835_valid : seed835.valid := by
  have h : seed835=block834.getLastD seed834 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed834_valid checked834_ordinary
theorem checked835_ordinary : PrefixTicket.check seed835 block835=true := PrefixTicket.fastVectorCheck_implies checked835
theorem block835_valid : ∀ r∈block835,r.valid := PrefixTicket.checked_valid seed835_valid checked835_ordinary

theorem seed836_valid : seed836.valid := by
  have h : seed836=block835.getLastD seed835 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed835_valid checked835_ordinary
theorem checked836_ordinary : PrefixTicket.check seed836 block836=true := PrefixTicket.fastVectorCheck_implies checked836
theorem block836_valid : ∀ r∈block836,r.valid := PrefixTicket.checked_valid seed836_valid checked836_ordinary

theorem seed837_valid : seed837.valid := by
  have h : seed837=block836.getLastD seed836 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed836_valid checked836_ordinary
theorem checked837_ordinary : PrefixTicket.check seed837 block837=true := PrefixTicket.fastVectorCheck_implies checked837
theorem block837_valid : ∀ r∈block837,r.valid := PrefixTicket.checked_valid seed837_valid checked837_ordinary

theorem seed838_valid : seed838.valid := by
  have h : seed838=block837.getLastD seed837 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed837_valid checked837_ordinary
theorem checked838_ordinary : PrefixTicket.check seed838 block838=true := PrefixTicket.fastVectorCheck_implies checked838
theorem block838_valid : ∀ r∈block838,r.valid := PrefixTicket.checked_valid seed838_valid checked838_ordinary

theorem seed839_valid : seed839.valid := by
  have h : seed839=block838.getLastD seed838 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed838_valid checked838_ordinary
theorem checked839_ordinary : PrefixTicket.check seed839 block839=true := PrefixTicket.fastVectorCheck_implies checked839
theorem block839_valid : ∀ r∈block839,r.valid := PrefixTicket.checked_valid seed839_valid checked839_ordinary

def group34 : List PrefixTicket := (block816 ++ (block817 ++ (block818 ++ (block819 ++ (block820 ++ (block821 ++ (block822 ++ (block823 ++ (block824 ++ (block825 ++ (block826 ++ (block827 ++ (block828 ++ (block829 ++ (block830 ++ (block831 ++ (block832 ++ (block833 ++ (block834 ++ (block835 ++ (block836 ++ (block837 ++ (block838 ++ block839)))))))))))))))))))))))
theorem group34_valid : ∀ r∈group34,r.valid := appendValid block816_valid (appendValid block817_valid (appendValid block818_valid (appendValid block819_valid (appendValid block820_valid (appendValid block821_valid (appendValid block822_valid (appendValid block823_valid (appendValid block824_valid (appendValid block825_valid (appendValid block826_valid (appendValid block827_valid (appendValid block828_valid (appendValid block829_valid (appendValid block830_valid (appendValid block831_valid (appendValid block832_valid (appendValid block833_valid (appendValid block834_valid (appendValid block835_valid (appendValid block836_valid (appendValid block837_valid (appendValid block838_valid (block839_valid)))))))))))))))))))))))



theorem seed840_valid : seed840.valid := by
  have h : seed840=block839.getLastD seed839 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed839_valid checked839_ordinary
theorem checked840_ordinary : PrefixTicket.check seed840 block840=true := PrefixTicket.fastVectorCheck_implies checked840
theorem block840_valid : ∀ r∈block840,r.valid := PrefixTicket.checked_valid seed840_valid checked840_ordinary

theorem seed841_valid : seed841.valid := by
  have h : seed841=block840.getLastD seed840 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed840_valid checked840_ordinary
theorem checked841_ordinary : PrefixTicket.check seed841 block841=true := PrefixTicket.fastVectorCheck_implies checked841
theorem block841_valid : ∀ r∈block841,r.valid := PrefixTicket.checked_valid seed841_valid checked841_ordinary

theorem seed842_valid : seed842.valid := by
  have h : seed842=block841.getLastD seed841 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed841_valid checked841_ordinary
theorem checked842_ordinary : PrefixTicket.check seed842 block842=true := PrefixTicket.fastVectorCheck_implies checked842
theorem block842_valid : ∀ r∈block842,r.valid := PrefixTicket.checked_valid seed842_valid checked842_ordinary

theorem seed843_valid : seed843.valid := by
  have h : seed843=block842.getLastD seed842 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed842_valid checked842_ordinary
theorem checked843_ordinary : PrefixTicket.check seed843 block843=true := PrefixTicket.fastVectorCheck_implies checked843
theorem block843_valid : ∀ r∈block843,r.valid := PrefixTicket.checked_valid seed843_valid checked843_ordinary

theorem seed844_valid : seed844.valid := by
  have h : seed844=block843.getLastD seed843 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed843_valid checked843_ordinary
theorem checked844_ordinary : PrefixTicket.check seed844 block844=true := PrefixTicket.fastVectorCheck_implies checked844
theorem block844_valid : ∀ r∈block844,r.valid := PrefixTicket.checked_valid seed844_valid checked844_ordinary

theorem seed845_valid : seed845.valid := by
  have h : seed845=block844.getLastD seed844 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed844_valid checked844_ordinary
theorem checked845_ordinary : PrefixTicket.check seed845 block845=true := PrefixTicket.fastVectorCheck_implies checked845
theorem block845_valid : ∀ r∈block845,r.valid := PrefixTicket.checked_valid seed845_valid checked845_ordinary

theorem seed846_valid : seed846.valid := by
  have h : seed846=block845.getLastD seed845 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed845_valid checked845_ordinary
theorem checked846_ordinary : PrefixTicket.check seed846 block846=true := PrefixTicket.fastVectorCheck_implies checked846
theorem block846_valid : ∀ r∈block846,r.valid := PrefixTicket.checked_valid seed846_valid checked846_ordinary

theorem seed847_valid : seed847.valid := by
  have h : seed847=block846.getLastD seed846 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed846_valid checked846_ordinary
theorem checked847_ordinary : PrefixTicket.check seed847 block847=true := PrefixTicket.fastVectorCheck_implies checked847
theorem block847_valid : ∀ r∈block847,r.valid := PrefixTicket.checked_valid seed847_valid checked847_ordinary

theorem seed848_valid : seed848.valid := by
  have h : seed848=block847.getLastD seed847 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed847_valid checked847_ordinary
theorem checked848_ordinary : PrefixTicket.check seed848 block848=true := PrefixTicket.fastVectorCheck_implies checked848
theorem block848_valid : ∀ r∈block848,r.valid := PrefixTicket.checked_valid seed848_valid checked848_ordinary

theorem seed849_valid : seed849.valid := by
  have h : seed849=block848.getLastD seed848 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed848_valid checked848_ordinary
theorem checked849_ordinary : PrefixTicket.check seed849 block849=true := PrefixTicket.fastVectorCheck_implies checked849
theorem block849_valid : ∀ r∈block849,r.valid := PrefixTicket.checked_valid seed849_valid checked849_ordinary

theorem seed850_valid : seed850.valid := by
  have h : seed850=block849.getLastD seed849 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed849_valid checked849_ordinary
theorem checked850_ordinary : PrefixTicket.check seed850 block850=true := PrefixTicket.fastVectorCheck_implies checked850
theorem block850_valid : ∀ r∈block850,r.valid := PrefixTicket.checked_valid seed850_valid checked850_ordinary

theorem seed851_valid : seed851.valid := by
  have h : seed851=block850.getLastD seed850 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed850_valid checked850_ordinary
theorem checked851_ordinary : PrefixTicket.check seed851 block851=true := PrefixTicket.fastVectorCheck_implies checked851
theorem block851_valid : ∀ r∈block851,r.valid := PrefixTicket.checked_valid seed851_valid checked851_ordinary

theorem seed852_valid : seed852.valid := by
  have h : seed852=block851.getLastD seed851 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed851_valid checked851_ordinary
theorem checked852_ordinary : PrefixTicket.check seed852 block852=true := PrefixTicket.fastVectorCheck_implies checked852
theorem block852_valid : ∀ r∈block852,r.valid := PrefixTicket.checked_valid seed852_valid checked852_ordinary

theorem seed853_valid : seed853.valid := by
  have h : seed853=block852.getLastD seed852 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed852_valid checked852_ordinary
theorem checked853_ordinary : PrefixTicket.check seed853 block853=true := PrefixTicket.fastVectorCheck_implies checked853
theorem block853_valid : ∀ r∈block853,r.valid := PrefixTicket.checked_valid seed853_valid checked853_ordinary

theorem seed854_valid : seed854.valid := by
  have h : seed854=block853.getLastD seed853 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed853_valid checked853_ordinary
theorem checked854_ordinary : PrefixTicket.check seed854 block854=true := PrefixTicket.fastVectorCheck_implies checked854
theorem block854_valid : ∀ r∈block854,r.valid := PrefixTicket.checked_valid seed854_valid checked854_ordinary

theorem seed855_valid : seed855.valid := by
  have h : seed855=block854.getLastD seed854 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed854_valid checked854_ordinary
theorem checked855_ordinary : PrefixTicket.check seed855 block855=true := PrefixTicket.fastVectorCheck_implies checked855
theorem block855_valid : ∀ r∈block855,r.valid := PrefixTicket.checked_valid seed855_valid checked855_ordinary

theorem seed856_valid : seed856.valid := by
  have h : seed856=block855.getLastD seed855 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed855_valid checked855_ordinary
theorem checked856_ordinary : PrefixTicket.check seed856 block856=true := PrefixTicket.fastVectorCheck_implies checked856
theorem block856_valid : ∀ r∈block856,r.valid := PrefixTicket.checked_valid seed856_valid checked856_ordinary

theorem seed857_valid : seed857.valid := by
  have h : seed857=block856.getLastD seed856 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed856_valid checked856_ordinary
theorem checked857_ordinary : PrefixTicket.check seed857 block857=true := PrefixTicket.fastVectorCheck_implies checked857
theorem block857_valid : ∀ r∈block857,r.valid := PrefixTicket.checked_valid seed857_valid checked857_ordinary

theorem seed858_valid : seed858.valid := by
  have h : seed858=block857.getLastD seed857 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed857_valid checked857_ordinary
theorem checked858_ordinary : PrefixTicket.check seed858 block858=true := PrefixTicket.fastVectorCheck_implies checked858
theorem block858_valid : ∀ r∈block858,r.valid := PrefixTicket.checked_valid seed858_valid checked858_ordinary

theorem seed859_valid : seed859.valid := by
  have h : seed859=block858.getLastD seed858 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed858_valid checked858_ordinary
theorem checked859_ordinary : PrefixTicket.check seed859 block859=true := PrefixTicket.fastVectorCheck_implies checked859
theorem block859_valid : ∀ r∈block859,r.valid := PrefixTicket.checked_valid seed859_valid checked859_ordinary

theorem seed860_valid : seed860.valid := by
  have h : seed860=block859.getLastD seed859 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed859_valid checked859_ordinary
theorem checked860_ordinary : PrefixTicket.check seed860 block860=true := PrefixTicket.fastVectorCheck_implies checked860
theorem block860_valid : ∀ r∈block860,r.valid := PrefixTicket.checked_valid seed860_valid checked860_ordinary

theorem seed861_valid : seed861.valid := by
  have h : seed861=block860.getLastD seed860 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed860_valid checked860_ordinary
theorem checked861_ordinary : PrefixTicket.check seed861 block861=true := PrefixTicket.fastVectorCheck_implies checked861
theorem block861_valid : ∀ r∈block861,r.valid := PrefixTicket.checked_valid seed861_valid checked861_ordinary

theorem seed862_valid : seed862.valid := by
  have h : seed862=block861.getLastD seed861 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed861_valid checked861_ordinary
theorem checked862_ordinary : PrefixTicket.check seed862 block862=true := PrefixTicket.fastVectorCheck_implies checked862
theorem block862_valid : ∀ r∈block862,r.valid := PrefixTicket.checked_valid seed862_valid checked862_ordinary

theorem seed863_valid : seed863.valid := by
  have h : seed863=block862.getLastD seed862 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed862_valid checked862_ordinary
theorem checked863_ordinary : PrefixTicket.check seed863 block863=true := PrefixTicket.fastVectorCheck_implies checked863
theorem block863_valid : ∀ r∈block863,r.valid := PrefixTicket.checked_valid seed863_valid checked863_ordinary

def group35 : List PrefixTicket := (block840 ++ (block841 ++ (block842 ++ (block843 ++ (block844 ++ (block845 ++ (block846 ++ (block847 ++ (block848 ++ (block849 ++ (block850 ++ (block851 ++ (block852 ++ (block853 ++ (block854 ++ (block855 ++ (block856 ++ (block857 ++ (block858 ++ (block859 ++ (block860 ++ (block861 ++ (block862 ++ block863)))))))))))))))))))))))
theorem group35_valid : ∀ r∈group35,r.valid := appendValid block840_valid (appendValid block841_valid (appendValid block842_valid (appendValid block843_valid (appendValid block844_valid (appendValid block845_valid (appendValid block846_valid (appendValid block847_valid (appendValid block848_valid (appendValid block849_valid (appendValid block850_valid (appendValid block851_valid (appendValid block852_valid (appendValid block853_valid (appendValid block854_valid (appendValid block855_valid (appendValid block856_valid (appendValid block857_valid (appendValid block858_valid (appendValid block859_valid (appendValid block860_valid (appendValid block861_valid (appendValid block862_valid (block863_valid)))))))))))))))))))))))



theorem seed864_valid : seed864.valid := by
  have h : seed864=block863.getLastD seed863 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed863_valid checked863_ordinary
theorem checked864_ordinary : PrefixTicket.check seed864 block864=true := PrefixTicket.fastVectorCheck_implies checked864
theorem block864_valid : ∀ r∈block864,r.valid := PrefixTicket.checked_valid seed864_valid checked864_ordinary

theorem seed865_valid : seed865.valid := by
  have h : seed865=block864.getLastD seed864 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed864_valid checked864_ordinary
theorem checked865_ordinary : PrefixTicket.check seed865 block865=true := PrefixTicket.fastVectorCheck_implies checked865
theorem block865_valid : ∀ r∈block865,r.valid := PrefixTicket.checked_valid seed865_valid checked865_ordinary

theorem seed866_valid : seed866.valid := by
  have h : seed866=block865.getLastD seed865 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed865_valid checked865_ordinary
theorem checked866_ordinary : PrefixTicket.check seed866 block866=true := PrefixTicket.fastVectorCheck_implies checked866
theorem block866_valid : ∀ r∈block866,r.valid := PrefixTicket.checked_valid seed866_valid checked866_ordinary

theorem seed867_valid : seed867.valid := by
  have h : seed867=block866.getLastD seed866 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed866_valid checked866_ordinary
theorem checked867_ordinary : PrefixTicket.check seed867 block867=true := PrefixTicket.fastVectorCheck_implies checked867
theorem block867_valid : ∀ r∈block867,r.valid := PrefixTicket.checked_valid seed867_valid checked867_ordinary

theorem seed868_valid : seed868.valid := by
  have h : seed868=block867.getLastD seed867 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed867_valid checked867_ordinary
theorem checked868_ordinary : PrefixTicket.check seed868 block868=true := PrefixTicket.fastVectorCheck_implies checked868
theorem block868_valid : ∀ r∈block868,r.valid := PrefixTicket.checked_valid seed868_valid checked868_ordinary

theorem seed869_valid : seed869.valid := by
  have h : seed869=block868.getLastD seed868 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed868_valid checked868_ordinary
theorem checked869_ordinary : PrefixTicket.check seed869 block869=true := PrefixTicket.fastVectorCheck_implies checked869
theorem block869_valid : ∀ r∈block869,r.valid := PrefixTicket.checked_valid seed869_valid checked869_ordinary

theorem seed870_valid : seed870.valid := by
  have h : seed870=block869.getLastD seed869 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed869_valid checked869_ordinary
theorem checked870_ordinary : PrefixTicket.check seed870 block870=true := PrefixTicket.fastVectorCheck_implies checked870
theorem block870_valid : ∀ r∈block870,r.valid := PrefixTicket.checked_valid seed870_valid checked870_ordinary

theorem seed871_valid : seed871.valid := by
  have h : seed871=block870.getLastD seed870 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed870_valid checked870_ordinary
theorem checked871_ordinary : PrefixTicket.check seed871 block871=true := PrefixTicket.fastVectorCheck_implies checked871
theorem block871_valid : ∀ r∈block871,r.valid := PrefixTicket.checked_valid seed871_valid checked871_ordinary

theorem seed872_valid : seed872.valid := by
  have h : seed872=block871.getLastD seed871 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed871_valid checked871_ordinary
theorem checked872_ordinary : PrefixTicket.check seed872 block872=true := PrefixTicket.fastVectorCheck_implies checked872
theorem block872_valid : ∀ r∈block872,r.valid := PrefixTicket.checked_valid seed872_valid checked872_ordinary

theorem seed873_valid : seed873.valid := by
  have h : seed873=block872.getLastD seed872 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed872_valid checked872_ordinary
theorem checked873_ordinary : PrefixTicket.check seed873 block873=true := PrefixTicket.fastVectorCheck_implies checked873
theorem block873_valid : ∀ r∈block873,r.valid := PrefixTicket.checked_valid seed873_valid checked873_ordinary

theorem seed874_valid : seed874.valid := by
  have h : seed874=block873.getLastD seed873 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed873_valid checked873_ordinary
theorem checked874_ordinary : PrefixTicket.check seed874 block874=true := PrefixTicket.fastVectorCheck_implies checked874
theorem block874_valid : ∀ r∈block874,r.valid := PrefixTicket.checked_valid seed874_valid checked874_ordinary

theorem seed875_valid : seed875.valid := by
  have h : seed875=block874.getLastD seed874 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed874_valid checked874_ordinary
theorem checked875_ordinary : PrefixTicket.check seed875 block875=true := PrefixTicket.fastVectorCheck_implies checked875
theorem block875_valid : ∀ r∈block875,r.valid := PrefixTicket.checked_valid seed875_valid checked875_ordinary

theorem seed876_valid : seed876.valid := by
  have h : seed876=block875.getLastD seed875 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed875_valid checked875_ordinary
theorem checked876_ordinary : PrefixTicket.check seed876 block876=true := PrefixTicket.fastVectorCheck_implies checked876
theorem block876_valid : ∀ r∈block876,r.valid := PrefixTicket.checked_valid seed876_valid checked876_ordinary

theorem seed877_valid : seed877.valid := by
  have h : seed877=block876.getLastD seed876 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed876_valid checked876_ordinary
theorem checked877_ordinary : PrefixTicket.check seed877 block877=true := PrefixTicket.fastVectorCheck_implies checked877
theorem block877_valid : ∀ r∈block877,r.valid := PrefixTicket.checked_valid seed877_valid checked877_ordinary

theorem seed878_valid : seed878.valid := by
  have h : seed878=block877.getLastD seed877 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed877_valid checked877_ordinary
theorem checked878_ordinary : PrefixTicket.check seed878 block878=true := PrefixTicket.fastVectorCheck_implies checked878
theorem block878_valid : ∀ r∈block878,r.valid := PrefixTicket.checked_valid seed878_valid checked878_ordinary

theorem seed879_valid : seed879.valid := by
  have h : seed879=block878.getLastD seed878 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed878_valid checked878_ordinary
theorem checked879_ordinary : PrefixTicket.check seed879 block879=true := PrefixTicket.fastVectorCheck_implies checked879
theorem block879_valid : ∀ r∈block879,r.valid := PrefixTicket.checked_valid seed879_valid checked879_ordinary

theorem seed880_valid : seed880.valid := by
  have h : seed880=block879.getLastD seed879 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed879_valid checked879_ordinary
theorem checked880_ordinary : PrefixTicket.check seed880 block880=true := PrefixTicket.fastVectorCheck_implies checked880
theorem block880_valid : ∀ r∈block880,r.valid := PrefixTicket.checked_valid seed880_valid checked880_ordinary

theorem seed881_valid : seed881.valid := by
  have h : seed881=block880.getLastD seed880 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed880_valid checked880_ordinary
theorem checked881_ordinary : PrefixTicket.check seed881 block881=true := PrefixTicket.fastVectorCheck_implies checked881
theorem block881_valid : ∀ r∈block881,r.valid := PrefixTicket.checked_valid seed881_valid checked881_ordinary

theorem seed882_valid : seed882.valid := by
  have h : seed882=block881.getLastD seed881 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed881_valid checked881_ordinary
theorem checked882_ordinary : PrefixTicket.check seed882 block882=true := PrefixTicket.fastVectorCheck_implies checked882
theorem block882_valid : ∀ r∈block882,r.valid := PrefixTicket.checked_valid seed882_valid checked882_ordinary

theorem seed883_valid : seed883.valid := by
  have h : seed883=block882.getLastD seed882 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed882_valid checked882_ordinary
theorem checked883_ordinary : PrefixTicket.check seed883 block883=true := PrefixTicket.fastVectorCheck_implies checked883
theorem block883_valid : ∀ r∈block883,r.valid := PrefixTicket.checked_valid seed883_valid checked883_ordinary

theorem seed884_valid : seed884.valid := by
  have h : seed884=block883.getLastD seed883 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed883_valid checked883_ordinary
theorem checked884_ordinary : PrefixTicket.check seed884 block884=true := PrefixTicket.fastVectorCheck_implies checked884
theorem block884_valid : ∀ r∈block884,r.valid := PrefixTicket.checked_valid seed884_valid checked884_ordinary

theorem seed885_valid : seed885.valid := by
  have h : seed885=block884.getLastD seed884 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed884_valid checked884_ordinary
theorem checked885_ordinary : PrefixTicket.check seed885 block885=true := PrefixTicket.fastVectorCheck_implies checked885
theorem block885_valid : ∀ r∈block885,r.valid := PrefixTicket.checked_valid seed885_valid checked885_ordinary

theorem seed886_valid : seed886.valid := by
  have h : seed886=block885.getLastD seed885 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed885_valid checked885_ordinary
theorem checked886_ordinary : PrefixTicket.check seed886 block886=true := PrefixTicket.fastVectorCheck_implies checked886
theorem block886_valid : ∀ r∈block886,r.valid := PrefixTicket.checked_valid seed886_valid checked886_ordinary

theorem seed887_valid : seed887.valid := by
  have h : seed887=block886.getLastD seed886 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed886_valid checked886_ordinary
theorem checked887_ordinary : PrefixTicket.check seed887 block887=true := PrefixTicket.fastVectorCheck_implies checked887
theorem block887_valid : ∀ r∈block887,r.valid := PrefixTicket.checked_valid seed887_valid checked887_ordinary

def group36 : List PrefixTicket := (block864 ++ (block865 ++ (block866 ++ (block867 ++ (block868 ++ (block869 ++ (block870 ++ (block871 ++ (block872 ++ (block873 ++ (block874 ++ (block875 ++ (block876 ++ (block877 ++ (block878 ++ (block879 ++ (block880 ++ (block881 ++ (block882 ++ (block883 ++ (block884 ++ (block885 ++ (block886 ++ block887)))))))))))))))))))))))
theorem group36_valid : ∀ r∈group36,r.valid := appendValid block864_valid (appendValid block865_valid (appendValid block866_valid (appendValid block867_valid (appendValid block868_valid (appendValid block869_valid (appendValid block870_valid (appendValid block871_valid (appendValid block872_valid (appendValid block873_valid (appendValid block874_valid (appendValid block875_valid (appendValid block876_valid (appendValid block877_valid (appendValid block878_valid (appendValid block879_valid (appendValid block880_valid (appendValid block881_valid (appendValid block882_valid (appendValid block883_valid (appendValid block884_valid (appendValid block885_valid (appendValid block886_valid (block887_valid)))))))))))))))))))))))



theorem seed888_valid : seed888.valid := by
  have h : seed888=block887.getLastD seed887 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed887_valid checked887_ordinary
theorem checked888_ordinary : PrefixTicket.check seed888 block888=true := PrefixTicket.fastVectorCheck_implies checked888
theorem block888_valid : ∀ r∈block888,r.valid := PrefixTicket.checked_valid seed888_valid checked888_ordinary

theorem seed889_valid : seed889.valid := by
  have h : seed889=block888.getLastD seed888 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed888_valid checked888_ordinary
theorem checked889_ordinary : PrefixTicket.check seed889 block889=true := PrefixTicket.fastVectorCheck_implies checked889
theorem block889_valid : ∀ r∈block889,r.valid := PrefixTicket.checked_valid seed889_valid checked889_ordinary

theorem seed890_valid : seed890.valid := by
  have h : seed890=block889.getLastD seed889 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed889_valid checked889_ordinary
theorem checked890_ordinary : PrefixTicket.check seed890 block890=true := PrefixTicket.fastVectorCheck_implies checked890
theorem block890_valid : ∀ r∈block890,r.valid := PrefixTicket.checked_valid seed890_valid checked890_ordinary

theorem seed891_valid : seed891.valid := by
  have h : seed891=block890.getLastD seed890 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed890_valid checked890_ordinary
theorem checked891_ordinary : PrefixTicket.check seed891 block891=true := PrefixTicket.fastVectorCheck_implies checked891
theorem block891_valid : ∀ r∈block891,r.valid := PrefixTicket.checked_valid seed891_valid checked891_ordinary

theorem seed892_valid : seed892.valid := by
  have h : seed892=block891.getLastD seed891 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed891_valid checked891_ordinary
theorem checked892_ordinary : PrefixTicket.check seed892 block892=true := PrefixTicket.fastVectorCheck_implies checked892
theorem block892_valid : ∀ r∈block892,r.valid := PrefixTicket.checked_valid seed892_valid checked892_ordinary

theorem seed893_valid : seed893.valid := by
  have h : seed893=block892.getLastD seed892 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed892_valid checked892_ordinary
theorem checked893_ordinary : PrefixTicket.check seed893 block893=true := PrefixTicket.fastVectorCheck_implies checked893
theorem block893_valid : ∀ r∈block893,r.valid := PrefixTicket.checked_valid seed893_valid checked893_ordinary

theorem seed894_valid : seed894.valid := by
  have h : seed894=block893.getLastD seed893 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed893_valid checked893_ordinary
theorem checked894_ordinary : PrefixTicket.check seed894 block894=true := PrefixTicket.fastVectorCheck_implies checked894
theorem block894_valid : ∀ r∈block894,r.valid := PrefixTicket.checked_valid seed894_valid checked894_ordinary

theorem seed895_valid : seed895.valid := by
  have h : seed895=block894.getLastD seed894 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed894_valid checked894_ordinary
theorem checked895_ordinary : PrefixTicket.check seed895 block895=true := PrefixTicket.fastVectorCheck_implies checked895
theorem block895_valid : ∀ r∈block895,r.valid := PrefixTicket.checked_valid seed895_valid checked895_ordinary

theorem seed896_valid : seed896.valid := by
  have h : seed896=block895.getLastD seed895 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed895_valid checked895_ordinary
theorem checked896_ordinary : PrefixTicket.check seed896 block896=true := PrefixTicket.fastVectorCheck_implies checked896
theorem block896_valid : ∀ r∈block896,r.valid := PrefixTicket.checked_valid seed896_valid checked896_ordinary

theorem seed897_valid : seed897.valid := by
  have h : seed897=block896.getLastD seed896 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed896_valid checked896_ordinary
theorem checked897_ordinary : PrefixTicket.check seed897 block897=true := PrefixTicket.fastVectorCheck_implies checked897
theorem block897_valid : ∀ r∈block897,r.valid := PrefixTicket.checked_valid seed897_valid checked897_ordinary

theorem seed898_valid : seed898.valid := by
  have h : seed898=block897.getLastD seed897 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed897_valid checked897_ordinary
theorem checked898_ordinary : PrefixTicket.check seed898 block898=true := PrefixTicket.fastVectorCheck_implies checked898
theorem block898_valid : ∀ r∈block898,r.valid := PrefixTicket.checked_valid seed898_valid checked898_ordinary

theorem seed899_valid : seed899.valid := by
  have h : seed899=block898.getLastD seed898 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed898_valid checked898_ordinary
theorem checked899_ordinary : PrefixTicket.check seed899 block899=true := PrefixTicket.fastVectorCheck_implies checked899
theorem block899_valid : ∀ r∈block899,r.valid := PrefixTicket.checked_valid seed899_valid checked899_ordinary

theorem seed900_valid : seed900.valid := by
  have h : seed900=block899.getLastD seed899 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed899_valid checked899_ordinary
theorem checked900_ordinary : PrefixTicket.check seed900 block900=true := PrefixTicket.fastVectorCheck_implies checked900
theorem block900_valid : ∀ r∈block900,r.valid := PrefixTicket.checked_valid seed900_valid checked900_ordinary

theorem seed901_valid : seed901.valid := by
  have h : seed901=block900.getLastD seed900 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed900_valid checked900_ordinary
theorem checked901_ordinary : PrefixTicket.check seed901 block901=true := PrefixTicket.fastVectorCheck_implies checked901
theorem block901_valid : ∀ r∈block901,r.valid := PrefixTicket.checked_valid seed901_valid checked901_ordinary

theorem seed902_valid : seed902.valid := by
  have h : seed902=block901.getLastD seed901 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed901_valid checked901_ordinary
theorem checked902_ordinary : PrefixTicket.check seed902 block902=true := PrefixTicket.fastVectorCheck_implies checked902
theorem block902_valid : ∀ r∈block902,r.valid := PrefixTicket.checked_valid seed902_valid checked902_ordinary

theorem seed903_valid : seed903.valid := by
  have h : seed903=block902.getLastD seed902 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed902_valid checked902_ordinary
theorem checked903_ordinary : PrefixTicket.check seed903 block903=true := PrefixTicket.fastVectorCheck_implies checked903
theorem block903_valid : ∀ r∈block903,r.valid := PrefixTicket.checked_valid seed903_valid checked903_ordinary

theorem seed904_valid : seed904.valid := by
  have h : seed904=block903.getLastD seed903 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed903_valid checked903_ordinary
theorem checked904_ordinary : PrefixTicket.check seed904 block904=true := PrefixTicket.fastVectorCheck_implies checked904
theorem block904_valid : ∀ r∈block904,r.valid := PrefixTicket.checked_valid seed904_valid checked904_ordinary

theorem seed905_valid : seed905.valid := by
  have h : seed905=block904.getLastD seed904 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed904_valid checked904_ordinary
theorem checked905_ordinary : PrefixTicket.check seed905 block905=true := PrefixTicket.fastVectorCheck_implies checked905
theorem block905_valid : ∀ r∈block905,r.valid := PrefixTicket.checked_valid seed905_valid checked905_ordinary

theorem seed906_valid : seed906.valid := by
  have h : seed906=block905.getLastD seed905 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed905_valid checked905_ordinary
theorem checked906_ordinary : PrefixTicket.check seed906 block906=true := PrefixTicket.fastVectorCheck_implies checked906
theorem block906_valid : ∀ r∈block906,r.valid := PrefixTicket.checked_valid seed906_valid checked906_ordinary

theorem seed907_valid : seed907.valid := by
  have h : seed907=block906.getLastD seed906 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed906_valid checked906_ordinary
theorem checked907_ordinary : PrefixTicket.check seed907 block907=true := PrefixTicket.fastVectorCheck_implies checked907
theorem block907_valid : ∀ r∈block907,r.valid := PrefixTicket.checked_valid seed907_valid checked907_ordinary

theorem seed908_valid : seed908.valid := by
  have h : seed908=block907.getLastD seed907 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed907_valid checked907_ordinary
theorem checked908_ordinary : PrefixTicket.check seed908 block908=true := PrefixTicket.fastVectorCheck_implies checked908
theorem block908_valid : ∀ r∈block908,r.valid := PrefixTicket.checked_valid seed908_valid checked908_ordinary

theorem seed909_valid : seed909.valid := by
  have h : seed909=block908.getLastD seed908 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed908_valid checked908_ordinary
theorem checked909_ordinary : PrefixTicket.check seed909 block909=true := PrefixTicket.fastVectorCheck_implies checked909
theorem block909_valid : ∀ r∈block909,r.valid := PrefixTicket.checked_valid seed909_valid checked909_ordinary

theorem seed910_valid : seed910.valid := by
  have h : seed910=block909.getLastD seed909 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed909_valid checked909_ordinary
theorem checked910_ordinary : PrefixTicket.check seed910 block910=true := PrefixTicket.fastVectorCheck_implies checked910
theorem block910_valid : ∀ r∈block910,r.valid := PrefixTicket.checked_valid seed910_valid checked910_ordinary

theorem seed911_valid : seed911.valid := by
  have h : seed911=block910.getLastD seed910 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed910_valid checked910_ordinary
theorem checked911_ordinary : PrefixTicket.check seed911 block911=true := PrefixTicket.fastVectorCheck_implies checked911
theorem block911_valid : ∀ r∈block911,r.valid := PrefixTicket.checked_valid seed911_valid checked911_ordinary

def group37 : List PrefixTicket := (block888 ++ (block889 ++ (block890 ++ (block891 ++ (block892 ++ (block893 ++ (block894 ++ (block895 ++ (block896 ++ (block897 ++ (block898 ++ (block899 ++ (block900 ++ (block901 ++ (block902 ++ (block903 ++ (block904 ++ (block905 ++ (block906 ++ (block907 ++ (block908 ++ (block909 ++ (block910 ++ block911)))))))))))))))))))))))
theorem group37_valid : ∀ r∈group37,r.valid := appendValid block888_valid (appendValid block889_valid (appendValid block890_valid (appendValid block891_valid (appendValid block892_valid (appendValid block893_valid (appendValid block894_valid (appendValid block895_valid (appendValid block896_valid (appendValid block897_valid (appendValid block898_valid (appendValid block899_valid (appendValid block900_valid (appendValid block901_valid (appendValid block902_valid (appendValid block903_valid (appendValid block904_valid (appendValid block905_valid (appendValid block906_valid (appendValid block907_valid (appendValid block908_valid (appendValid block909_valid (appendValid block910_valid (block911_valid)))))))))))))))))))))))



theorem seed912_valid : seed912.valid := by
  have h : seed912=block911.getLastD seed911 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed911_valid checked911_ordinary
theorem checked912_ordinary : PrefixTicket.check seed912 block912=true := PrefixTicket.fastVectorCheck_implies checked912
theorem block912_valid : ∀ r∈block912,r.valid := PrefixTicket.checked_valid seed912_valid checked912_ordinary

theorem seed913_valid : seed913.valid := by
  have h : seed913=block912.getLastD seed912 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed912_valid checked912_ordinary
theorem checked913_ordinary : PrefixTicket.check seed913 block913=true := PrefixTicket.fastVectorCheck_implies checked913
theorem block913_valid : ∀ r∈block913,r.valid := PrefixTicket.checked_valid seed913_valid checked913_ordinary

theorem seed914_valid : seed914.valid := by
  have h : seed914=block913.getLastD seed913 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed913_valid checked913_ordinary
theorem checked914_ordinary : PrefixTicket.check seed914 block914=true := PrefixTicket.fastVectorCheck_implies checked914
theorem block914_valid : ∀ r∈block914,r.valid := PrefixTicket.checked_valid seed914_valid checked914_ordinary

theorem seed915_valid : seed915.valid := by
  have h : seed915=block914.getLastD seed914 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed914_valid checked914_ordinary
theorem checked915_ordinary : PrefixTicket.check seed915 block915=true := PrefixTicket.fastVectorCheck_implies checked915
theorem block915_valid : ∀ r∈block915,r.valid := PrefixTicket.checked_valid seed915_valid checked915_ordinary

theorem seed916_valid : seed916.valid := by
  have h : seed916=block915.getLastD seed915 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed915_valid checked915_ordinary
theorem checked916_ordinary : PrefixTicket.check seed916 block916=true := PrefixTicket.fastVectorCheck_implies checked916
theorem block916_valid : ∀ r∈block916,r.valid := PrefixTicket.checked_valid seed916_valid checked916_ordinary

theorem seed917_valid : seed917.valid := by
  have h : seed917=block916.getLastD seed916 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed916_valid checked916_ordinary
theorem checked917_ordinary : PrefixTicket.check seed917 block917=true := PrefixTicket.fastVectorCheck_implies checked917
theorem block917_valid : ∀ r∈block917,r.valid := PrefixTicket.checked_valid seed917_valid checked917_ordinary

theorem seed918_valid : seed918.valid := by
  have h : seed918=block917.getLastD seed917 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed917_valid checked917_ordinary
theorem checked918_ordinary : PrefixTicket.check seed918 block918=true := PrefixTicket.fastVectorCheck_implies checked918
theorem block918_valid : ∀ r∈block918,r.valid := PrefixTicket.checked_valid seed918_valid checked918_ordinary

theorem seed919_valid : seed919.valid := by
  have h : seed919=block918.getLastD seed918 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed918_valid checked918_ordinary
theorem checked919_ordinary : PrefixTicket.check seed919 block919=true := PrefixTicket.fastVectorCheck_implies checked919
theorem block919_valid : ∀ r∈block919,r.valid := PrefixTicket.checked_valid seed919_valid checked919_ordinary

theorem seed920_valid : seed920.valid := by
  have h : seed920=block919.getLastD seed919 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed919_valid checked919_ordinary
theorem checked920_ordinary : PrefixTicket.check seed920 block920=true := PrefixTicket.fastVectorCheck_implies checked920
theorem block920_valid : ∀ r∈block920,r.valid := PrefixTicket.checked_valid seed920_valid checked920_ordinary

theorem seed921_valid : seed921.valid := by
  have h : seed921=block920.getLastD seed920 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed920_valid checked920_ordinary
theorem checked921_ordinary : PrefixTicket.check seed921 block921=true := PrefixTicket.fastVectorCheck_implies checked921
theorem block921_valid : ∀ r∈block921,r.valid := PrefixTicket.checked_valid seed921_valid checked921_ordinary

theorem seed922_valid : seed922.valid := by
  have h : seed922=block921.getLastD seed921 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed921_valid checked921_ordinary
theorem checked922_ordinary : PrefixTicket.check seed922 block922=true := PrefixTicket.fastVectorCheck_implies checked922
theorem block922_valid : ∀ r∈block922,r.valid := PrefixTicket.checked_valid seed922_valid checked922_ordinary

theorem seed923_valid : seed923.valid := by
  have h : seed923=block922.getLastD seed922 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed922_valid checked922_ordinary
theorem checked923_ordinary : PrefixTicket.check seed923 block923=true := PrefixTicket.fastVectorCheck_implies checked923
theorem block923_valid : ∀ r∈block923,r.valid := PrefixTicket.checked_valid seed923_valid checked923_ordinary

theorem seed924_valid : seed924.valid := by
  have h : seed924=block923.getLastD seed923 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed923_valid checked923_ordinary
theorem checked924_ordinary : PrefixTicket.check seed924 block924=true := PrefixTicket.fastVectorCheck_implies checked924
theorem block924_valid : ∀ r∈block924,r.valid := PrefixTicket.checked_valid seed924_valid checked924_ordinary

theorem seed925_valid : seed925.valid := by
  have h : seed925=block924.getLastD seed924 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed924_valid checked924_ordinary
theorem checked925_ordinary : PrefixTicket.check seed925 block925=true := PrefixTicket.fastVectorCheck_implies checked925
theorem block925_valid : ∀ r∈block925,r.valid := PrefixTicket.checked_valid seed925_valid checked925_ordinary

theorem seed926_valid : seed926.valid := by
  have h : seed926=block925.getLastD seed925 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed925_valid checked925_ordinary
theorem checked926_ordinary : PrefixTicket.check seed926 block926=true := PrefixTicket.fastVectorCheck_implies checked926
theorem block926_valid : ∀ r∈block926,r.valid := PrefixTicket.checked_valid seed926_valid checked926_ordinary

theorem seed927_valid : seed927.valid := by
  have h : seed927=block926.getLastD seed926 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed926_valid checked926_ordinary
theorem checked927_ordinary : PrefixTicket.check seed927 block927=true := PrefixTicket.fastVectorCheck_implies checked927
theorem block927_valid : ∀ r∈block927,r.valid := PrefixTicket.checked_valid seed927_valid checked927_ordinary

theorem seed928_valid : seed928.valid := by
  have h : seed928=block927.getLastD seed927 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed927_valid checked927_ordinary
theorem checked928_ordinary : PrefixTicket.check seed928 block928=true := PrefixTicket.fastVectorCheck_implies checked928
theorem block928_valid : ∀ r∈block928,r.valid := PrefixTicket.checked_valid seed928_valid checked928_ordinary

theorem seed929_valid : seed929.valid := by
  have h : seed929=block928.getLastD seed928 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed928_valid checked928_ordinary
theorem checked929_ordinary : PrefixTicket.check seed929 block929=true := PrefixTicket.fastVectorCheck_implies checked929
theorem block929_valid : ∀ r∈block929,r.valid := PrefixTicket.checked_valid seed929_valid checked929_ordinary

theorem seed930_valid : seed930.valid := by
  have h : seed930=block929.getLastD seed929 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed929_valid checked929_ordinary
theorem checked930_ordinary : PrefixTicket.check seed930 block930=true := PrefixTicket.fastVectorCheck_implies checked930
theorem block930_valid : ∀ r∈block930,r.valid := PrefixTicket.checked_valid seed930_valid checked930_ordinary

theorem seed931_valid : seed931.valid := by
  have h : seed931=block930.getLastD seed930 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed930_valid checked930_ordinary
theorem checked931_ordinary : PrefixTicket.check seed931 block931=true := PrefixTicket.fastVectorCheck_implies checked931
theorem block931_valid : ∀ r∈block931,r.valid := PrefixTicket.checked_valid seed931_valid checked931_ordinary

theorem seed932_valid : seed932.valid := by
  have h : seed932=block931.getLastD seed931 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed931_valid checked931_ordinary
theorem checked932_ordinary : PrefixTicket.check seed932 block932=true := PrefixTicket.fastVectorCheck_implies checked932
theorem block932_valid : ∀ r∈block932,r.valid := PrefixTicket.checked_valid seed932_valid checked932_ordinary

theorem seed933_valid : seed933.valid := by
  have h : seed933=block932.getLastD seed932 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed932_valid checked932_ordinary
theorem checked933_ordinary : PrefixTicket.check seed933 block933=true := PrefixTicket.fastVectorCheck_implies checked933
theorem block933_valid : ∀ r∈block933,r.valid := PrefixTicket.checked_valid seed933_valid checked933_ordinary

theorem seed934_valid : seed934.valid := by
  have h : seed934=block933.getLastD seed933 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed933_valid checked933_ordinary
theorem checked934_ordinary : PrefixTicket.check seed934 block934=true := PrefixTicket.fastVectorCheck_implies checked934
theorem block934_valid : ∀ r∈block934,r.valid := PrefixTicket.checked_valid seed934_valid checked934_ordinary

theorem seed935_valid : seed935.valid := by
  have h : seed935=block934.getLastD seed934 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed934_valid checked934_ordinary
theorem checked935_ordinary : PrefixTicket.check seed935 block935=true := PrefixTicket.fastVectorCheck_implies checked935
theorem block935_valid : ∀ r∈block935,r.valid := PrefixTicket.checked_valid seed935_valid checked935_ordinary

def group38 : List PrefixTicket := (block912 ++ (block913 ++ (block914 ++ (block915 ++ (block916 ++ (block917 ++ (block918 ++ (block919 ++ (block920 ++ (block921 ++ (block922 ++ (block923 ++ (block924 ++ (block925 ++ (block926 ++ (block927 ++ (block928 ++ (block929 ++ (block930 ++ (block931 ++ (block932 ++ (block933 ++ (block934 ++ block935)))))))))))))))))))))))
theorem group38_valid : ∀ r∈group38,r.valid := appendValid block912_valid (appendValid block913_valid (appendValid block914_valid (appendValid block915_valid (appendValid block916_valid (appendValid block917_valid (appendValid block918_valid (appendValid block919_valid (appendValid block920_valid (appendValid block921_valid (appendValid block922_valid (appendValid block923_valid (appendValid block924_valid (appendValid block925_valid (appendValid block926_valid (appendValid block927_valid (appendValid block928_valid (appendValid block929_valid (appendValid block930_valid (appendValid block931_valid (appendValid block932_valid (appendValid block933_valid (appendValid block934_valid (block935_valid)))))))))))))))))))))))



theorem seed936_valid : seed936.valid := by
  have h : seed936=block935.getLastD seed935 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed935_valid checked935_ordinary
theorem checked936_ordinary : PrefixTicket.check seed936 block936=true := PrefixTicket.fastVectorCheck_implies checked936
theorem block936_valid : ∀ r∈block936,r.valid := PrefixTicket.checked_valid seed936_valid checked936_ordinary

theorem seed937_valid : seed937.valid := by
  have h : seed937=block936.getLastD seed936 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed936_valid checked936_ordinary
theorem checked937_ordinary : PrefixTicket.check seed937 block937=true := PrefixTicket.fastVectorCheck_implies checked937
theorem block937_valid : ∀ r∈block937,r.valid := PrefixTicket.checked_valid seed937_valid checked937_ordinary

theorem seed938_valid : seed938.valid := by
  have h : seed938=block937.getLastD seed937 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed937_valid checked937_ordinary
theorem checked938_ordinary : PrefixTicket.check seed938 block938=true := PrefixTicket.fastVectorCheck_implies checked938
theorem block938_valid : ∀ r∈block938,r.valid := PrefixTicket.checked_valid seed938_valid checked938_ordinary

theorem seed939_valid : seed939.valid := by
  have h : seed939=block938.getLastD seed938 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed938_valid checked938_ordinary
theorem checked939_ordinary : PrefixTicket.check seed939 block939=true := PrefixTicket.fastVectorCheck_implies checked939
theorem block939_valid : ∀ r∈block939,r.valid := PrefixTicket.checked_valid seed939_valid checked939_ordinary

theorem seed940_valid : seed940.valid := by
  have h : seed940=block939.getLastD seed939 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed939_valid checked939_ordinary
theorem checked940_ordinary : PrefixTicket.check seed940 block940=true := PrefixTicket.fastVectorCheck_implies checked940
theorem block940_valid : ∀ r∈block940,r.valid := PrefixTicket.checked_valid seed940_valid checked940_ordinary

theorem seed941_valid : seed941.valid := by
  have h : seed941=block940.getLastD seed940 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed940_valid checked940_ordinary
theorem checked941_ordinary : PrefixTicket.check seed941 block941=true := PrefixTicket.fastVectorCheck_implies checked941
theorem block941_valid : ∀ r∈block941,r.valid := PrefixTicket.checked_valid seed941_valid checked941_ordinary

theorem seed942_valid : seed942.valid := by
  have h : seed942=block941.getLastD seed941 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed941_valid checked941_ordinary
theorem checked942_ordinary : PrefixTicket.check seed942 block942=true := PrefixTicket.fastVectorCheck_implies checked942
theorem block942_valid : ∀ r∈block942,r.valid := PrefixTicket.checked_valid seed942_valid checked942_ordinary

def group39 : List PrefixTicket := (block936 ++ (block937 ++ (block938 ++ (block939 ++ (block940 ++ (block941 ++ block942))))))
theorem group39_valid : ∀ r∈group39,r.valid := appendValid block936_valid (appendValid block937_valid (appendValid block938_valid (appendValid block939_valid (appendValid block940_valid (appendValid block941_valid (block942_valid))))))

end Second.Frames.MiddlePrefixHigh
