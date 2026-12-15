import Subthree.CheckedTree
import Subthree.Sides.Part190
import Subthree.Sides.Part191
import Subthree.Sides.Part192
import Subthree.Sides.Part193
import Subthree.Sides.Part194
import Subthree.Sides.Part195
import Subthree.Sides.Part196
import Subthree.Sides.Part197
import Subthree.Sides.Part198
import Subthree.Sides.Part199
import Subthree.Sides.Part200
import Subthree.Sides.Part201
import Subthree.Sides.Part202

/-! All 5201 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R032
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,13,9,-3,87397893,61500805362243⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,30⟩
def gy : Grid := ⟨180,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,140000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨140000000000000000000000000,0,0,140000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,140000000000000000000000000,0,235000000000000000000000000,0,686000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨140000000000000000000000000,0,0,140000000000000000000000000,0,686000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t14660 : Card gx false := ⟨Group190.side14660,Group190.side14660_sound⟩
def t14661 : Card gy true := ⟨Group190.side14661,Group190.side14661_sound⟩
def t14662 : Card gy true := ⟨Group190.side14662,Group190.side14662_sound⟩
def t14663 : Card gx false := ⟨Group190.side14663,Group190.side14663_sound⟩
def t14664 : Card gx false := ⟨Group190.side14664,Group190.side14664_sound⟩
def t14665 : Card gx false := ⟨Group190.side14665,Group190.side14665_sound⟩
def t14666 : Card gy true := ⟨Group190.side14666,Group190.side14666_sound⟩
def t14667 : Card gx false := ⟨Group190.side14667,Group190.side14667_sound⟩
def t14668 : Card gy true := ⟨Group190.side14668,Group190.side14668_sound⟩
def t14669 : Card gx false := ⟨Group190.side14669,Group190.side14669_sound⟩
def t14670 : Card gy true := ⟨Group190.side14670,Group190.side14670_sound⟩
def t14671 : Card gy true := ⟨Group190.side14671,Group190.side14671_sound⟩
def t14672 : Card gy true := ⟨Group190.side14672,Group190.side14672_sound⟩
def t14673 : Card gy true := ⟨Group190.side14673,Group190.side14673_sound⟩
def t14674 : Card gx false := ⟨Group190.side14674,Group190.side14674_sound⟩
def t14675 : Card gx false := ⟨Group190.side14675,Group190.side14675_sound⟩
def t14676 : Card gx false := ⟨Group190.side14676,Group190.side14676_sound⟩
def t14677 : Card gy true := ⟨Group190.side14677,Group190.side14677_sound⟩
def t14678 : Card gx false := ⟨Group190.side14678,Group190.side14678_sound⟩
def t14679 : Card gy true := ⟨Group190.side14679,Group190.side14679_sound⟩
def t14680 : Card gx false := ⟨Group190.side14680,Group190.side14680_sound⟩
def t14681 : Card gx false := ⟨Group190.side14681,Group190.side14681_sound⟩
def t14682 : Card gx false := ⟨Group190.side14682,Group190.side14682_sound⟩
def t14683 : Card gx false := ⟨Group190.side14683,Group190.side14683_sound⟩
def t14684 : Card gy true := ⟨Group190.side14684,Group190.side14684_sound⟩
def t14685 : Card gy true := ⟨Group190.side14685,Group190.side14685_sound⟩
def t14686 : Card gx false := ⟨Group190.side14686,Group190.side14686_sound⟩
def t14687 : Card gx false := ⟨Group190.side14687,Group190.side14687_sound⟩
def t14688 : Card gy true := ⟨Group190.side14688,Group190.side14688_sound⟩
def t14689 : Card gy true := ⟨Group190.side14689,Group190.side14689_sound⟩
def t14690 : Card gy true := ⟨Group190.side14690,Group190.side14690_sound⟩
def t14691 : Card gy true := ⟨Group190.side14691,Group190.side14691_sound⟩
def t14692 : Card gy true := ⟨Group190.side14692,Group190.side14692_sound⟩
def t14693 : Card gy true := ⟨Group190.side14693,Group190.side14693_sound⟩
def t14694 : Card gx false := ⟨Group190.side14694,Group190.side14694_sound⟩
def t14695 : Card gy true := ⟨Group190.side14695,Group190.side14695_sound⟩
def t14696 : Card gy true := ⟨Group190.side14696,Group190.side14696_sound⟩
def t14697 : Card gx false := ⟨Group190.side14697,Group190.side14697_sound⟩
def t14698 : Card gy true := ⟨Group190.side14698,Group190.side14698_sound⟩
def t14699 : Card gy true := ⟨Group190.side14699,Group190.side14699_sound⟩
def t14700 : Card gx false := ⟨Group190.side14700,Group190.side14700_sound⟩
def t14701 : Card gx false := ⟨Group190.side14701,Group190.side14701_sound⟩
def t14702 : Card gx false := ⟨Group190.side14702,Group190.side14702_sound⟩
def t14703 : Card gx false := ⟨Group190.side14703,Group190.side14703_sound⟩
def t14704 : Card gy true := ⟨Group190.side14704,Group190.side14704_sound⟩
def t14705 : Card gy true := ⟨Group190.side14705,Group190.side14705_sound⟩
def t14706 : Card gy true := ⟨Group190.side14706,Group190.side14706_sound⟩
def t14707 : Card gy true := ⟨Group190.side14707,Group190.side14707_sound⟩
def t14708 : Card gx false := ⟨Group190.side14708,Group190.side14708_sound⟩
def t14709 : Card gx false := ⟨Group190.side14709,Group190.side14709_sound⟩
def t14710 : Card gy true := ⟨Group190.side14710,Group190.side14710_sound⟩
def t14711 : Card gy true := ⟨Group190.side14711,Group190.side14711_sound⟩
def t14712 : Card gx false := ⟨Group190.side14712,Group190.side14712_sound⟩
def t14713 : Card gy true := ⟨Group190.side14713,Group190.side14713_sound⟩
def t14714 : Card gx false := ⟨Group190.side14714,Group190.side14714_sound⟩
def t14715 : Card gx false := ⟨Group190.side14715,Group190.side14715_sound⟩
def t14716 : Card gx false := ⟨Group190.side14716,Group190.side14716_sound⟩
def t14717 : Card gy true := ⟨Group191.side14717,Group191.side14717_sound⟩
def t14718 : Card gx false := ⟨Group191.side14718,Group191.side14718_sound⟩
def t14719 : Card gy true := ⟨Group191.side14719,Group191.side14719_sound⟩
def t14720 : Card gx false := ⟨Group191.side14720,Group191.side14720_sound⟩
def t14721 : Card gx false := ⟨Group191.side14721,Group191.side14721_sound⟩
def t14722 : Card gx false := ⟨Group191.side14722,Group191.side14722_sound⟩
def t14723 : Card gx false := ⟨Group191.side14723,Group191.side14723_sound⟩
def t14724 : Card gx false := ⟨Group191.side14724,Group191.side14724_sound⟩
def t14725 : Card gx false := ⟨Group191.side14725,Group191.side14725_sound⟩
def t14726 : Card gx false := ⟨Group191.side14726,Group191.side14726_sound⟩
def t14727 : Card gx false := ⟨Group191.side14727,Group191.side14727_sound⟩
def t14728 : Card gx false := ⟨Group191.side14728,Group191.side14728_sound⟩
def t14729 : Card gx false := ⟨Group191.side14729,Group191.side14729_sound⟩
def t14730 : Card gy true := ⟨Group191.side14730,Group191.side14730_sound⟩
def t14731 : Card gy true := ⟨Group191.side14731,Group191.side14731_sound⟩
def t14732 : Card gx false := ⟨Group191.side14732,Group191.side14732_sound⟩
def t14733 : Card gx false := ⟨Group191.side14733,Group191.side14733_sound⟩
def t14734 : Card gx false := ⟨Group191.side14734,Group191.side14734_sound⟩
def t14735 : Card gx false := ⟨Group191.side14735,Group191.side14735_sound⟩
def t14736 : Card gx false := ⟨Group191.side14736,Group191.side14736_sound⟩
def t14737 : Card gx false := ⟨Group191.side14737,Group191.side14737_sound⟩
def t14738 : Card gx false := ⟨Group191.side14738,Group191.side14738_sound⟩
def t14739 : Card gx false := ⟨Group191.side14739,Group191.side14739_sound⟩
def t14740 : Card gx false := ⟨Group191.side14740,Group191.side14740_sound⟩
def t14741 : Card gx false := ⟨Group191.side14741,Group191.side14741_sound⟩
def t14742 : Card gx false := ⟨Group191.side14742,Group191.side14742_sound⟩
def t14743 : Card gx false := ⟨Group191.side14743,Group191.side14743_sound⟩
def t14744 : Card gx false := ⟨Group191.side14744,Group191.side14744_sound⟩
def t14745 : Card gy true := ⟨Group191.side14745,Group191.side14745_sound⟩
def t14746 : Card gy true := ⟨Group191.side14746,Group191.side14746_sound⟩
def t14747 : Card gx false := ⟨Group191.side14747,Group191.side14747_sound⟩
def t14748 : Card gx false := ⟨Group191.side14748,Group191.side14748_sound⟩
def t14749 : Card gx false := ⟨Group191.side14749,Group191.side14749_sound⟩
def t14750 : Card gx false := ⟨Group191.side14750,Group191.side14750_sound⟩
def t14751 : Card gx false := ⟨Group191.side14751,Group191.side14751_sound⟩
def t14752 : Card gx false := ⟨Group191.side14752,Group191.side14752_sound⟩
def t14753 : Card gx false := ⟨Group191.side14753,Group191.side14753_sound⟩
def t14754 : Card gx false := ⟨Group191.side14754,Group191.side14754_sound⟩
def t14755 : Card gx false := ⟨Group191.side14755,Group191.side14755_sound⟩
def t14756 : Card gx false := ⟨Group191.side14756,Group191.side14756_sound⟩
def t14757 : Card gx false := ⟨Group191.side14757,Group191.side14757_sound⟩
def t14758 : Card gx false := ⟨Group191.side14758,Group191.side14758_sound⟩
def t14759 : Card gx false := ⟨Group191.side14759,Group191.side14759_sound⟩
def t14760 : Card gy true := ⟨Group191.side14760,Group191.side14760_sound⟩
def t14761 : Card gx false := ⟨Group191.side14761,Group191.side14761_sound⟩
def t14762 : Card gx false := ⟨Group191.side14762,Group191.side14762_sound⟩
def t14763 : Card gx false := ⟨Group191.side14763,Group191.side14763_sound⟩
def t14764 : Card gx false := ⟨Group191.side14764,Group191.side14764_sound⟩
def t14765 : Card gx false := ⟨Group191.side14765,Group191.side14765_sound⟩
def t14766 : Card gx false := ⟨Group191.side14766,Group191.side14766_sound⟩
def t14767 : Card gx false := ⟨Group191.side14767,Group191.side14767_sound⟩
def t14768 : Card gx false := ⟨Group191.side14768,Group191.side14768_sound⟩
def t14769 : Card gx false := ⟨Group191.side14769,Group191.side14769_sound⟩
def t14770 : Card gx false := ⟨Group191.side14770,Group191.side14770_sound⟩
def t14771 : Card gx false := ⟨Group191.side14771,Group191.side14771_sound⟩
def t14772 : Card gx false := ⟨Group191.side14772,Group191.side14772_sound⟩
def t14773 : Card gx false := ⟨Group191.side14773,Group191.side14773_sound⟩
def t14774 : Card gy true := ⟨Group191.side14774,Group191.side14774_sound⟩
def t14775 : Card gx false := ⟨Group191.side14775,Group191.side14775_sound⟩
def t14776 : Card gx false := ⟨Group191.side14776,Group191.side14776_sound⟩
def t14777 : Card gx false := ⟨Group191.side14777,Group191.side14777_sound⟩
def t14778 : Card gx false := ⟨Group191.side14778,Group191.side14778_sound⟩
def t14779 : Card gx false := ⟨Group191.side14779,Group191.side14779_sound⟩
def t14780 : Card gx false := ⟨Group191.side14780,Group191.side14780_sound⟩
def t14781 : Card gx false := ⟨Group191.side14781,Group191.side14781_sound⟩
def t14782 : Card gx false := ⟨Group191.side14782,Group191.side14782_sound⟩
def t14783 : Card gx false := ⟨Group191.side14783,Group191.side14783_sound⟩
def t14784 : Card gx false := ⟨Group191.side14784,Group191.side14784_sound⟩
def t14785 : Card gx false := ⟨Group191.side14785,Group191.side14785_sound⟩
def t14786 : Card gx false := ⟨Group191.side14786,Group191.side14786_sound⟩
def t14787 : Card gx false := ⟨Group191.side14787,Group191.side14787_sound⟩
def t14788 : Card gx false := ⟨Group191.side14788,Group191.side14788_sound⟩
def t14789 : Card gx false := ⟨Group191.side14789,Group191.side14789_sound⟩
def t14790 : Card gx false := ⟨Group191.side14790,Group191.side14790_sound⟩
def t14791 : Card gx false := ⟨Group191.side14791,Group191.side14791_sound⟩
def t14792 : Card gx false := ⟨Group191.side14792,Group191.side14792_sound⟩
def t14793 : Card gx false := ⟨Group191.side14793,Group191.side14793_sound⟩
def t14794 : Card gx false := ⟨Group191.side14794,Group191.side14794_sound⟩
def t14795 : Card gx false := ⟨Group191.side14795,Group191.side14795_sound⟩
def t14796 : Card gx false := ⟨Group191.side14796,Group191.side14796_sound⟩
def t14797 : Card gx false := ⟨Group191.side14797,Group191.side14797_sound⟩
def t14798 : Card gx false := ⟨Group191.side14798,Group191.side14798_sound⟩
def t14799 : Card gx false := ⟨Group191.side14799,Group191.side14799_sound⟩
def t14800 : Card gx false := ⟨Group191.side14800,Group191.side14800_sound⟩
def t14801 : Card gx false := ⟨Group191.side14801,Group191.side14801_sound⟩
def t14802 : Card gx false := ⟨Group191.side14802,Group191.side14802_sound⟩
def t14803 : Card gx false := ⟨Group191.side14803,Group191.side14803_sound⟩
def t14804 : Card gx false := ⟨Group192.side14804,Group192.side14804_sound⟩
def t14805 : Card gx false := ⟨Group192.side14805,Group192.side14805_sound⟩
def t14806 : Card gx false := ⟨Group192.side14806,Group192.side14806_sound⟩
def t14807 : Card gx false := ⟨Group192.side14807,Group192.side14807_sound⟩
def t14808 : Card gx false := ⟨Group192.side14808,Group192.side14808_sound⟩
def t14809 : Card gx false := ⟨Group192.side14809,Group192.side14809_sound⟩
def t14810 : Card gx false := ⟨Group192.side14810,Group192.side14810_sound⟩
def t14811 : Card gx false := ⟨Group192.side14811,Group192.side14811_sound⟩
def t14812 : Card gx false := ⟨Group192.side14812,Group192.side14812_sound⟩
def t14813 : Card gx false := ⟨Group192.side14813,Group192.side14813_sound⟩
def t14814 : Card gy true := ⟨Group192.side14814,Group192.side14814_sound⟩
def t14815 : Card gy true := ⟨Group192.side14815,Group192.side14815_sound⟩
def t14816 : Card gx false := ⟨Group192.side14816,Group192.side14816_sound⟩
def t14817 : Card gx false := ⟨Group192.side14817,Group192.side14817_sound⟩
def t14818 : Card gx false := ⟨Group192.side14818,Group192.side14818_sound⟩
def t14819 : Card gx false := ⟨Group192.side14819,Group192.side14819_sound⟩
def t14820 : Card gx false := ⟨Group192.side14820,Group192.side14820_sound⟩
def t14821 : Card gy true := ⟨Group192.side14821,Group192.side14821_sound⟩
def t14822 : Card gy true := ⟨Group192.side14822,Group192.side14822_sound⟩
def t14823 : Card gx false := ⟨Group192.side14823,Group192.side14823_sound⟩
def t14824 : Card gx false := ⟨Group192.side14824,Group192.side14824_sound⟩
def t14825 : Card gy true := ⟨Group192.side14825,Group192.side14825_sound⟩
def t14826 : Card gy true := ⟨Group192.side14826,Group192.side14826_sound⟩
def t14827 : Card gx false := ⟨Group192.side14827,Group192.side14827_sound⟩
def t14828 : Card gx false := ⟨Group192.side14828,Group192.side14828_sound⟩
def t14829 : Card gx false := ⟨Group192.side14829,Group192.side14829_sound⟩
def t14830 : Card gx false := ⟨Group192.side14830,Group192.side14830_sound⟩
def t14831 : Card gy true := ⟨Group192.side14831,Group192.side14831_sound⟩
def t14832 : Card gy true := ⟨Group192.side14832,Group192.side14832_sound⟩
def t14833 : Card gx false := ⟨Group192.side14833,Group192.side14833_sound⟩
def t14834 : Card gx false := ⟨Group192.side14834,Group192.side14834_sound⟩
def t14835 : Card gx false := ⟨Group192.side14835,Group192.side14835_sound⟩
def t14836 : Card gx false := ⟨Group192.side14836,Group192.side14836_sound⟩
def t14837 : Card gx false := ⟨Group192.side14837,Group192.side14837_sound⟩
def t14838 : Card gx false := ⟨Group192.side14838,Group192.side14838_sound⟩
def t14839 : Card gx false := ⟨Group192.side14839,Group192.side14839_sound⟩
def t14840 : Card gx false := ⟨Group192.side14840,Group192.side14840_sound⟩
def t14841 : Card gx false := ⟨Group192.side14841,Group192.side14841_sound⟩
def t14842 : Card gx false := ⟨Group192.side14842,Group192.side14842_sound⟩
def t14843 : Card gx false := ⟨Group192.side14843,Group192.side14843_sound⟩
def t14844 : Card gx false := ⟨Group192.side14844,Group192.side14844_sound⟩
def t14845 : Card gx false := ⟨Group192.side14845,Group192.side14845_sound⟩
def t14846 : Card gx false := ⟨Group192.side14846,Group192.side14846_sound⟩
def t14847 : Card gx false := ⟨Group192.side14847,Group192.side14847_sound⟩
def t14848 : Card gx false := ⟨Group192.side14848,Group192.side14848_sound⟩
def t14849 : Card gx false := ⟨Group192.side14849,Group192.side14849_sound⟩
def t14850 : Card gx false := ⟨Group192.side14850,Group192.side14850_sound⟩
def t14851 : Card gx false := ⟨Group192.side14851,Group192.side14851_sound⟩
def t14852 : Card gx false := ⟨Group192.side14852,Group192.side14852_sound⟩
def t14853 : Card gx false := ⟨Group192.side14853,Group192.side14853_sound⟩
def t14854 : Card gx false := ⟨Group192.side14854,Group192.side14854_sound⟩
def t14855 : Card gy true := ⟨Group192.side14855,Group192.side14855_sound⟩
def t14856 : Card gx false := ⟨Group192.side14856,Group192.side14856_sound⟩
def t14857 : Card gx false := ⟨Group192.side14857,Group192.side14857_sound⟩
def t14858 : Card gx false := ⟨Group192.side14858,Group192.side14858_sound⟩
def t14859 : Card gx false := ⟨Group192.side14859,Group192.side14859_sound⟩
def t14860 : Card gx false := ⟨Group192.side14860,Group192.side14860_sound⟩
def t14861 : Card gx false := ⟨Group192.side14861,Group192.side14861_sound⟩
def t14862 : Card gx false := ⟨Group192.side14862,Group192.side14862_sound⟩
def t14863 : Card gx false := ⟨Group192.side14863,Group192.side14863_sound⟩
def t14864 : Card gx false := ⟨Group192.side14864,Group192.side14864_sound⟩
def t14865 : Card gx false := ⟨Group192.side14865,Group192.side14865_sound⟩
def t14866 : Card gx false := ⟨Group192.side14866,Group192.side14866_sound⟩
def t14867 : Card gx false := ⟨Group192.side14867,Group192.side14867_sound⟩
def t14868 : Card gx false := ⟨Group192.side14868,Group192.side14868_sound⟩
def t14869 : Card gy true := ⟨Group192.side14869,Group192.side14869_sound⟩
def t14870 : Card gy true := ⟨Group192.side14870,Group192.side14870_sound⟩
def t14871 : Card gx false := ⟨Group192.side14871,Group192.side14871_sound⟩
def t14872 : Card gx false := ⟨Group192.side14872,Group192.side14872_sound⟩
def t14873 : Card gx false := ⟨Group192.side14873,Group192.side14873_sound⟩
def t14874 : Card gy true := ⟨Group192.side14874,Group192.side14874_sound⟩
def t14875 : Card gy true := ⟨Group192.side14875,Group192.side14875_sound⟩
def t14876 : Card gx false := ⟨Group192.side14876,Group192.side14876_sound⟩
def t14877 : Card gy true := ⟨Group192.side14877,Group192.side14877_sound⟩
def t14878 : Card gx false := ⟨Group192.side14878,Group192.side14878_sound⟩
def t14879 : Card gy true := ⟨Group192.side14879,Group192.side14879_sound⟩
def t14880 : Card gx false := ⟨Group192.side14880,Group192.side14880_sound⟩
def t14881 : Card gx false := ⟨Group192.side14881,Group192.side14881_sound⟩
def t14882 : Card gy true := ⟨Group192.side14882,Group192.side14882_sound⟩
def t14883 : Card gy true := ⟨Group192.side14883,Group192.side14883_sound⟩
def t14884 : Card gx false := ⟨Group192.side14884,Group192.side14884_sound⟩
def t14885 : Card gx false := ⟨Group192.side14885,Group192.side14885_sound⟩
def t14886 : Card gy true := ⟨Group192.side14886,Group192.side14886_sound⟩
def t14887 : Card gy true := ⟨Group192.side14887,Group192.side14887_sound⟩
def t14888 : Card gy true := ⟨Group192.side14888,Group192.side14888_sound⟩
def t14889 : Card gy true := ⟨Group192.side14889,Group192.side14889_sound⟩
def t14890 : Card gx false := ⟨Group192.side14890,Group192.side14890_sound⟩
def t14891 : Card gx false := ⟨Group192.side14891,Group192.side14891_sound⟩
def t14892 : Card gx false := ⟨Group192.side14892,Group192.side14892_sound⟩
def t14893 : Card gx false := ⟨Group192.side14893,Group192.side14893_sound⟩
def t14894 : Card gx false := ⟨Group192.side14894,Group192.side14894_sound⟩
def t14895 : Card gx false := ⟨Group193.side14895,Group193.side14895_sound⟩
def t14896 : Card gx false := ⟨Group193.side14896,Group193.side14896_sound⟩
def t14897 : Card gx false := ⟨Group193.side14897,Group193.side14897_sound⟩
def t14898 : Card gx false := ⟨Group193.side14898,Group193.side14898_sound⟩
def t14899 : Card gx false := ⟨Group193.side14899,Group193.side14899_sound⟩
def t14900 : Card gx false := ⟨Group193.side14900,Group193.side14900_sound⟩
def t14901 : Card gx false := ⟨Group193.side14901,Group193.side14901_sound⟩
def t14902 : Card gx false := ⟨Group193.side14902,Group193.side14902_sound⟩
def t14903 : Card gx false := ⟨Group193.side14903,Group193.side14903_sound⟩
def t14904 : Card gx false := ⟨Group193.side14904,Group193.side14904_sound⟩
def t14905 : Card gx false := ⟨Group193.side14905,Group193.side14905_sound⟩
def t14906 : Card gx false := ⟨Group193.side14906,Group193.side14906_sound⟩
def t14907 : Card gx false := ⟨Group193.side14907,Group193.side14907_sound⟩
def t14908 : Card gx false := ⟨Group193.side14908,Group193.side14908_sound⟩
def t14909 : Card gy true := ⟨Group193.side14909,Group193.side14909_sound⟩
def t14910 : Card gy true := ⟨Group193.side14910,Group193.side14910_sound⟩
def t14911 : Card gx false := ⟨Group193.side14911,Group193.side14911_sound⟩
def t14912 : Card gx false := ⟨Group193.side14912,Group193.side14912_sound⟩
def t14913 : Card gx false := ⟨Group193.side14913,Group193.side14913_sound⟩
def t14914 : Card gx false := ⟨Group193.side14914,Group193.side14914_sound⟩
def t14915 : Card gx false := ⟨Group193.side14915,Group193.side14915_sound⟩
def t14916 : Card gx false := ⟨Group193.side14916,Group193.side14916_sound⟩
def t14917 : Card gx false := ⟨Group193.side14917,Group193.side14917_sound⟩
def t14918 : Card gx false := ⟨Group193.side14918,Group193.side14918_sound⟩
def t14919 : Card gx false := ⟨Group193.side14919,Group193.side14919_sound⟩
def t14920 : Card gx false := ⟨Group193.side14920,Group193.side14920_sound⟩
def t14921 : Card gx false := ⟨Group193.side14921,Group193.side14921_sound⟩
def t14922 : Card gx false := ⟨Group193.side14922,Group193.side14922_sound⟩
def t14923 : Card gx false := ⟨Group193.side14923,Group193.side14923_sound⟩
def t14924 : Card gx false := ⟨Group193.side14924,Group193.side14924_sound⟩
def t14925 : Card gy true := ⟨Group193.side14925,Group193.side14925_sound⟩
def t14926 : Card gy true := ⟨Group193.side14926,Group193.side14926_sound⟩
def t14927 : Card gx false := ⟨Group193.side14927,Group193.side14927_sound⟩
def t14928 : Card gx false := ⟨Group193.side14928,Group193.side14928_sound⟩
def t14929 : Card gy true := ⟨Group193.side14929,Group193.side14929_sound⟩
def t14930 : Card gy true := ⟨Group193.side14930,Group193.side14930_sound⟩
def t14931 : Card gy true := ⟨Group193.side14931,Group193.side14931_sound⟩
def t14932 : Card gy true := ⟨Group193.side14932,Group193.side14932_sound⟩
def t14933 : Card gx false := ⟨Group193.side14933,Group193.side14933_sound⟩
def t14934 : Card gx false := ⟨Group193.side14934,Group193.side14934_sound⟩
def t14935 : Card gx false := ⟨Group193.side14935,Group193.side14935_sound⟩
def t14936 : Card gx false := ⟨Group193.side14936,Group193.side14936_sound⟩
def t14937 : Card gx false := ⟨Group193.side14937,Group193.side14937_sound⟩
def t14938 : Card gx false := ⟨Group193.side14938,Group193.side14938_sound⟩
def t14939 : Card gx false := ⟨Group193.side14939,Group193.side14939_sound⟩
def t14940 : Card gx false := ⟨Group193.side14940,Group193.side14940_sound⟩
def t14941 : Card gx false := ⟨Group193.side14941,Group193.side14941_sound⟩
def t14942 : Card gx false := ⟨Group193.side14942,Group193.side14942_sound⟩
def t14943 : Card gx false := ⟨Group193.side14943,Group193.side14943_sound⟩
def t14944 : Card gx false := ⟨Group194.side14944,Group194.side14944_sound⟩
def t14945 : Card gx false := ⟨Group194.side14945,Group194.side14945_sound⟩
def t14946 : Card gx false := ⟨Group194.side14946,Group194.side14946_sound⟩
def t14947 : Card gx false := ⟨Group194.side14947,Group194.side14947_sound⟩
def t14948 : Card gy true := ⟨Group194.side14948,Group194.side14948_sound⟩
def t14949 : Card gy true := ⟨Group194.side14949,Group194.side14949_sound⟩
def t14950 : Card gx false := ⟨Group194.side14950,Group194.side14950_sound⟩
def t14951 : Card gx false := ⟨Group194.side14951,Group194.side14951_sound⟩
def t14952 : Card gx false := ⟨Group194.side14952,Group194.side14952_sound⟩
def t14953 : Card gx false := ⟨Group194.side14953,Group194.side14953_sound⟩
def t14954 : Card gx false := ⟨Group194.side14954,Group194.side14954_sound⟩
def t14955 : Card gx false := ⟨Group194.side14955,Group194.side14955_sound⟩
def t14956 : Card gx false := ⟨Group194.side14956,Group194.side14956_sound⟩
def t14957 : Card gx false := ⟨Group194.side14957,Group194.side14957_sound⟩
def t14958 : Card gx false := ⟨Group194.side14958,Group194.side14958_sound⟩
def t14959 : Card gx false := ⟨Group194.side14959,Group194.side14959_sound⟩
def t14960 : Card gy true := ⟨Group194.side14960,Group194.side14960_sound⟩
def t14961 : Card gx false := ⟨Group194.side14961,Group194.side14961_sound⟩
def t14962 : Card gx false := ⟨Group194.side14962,Group194.side14962_sound⟩
def t14963 : Card gx false := ⟨Group194.side14963,Group194.side14963_sound⟩
def t14964 : Card gx false := ⟨Group194.side14964,Group194.side14964_sound⟩
def t14965 : Card gx false := ⟨Group194.side14965,Group194.side14965_sound⟩
def t14966 : Card gx false := ⟨Group194.side14966,Group194.side14966_sound⟩
def t14967 : Card gy true := ⟨Group194.side14967,Group194.side14967_sound⟩
def t14968 : Card gy true := ⟨Group194.side14968,Group194.side14968_sound⟩
def t14969 : Card gy true := ⟨Group194.side14969,Group194.side14969_sound⟩
def t14970 : Card gy true := ⟨Group194.side14970,Group194.side14970_sound⟩
def t14971 : Card gx false := ⟨Group194.side14971,Group194.side14971_sound⟩
def t14972 : Card gx false := ⟨Group194.side14972,Group194.side14972_sound⟩
def t14973 : Card gx false := ⟨Group194.side14973,Group194.side14973_sound⟩
def t14974 : Card gx false := ⟨Group194.side14974,Group194.side14974_sound⟩
def t14975 : Card gx false := ⟨Group194.side14975,Group194.side14975_sound⟩
def t14976 : Card gx false := ⟨Group194.side14976,Group194.side14976_sound⟩
def t14977 : Card gy true := ⟨Group194.side14977,Group194.side14977_sound⟩
def t14978 : Card gy true := ⟨Group194.side14978,Group194.side14978_sound⟩
def t14979 : Card gy true := ⟨Group194.side14979,Group194.side14979_sound⟩
def t14980 : Card gy true := ⟨Group194.side14980,Group194.side14980_sound⟩
def t14981 : Card gy true := ⟨Group194.side14981,Group194.side14981_sound⟩
def t14982 : Card gy true := ⟨Group194.side14982,Group194.side14982_sound⟩
def t14983 : Card gx false := ⟨Group194.side14983,Group194.side14983_sound⟩
def t14984 : Card gx false := ⟨Group194.side14984,Group194.side14984_sound⟩
def t14985 : Card gx false := ⟨Group194.side14985,Group194.side14985_sound⟩
def t14986 : Card gx false := ⟨Group194.side14986,Group194.side14986_sound⟩
def t14987 : Card gx false := ⟨Group194.side14987,Group194.side14987_sound⟩
def t14988 : Card gx false := ⟨Group194.side14988,Group194.side14988_sound⟩
def t14989 : Card gx false := ⟨Group194.side14989,Group194.side14989_sound⟩
def t14990 : Card gx false := ⟨Group194.side14990,Group194.side14990_sound⟩
def t14991 : Card gx false := ⟨Group194.side14991,Group194.side14991_sound⟩
def t14992 : Card gx false := ⟨Group194.side14992,Group194.side14992_sound⟩
def t14993 : Card gx false := ⟨Group194.side14993,Group194.side14993_sound⟩
def t14994 : Card gx false := ⟨Group194.side14994,Group194.side14994_sound⟩
def t14995 : Card gy true := ⟨Group194.side14995,Group194.side14995_sound⟩
def t14996 : Card gy true := ⟨Group195.side14996,Group195.side14996_sound⟩
def t14997 : Card gy true := ⟨Group195.side14997,Group195.side14997_sound⟩
def t14998 : Card gy true := ⟨Group195.side14998,Group195.side14998_sound⟩
def t14999 : Card gy true := ⟨Group195.side14999,Group195.side14999_sound⟩
def t15000 : Card gy true := ⟨Group195.side15000,Group195.side15000_sound⟩
def t15001 : Card gx false := ⟨Group195.side15001,Group195.side15001_sound⟩
def t15002 : Card gx false := ⟨Group195.side15002,Group195.side15002_sound⟩
def t15003 : Card gx false := ⟨Group195.side15003,Group195.side15003_sound⟩
def t15004 : Card gx false := ⟨Group195.side15004,Group195.side15004_sound⟩
def t15005 : Card gy true := ⟨Group195.side15005,Group195.side15005_sound⟩
def t15006 : Card gy true := ⟨Group195.side15006,Group195.side15006_sound⟩
def t15007 : Card gy true := ⟨Group195.side15007,Group195.side15007_sound⟩
def t15008 : Card gx false := ⟨Group195.side15008,Group195.side15008_sound⟩
def t15009 : Card gx false := ⟨Group195.side15009,Group195.side15009_sound⟩
def t15010 : Card gy true := ⟨Group195.side15010,Group195.side15010_sound⟩
def t15011 : Card gy true := ⟨Group195.side15011,Group195.side15011_sound⟩
def t15012 : Card gx false := ⟨Group195.side15012,Group195.side15012_sound⟩
def t15013 : Card gx false := ⟨Group195.side15013,Group195.side15013_sound⟩
def t15014 : Card gy true := ⟨Group195.side15014,Group195.side15014_sound⟩
def t15015 : Card gy true := ⟨Group195.side15015,Group195.side15015_sound⟩
def t15016 : Card gx false := ⟨Group195.side15016,Group195.side15016_sound⟩
def t15017 : Card gx false := ⟨Group195.side15017,Group195.side15017_sound⟩
def t15018 : Card gx false := ⟨Group195.side15018,Group195.side15018_sound⟩
def t15019 : Card gx false := ⟨Group195.side15019,Group195.side15019_sound⟩
def t15020 : Card gy true := ⟨Group195.side15020,Group195.side15020_sound⟩
def t15021 : Card gy true := ⟨Group195.side15021,Group195.side15021_sound⟩
def t15022 : Card gx false := ⟨Group195.side15022,Group195.side15022_sound⟩
def t15023 : Card gx false := ⟨Group195.side15023,Group195.side15023_sound⟩
def t15024 : Card gx false := ⟨Group195.side15024,Group195.side15024_sound⟩
def t15025 : Card gx false := ⟨Group195.side15025,Group195.side15025_sound⟩
def t15026 : Card gy true := ⟨Group195.side15026,Group195.side15026_sound⟩
def t15027 : Card gy true := ⟨Group195.side15027,Group195.side15027_sound⟩
def t15028 : Card gx false := ⟨Group195.side15028,Group195.side15028_sound⟩
def t15029 : Card gx false := ⟨Group195.side15029,Group195.side15029_sound⟩
def t15030 : Card gx false := ⟨Group195.side15030,Group195.side15030_sound⟩
def t15031 : Card gx false := ⟨Group195.side15031,Group195.side15031_sound⟩
def t15032 : Card gx false := ⟨Group195.side15032,Group195.side15032_sound⟩
def t15033 : Card gx false := ⟨Group195.side15033,Group195.side15033_sound⟩
def t15034 : Card gx false := ⟨Group195.side15034,Group195.side15034_sound⟩
def t15035 : Card gx false := ⟨Group195.side15035,Group195.side15035_sound⟩
def t15036 : Card gx false := ⟨Group195.side15036,Group195.side15036_sound⟩
def t15037 : Card gx false := ⟨Group195.side15037,Group195.side15037_sound⟩
def t15038 : Card gx false := ⟨Group195.side15038,Group195.side15038_sound⟩
def t15039 : Card gx false := ⟨Group195.side15039,Group195.side15039_sound⟩
def t15040 : Card gx false := ⟨Group195.side15040,Group195.side15040_sound⟩
def t15041 : Card gx false := ⟨Group195.side15041,Group195.side15041_sound⟩
def t15042 : Card gx false := ⟨Group195.side15042,Group195.side15042_sound⟩
def t15043 : Card gx false := ⟨Group195.side15043,Group195.side15043_sound⟩
def t15044 : Card gx false := ⟨Group196.side15044,Group196.side15044_sound⟩
def t15045 : Card gx false := ⟨Group196.side15045,Group196.side15045_sound⟩
def t15046 : Card gx false := ⟨Group196.side15046,Group196.side15046_sound⟩
def t15047 : Card gx false := ⟨Group196.side15047,Group196.side15047_sound⟩
def t15048 : Card gx false := ⟨Group196.side15048,Group196.side15048_sound⟩
def t15049 : Card gx false := ⟨Group196.side15049,Group196.side15049_sound⟩
def t15050 : Card gy true := ⟨Group196.side15050,Group196.side15050_sound⟩
def t15051 : Card gy true := ⟨Group196.side15051,Group196.side15051_sound⟩
def t15052 : Card gx false := ⟨Group196.side15052,Group196.side15052_sound⟩
def t15053 : Card gx false := ⟨Group196.side15053,Group196.side15053_sound⟩
def t15054 : Card gx false := ⟨Group196.side15054,Group196.side15054_sound⟩
def t15055 : Card gx false := ⟨Group196.side15055,Group196.side15055_sound⟩
def t15056 : Card gx false := ⟨Group196.side15056,Group196.side15056_sound⟩
def t15057 : Card gx false := ⟨Group196.side15057,Group196.side15057_sound⟩
def t15058 : Card gx false := ⟨Group196.side15058,Group196.side15058_sound⟩
def t15059 : Card gx false := ⟨Group196.side15059,Group196.side15059_sound⟩
def t15060 : Card gx false := ⟨Group196.side15060,Group196.side15060_sound⟩
def t15061 : Card gx false := ⟨Group196.side15061,Group196.side15061_sound⟩
def t15062 : Card gx false := ⟨Group196.side15062,Group196.side15062_sound⟩
def t15063 : Card gx false := ⟨Group196.side15063,Group196.side15063_sound⟩
def t15064 : Card gx false := ⟨Group196.side15064,Group196.side15064_sound⟩
def t15065 : Card gx false := ⟨Group196.side15065,Group196.side15065_sound⟩
def t15066 : Card gx false := ⟨Group196.side15066,Group196.side15066_sound⟩
def t15067 : Card gx false := ⟨Group196.side15067,Group196.side15067_sound⟩
def t15068 : Card gx false := ⟨Group196.side15068,Group196.side15068_sound⟩
def t15069 : Card gx false := ⟨Group196.side15069,Group196.side15069_sound⟩
def t15070 : Card gx false := ⟨Group196.side15070,Group196.side15070_sound⟩
def t15071 : Card gx false := ⟨Group196.side15071,Group196.side15071_sound⟩
def t15072 : Card gx false := ⟨Group196.side15072,Group196.side15072_sound⟩
def t15073 : Card gx false := ⟨Group196.side15073,Group196.side15073_sound⟩
def t15074 : Card gx false := ⟨Group196.side15074,Group196.side15074_sound⟩
def t15075 : Card gx false := ⟨Group196.side15075,Group196.side15075_sound⟩
def t15076 : Card gx false := ⟨Group196.side15076,Group196.side15076_sound⟩
def t15077 : Card gx false := ⟨Group196.side15077,Group196.side15077_sound⟩
def t15078 : Card gx false := ⟨Group196.side15078,Group196.side15078_sound⟩
def t15079 : Card gx false := ⟨Group196.side15079,Group196.side15079_sound⟩
def t15080 : Card gx false := ⟨Group196.side15080,Group196.side15080_sound⟩
def t15081 : Card gx false := ⟨Group196.side15081,Group196.side15081_sound⟩
def t15082 : Card gx false := ⟨Group196.side15082,Group196.side15082_sound⟩
def t15083 : Card gx false := ⟨Group196.side15083,Group196.side15083_sound⟩
def t15084 : Card gx false := ⟨Group196.side15084,Group196.side15084_sound⟩
def t15085 : Card gx false := ⟨Group196.side15085,Group196.side15085_sound⟩
def t15086 : Card gx false := ⟨Group196.side15086,Group196.side15086_sound⟩
def t15087 : Card gx false := ⟨Group196.side15087,Group196.side15087_sound⟩
def t15088 : Card gx false := ⟨Group196.side15088,Group196.side15088_sound⟩
def t15089 : Card gx false := ⟨Group196.side15089,Group196.side15089_sound⟩
def t15090 : Card gx false := ⟨Group196.side15090,Group196.side15090_sound⟩
def t15091 : Card gx false := ⟨Group196.side15091,Group196.side15091_sound⟩
def t15092 : Card gx false := ⟨Group196.side15092,Group196.side15092_sound⟩
def t15093 : Card gx false := ⟨Group196.side15093,Group196.side15093_sound⟩
def t15094 : Card gx false := ⟨Group196.side15094,Group196.side15094_sound⟩
def t15095 : Card gx false := ⟨Group196.side15095,Group196.side15095_sound⟩
def t15096 : Card gx false := ⟨Group196.side15096,Group196.side15096_sound⟩
def t15097 : Card gx false := ⟨Group196.side15097,Group196.side15097_sound⟩
def t15098 : Card gx false := ⟨Group196.side15098,Group196.side15098_sound⟩
def t15099 : Card gx false := ⟨Group196.side15099,Group196.side15099_sound⟩
def t15100 : Card gx false := ⟨Group196.side15100,Group196.side15100_sound⟩
def t15101 : Card gx false := ⟨Group196.side15101,Group196.side15101_sound⟩
def t15102 : Card gx false := ⟨Group196.side15102,Group196.side15102_sound⟩
def t15103 : Card gx false := ⟨Group196.side15103,Group196.side15103_sound⟩
def t15104 : Card gx false := ⟨Group197.side15104,Group197.side15104_sound⟩
def t15105 : Card gx false := ⟨Group197.side15105,Group197.side15105_sound⟩
def t15106 : Card gx false := ⟨Group197.side15106,Group197.side15106_sound⟩
def t15107 : Card gx false := ⟨Group197.side15107,Group197.side15107_sound⟩
def t15108 : Card gx false := ⟨Group197.side15108,Group197.side15108_sound⟩
def t15109 : Card gx false := ⟨Group197.side15109,Group197.side15109_sound⟩
def t15110 : Card gx false := ⟨Group197.side15110,Group197.side15110_sound⟩
def t15111 : Card gy true := ⟨Group197.side15111,Group197.side15111_sound⟩
def t15112 : Card gy true := ⟨Group197.side15112,Group197.side15112_sound⟩
def t15113 : Card gx false := ⟨Group197.side15113,Group197.side15113_sound⟩
def t15114 : Card gx false := ⟨Group197.side15114,Group197.side15114_sound⟩
def t15115 : Card gx false := ⟨Group197.side15115,Group197.side15115_sound⟩
def t15116 : Card gx false := ⟨Group197.side15116,Group197.side15116_sound⟩
def t15117 : Card gx false := ⟨Group197.side15117,Group197.side15117_sound⟩
def t15118 : Card gx false := ⟨Group197.side15118,Group197.side15118_sound⟩
def t15119 : Card gx false := ⟨Group197.side15119,Group197.side15119_sound⟩
def t15120 : Card gx false := ⟨Group197.side15120,Group197.side15120_sound⟩
def t15121 : Card gx false := ⟨Group197.side15121,Group197.side15121_sound⟩
def t15122 : Card gx false := ⟨Group197.side15122,Group197.side15122_sound⟩
def t15123 : Card gx false := ⟨Group197.side15123,Group197.side15123_sound⟩
def t15124 : Card gx false := ⟨Group197.side15124,Group197.side15124_sound⟩
def t15125 : Card gx false := ⟨Group197.side15125,Group197.side15125_sound⟩
def t15126 : Card gy true := ⟨Group197.side15126,Group197.side15126_sound⟩
def t15127 : Card gx false := ⟨Group197.side15127,Group197.side15127_sound⟩
def t15128 : Card gy true := ⟨Group197.side15128,Group197.side15128_sound⟩
def t15129 : Card gy true := ⟨Group197.side15129,Group197.side15129_sound⟩
def t15130 : Card gy true := ⟨Group197.side15130,Group197.side15130_sound⟩
def t15131 : Card gx false := ⟨Group197.side15131,Group197.side15131_sound⟩
def t15132 : Card gx false := ⟨Group197.side15132,Group197.side15132_sound⟩
def t15133 : Card gx false := ⟨Group197.side15133,Group197.side15133_sound⟩
def t15134 : Card gy true := ⟨Group197.side15134,Group197.side15134_sound⟩
def t15135 : Card gy true := ⟨Group197.side15135,Group197.side15135_sound⟩
def t15136 : Card gx false := ⟨Group197.side15136,Group197.side15136_sound⟩
def t15137 : Card gy true := ⟨Group197.side15137,Group197.side15137_sound⟩
def t15138 : Card gy true := ⟨Group197.side15138,Group197.side15138_sound⟩
def t15139 : Card gx false := ⟨Group197.side15139,Group197.side15139_sound⟩
def t15140 : Card gx false := ⟨Group197.side15140,Group197.side15140_sound⟩
def t15141 : Card gx false := ⟨Group197.side15141,Group197.side15141_sound⟩
def t15142 : Card gy true := ⟨Group197.side15142,Group197.side15142_sound⟩
def t15143 : Card gy true := ⟨Group197.side15143,Group197.side15143_sound⟩
def t15144 : Card gy true := ⟨Group197.side15144,Group197.side15144_sound⟩
def t15145 : Card gy true := ⟨Group197.side15145,Group197.side15145_sound⟩
def t15146 : Card gx false := ⟨Group197.side15146,Group197.side15146_sound⟩
def t15147 : Card gx false := ⟨Group197.side15147,Group197.side15147_sound⟩
def t15148 : Card gx false := ⟨Group197.side15148,Group197.side15148_sound⟩
def t15149 : Card gx false := ⟨Group197.side15149,Group197.side15149_sound⟩
def t15150 : Card gx false := ⟨Group197.side15150,Group197.side15150_sound⟩
def t15151 : Card gx false := ⟨Group197.side15151,Group197.side15151_sound⟩
def t15152 : Card gx false := ⟨Group197.side15152,Group197.side15152_sound⟩
def t15153 : Card gx false := ⟨Group197.side15153,Group197.side15153_sound⟩
def t15154 : Card gx false := ⟨Group197.side15154,Group197.side15154_sound⟩
def t15155 : Card gx false := ⟨Group197.side15155,Group197.side15155_sound⟩
def t15156 : Card gx false := ⟨Group197.side15156,Group197.side15156_sound⟩
def t15157 : Card gx false := ⟨Group198.side15157,Group198.side15157_sound⟩
def t15158 : Card gx false := ⟨Group198.side15158,Group198.side15158_sound⟩
def t15159 : Card gx false := ⟨Group198.side15159,Group198.side15159_sound⟩
def t15160 : Card gx false := ⟨Group198.side15160,Group198.side15160_sound⟩
def t15161 : Card gx false := ⟨Group198.side15161,Group198.side15161_sound⟩
def t15162 : Card gx false := ⟨Group198.side15162,Group198.side15162_sound⟩
def t15163 : Card gx false := ⟨Group198.side15163,Group198.side15163_sound⟩
def t15164 : Card gy true := ⟨Group198.side15164,Group198.side15164_sound⟩
def t15165 : Card gy true := ⟨Group198.side15165,Group198.side15165_sound⟩
def t15166 : Card gx false := ⟨Group198.side15166,Group198.side15166_sound⟩
def t15167 : Card gx false := ⟨Group198.side15167,Group198.side15167_sound⟩
def t15168 : Card gx false := ⟨Group198.side15168,Group198.side15168_sound⟩
def t15169 : Card gx false := ⟨Group198.side15169,Group198.side15169_sound⟩
def t15170 : Card gx false := ⟨Group198.side15170,Group198.side15170_sound⟩
def t15171 : Card gx false := ⟨Group198.side15171,Group198.side15171_sound⟩
def t15172 : Card gx false := ⟨Group198.side15172,Group198.side15172_sound⟩
def t15173 : Card gx false := ⟨Group198.side15173,Group198.side15173_sound⟩
def t15174 : Card gx false := ⟨Group198.side15174,Group198.side15174_sound⟩
def t15175 : Card gx false := ⟨Group198.side15175,Group198.side15175_sound⟩
def t15176 : Card gx false := ⟨Group198.side15176,Group198.side15176_sound⟩
def t15177 : Card gx false := ⟨Group198.side15177,Group198.side15177_sound⟩
def t15178 : Card gx false := ⟨Group198.side15178,Group198.side15178_sound⟩
def t15179 : Card gx false := ⟨Group198.side15179,Group198.side15179_sound⟩
def t15180 : Card gx false := ⟨Group198.side15180,Group198.side15180_sound⟩
def t15181 : Card gx false := ⟨Group198.side15181,Group198.side15181_sound⟩
def t15182 : Card gx false := ⟨Group198.side15182,Group198.side15182_sound⟩
def t15183 : Card gx false := ⟨Group198.side15183,Group198.side15183_sound⟩
def t15184 : Card gx false := ⟨Group198.side15184,Group198.side15184_sound⟩
def t15185 : Card gx false := ⟨Group198.side15185,Group198.side15185_sound⟩
def t15186 : Card gx false := ⟨Group198.side15186,Group198.side15186_sound⟩
def t15187 : Card gx false := ⟨Group198.side15187,Group198.side15187_sound⟩
def t15188 : Card gx false := ⟨Group198.side15188,Group198.side15188_sound⟩
def t15189 : Card gy true := ⟨Group198.side15189,Group198.side15189_sound⟩
def t15190 : Card gy true := ⟨Group198.side15190,Group198.side15190_sound⟩
def t15191 : Card gx false := ⟨Group198.side15191,Group198.side15191_sound⟩
def t15192 : Card gx false := ⟨Group198.side15192,Group198.side15192_sound⟩
def t15193 : Card gx false := ⟨Group198.side15193,Group198.side15193_sound⟩
def t15194 : Card gx false := ⟨Group198.side15194,Group198.side15194_sound⟩
def t15195 : Card gx false := ⟨Group198.side15195,Group198.side15195_sound⟩
def t15196 : Card gx false := ⟨Group198.side15196,Group198.side15196_sound⟩
def t15197 : Card gy true := ⟨Group198.side15197,Group198.side15197_sound⟩
def t15198 : Card gy true := ⟨Group198.side15198,Group198.side15198_sound⟩
def t15199 : Card gy true := ⟨Group198.side15199,Group198.side15199_sound⟩
def t15200 : Card gy true := ⟨Group198.side15200,Group198.side15200_sound⟩
def t15201 : Card gx false := ⟨Group198.side15201,Group198.side15201_sound⟩
def t15202 : Card gx false := ⟨Group198.side15202,Group198.side15202_sound⟩
def t15203 : Card gx false := ⟨Group198.side15203,Group198.side15203_sound⟩
def t15204 : Card gx false := ⟨Group198.side15204,Group198.side15204_sound⟩
def t15205 : Card gx false := ⟨Group198.side15205,Group198.side15205_sound⟩
def t15206 : Card gy true := ⟨Group198.side15206,Group198.side15206_sound⟩
def t15207 : Card gy true := ⟨Group198.side15207,Group198.side15207_sound⟩
def t15208 : Card gy true := ⟨Group198.side15208,Group198.side15208_sound⟩
def t15209 : Card gy true := ⟨Group198.side15209,Group198.side15209_sound⟩
def t15210 : Card gy true := ⟨Group198.side15210,Group198.side15210_sound⟩
def t15211 : Card gy true := ⟨Group198.side15211,Group198.side15211_sound⟩
def t15212 : Card gx false := ⟨Group198.side15212,Group198.side15212_sound⟩
def t15213 : Card gx false := ⟨Group198.side15213,Group198.side15213_sound⟩
def t15214 : Card gx false := ⟨Group198.side15214,Group198.side15214_sound⟩
def t15215 : Card gx false := ⟨Group198.side15215,Group198.side15215_sound⟩
def t15216 : Card gx false := ⟨Group198.side15216,Group198.side15216_sound⟩
def t15217 : Card gx false := ⟨Group198.side15217,Group198.side15217_sound⟩
def t15218 : Card gx false := ⟨Group198.side15218,Group198.side15218_sound⟩
def t15219 : Card gx false := ⟨Group198.side15219,Group198.side15219_sound⟩
def t15220 : Card gx false := ⟨Group198.side15220,Group198.side15220_sound⟩
def t15221 : Card gx false := ⟨Group198.side15221,Group198.side15221_sound⟩
def t15222 : Card gx false := ⟨Group198.side15222,Group198.side15222_sound⟩
def t15223 : Card gx false := ⟨Group199.side15223,Group199.side15223_sound⟩
def t15224 : Card gx false := ⟨Group199.side15224,Group199.side15224_sound⟩
def t15225 : Card gx false := ⟨Group199.side15225,Group199.side15225_sound⟩
def t15226 : Card gy true := ⟨Group199.side15226,Group199.side15226_sound⟩
def t15227 : Card gy true := ⟨Group199.side15227,Group199.side15227_sound⟩
def t15228 : Card gy true := ⟨Group199.side15228,Group199.side15228_sound⟩
def t15229 : Card gy true := ⟨Group199.side15229,Group199.side15229_sound⟩
def t15230 : Card gy true := ⟨Group199.side15230,Group199.side15230_sound⟩
def t15231 : Card gy true := ⟨Group199.side15231,Group199.side15231_sound⟩
def t15232 : Card gx false := ⟨Group199.side15232,Group199.side15232_sound⟩
def t15233 : Card gy true := ⟨Group199.side15233,Group199.side15233_sound⟩
def t15234 : Card gy true := ⟨Group199.side15234,Group199.side15234_sound⟩
def t15235 : Card gy true := ⟨Group199.side15235,Group199.side15235_sound⟩
def t15236 : Card gy true := ⟨Group199.side15236,Group199.side15236_sound⟩
def t15237 : Card gy true := ⟨Group199.side15237,Group199.side15237_sound⟩
def t15238 : Card gy true := ⟨Group199.side15238,Group199.side15238_sound⟩
def t15239 : Card gx false := ⟨Group199.side15239,Group199.side15239_sound⟩
def t15240 : Card gx false := ⟨Group199.side15240,Group199.side15240_sound⟩
def t15241 : Card gx false := ⟨Group199.side15241,Group199.side15241_sound⟩
def t15242 : Card gy true := ⟨Group199.side15242,Group199.side15242_sound⟩
def t15243 : Card gy true := ⟨Group199.side15243,Group199.side15243_sound⟩
def t15244 : Card gx false := ⟨Group199.side15244,Group199.side15244_sound⟩
def t15245 : Card gx false := ⟨Group199.side15245,Group199.side15245_sound⟩
def t15246 : Card gx false := ⟨Group199.side15246,Group199.side15246_sound⟩
def t15247 : Card gx false := ⟨Group199.side15247,Group199.side15247_sound⟩
def t15248 : Card gx false := ⟨Group199.side15248,Group199.side15248_sound⟩
def t15249 : Card gx false := ⟨Group199.side15249,Group199.side15249_sound⟩
def t15250 : Card gx false := ⟨Group199.side15250,Group199.side15250_sound⟩
def t15251 : Card gx false := ⟨Group199.side15251,Group199.side15251_sound⟩
def t15252 : Card gx false := ⟨Group199.side15252,Group199.side15252_sound⟩
def t15253 : Card gx false := ⟨Group199.side15253,Group199.side15253_sound⟩
def t15254 : Card gx false := ⟨Group199.side15254,Group199.side15254_sound⟩
def t15255 : Card gx false := ⟨Group199.side15255,Group199.side15255_sound⟩
def t15256 : Card gx false := ⟨Group199.side15256,Group199.side15256_sound⟩
def t15257 : Card gx false := ⟨Group199.side15257,Group199.side15257_sound⟩
def t15258 : Card gx false := ⟨Group199.side15258,Group199.side15258_sound⟩
def t15259 : Card gx false := ⟨Group199.side15259,Group199.side15259_sound⟩
def t15260 : Card gx false := ⟨Group199.side15260,Group199.side15260_sound⟩
def t15261 : Card gx false := ⟨Group199.side15261,Group199.side15261_sound⟩
def t15262 : Card gx false := ⟨Group199.side15262,Group199.side15262_sound⟩
def t15263 : Card gx false := ⟨Group199.side15263,Group199.side15263_sound⟩
def t15264 : Card gx false := ⟨Group199.side15264,Group199.side15264_sound⟩
def t15265 : Card gx false := ⟨Group199.side15265,Group199.side15265_sound⟩
def t15266 : Card gx false := ⟨Group199.side15266,Group199.side15266_sound⟩
def t15267 : Card gx false := ⟨Group199.side15267,Group199.side15267_sound⟩
def t15268 : Card gx false := ⟨Group199.side15268,Group199.side15268_sound⟩
def t15269 : Card gx false := ⟨Group199.side15269,Group199.side15269_sound⟩
def t15270 : Card gx false := ⟨Group199.side15270,Group199.side15270_sound⟩
def t15271 : Card gx false := ⟨Group199.side15271,Group199.side15271_sound⟩
def t15272 : Card gx false := ⟨Group199.side15272,Group199.side15272_sound⟩
def t15273 : Card gx false := ⟨Group199.side15273,Group199.side15273_sound⟩
def t15274 : Card gx false := ⟨Group199.side15274,Group199.side15274_sound⟩
def t15275 : Card gx false := ⟨Group199.side15275,Group199.side15275_sound⟩
def t15276 : Card gx false := ⟨Group199.side15276,Group199.side15276_sound⟩
def t15277 : Card gx false := ⟨Group199.side15277,Group199.side15277_sound⟩
def t15278 : Card gx false := ⟨Group199.side15278,Group199.side15278_sound⟩
def t15279 : Card gx false := ⟨Group199.side15279,Group199.side15279_sound⟩
def t15280 : Card gx false := ⟨Group199.side15280,Group199.side15280_sound⟩
def t15281 : Card gx false := ⟨Group199.side15281,Group199.side15281_sound⟩
def t15282 : Card gx false := ⟨Group199.side15282,Group199.side15282_sound⟩
def t15283 : Card gx false := ⟨Group199.side15283,Group199.side15283_sound⟩
def t15284 : Card gx false := ⟨Group199.side15284,Group199.side15284_sound⟩
def t15285 : Card gx false := ⟨Group199.side15285,Group199.side15285_sound⟩
def t15286 : Card gx false := ⟨Group199.side15286,Group199.side15286_sound⟩
def t15287 : Card gx false := ⟨Group199.side15287,Group199.side15287_sound⟩
def t15288 : Card gx false := ⟨Group199.side15288,Group199.side15288_sound⟩
def t15289 : Card gx false := ⟨Group199.side15289,Group199.side15289_sound⟩
def t15290 : Card gx false := ⟨Group199.side15290,Group199.side15290_sound⟩
def t15291 : Card gx false := ⟨Group199.side15291,Group199.side15291_sound⟩
def t15292 : Card gx false := ⟨Group199.side15292,Group199.side15292_sound⟩
def t15293 : Card gx false := ⟨Group199.side15293,Group199.side15293_sound⟩
def t15294 : Card gx false := ⟨Group199.side15294,Group199.side15294_sound⟩
def t15295 : Card gx false := ⟨Group199.side15295,Group199.side15295_sound⟩
def t15296 : Card gx false := ⟨Group200.side15296,Group200.side15296_sound⟩
def t15297 : Card gx false := ⟨Group200.side15297,Group200.side15297_sound⟩
def t15298 : Card gx false := ⟨Group200.side15298,Group200.side15298_sound⟩
def t15299 : Card gx false := ⟨Group200.side15299,Group200.side15299_sound⟩
def t15300 : Card gx false := ⟨Group200.side15300,Group200.side15300_sound⟩
def t15301 : Card gx false := ⟨Group200.side15301,Group200.side15301_sound⟩
def t15302 : Card gx false := ⟨Group200.side15302,Group200.side15302_sound⟩
def t15303 : Card gx false := ⟨Group200.side15303,Group200.side15303_sound⟩
def t15304 : Card gx false := ⟨Group200.side15304,Group200.side15304_sound⟩
def t15305 : Card gx false := ⟨Group200.side15305,Group200.side15305_sound⟩
def t15306 : Card gx false := ⟨Group200.side15306,Group200.side15306_sound⟩
def t15307 : Card gx false := ⟨Group200.side15307,Group200.side15307_sound⟩
def t15308 : Card gx false := ⟨Group200.side15308,Group200.side15308_sound⟩
def t15309 : Card gx false := ⟨Group200.side15309,Group200.side15309_sound⟩
def t15310 : Card gx false := ⟨Group200.side15310,Group200.side15310_sound⟩
def t15311 : Card gx false := ⟨Group200.side15311,Group200.side15311_sound⟩
def t15312 : Card gx false := ⟨Group200.side15312,Group200.side15312_sound⟩
def t15313 : Card gx false := ⟨Group200.side15313,Group200.side15313_sound⟩
def t15314 : Card gx false := ⟨Group200.side15314,Group200.side15314_sound⟩
def t15315 : Card gx false := ⟨Group200.side15315,Group200.side15315_sound⟩
def t15316 : Card gx false := ⟨Group200.side15316,Group200.side15316_sound⟩
def t15317 : Card gx false := ⟨Group200.side15317,Group200.side15317_sound⟩
def t15318 : Card gx false := ⟨Group200.side15318,Group200.side15318_sound⟩
def t15319 : Card gx false := ⟨Group200.side15319,Group200.side15319_sound⟩
def t15320 : Card gx false := ⟨Group200.side15320,Group200.side15320_sound⟩
def t15321 : Card gx false := ⟨Group200.side15321,Group200.side15321_sound⟩
def t15322 : Card gx false := ⟨Group200.side15322,Group200.side15322_sound⟩
def t15323 : Card gx false := ⟨Group200.side15323,Group200.side15323_sound⟩
def t15324 : Card gx false := ⟨Group200.side15324,Group200.side15324_sound⟩
def t15325 : Card gx false := ⟨Group200.side15325,Group200.side15325_sound⟩
def t15326 : Card gx false := ⟨Group200.side15326,Group200.side15326_sound⟩
def t15327 : Card gx false := ⟨Group200.side15327,Group200.side15327_sound⟩
def t15328 : Card gx false := ⟨Group200.side15328,Group200.side15328_sound⟩
def t15329 : Card gx false := ⟨Group200.side15329,Group200.side15329_sound⟩
def t15330 : Card gx false := ⟨Group200.side15330,Group200.side15330_sound⟩
def t15331 : Card gx false := ⟨Group200.side15331,Group200.side15331_sound⟩
def t15332 : Card gx false := ⟨Group200.side15332,Group200.side15332_sound⟩
def t15333 : Card gx false := ⟨Group200.side15333,Group200.side15333_sound⟩
def t15334 : Card gx false := ⟨Group200.side15334,Group200.side15334_sound⟩
def t15335 : Card gx false := ⟨Group200.side15335,Group200.side15335_sound⟩
def t15336 : Card gx false := ⟨Group200.side15336,Group200.side15336_sound⟩
def t15337 : Card gx false := ⟨Group200.side15337,Group200.side15337_sound⟩
def t15338 : Card gx false := ⟨Group200.side15338,Group200.side15338_sound⟩
def t15339 : Card gx false := ⟨Group200.side15339,Group200.side15339_sound⟩
def t15340 : Card gx false := ⟨Group200.side15340,Group200.side15340_sound⟩
def t15341 : Card gx false := ⟨Group200.side15341,Group200.side15341_sound⟩
def t15342 : Card gy true := ⟨Group200.side15342,Group200.side15342_sound⟩
def t15343 : Card gx false := ⟨Group200.side15343,Group200.side15343_sound⟩
def t15344 : Card gx false := ⟨Group200.side15344,Group200.side15344_sound⟩
def t15345 : Card gx false := ⟨Group200.side15345,Group200.side15345_sound⟩
def t15346 : Card gx false := ⟨Group200.side15346,Group200.side15346_sound⟩
def t15347 : Card gx false := ⟨Group200.side15347,Group200.side15347_sound⟩
def t15348 : Card gx false := ⟨Group200.side15348,Group200.side15348_sound⟩
def t15349 : Card gx false := ⟨Group200.side15349,Group200.side15349_sound⟩
def t15350 : Card gx false := ⟨Group200.side15350,Group200.side15350_sound⟩
def t15351 : Card gx false := ⟨Group200.side15351,Group200.side15351_sound⟩
def t15352 : Card gx false := ⟨Group200.side15352,Group200.side15352_sound⟩
def t15353 : Card gx false := ⟨Group200.side15353,Group200.side15353_sound⟩
def t15354 : Card gx false := ⟨Group200.side15354,Group200.side15354_sound⟩
def t15355 : Card gx false := ⟨Group200.side15355,Group200.side15355_sound⟩
def t15356 : Card gx false := ⟨Group200.side15356,Group200.side15356_sound⟩
def t15357 : Card gx false := ⟨Group200.side15357,Group200.side15357_sound⟩
def t15358 : Card gx false := ⟨Group200.side15358,Group200.side15358_sound⟩
def t15359 : Card gx false := ⟨Group200.side15359,Group200.side15359_sound⟩
def t15360 : Card gx false := ⟨Group200.side15360,Group200.side15360_sound⟩
def t15361 : Card gx false := ⟨Group200.side15361,Group200.side15361_sound⟩
def t15362 : Card gx false := ⟨Group200.side15362,Group200.side15362_sound⟩
def t15363 : Card gx false := ⟨Group200.side15363,Group200.side15363_sound⟩
def t15364 : Card gx false := ⟨Group200.side15364,Group200.side15364_sound⟩
def t15365 : Card gx false := ⟨Group200.side15365,Group200.side15365_sound⟩
def t15366 : Card gx false := ⟨Group200.side15366,Group200.side15366_sound⟩
def t15367 : Card gx false := ⟨Group200.side15367,Group200.side15367_sound⟩
def t15368 : Card gy true := ⟨Group200.side15368,Group200.side15368_sound⟩
def t15369 : Card gy true := ⟨Group200.side15369,Group200.side15369_sound⟩
def t15370 : Card gy true := ⟨Group200.side15370,Group200.side15370_sound⟩
def t15371 : Card gx false := ⟨Group200.side15371,Group200.side15371_sound⟩
def t15372 : Card gx false := ⟨Group200.side15372,Group200.side15372_sound⟩
def t15373 : Card gy true := ⟨Group200.side15373,Group200.side15373_sound⟩
def t15374 : Card gx false := ⟨Group200.side15374,Group200.side15374_sound⟩
def t15375 : Card gx false := ⟨Group200.side15375,Group200.side15375_sound⟩
def t15376 : Card gx false := ⟨Group200.side15376,Group200.side15376_sound⟩
def t15377 : Card gy true := ⟨Group200.side15377,Group200.side15377_sound⟩
def t15378 : Card gy true := ⟨Group200.side15378,Group200.side15378_sound⟩
def t15379 : Card gx false := ⟨Group200.side15379,Group200.side15379_sound⟩
def t15380 : Card gx false := ⟨Group200.side15380,Group200.side15380_sound⟩
def t15381 : Card gx false := ⟨Group200.side15381,Group200.side15381_sound⟩
def t15382 : Card gx false := ⟨Group200.side15382,Group200.side15382_sound⟩
def t15383 : Card gx false := ⟨Group200.side15383,Group200.side15383_sound⟩
def t15384 : Card gx false := ⟨Group200.side15384,Group200.side15384_sound⟩
def t15385 : Card gx false := ⟨Group200.side15385,Group200.side15385_sound⟩
def t15386 : Card gx false := ⟨Group200.side15386,Group200.side15386_sound⟩
def t15387 : Card gx false := ⟨Group200.side15387,Group200.side15387_sound⟩
def t15388 : Card gx false := ⟨Group200.side15388,Group200.side15388_sound⟩
def t15389 : Card gx false := ⟨Group200.side15389,Group200.side15389_sound⟩
def t15390 : Card gx false := ⟨Group200.side15390,Group200.side15390_sound⟩
def t15391 : Card gx false := ⟨Group200.side15391,Group200.side15391_sound⟩
def t15392 : Card gx false := ⟨Group200.side15392,Group200.side15392_sound⟩
def t15393 : Card gx false := ⟨Group200.side15393,Group200.side15393_sound⟩
def t15394 : Card gx false := ⟨Group200.side15394,Group200.side15394_sound⟩
def t15395 : Card gx false := ⟨Group200.side15395,Group200.side15395_sound⟩
def t15396 : Card gx false := ⟨Group200.side15396,Group200.side15396_sound⟩
def t15397 : Card gx false := ⟨Group200.side15397,Group200.side15397_sound⟩
def t15398 : Card gx false := ⟨Group200.side15398,Group200.side15398_sound⟩
def t15399 : Card gx false := ⟨Group200.side15399,Group200.side15399_sound⟩
def t15400 : Card gx false := ⟨Group200.side15400,Group200.side15400_sound⟩
def t15401 : Card gy true := ⟨Group200.side15401,Group200.side15401_sound⟩
def t15402 : Card gy true := ⟨Group200.side15402,Group200.side15402_sound⟩
def t15403 : Card gy true := ⟨Group201.side15403,Group201.side15403_sound⟩
def t15404 : Card gy true := ⟨Group201.side15404,Group201.side15404_sound⟩
def t15405 : Card gy true := ⟨Group201.side15405,Group201.side15405_sound⟩
def t15406 : Card gx false := ⟨Group201.side15406,Group201.side15406_sound⟩
def t15407 : Card gx false := ⟨Group201.side15407,Group201.side15407_sound⟩
def t15408 : Card gy true := ⟨Group201.side15408,Group201.side15408_sound⟩
def t15409 : Card gy true := ⟨Group201.side15409,Group201.side15409_sound⟩
def t15410 : Card gy true := ⟨Group201.side15410,Group201.side15410_sound⟩
def t15411 : Card gy true := ⟨Group201.side15411,Group201.side15411_sound⟩
def t15412 : Card gx false := ⟨Group201.side15412,Group201.side15412_sound⟩
def t15413 : Card gx false := ⟨Group201.side15413,Group201.side15413_sound⟩
def t15414 : Card gy true := ⟨Group201.side15414,Group201.side15414_sound⟩
def t15415 : Card gy true := ⟨Group201.side15415,Group201.side15415_sound⟩
def t15416 : Card gx false := ⟨Group201.side15416,Group201.side15416_sound⟩
def t15417 : Card gx false := ⟨Group201.side15417,Group201.side15417_sound⟩
def t15418 : Card gy true := ⟨Group201.side15418,Group201.side15418_sound⟩
def t15419 : Card gy true := ⟨Group201.side15419,Group201.side15419_sound⟩
def t15420 : Card gx false := ⟨Group201.side15420,Group201.side15420_sound⟩
def t15421 : Card gx false := ⟨Group201.side15421,Group201.side15421_sound⟩
def t15422 : Card gx false := ⟨Group201.side15422,Group201.side15422_sound⟩
def t15423 : Card gx false := ⟨Group201.side15423,Group201.side15423_sound⟩
def t15424 : Card gx false := ⟨Group201.side15424,Group201.side15424_sound⟩
def t15425 : Card gy true := ⟨Group201.side15425,Group201.side15425_sound⟩
def t15426 : Card gy true := ⟨Group201.side15426,Group201.side15426_sound⟩
def t15427 : Card gy true := ⟨Group201.side15427,Group201.side15427_sound⟩
def t15428 : Card gy true := ⟨Group201.side15428,Group201.side15428_sound⟩
def t15429 : Card gx false := ⟨Group201.side15429,Group201.side15429_sound⟩
def t15430 : Card gy true := ⟨Group201.side15430,Group201.side15430_sound⟩
def t15431 : Card gy true := ⟨Group201.side15431,Group201.side15431_sound⟩
def t15432 : Card gy true := ⟨Group201.side15432,Group201.side15432_sound⟩
def t15433 : Card gy true := ⟨Group201.side15433,Group201.side15433_sound⟩
def t15434 : Card gx false := ⟨Group201.side15434,Group201.side15434_sound⟩
def t15435 : Card gx false := ⟨Group201.side15435,Group201.side15435_sound⟩
def t15436 : Card gx false := ⟨Group201.side15436,Group201.side15436_sound⟩
def t15437 : Card gy true := ⟨Group201.side15437,Group201.side15437_sound⟩
def t15438 : Card gy true := ⟨Group201.side15438,Group201.side15438_sound⟩
def t15439 : Card gy true := ⟨Group201.side15439,Group201.side15439_sound⟩
def t15440 : Card gy true := ⟨Group201.side15440,Group201.side15440_sound⟩
def t15441 : Card gy true := ⟨Group201.side15441,Group201.side15441_sound⟩
def t15442 : Card gy true := ⟨Group201.side15442,Group201.side15442_sound⟩
def t15443 : Card gy true := ⟨Group201.side15443,Group201.side15443_sound⟩
def t15444 : Card gy true := ⟨Group201.side15444,Group201.side15444_sound⟩
def t15445 : Card gx false := ⟨Group201.side15445,Group201.side15445_sound⟩
def t15446 : Card gx false := ⟨Group201.side15446,Group201.side15446_sound⟩
def t15447 : Card gx false := ⟨Group201.side15447,Group201.side15447_sound⟩
def t15448 : Card gx false := ⟨Group201.side15448,Group201.side15448_sound⟩
def t15449 : Card gx false := ⟨Group201.side15449,Group201.side15449_sound⟩
def t15450 : Card gx false := ⟨Group201.side15450,Group201.side15450_sound⟩
def t15451 : Card gy true := ⟨Group201.side15451,Group201.side15451_sound⟩
def t15452 : Card gy true := ⟨Group201.side15452,Group201.side15452_sound⟩
def t15453 : Card gx false := ⟨Group201.side15453,Group201.side15453_sound⟩
def t15454 : Card gx false := ⟨Group201.side15454,Group201.side15454_sound⟩
def t15455 : Card gx false := ⟨Group201.side15455,Group201.side15455_sound⟩
def t15456 : Card gx false := ⟨Group201.side15456,Group201.side15456_sound⟩
def t15457 : Card gx false := ⟨Group201.side15457,Group201.side15457_sound⟩
def t15458 : Card gx false := ⟨Group201.side15458,Group201.side15458_sound⟩
def t15459 : Card gx false := ⟨Group201.side15459,Group201.side15459_sound⟩
def t15460 : Card gy true := ⟨Group201.side15460,Group201.side15460_sound⟩
def t15461 : Card gy true := ⟨Group201.side15461,Group201.side15461_sound⟩
def t15462 : Card gx false := ⟨Group201.side15462,Group201.side15462_sound⟩
def t15463 : Card gx false := ⟨Group201.side15463,Group201.side15463_sound⟩
def t15464 : Card gx false := ⟨Group201.side15464,Group201.side15464_sound⟩
def t15465 : Card gx false := ⟨Group202.side15465,Group202.side15465_sound⟩
def t15466 : Card gx false := ⟨Group202.side15466,Group202.side15466_sound⟩
def t15467 : Card gy true := ⟨Group202.side15467,Group202.side15467_sound⟩
def t15468 : Card gy true := ⟨Group202.side15468,Group202.side15468_sound⟩
def t15469 : Card gx false := ⟨Group202.side15469,Group202.side15469_sound⟩
def t15470 : Card gx false := ⟨Group202.side15470,Group202.side15470_sound⟩
def t15471 : Card gx false := ⟨Group202.side15471,Group202.side15471_sound⟩
def t15472 : Card gx false := ⟨Group202.side15472,Group202.side15472_sound⟩
def t15473 : Card gx false := ⟨Group202.side15473,Group202.side15473_sound⟩
def t15474 : Card gx false := ⟨Group202.side15474,Group202.side15474_sound⟩
def t15475 : Card gx false := ⟨Group202.side15475,Group202.side15475_sound⟩
def t15476 : Card gx false := ⟨Group202.side15476,Group202.side15476_sound⟩
def t15477 : Card gx false := ⟨Group202.side15477,Group202.side15477_sound⟩
def t15478 : Card gx false := ⟨Group202.side15478,Group202.side15478_sound⟩
def t15479 : Card gx false := ⟨Group202.side15479,Group202.side15479_sound⟩
def t15480 : Card gx false := ⟨Group202.side15480,Group202.side15480_sound⟩
def t15481 : Card gx false := ⟨Group202.side15481,Group202.side15481_sound⟩
def t15482 : Card gx false := ⟨Group202.side15482,Group202.side15482_sound⟩
def t15483 : Card gx false := ⟨Group202.side15483,Group202.side15483_sound⟩
def t15484 : Card gx false := ⟨Group202.side15484,Group202.side15484_sound⟩
def t15485 : Card gx false := ⟨Group202.side15485,Group202.side15485_sound⟩
def t15486 : Card gx false := ⟨Group202.side15486,Group202.side15486_sound⟩
def t15487 : Card gx false := ⟨Group202.side15487,Group202.side15487_sound⟩
def t15488 : Card gx false := ⟨Group202.side15488,Group202.side15488_sound⟩
def t15489 : Card gx false := ⟨Group202.side15489,Group202.side15489_sound⟩
def t15490 : Card gx false := ⟨Group202.side15490,Group202.side15490_sound⟩
def t15491 : Card gx false := ⟨Group202.side15491,Group202.side15491_sound⟩
def t15492 : Card gx false := ⟨Group202.side15492,Group202.side15492_sound⟩
def t15493 : Card gx false := ⟨Group202.side15493,Group202.side15493_sound⟩
def t15494 : Card gx false := ⟨Group202.side15494,Group202.side15494_sound⟩
def t15495 : Card gx false := ⟨Group202.side15495,Group202.side15495_sound⟩
def t15496 : Card gx false := ⟨Group202.side15496,Group202.side15496_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t14660 t14661)
(.stop 63 t14660 t14662))
(.right false 171500000000000000000000000
(.stop 63 t14663 t14661)
(.left false 375000000000000000000000000
(.stop 63 t14664 t14662)
(.stop 95 t14665 t14662))))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.stop 95 t14660 t14666)
(.left false 125000000000000000000000000
(.stop 63 t14667 t14668)
(.stop 63 t14669 t14668)))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14664 t14671)
(.stop 95 t14664 t14670))
(.right true 105000000000000000000000000
(.stop 63 t14665 t14671)
(.stop 95 t14665 t14670)))
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14664 t14673)
(.stop 95 t14664 t14672))
(.right true 105000000000000000000000000
(.stop 63 t14665 t14673)
(.left true 105000000000000000000000000
(.stop 95 t14675 t14672)
(.stop 95 t14674 t14672)))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t14676 t14661)
(.right false 257250000000000000000000000
(.stop 95 t14676 t14677)
(.left true 105000000000000000000000000
(.stop 63 t14680 t14679)
(.stop 95 t14678 t14679))))
(.right false 171500000000000000000000000
(.stop 63 t14681 t14661)
(.right false 257250000000000000000000000
(.stop 95 t14681 t14677)
(.left true 105000000000000000000000000
(.stop 63 t14683 t14679)
(.stop 95 t14682 t14679)))))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14676 t14671)
(.left true 105000000000000000000000000
(.stop 95 t14680 t14670)
(.right false 428750000000000000000000000
(.stop 95 t14678 t14684)
(.stop 95 t14678 t14685))))
(.right true 105000000000000000000000000
(.stop 95 t14676 t14673)
(.left true 105000000000000000000000000
(.stop 95 t14680 t14672)
(.left false 625000000000000000000000000
(.stop 95 t14686 t14672)
(.stop 95 t14687 t14672)))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14681 t14671)
(.left true 105000000000000000000000000
(.stop 95 t14683 t14670)
(.right false 428750000000000000000000000
(.stop 95 t14682 t14684)
(.stop 95 t14682 t14685))))
(.right true 105000000000000000000000000
(.stop 95 t14681 t14673)
(.left true 105000000000000000000000000
(.stop 95 t14683 t14672)
(.stop 95 t14682 t14672)))))))

theorem tree11_ok : Route.test 92 359 61500805362243 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t14660 t14688)
(.stop 95 t14660 t14689))
(.right false 257250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t14667 t14690)
(.stop 95 t14669 t14690))
(.left false 125000000000000000000000000
(.stop 95 t14667 t14691)
(.stop 127 t14669 t14691))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t14664 t14688)
(.stop 95 t14664 t14689))
(.right false 85750000000000000000000000
(.stop 95 t14665 t14688)
(.stop 95 t14665 t14689)))
(.right false 257250000000000000000000000
(.left false 375000000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t14664 t14692)
(.stop 95 t14664 t14693))
(.left true 105000000000000000000000000
(.stop 95 t14675 t14690)
(.stop 127 t14674 t14690)))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t14697 t14691)
(.right true 163750000000000000000000000
(.stop 63 t14694 t14695)
(.stop 95 t14694 t14696)))
(.left true 105000000000000000000000000
(.stop 127 t14675 t14691)
(.right true 163750000000000000000000000
(.stop 63 t14674 t14695)
(.stop 95 t14674 t14696)))))))
(.right false 514500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14667 t14698)
(.stop 95 t14667 t14699))
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14700 t14698)
(.stop 95 t14701 t14698))
(.left false 187500000000000000000000000
(.stop 95 t14700 t14699)
(.stop 127 t14701 t14699))))
(.left false 375000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t14697 t14698)
(.left false 312500000000000000000000000
(.stop 95 t14702 t14698)
(.stop 127 t14703 t14698)))
(.left true 105000000000000000000000000
(.stop 159 t14697 t14699)
(.left false 312500000000000000000000000
(.stop 127 t14702 t14699)
(.stop 127 t14703 t14699))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t14675 t14698)
(.right true 163750000000000000000000000
(.stop 95 t14674 t14704)
(.stop 127 t14674 t14705)))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t14709 t14699)
(.stop 127 t14708 t14699))
(.right true 163750000000000000000000000
(.stop 95 t14674 t14706)
(.stop 159 t14674 t14707))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t14667 t14710)
(.stop 95 t14667 t14711))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t14700 t14710)
(.stop 95 t14700 t14711))
(.left true 105000000000000000000000000
(.stop 159 t14714 t14713)
(.stop 191 t14712 t14713))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t14716 t14710)
(.stop 127 t14715 t14710))
(.left true 61250000000000000000000000
(.stop 95 t14716 t14711)
(.stop 127 t14715 t14711)))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14702 t14710)
(.stop 127 t14702 t14711))
(.right false 600250000000000000000000000
(.stop 127 t14703 t14710)
(.stop 127 t14703 t14711))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14709 t14713)
(.right false 600250000000000000000000000
(.stop 127 t14708 t14710)
(.stop 127 t14708 t14711)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14674 t14717)
(.left true 131250000000000000000000000
(.stop 127 t14720 t14719)
(.stop 127 t14718 t14719)))
(.left true 131250000000000000000000000
(.stop 159 t14720 t14711)
(.stop 159 t14718 t14711))))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14676 t14688)
(.left false 625000000000000000000000000
(.stop 95 t14721 t14689)
(.stop 127 t14722 t14689)))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t14723 t14690)
(.stop 95 t14724 t14690))
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t14686 t14692)
(.stop 95 t14686 t14693))
(.right false 214375000000000000000000000
(.stop 95 t14687 t14692)
(.stop 95 t14687 t14693))))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t14723 t14691)
(.stop 127 t14724 t14691))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14686 t14695)
(.stop 127 t14686 t14696))
(.right true 163750000000000000000000000
(.stop 95 t14687 t14695)
(.stop 127 t14687 t14696))))))
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14681 t14688)
(.left true 105000000000000000000000000
(.stop 95 t14683 t14689)
(.left false 875000000000000000000000000
(.stop 95 t14725 t14689)
(.stop 95 t14726 t14689))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t14683 t14692)
(.stop 127 t14683 t14693))
(.right false 214375000000000000000000000
(.stop 127 t14682 t14692)
(.left false 875000000000000000000000000
(.stop 95 t14725 t14693)
(.stop 95 t14726 t14693))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t14729 t14691)
(.left false 875000000000000000000000000
(.stop 127 t14727 t14691)
(.stop 127 t14728 t14691)))
(.right true 163750000000000000000000000
(.stop 95 t14682 t14695)
(.left false 875000000000000000000000000
(.stop 127 t14725 t14696)
(.stop 127 t14726 t14696)))))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14734 t14698)
(.left false 625000000000000000000000000
(.stop 127 t14732 t14698)
(.stop 127 t14733 t14698)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14686 t14704)
(.stop 127 t14686 t14705))
(.right true 163750000000000000000000000
(.stop 95 t14687 t14704)
(.right true 193437500000000000000000000
(.stop 95 t14687 t14730)
(.stop 127 t14687 t14731)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14734 t14699)
(.left false 625000000000000000000000000
(.stop 127 t14732 t14699)
(.stop 127 t14733 t14699)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14686 t14706)
(.left true 131250000000000000000000000
(.stop 127 t14736 t14707)
(.stop 159 t14735 t14707)))
(.right true 163750000000000000000000000
(.stop 95 t14687 t14706)
(.left true 131250000000000000000000000
(.stop 127 t14738 t14707)
(.stop 159 t14737 t14707))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14729 t14698)
(.left false 875000000000000000000000000
(.stop 127 t14727 t14698)
(.stop 127 t14728 t14698)))
(.right true 163750000000000000000000000
(.stop 95 t14682 t14704)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t14725 t14730)
(.stop 127 t14725 t14731))
(.right true 193437500000000000000000000
(.stop 95 t14726 t14730)
(.stop 127 t14726 t14731)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14729 t14699)
(.stop 191 t14743 t14699))
(.right true 163750000000000000000000000
(.stop 95 t14682 t14706)
(.left false 875000000000000000000000000
(.left true 131250000000000000000000000
(.stop 127 t14740 t14707)
(.stop 159 t14739 t14707))
(.left true 131250000000000000000000000
(.stop 127 t14742 t14707)
(.stop 159 t14741 t14707)))))))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14734 t14710)
(.stop 127 t14734 t14711))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14732 t14710)
(.stop 127 t14732 t14711))
(.right false 600250000000000000000000000
(.stop 127 t14733 t14710)
(.stop 127 t14733 t14711))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14686 t14717)
(.left true 131250000000000000000000000
(.stop 127 t14736 t14719)
(.stop 127 t14735 t14719)))
(.left true 131250000000000000000000000
(.stop 159 t14736 t14711)
(.stop 159 t14735 t14711)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14687 t14717)
(.left true 131250000000000000000000000
(.stop 127 t14738 t14719)
(.stop 159 t14737 t14719)))
(.left true 131250000000000000000000000
(.stop 159 t14738 t14711)
(.stop 159 t14737 t14711)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14729 t14710)
(.stop 127 t14729 t14711))
(.right false 600250000000000000000000000
(.stop 191 t14743 t14710)
(.stop 159 t14743 t14711)))
(.right false 600250000000000000000000000
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 159 t14740 t14710)
(.stop 159 t14742 t14710))
(.right true 163750000000000000000000000
(.stop 95 t14744 t14717)
(.left false 875000000000000000000000000
(.stop 159 t14739 t14719)
(.stop 159 t14741 t14719))))
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 159 t14740 t14711)
(.stop 159 t14742 t14711))
(.right true 163750000000000000000000000
(.stop 95 t14744 t14745)
(.left false 875000000000000000000000000
(.stop 127 t14739 t14746)
(.stop 127 t14741 t14746))))))))))

theorem tree10_ok : Route.test 92 359 61500805362243 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14747 t14661)
(.stop 63 t14748 t14661))
(.left true 215937500000000000000000000
(.stop 63 t14747 t14662)
(.left true 310859375000000000000000000
(.stop 63 t14749 t14662)
(.stop 63 t14750 t14662))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14751 t14661)
(.stop 127 t14752 t14661))
(.left true 215937500000000000000000000
(.stop 95 t14751 t14662)
(.left true 310859375000000000000000000
(.stop 95 t14753 t14662)
(.stop 95 t14754 t14662)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14747 t14666)
(.left true 310859375000000000000000000
(.stop 63 t14749 t14666)
(.stop 63 t14750 t14666)))
(.left true 215937500000000000000000000
(.stop 95 t14747 t14668)
(.left true 310859375000000000000000000
(.stop 95 t14749 t14668)
(.stop 95 t14750 t14668))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14751 t14671)
(.stop 95 t14751 t14670))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14755 t14666)
(.stop 95 t14756 t14666))
(.left false 187500000000000000000000000
(.stop 63 t14757 t14666)
(.stop 95 t14758 t14666))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14751 t14673)
(.stop 95 t14751 t14672))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14755 t14668)
(.stop 95 t14756 t14668))
(.left false 187500000000000000000000000
(.stop 95 t14757 t14668)
(.right true 105000000000000000000000000
(.stop 63 t14758 t14673)
(.stop 95 t14758 t14672))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t14759 t14760)
(.stop 47 t14761 t14760))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t14762 t14661)
(.stop 63 t14762 t14662))
(.stop 63 t14763 t14760)))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t14759 t14666)
(.stop 47 t14761 t14666))
(.left true 614609375000000000000000000
(.stop 63 t14759 t14668)
(.stop 63 t14761 t14668)))
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t14764 t14666)
(.stop 63 t14765 t14666))
(.left false 187500000000000000000000000
(.stop 63 t14764 t14668)
(.left true 524433593750000000000000000
(.stop 63 t14766 t14668)
(.stop 63 t14767 t14668))))
(.right false 514500000000000000000000000
(.stop 95 t14763 t14666)
(.left false 187500000000000000000000000
(.stop 63 t14768 t14668)
(.stop 63 t14769 t14668))))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t14770 t14760)
(.left true 1070234375000000000000000000
(.stop 47 t14771 t14760)
(.stop 31 t14772 t14760)))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 63 t14773 t14774)
(.stop 47 t14775 t14774))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t14771 t14666)
(.stop 47 t14771 t14668))
(.stop 47 t14772 t14774))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14776 t14661)
(.left true 310859375000000000000000000
(.stop 63 t14777 t14661)
(.stop 63 t14778 t14661)))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14776 t14677)
(.stop 95 t14776 t14679))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14777 t14677)
(.stop 95 t14777 t14679))
(.left false 312500000000000000000000000
(.stop 95 t14779 t14662)
(.right false 257250000000000000000000000
(.stop 63 t14780 t14677)
(.stop 95 t14780 t14679))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14781 t14661)
(.left true 310859375000000000000000000
(.stop 95 t14782 t14661)
(.left false 437500000000000000000000000
(.stop 63 t14783 t14661)
(.stop 95 t14784 t14661))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14781 t14677)
(.stop 95 t14781 t14679))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14782 t14677)
(.left false 437500000000000000000000000
(.stop 95 t14783 t14677)
(.stop 95 t14784 t14677)))
(.left true 310859375000000000000000000
(.stop 95 t14782 t14679)
(.left false 437500000000000000000000000
(.stop 95 t14783 t14679)
(.stop 127 t14784 t14679)))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14776 t14671)
(.stop 95 t14776 t14670))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t14785 t14666)
(.right true 105000000000000000000000000
(.stop 95 t14786 t14671)
(.stop 95 t14786 t14670)))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14779 t14671)
(.stop 95 t14779 t14670))
(.right true 105000000000000000000000000
(.stop 95 t14780 t14671)
(.right false 428750000000000000000000000
(.stop 95 t14780 t14684)
(.stop 95 t14780 t14685))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14776 t14673)
(.stop 95 t14776 t14672))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t14785 t14668)
(.right true 105000000000000000000000000
(.stop 95 t14786 t14673)
(.stop 95 t14786 t14672)))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14779 t14673)
(.stop 127 t14779 t14672))
(.right true 105000000000000000000000000
(.stop 95 t14780 t14673)
(.left true 372558593750000000000000000
(.stop 95 t14787 t14672)
(.stop 95 t14788 t14672)))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14781 t14671)
(.stop 95 t14781 t14670))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14782 t14671)
(.right false 428750000000000000000000000
(.stop 95 t14782 t14684)
(.stop 95 t14782 t14685)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14783 t14671)
(.stop 127 t14784 t14671))
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14783 t14684)
(.stop 95 t14783 t14685))
(.right false 428750000000000000000000000
(.stop 95 t14784 t14684)
(.stop 127 t14784 t14685))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14781 t14673)
(.stop 95 t14781 t14672))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14782 t14673)
(.left false 437500000000000000000000000
(.stop 95 t14789 t14672)
(.stop 95 t14790 t14672)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14783 t14673)
(.stop 127 t14784 t14673))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t14791 t14672)
(.stop 95 t14792 t14672))
(.left true 372558593750000000000000000
(.stop 95 t14793 t14672)
(.stop 127 t14794 t14672)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t14795 t14661)
(.left false 312500000000000000000000000
(.stop 63 t14796 t14662)
(.stop 95 t14797 t14662)))
(.right false 171500000000000000000000000
(.stop 63 t14798 t14661)
(.left false 312500000000000000000000000
(.stop 47 t14799 t14662)
(.stop 63 t14800 t14662))))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14801 t14661)
(.stop 95 t14802 t14661))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14801 t14677)
(.stop 95 t14801 t14679))
(.right false 257250000000000000000000000
(.stop 127 t14802 t14677)
(.left true 524433593750000000000000000
(.stop 95 t14803 t14679)
(.stop 95 t14804 t14679)))))
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14805 t14661)
(.stop 63 t14806 t14661))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14807 t14662)
(.stop 63 t14808 t14662))
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14809 t14677)
(.stop 95 t14809 t14679))
(.stop 63 t14810 t14662))))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14811 t14666)
(.stop 63 t14812 t14666))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14813 t14814)
(.stop 95 t14813 t14815))
(.stop 95 t14816 t14666)))
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14811 t14668)
(.stop 95 t14812 t14668))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14813 t14673)
(.stop 95 t14813 t14672))
(.right true 105000000000000000000000000
(.stop 63 t14816 t14673)
(.stop 127 t14816 t14672)))))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t14799 t14666)
(.left true 714277343750000000000000000
(.stop 63 t14817 t14666)
(.stop 63 t14818 t14666)))
(.left false 312500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14819 t14668)
(.stop 63 t14820 t14668))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t14817 t14821)
(.stop 95 t14817 t14822))
(.stop 63 t14818 t14668)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14823 t14671)
(.stop 127 t14823 t14670))
(.right false 428750000000000000000000000
(.stop 95 t14824 t14814)
(.stop 127 t14824 t14815)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14803 t14671)
(.stop 127 t14804 t14671))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14803 t14684)
(.stop 95 t14803 t14685))
(.right false 428750000000000000000000000
(.stop 95 t14804 t14684)
(.stop 127 t14804 t14685)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14807 t14814)
(.stop 95 t14807 t14815))
(.stop 95 t14808 t14666))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14809 t14671)
(.right false 428750000000000000000000000
(.stop 95 t14809 t14684)
(.stop 95 t14809 t14685)))
(.right false 428750000000000000000000000
(.stop 95 t14810 t14814)
(.stop 95 t14810 t14815)))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14823 t14673)
(.stop 95 t14824 t14673))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t14823 t14825)
(.stop 95 t14823 t14826))
(.right false 600250000000000000000000000
(.stop 95 t14824 t14825)
(.stop 159 t14824 t14826))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14803 t14673)
(.right true 61250000000000000000000000
(.stop 63 t14804 t14832)
(.stop 95 t14804 t14831)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14803 t14825)
(.stop 127 t14803 t14826))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14827 t14825)
(.stop 127 t14828 t14825))
(.left true 568334960937500000000000000
(.stop 127 t14827 t14826)
(.left false 468750000000000000000000000
(.stop 95 t14829 t14826)
(.stop 127 t14830 t14826)))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14807 t14673)
(.right false 600250000000000000000000000
(.stop 95 t14807 t14825)
(.stop 127 t14807 t14826)))
(.right false 600250000000000000000000000
(.stop 95 t14808 t14821)
(.stop 127 t14808 t14822)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t14809 t14673)
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14833 t14825)
(.stop 95 t14834 t14825))
(.left true 663256835937500000000000000
(.left false 468750000000000000000000000
(.stop 95 t14835 t14826)
(.stop 127 t14836 t14826))
(.left false 468750000000000000000000000
(.stop 95 t14837 t14826)
(.stop 127 t14838 t14826)))))
(.right true 105000000000000000000000000
(.stop 95 t14810 t14673)
(.right false 600250000000000000000000000
(.stop 95 t14810 t14825)
(.left true 767670898437500000000000000
(.stop 127 t14839 t14826)
(.stop 95 t14840 t14826))))))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 63 t14841 t14760)
(.stop 47 t14842 t14760))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t14843 t14666)
(.stop 47 t14844 t14666))
(.left false 312500000000000000000000000
(.stop 47 t14843 t14668)
(.stop 63 t14844 t14668)))
(.stop 47 t14842 t14774)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14845 t14760)
(.right false 171500000000000000000000000
(.stop 47 t14846 t14661)
(.stop 63 t14846 t14662)))
(.stop 47 t14847 t14760))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14845 t14666)
(.left true 942089843750000000000000000
(.stop 63 t14848 t14666)
(.stop 47 t14849 t14666)))
(.left false 437500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t14850 t14668)
(.stop 47 t14851 t14668))
(.left true 942089843750000000000000000
(.stop 95 t14848 t14668)
(.stop 47 t14849 t14668))))
(.right false 514500000000000000000000000
(.stop 47 t14847 t14666)
(.stop 47 t14847 t14668))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t14852 t14760)
(.stop 31 t14853 t14760))
(.left false 125000000000000000000000000
(.stop 31 t14852 t14774)
(.stop 31 t14853 t14774)))
(.stop 31 t14854 t14855))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t14856 t14760)
(.stop 47 t14856 t14774))
(.right false 343000000000000000000000000
(.stop 47 t14857 t14760)
(.left true 1677734375000000000000000000
(.stop 31 t14858 t14774)
(.stop 23 t14859 t14774))))
(.left false 375000000000000000000000000
(.stop 23 t14860 t14855)
(.stop 23 t14861 t14855))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t14862 t14855)
(.stop 15 t14863 t14855))
(.left true 3860937500000000000000000000
(.stop 23 t14864 t14855)
(.stop 23 t14865 t14855)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14866 t14661)
(.left true 310859375000000000000000000
(.stop 95 t14867 t14661)
(.right false 85750000000000000000000000
(.stop 95 t14868 t14869)
(.stop 95 t14868 t14870))))
(.left true 215937500000000000000000000
(.stop 63 t14871 t14661)
(.left true 310859375000000000000000000
(.stop 95 t14872 t14661)
(.right false 85750000000000000000000000
(.stop 95 t14873 t14869)
(.stop 95 t14873 t14870)))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14866 t14677)
(.stop 95 t14866 t14679))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14867 t14677)
(.right true 105000000000000000000000000
(.stop 95 t14868 t14875)
(.stop 127 t14868 t14874)))
(.left true 310859375000000000000000000
(.stop 95 t14867 t14679)
(.right true 105000000000000000000000000
(.stop 127 t14868 t14879)
(.left false 562500000000000000000000000
(.stop 95 t14876 t14877)
(.stop 95 t14878 t14877))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14871 t14677)
(.left true 310859375000000000000000000
(.stop 95 t14872 t14677)
(.right true 105000000000000000000000000
(.stop 95 t14873 t14875)
(.stop 127 t14873 t14874))))
(.left true 215937500000000000000000000
(.stop 95 t14871 t14679)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14872 t14879)
(.stop 127 t14873 t14879))
(.left true 310859375000000000000000000
(.stop 95 t14872 t14877)
(.left false 687500000000000000000000000
(.stop 95 t14880 t14877)
(.stop 127 t14881 t14877))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14866 t14671)
(.stop 95 t14866 t14670))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14867 t14671)
(.right true 61250000000000000000000000
(.stop 95 t14868 t14883)
(.left false 562500000000000000000000000
(.stop 95 t14876 t14882)
(.stop 127 t14878 t14882))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14867 t14684)
(.stop 95 t14867 t14685))
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t14876 t14684)
(.stop 127 t14878 t14684))
(.left false 562500000000000000000000000
(.stop 127 t14876 t14685)
(.stop 127 t14878 t14685))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14871 t14671)
(.stop 95 t14871 t14670))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14872 t14671)
(.right true 61250000000000000000000000
(.stop 95 t14873 t14883)
(.right false 428750000000000000000000000
(.stop 127 t14873 t14886)
(.stop 127 t14873 t14887))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14872 t14684)
(.stop 95 t14872 t14685))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t14884 t14684)
(.stop 127 t14885 t14684))
(.left true 372558593750000000000000000
(.stop 95 t14884 t14685)
(.stop 127 t14885 t14685)))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14866 t14673)
(.stop 95 t14866 t14672))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14867 t14673)
(.right true 61250000000000000000000000
(.stop 95 t14868 t14832)
(.left false 562500000000000000000000000
(.stop 95 t14876 t14831)
(.stop 127 t14878 t14831))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14867 t14889)
(.stop 127 t14867 t14888))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t14890 t14672)
(.stop 127 t14891 t14672))
(.left true 372558593750000000000000000
(.stop 95 t14892 t14672)
(.stop 127 t14893 t14672))))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14871 t14673)
(.left true 310859375000000000000000000
(.stop 95 t14872 t14673)
(.right true 61250000000000000000000000
(.stop 95 t14873 t14832)
(.stop 159 t14873 t14831))))
(.left true 215937500000000000000000000
(.stop 95 t14871 t14672)
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14872 t14889)
(.stop 127 t14872 t14888))
(.left true 372558593750000000000000000
(.stop 127 t14884 t14672)
(.left false 687500000000000000000000000
(.stop 127 t14894 t14672)
(.stop 159 t14895 t14672)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14896 t14661)
(.stop 95 t14897 t14661))
(.right false 85750000000000000000000000
(.stop 95 t14898 t14869)
(.left true 524433593750000000000000000
(.stop 95 t14899 t14870)
(.stop 95 t14900 t14870))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14896 t14677)
(.stop 95 t14897 t14677))
(.left true 524433593750000000000000000
(.stop 95 t14899 t14677)
(.right true 105000000000000000000000000
(.stop 95 t14900 t14875)
(.stop 95 t14900 t14874))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14896 t14679)
(.right true 105000000000000000000000000
(.stop 95 t14897 t14879)
(.stop 95 t14897 t14877)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14899 t14879)
(.stop 95 t14900 t14879))
(.left true 524433593750000000000000000
(.stop 95 t14899 t14877)
(.stop 159 t14900 t14877))))))
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14901 t14661)
(.stop 63 t14902 t14661))
(.left true 714277343750000000000000000
(.stop 127 t14903 t14661)
(.stop 95 t14904 t14661)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14901 t14677)
(.stop 127 t14901 t14679))
(.right false 257250000000000000000000000
(.stop 63 t14902 t14677)
(.stop 95 t14902 t14679)))
(.right false 257250000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14903 t14875)
(.stop 95 t14903 t14874))
(.stop 95 t14904 t14677))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14903 t14879)
(.stop 191 t14903 t14877))
(.right true 105000000000000000000000000
(.stop 95 t14904 t14879)
(.stop 159 t14904 t14877)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t14869)
(.stop 95 t14906 t14869))
(.left true 524433593750000000000000000
(.stop 95 t14907 t14869)
(.stop 95 t14908 t14869)))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t14870)
(.stop 95 t14906 t14870))
(.left true 524433593750000000000000000
(.stop 95 t14907 t14870)
(.right false 128625000000000000000000000
(.stop 95 t14908 t14909)
(.stop 95 t14908 t14910)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14911 t14869)
(.left true 663256835937500000000000000
(.stop 95 t14912 t14870)
(.stop 95 t14913 t14870)))
(.right false 85750000000000000000000000
(.stop 95 t14914 t14869)
(.stop 127 t14914 t14870)))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 159 t14915 t14869)
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.stop 95 t14916 t14909)
(.stop 95 t14916 t14910))
(.left false 718750000000000000000000000
(.stop 95 t14917 t14870)
(.stop 127 t14918 t14870))))
(.right false 85750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t14919 t14869)
(.stop 95 t14920 t14869))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t14921 t14870)
(.stop 95 t14922 t14870))
(.left false 718750000000000000000000000
(.stop 95 t14923 t14870)
(.stop 95 t14924 t14870)))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t14677)
(.right true 105000000000000000000000000
(.stop 95 t14906 t14875)
(.stop 127 t14906 t14874)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14907 t14875)
(.stop 127 t14908 t14875))
(.left true 524433593750000000000000000
(.stop 95 t14907 t14874)
(.right false 214375000000000000000000000
(.stop 95 t14908 t14925)
(.stop 127 t14908 t14926)))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t14879)
(.stop 159 t14906 t14879))
(.left true 524433593750000000000000000
(.stop 95 t14907 t14879)
(.right true 61250000000000000000000000
(.stop 95 t14908 t14932)
(.stop 127 t14908 t14931))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t14877)
(.left true 568334960937500000000000000
(.stop 95 t14927 t14877)
(.stop 127 t14928 t14877)))
(.left true 524433593750000000000000000
(.stop 127 t14907 t14877)
(.right false 300125000000000000000000000
(.stop 127 t14908 t14929)
(.stop 159 t14908 t14930))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t14912 t14875)
(.stop 95 t14913 t14875))
(.left true 663256835937500000000000000
(.stop 127 t14912 t14874)
(.stop 127 t14913 t14874)))
(.right true 105000000000000000000000000
(.stop 127 t14914 t14875)
(.left true 767670898437500000000000000
(.stop 127 t14933 t14874)
(.stop 95 t14934 t14874))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t14916 t14875)
(.left false 718750000000000000000000000
(.stop 95 t14917 t14875)
(.stop 127 t14918 t14875)))
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t14916 t14925)
(.stop 127 t14935 t14925))
(.left true 663256835937500000000000000
(.stop 127 t14916 t14926)
(.stop 159 t14935 t14926))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t14921 t14875)
(.stop 95 t14922 t14875))
(.stop 255 t14920 t14875))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t14921 t14874)
(.stop 127 t14922 t14874))
(.left false 718750000000000000000000000
(.stop 95 t14923 t14874)
(.stop 127 t14924 t14874))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14911 t14932)
(.stop 159 t14911 t14931))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t14936 t14877)
(.stop 127 t14937 t14877))
(.left false 656250000000000000000000000
(.stop 95 t14938 t14877)
(.stop 127 t14939 t14877))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14933 t14879)
(.stop 95 t14934 t14879))
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 95 t14940 t14877)
(.stop 127 t14941 t14877))
(.stop 127 t14934 t14877))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t14915 t14932)
(.left true 663256835937500000000000000
(.stop 127 t14916 t14931)
(.stop 159 t14935 t14931)))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 127 t14916 t14929)
(.stop 159 t14916 t14930))
(.left false 718750000000000000000000000
(.stop 191 t14917 t14877)
(.right false 300125000000000000000000000
(.stop 127 t14918 t14929)
(.stop 159 t14918 t14930)))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t14919 t14932)
(.stop 159 t14919 t14931))
(.left false 718750000000000000000000000
(.stop 95 t14923 t14879)
(.stop 127 t14924 t14879)))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 159 t14921 t14877)
(.stop 255 t14922 t14877))
(.left false 718750000000000000000000000
(.stop 127 t14923 t14877)
(.stop 159 t14924 t14877))))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t14896 t14671)
(.right false 428750000000000000000000000
(.stop 95 t14897 t14948)
(.stop 127 t14897 t14949)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14899 t14883)
(.stop 127 t14899 t14882))
(.right true 61250000000000000000000000
(.stop 95 t14900 t14883)
(.right false 428750000000000000000000000
(.stop 95 t14900 t14886)
(.stop 127 t14900 t14887)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14896 t14684)
(.stop 127 t14896 t14685))
(.right false 428750000000000000000000000
(.stop 159 t14897 t14684)
(.left true 568334960937500000000000000
(.stop 127 t14942 t14685)
(.stop 127 t14943 t14685))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14899 t14684)
(.left true 568334960937500000000000000
(.stop 127 t14944 t14684)
(.stop 127 t14945 t14684)))
(.left true 524433593750000000000000000
(.stop 127 t14899 t14685)
(.left true 568334960937500000000000000
(.stop 127 t14944 t14685)
(.left false 593750000000000000000000000
(.stop 127 t14946 t14685)
(.stop 159 t14947 t14685)))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14901 t14948)
(.stop 95 t14901 t14949))
(.right false 428750000000000000000000000
(.stop 127 t14901 t14684)
(.left true 663256835937500000000000000
(.stop 159 t14950 t14685)
(.stop 127 t14951 t14685))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14902 t14948)
(.stop 95 t14902 t14949))
(.right false 428750000000000000000000000
(.stop 95 t14902 t14684)
(.left true 767670898437500000000000000
(.stop 95 t14952 t14685)
(.stop 95 t14953 t14685)))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 191 t14903 t14948)
(.right true 61250000000000000000000000
(.stop 95 t14903 t14960)
(.stop 127 t14903 t14887)))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t14954 t14684)
(.stop 159 t14955 t14684))
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t14956 t14685)
(.stop 191 t14957 t14685))
(.left false 593750000000000000000000000
(.stop 127 t14958 t14685)
(.stop 159 t14959 t14685)))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t14904 t14948)
(.left true 767670898437500000000000000
(.stop 127 t14961 t14949)
(.stop 95 t14962 t14949)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t14961 t14684)
(.stop 95 t14962 t14684))
(.left true 767670898437500000000000000
(.left false 593750000000000000000000000
(.stop 127 t14963 t14685)
(.stop 159 t14964 t14685))
(.stop 127 t14962 t14685)))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 191 t14896 t14673)
(.right true 61250000000000000000000000
(.stop 95 t14897 t14832)
(.right false 600250000000000000000000000
(.stop 95 t14897 t14969)
(.stop 127 t14897 t14970))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14899 t14832)
(.stop 127 t14899 t14831))
(.right true 61250000000000000000000000
(.stop 95 t14900 t14832)
(.right false 600250000000000000000000000
(.stop 127 t14900 t14969)
(.stop 159 t14900 t14970)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t14896 t14825)
(.stop 191 t14896 t14826))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14942 t14825)
(.left false 531250000000000000000000000
(.stop 127 t14965 t14825)
(.stop 159 t14966 t14825)))
(.left true 568334960937500000000000000
(.stop 159 t14942 t14826)
(.left false 531250000000000000000000000
(.stop 159 t14965 t14826)
(.stop 255 t14966 t14826)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t14899 t14825)
(.right true 131250000000000000000000000
(.stop 127 t14899 t14968)
(.stop 159 t14899 t14967)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14944 t14825)
(.left false 593750000000000000000000000
(.stop 159 t14946 t14825)
(.stop 191 t14947 t14825)))
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.stop 159 t14944 t14968)
(.stop 191 t14944 t14967))
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14946 t14968)
(.stop 191 t14946 t14967))
(.right true 131250000000000000000000000
(.stop 159 t14947 t14968)
(.stop 191 t14947 t14967))))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14901 t14832)
(.right false 600250000000000000000000000
(.stop 95 t14901 t14969)
(.stop 127 t14901 t14970)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 531250000000000000000000000
(.stop 127 t14971 t14825)
(.stop 159 t14972 t14825))
(.left false 531250000000000000000000000
(.stop 127 t14973 t14825)
(.stop 127 t14974 t14825)))
(.left true 663256835937500000000000000
(.left false 531250000000000000000000000
(.stop 159 t14971 t14826)
(.right true 131250000000000000000000000
(.stop 127 t14972 t14968)
(.stop 255 t14972 t14967)))
(.left false 531250000000000000000000000
(.stop 159 t14973 t14826)
(.right true 131250000000000000000000000
(.stop 127 t14974 t14968)
(.stop 191 t14974 t14967))))))
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t14902 t14977)
(.stop 255 t14902 t14978))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 531250000000000000000000000
(.stop 95 t14975 t14825)
(.stop 127 t14976 t14825))
(.stop 95 t14953 t14825))
(.left true 767670898437500000000000000
(.left false 531250000000000000000000000
(.stop 127 t14975 t14826)
(.stop 191 t14976 t14826))
(.stop 159 t14953 t14826)))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14903 t14832)
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14954 t14969)
(.stop 127 t14955 t14969))
(.left true 663256835937500000000000000
(.stop 127 t14954 t14970)
(.stop 127 t14955 t14970))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14956 t14980)
(.stop 191 t14956 t14979))
(.right true 131250000000000000000000000
(.stop 159 t14957 t14980)
(.stop 255 t14957 t14979)))
(.left false 593750000000000000000000000
(.stop 191 t14958 t14825)
(.right true 131250000000000000000000000
(.stop 159 t14959 t14980)
(.stop 255 t14959 t14979))))
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14956 t14968)
(.right false 643125000000000000000000000
(.stop 191 t14956 t14981)
(.stop 255 t14956 t14982)))
(.right true 131250000000000000000000000
(.stop 255 t14957 t14968)
(.right false 643125000000000000000000000
(.stop 255 t14957 t14981)
(.left true 638636474609375000000000000
(.stop 191 t14983 t14982)
(.stop 191 t14984 t14982)))))
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14958 t14968)
(.right false 643125000000000000000000000
(.stop 159 t14958 t14981)
(.stop 255 t14958 t14982)))
(.right true 131250000000000000000000000
(.left true 688470458984375000000000000
(.stop 191 t14985 t14968)
(.stop 191 t14986 t14968))
(.left true 688470458984375000000000000
(.right false 643125000000000000000000000
(.stop 191 t14985 t14981)
(.stop 255 t14985 t14982))
(.right false 643125000000000000000000000
(.stop 191 t14986 t14981)
(.stop 255 t14986 t14982))))))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14904 t14832)
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t14961 t14969)
(.stop 95 t14962 t14969))
(.left true 767670898437500000000000000
(.stop 127 t14961 t14970)
(.stop 95 t14962 t14970))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 593750000000000000000000000
(.stop 159 t14963 t14825)
(.right true 131250000000000000000000000
(.stop 159 t14964 t14980)
(.stop 255 t14964 t14979)))
(.left false 593750000000000000000000000
(.stop 95 t14987 t14825)
(.stop 127 t14988 t14825)))
(.left true 767670898437500000000000000
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14963 t14968)
(.left true 740677490234375000000000000
(.stop 191 t14989 t14967)
(.stop 159 t14990 t14967)))
(.right true 131250000000000000000000000
(.stop 319 t14964 t14968)
(.left true 740677490234375000000000000
(.right false 643125000000000000000000000
(.stop 159 t14991 t14981)
(.stop 255 t14991 t14982))
(.stop 255 t14992 t14967))))
(.left false 593750000000000000000000000
(.stop 127 t14987 t14826)
(.right true 131250000000000000000000000
(.stop 127 t14988 t14968)
(.stop 159 t14988 t14967))))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14905 t14883)
(.stop 127 t14905 t14882))
(.right true 61250000000000000000000000
(.stop 127 t14906 t14883)
(.right false 428750000000000000000000000
(.stop 127 t14906 t14886)
(.stop 127 t14906 t14887))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14907 t14883)
(.stop 127 t14908 t14883))
(.left true 524433593750000000000000000
(.stop 127 t14907 t14882)
(.right false 428750000000000000000000000
(.stop 127 t14908 t14886)
(.stop 159 t14908 t14887)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t14905 t14684)
(.stop 127 t14907 t14684))
(.left false 687500000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14927 t14684)
(.stop 191 t14928 t14684))
(.left true 568334960937500000000000000
(.stop 127 t14993 t14684)
(.right true 131250000000000000000000000
(.stop 159 t14994 t14996)
(.stop 159 t14994 t14995)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t14905 t14685)
(.stop 127 t14907 t14685))
(.left false 687500000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14927 t14685)
(.right true 131250000000000000000000000
(.stop 159 t14928 t14998)
(.stop 191 t14928 t14997)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14993 t14998)
(.stop 159 t14994 t14998))
(.left true 568334960937500000000000000
(.stop 127 t14993 t14997)
(.stop 191 t14994 t14997)))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14911 t15007)
(.stop 95 t14911 t14960))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14912 t14886)
(.stop 127 t14913 t14886))
(.left true 663256835937500000000000000
(.stop 127 t14912 t14887)
(.stop 159 t14913 t14887))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t14933 t15007)
(.stop 127 t14933 t14886))
(.stop 127 t14934 t14948))
(.right true 61250000000000000000000000
(.stop 95 t14914 t14960)
(.left true 767670898437500000000000000
(.stop 127 t14933 t14887)
(.stop 127 t14934 t14887)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t14916 t15007)
(.stop 127 t14935 t15007))
(.left true 663256835937500000000000000
(.stop 95 t14916 t14960)
(.stop 127 t14935 t14960)))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14916 t14886)
(.left false 718750000000000000000000000
(.stop 127 t14917 t14886)
(.stop 127 t14918 t14886)))
(.left true 663256835937500000000000000
(.stop 127 t14916 t14887)
(.left false 718750000000000000000000000
(.stop 127 t14917 t14887)
(.stop 127 t14918 t14887)))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 428750000000000000000000000
(.stop 95 t14919 t15007)
(.stop 127 t14919 t14960))
(.left false 718750000000000000000000000
(.stop 95 t14923 t14883)
(.stop 95 t14924 t14883)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 127 t14921 t14886)
(.stop 127 t14922 t14886))
(.stop 191 t14920 t14886))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 127 t14921 t14887)
(.stop 127 t14922 t14887))
(.left false 718750000000000000000000000
(.stop 127 t14923 t14887)
(.stop 127 t14924 t14887)))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t14936 t14684)
(.stop 191 t14937 t14684))
(.left false 656250000000000000000000000
(.stop 159 t14938 t14684)
(.right false 385875000000000000000000000
(.stop 127 t14939 t14999)
(.stop 159 t14939 t15000))))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14936 t14998)
(.stop 191 t14936 t14997))
(.right true 131250000000000000000000000
(.stop 159 t14937 t14998)
(.stop 191 t14937 t14997)))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14938 t14998)
(.stop 191 t14938 t14997))
(.right true 131250000000000000000000000
(.stop 191 t14939 t14998)
(.stop 319 t14939 t14997)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 127 t14940 t14684)
(.stop 191 t14941 t14684))
(.left false 656250000000000000000000000
(.stop 95 t15001 t14684)
(.stop 127 t15002 t14684)))
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14940 t14998)
(.stop 159 t14940 t14997))
(.right true 131250000000000000000000000
(.stop 159 t14941 t14998)
(.stop 255 t14941 t14997)))
(.left false 656250000000000000000000000
(.stop 127 t15001 t14685)
(.stop 191 t15002 t14685)))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 359 t15003 t14684)
(.right true 131250000000000000000000000
(.stop 159 t15004 t14996)
(.stop 191 t15004 t14995)))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14917 t14996)
(.stop 255 t14917 t14995))
(.right true 131250000000000000000000000
(.stop 191 t14918 t14996)
(.stop 255 t14918 t14995))))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t15003 t14998)
(.stop 159 t15004 t14998))
(.left false 718750000000000000000000000
(.stop 255 t15003 t14997)
(.stop 255 t15004 t14997)))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t14917 t14998)
(.right false 471625000000000000000000000
(.stop 191 t14917 t15005)
(.stop 191 t14917 t15006)))
(.right true 131250000000000000000000000
(.stop 319 t14918 t14998)
(.right false 471625000000000000000000000
(.stop 191 t14918 t15005)
(.stop 255 t14918 t15006))))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t14921 t14999)
(.stop 159 t14921 t15000))
(.right true 131250000000000000000000000
(.stop 159 t14922 t14996)
(.stop 255 t14922 t14995)))
(.left false 718750000000000000000000000
(.stop 159 t14923 t14684)
(.right false 385875000000000000000000000
(.stop 159 t14924 t14999)
(.stop 159 t14924 t15000))))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t14921 t14998)
(.stop 359 t14921 t14997))
(.right true 131250000000000000000000000
(.stop 255 t14922 t14998)
(.right false 471625000000000000000000000
(.stop 191 t14922 t15005)
(.stop 255 t14922 t15006))))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14923 t14998)
(.stop 191 t14923 t14997))
(.right true 131250000000000000000000000
(.stop 191 t14924 t14998)
(.stop 319 t14924 t14997)))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t14832)
(.stop 127 t14906 t14832))
(.left true 524433593750000000000000000
(.stop 127 t14905 t14831)
(.right false 600250000000000000000000000
(.stop 159 t14906 t14969)
(.stop 159 t14906 t14970))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14907 t14832)
(.stop 127 t14908 t14832))
(.left true 524433593750000000000000000
(.stop 127 t14907 t14831)
(.right false 600250000000000000000000000
(.stop 159 t14908 t14969)
(.stop 159 t14908 t14970)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t14905 t14825)
(.right true 131250000000000000000000000
(.stop 127 t14905 t14968)
(.stop 159 t14905 t14967)))
(.right true 131250000000000000000000000
(.stop 191 t14907 t14889)
(.right false 600250000000000000000000000
(.stop 127 t14907 t14979)
(.stop 159 t14907 t14967))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14927 t14980)
(.stop 191 t14928 t14980))
(.left true 568334960937500000000000000
(.stop 159 t14927 t14979)
(.left false 656250000000000000000000000
(.stop 159 t15008 t14979)
(.stop 191 t15009 t14979))))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14927 t14968)
(.stop 359 t14928 t14968))
(.left true 568334960937500000000000000
(.stop 191 t14927 t14967)
(.left false 656250000000000000000000000
(.stop 191 t15008 t14967)
(.stop 191 t15009 t14967)))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14993 t14980)
(.stop 191 t14994 t14980))
(.left true 568334960937500000000000000
(.stop 159 t14993 t14979)
(.stop 255 t14994 t14979)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14993 t14968)
(.stop 191 t14994 t14968))
(.left true 568334960937500000000000000
(.stop 159 t14993 t14967)
(.stop 319 t14994 t14967)))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t14912 t14832)
(.stop 127 t14913 t14832))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t14912 t14969)
(.stop 255 t14913 t14969))
(.left true 663256835937500000000000000
(.stop 159 t14912 t14970)
(.left false 656250000000000000000000000
(.stop 127 t14938 t14970)
(.stop 127 t14939 t14970)))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t14933 t14832)
(.stop 95 t14934 t14832))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t14933 t14969)
(.stop 127 t14934 t14969))
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 127 t14940 t14970)
(.stop 127 t14941 t14970))
(.stop 159 t14934 t14970)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14916 t14832)
(.left false 718750000000000000000000000
(.stop 127 t14917 t14832)
(.stop 127 t14918 t14832)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t14916 t14969)
(.left false 718750000000000000000000000
(.stop 127 t14917 t14969)
(.stop 159 t14918 t14969)))
(.left true 663256835937500000000000000
(.stop 191 t14916 t14970)
(.left false 718750000000000000000000000
(.stop 159 t14917 t14970)
(.stop 159 t14918 t14970)))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t14921 t14832)
(.stop 127 t14922 t14832))
(.left false 718750000000000000000000000
(.stop 95 t14923 t14832)
(.stop 127 t14924 t14832)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 127 t14921 t14969)
(.stop 127 t14922 t14969))
(.left false 718750000000000000000000000
(.stop 127 t14923 t14969)
(.stop 127 t14924 t14969)))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 127 t14921 t14970)
(.stop 159 t14922 t14970))
(.left false 718750000000000000000000000
(.stop 127 t14923 t14970)
(.stop 127 t14924 t14970)))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t14936 t14980)
(.stop 191 t14937 t14980))
(.left false 656250000000000000000000000
(.stop 319 t14936 t14979)
(.right false 557375000000000000000000000
(.stop 191 t14937 t15010)
(.stop 255 t14937 t15011))))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t14938 t14980)
(.right false 557375000000000000000000000
(.stop 191 t14938 t15010)
(.stop 255 t14938 t15011)))
(.right true 131250000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t14939 t15014)
(.stop 191 t14939 t15015))
(.right false 557375000000000000000000000
(.stop 255 t14939 t15010)
(.left true 688470458984375000000000000
(.stop 191 t15012 t15011)
(.stop 191 t15013 t15011))))))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 656250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t14936 t15021)
(.stop 191 t14936 t15020))
(.right true 120312500000000000000000000
(.stop 159 t14937 t15021)
(.stop 191 t14937 t15020)))
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t14936 t14981)
(.left true 638636474609375000000000000
(.stop 191 t15016 t14982)
(.stop 255 t15017 t14982)))
(.right false 643125000000000000000000000
(.stop 319 t14937 t14981)
(.left true 638636474609375000000000000
(.stop 191 t15018 t14982)
(.stop 255 t15019 t14982)))))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.left true 688470458984375000000000000
(.stop 255 t15022 t14968)
(.right false 643125000000000000000000000
(.stop 159 t15023 t15026)
(.stop 191 t15023 t15027)))
(.left true 688470458984375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15022 t14981)
(.stop 319 t15022 t14982))
(.right false 643125000000000000000000000
(.stop 255 t15023 t14981)
(.left false 640625000000000000000000000
(.stop 255 t15024 t14982)
(.stop 255 t15025 t14982)))))
(.right true 131250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t14939 t15021)
(.left true 688470458984375000000000000
(.stop 191 t15012 t15020)
(.stop 255 t15013 t15020)))
(.left true 688470458984375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15012 t14981)
(.left false 671875000000000000000000000
(.stop 255 t15028 t14982)
(.stop 255 t15029 t14982)))
(.right false 643125000000000000000000000
(.stop 255 t15013 t14981)
(.left false 671875000000000000000000000
(.stop 255 t15030 t14982)
(.stop 319 t15031 t14982))))))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t14940 t14980)
(.right false 557375000000000000000000000
(.stop 159 t14940 t15010)
(.stop 255 t14940 t15011)))
(.right true 131250000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t14941 t15014)
(.stop 191 t14941 t15015))
(.right false 557375000000000000000000000
(.stop 191 t14941 t15010)
(.stop 319 t14941 t15011))))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t15001 t14980)
(.stop 159 t15001 t14979))
(.right true 131250000000000000000000000
(.stop 159 t15002 t14980)
(.stop 255 t15002 t14979))))
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.left true 740677490234375000000000000
(.stop 319 t15032 t14968)
(.stop 191 t15035 t14968))
(.left true 740677490234375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15032 t14981)
(.left false 640625000000000000000000000
(.stop 191 t15033 t14982)
(.stop 255 t15034 t14982)))
(.right false 643125000000000000000000000
(.stop 191 t15035 t14981)
(.stop 255 t15035 t14982))))
(.right true 131250000000000000000000000
(.left true 740677490234375000000000000
(.right false 643125000000000000000000000
(.stop 191 t15036 t15026)
(.stop 191 t15036 t15027))
(.right false 643125000000000000000000000
(.stop 159 t15039 t15026)
(.stop 191 t15039 t15027)))
(.left true 740677490234375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15036 t14981)
(.left false 671875000000000000000000000
(.stop 255 t15037 t14982)
(.stop 255 t15038 t14982)))
(.right false 643125000000000000000000000
(.stop 255 t15039 t14981)
(.left false 671875000000000000000000000
(.stop 255 t15040 t14982)
(.stop 255 t15041 t14982))))))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15001 t14968)
(.left true 795257568359375000000000000
(.stop 255 t15042 t14967)
(.stop 159 t15043 t14967)))
(.right true 131250000000000000000000000
(.left true 795257568359375000000000000
(.stop 191 t15044 t14968)
(.stop 127 t15045 t14968))
(.left true 795257568359375000000000000
(.right false 643125000000000000000000000
(.stop 191 t15044 t14981)
(.stop 191 t15044 t14982))
(.stop 159 t15045 t14967)))))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t15003 t14980)
(.stop 191 t15004 t14980))
(.left false 718750000000000000000000000
(.stop 319 t15003 t14979)
(.stop 255 t15004 t14979)))
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t14917 t15051)
(.stop 255 t14917 t15050))
(.right true 120312500000000000000000000
(.stop 159 t14918 t15051)
(.stop 255 t14918 t15050)))
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t14917 t15010)
(.left true 688470458984375000000000000
(.stop 255 t15046 t15011)
(.stop 255 t15047 t15011)))
(.right false 557375000000000000000000000
(.stop 319 t14918 t15010)
(.left true 688470458984375000000000000
(.stop 191 t15048 t15011)
(.stop 255 t15049 t15011))))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 319 t15003 t14968)
(.stop 255 t15004 t14968))
(.left false 718750000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t14917 t15021)
(.left true 688470458984375000000000000
(.stop 191 t15046 t15020)
(.stop 255 t15047 t15020)))
(.right true 120312500000000000000000000
(.stop 191 t14918 t15021)
(.left true 688470458984375000000000000
(.stop 191 t15048 t15020)
(.stop 255 t15049 t15020)))))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t15003 t14981)
(.stop 319 t15003 t14982))
(.stop 319 t15004 t14967))
(.left false 718750000000000000000000000
(.left true 688470458984375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15046 t14981)
(.stop 319 t15046 t14982))
(.right false 643125000000000000000000000
(.stop 319 t15047 t14981)
(.left false 703125000000000000000000000
(.stop 319 t15052 t14982)
(.stop 255 t15053 t14982))))
(.left true 688470458984375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15048 t14981)
(.stop 255 t15048 t14982))
(.right false 643125000000000000000000000
(.stop 319 t15049 t14981)
(.stop 359 t15049 t14982)))))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t14921 t15014)
(.stop 191 t14921 t15015))
(.right false 557375000000000000000000000
(.stop 255 t14921 t15010)
(.left true 740677490234375000000000000
(.stop 255 t15054 t15011)
(.stop 191 t15055 t15011))))
(.right true 131250000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t14922 t15014)
(.stop 255 t14922 t15015))
(.right false 557375000000000000000000000
(.stop 255 t14922 t15010)
(.left true 740677490234375000000000000
(.stop 255 t15056 t15011)
(.stop 255 t15057 t15011)))))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t14923 t14980)
(.left true 795257568359375000000000000
(.stop 255 t15058 t14979)
(.stop 159 t15059 t14979)))
(.right true 131250000000000000000000000
(.left true 795257568359375000000000000
(.stop 191 t15060 t14980)
(.stop 159 t15061 t14980))
(.left true 795257568359375000000000000
(.stop 255 t15060 t14979)
(.stop 191 t15061 t14979)))))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t14921 t15021)
(.left true 740677490234375000000000000
(.stop 255 t15054 t15020)
(.stop 255 t15055 t15020)))
(.left true 740677490234375000000000000
(.right false 643125000000000000000000000
(.stop 319 t15054 t14981)
(.left false 703125000000000000000000000
(.stop 255 t15062 t14982)
(.stop 255 t15063 t14982)))
(.right false 643125000000000000000000000
(.stop 255 t15055 t14981)
(.left false 703125000000000000000000000
(.stop 255 t15064 t14982)
(.stop 255 t15065 t14982)))))
(.right true 131250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t14922 t15021)
(.left true 740677490234375000000000000
(.stop 255 t15056 t15020)
(.stop 255 t15057 t15020)))
(.left true 740677490234375000000000000
(.right false 643125000000000000000000000
(.stop 319 t15056 t14981)
(.left false 734375000000000000000000000
(.stop 255 t15066 t14982)
(.stop 255 t15067 t14982)))
(.right false 643125000000000000000000000
(.stop 319 t15057 t14981)
(.left false 734375000000000000000000000
(.stop 255 t15068 t14982)
(.stop 255 t15069 t14982))))))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.left true 795257568359375000000000000
(.stop 255 t15058 t14968)
(.stop 159 t15059 t14968))
(.left true 795257568359375000000000000
(.right false 643125000000000000000000000
(.stop 191 t15058 t14981)
(.stop 255 t15058 t14982))
(.stop 191 t15059 t14967)))
(.right true 131250000000000000000000000
(.left true 795257568359375000000000000
(.stop 319 t15060 t14968)
(.stop 159 t15061 t14968))
(.left true 795257568359375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15060 t14981)
(.stop 319 t15060 t14982))
(.stop 255 t15061 t14967)))))))))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t15070 t14661)
(.left true 942089843750000000000000000
(.stop 63 t15071 t14661)
(.stop 47 t15072 t14661)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15073 t14662)
(.stop 47 t15074 t14662))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t15071 t14677)
(.stop 95 t15071 t14679))
(.stop 47 t15072 t14662))))
(.left false 562500000000000000000000000
(.stop 47 t15075 t14760)
(.stop 47 t15076 t14760)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t15073 t14814)
(.stop 95 t15073 t14815))
(.stop 47 t15074 t14666))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15071 t14671)
(.right false 428750000000000000000000000
(.stop 95 t15071 t14684)
(.stop 127 t15071 t14685)))
(.stop 63 t15072 t14666)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15073 t14673)
(.right false 600250000000000000000000000
(.stop 95 t15073 t14825)
(.stop 95 t15073 t14826)))
(.stop 63 t15074 t14668))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15077 t14673)
(.stop 63 t15078 t14673))
(.right false 600250000000000000000000000
(.stop 191 t15071 t14825)
(.left true 881577148437500000000000000
(.stop 127 t15077 t14826)
(.stop 95 t15078 t14826))))
(.stop 95 t15072 t14668))))
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t15075 t14666)
(.stop 47 t15076 t14666))
(.left false 562500000000000000000000000
(.stop 47 t15075 t14668)
(.stop 47 t15076 t14668)))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t15079 t14661)
(.stop 63 t15080 t14661))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t15081 t14869)
(.left true 881577148437500000000000000
(.stop 95 t15082 t14870)
(.stop 63 t15083 t14870)))
(.stop 63 t15084 t14661)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15079 t14677)
(.right true 105000000000000000000000000
(.stop 95 t15079 t14879)
(.stop 127 t15079 t14877)))
(.stop 63 t15080 t14662))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.left true 881577148437500000000000000
(.right true 105000000000000000000000000
(.stop 95 t15082 t14875)
(.stop 95 t15082 t14874))
(.stop 95 t15083 t14677))
(.right true 105000000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15082 t14879)
(.stop 95 t15083 t14879))
(.left true 881577148437500000000000000
(.stop 159 t15082 t14877)
(.stop 95 t15083 t14877))))
(.right false 257250000000000000000000000
(.stop 63 t15084 t14677)
(.stop 95 t15084 t14679)))))
(.left false 687500000000000000000000000
(.stop 63 t15085 t14760)
(.right false 171500000000000000000000000
(.stop 63 t15086 t14661)
(.stop 63 t15086 t14662))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15079 t14948)
(.left true 881577148437500000000000000
(.stop 95 t15087 t14949)
(.stop 63 t15088 t14949)))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15087 t14684)
(.stop 95 t15088 t14684))
(.left true 881577148437500000000000000
(.stop 127 t15087 t14685)
(.stop 95 t15088 t14685))))
(.stop 95 t15080 t14666))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t15082 t14948)
(.stop 95 t15083 t14948))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t15082 t14960)
(.stop 127 t15082 t14887))
(.stop 95 t15083 t14949)))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t15089 t14684)
(.stop 127 t15090 t14684))
(.stop 95 t15083 t14684))
(.left true 881577148437500000000000000
(.left false 718750000000000000000000000
(.stop 127 t15089 t14685)
(.stop 159 t15090 t14685))
(.stop 127 t15083 t14685))))
(.right true 105000000000000000000000000
(.stop 95 t15084 t14671)
(.stop 127 t15084 t14670))))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15079 t14832)
(.left true 881577148437500000000000000
(.stop 159 t15087 t14831)
(.stop 95 t15088 t14831)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 656250000000000000000000000
(.stop 95 t15091 t14825)
(.stop 127 t15092 t14825))
(.stop 95 t15088 t14825))
(.left true 881577148437500000000000000
(.left false 656250000000000000000000000
(.stop 127 t15091 t14826)
(.stop 159 t15092 t14826))
(.stop 95 t15088 t14826))))
(.right true 105000000000000000000000000
(.stop 63 t15080 t14673)
(.stop 95 t15080 t14672)))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15082 t14832)
(.stop 95 t15083 t14832))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t15082 t14969)
(.stop 159 t15082 t14970))
(.stop 127 t15083 t14831)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 718750000000000000000000000
(.stop 159 t15089 t14825)
(.stop 191 t15090 t14825))
(.stop 127 t15083 t14825))
(.left true 881577148437500000000000000
(.left false 718750000000000000000000000
(.stop 255 t15089 t14826)
(.right true 131250000000000000000000000
(.stop 159 t15090 t14968)
(.stop 191 t15090 t14967)))
(.stop 159 t15083 t14826))))
(.right true 105000000000000000000000000
(.stop 95 t15084 t14673)
(.stop 159 t15084 t14672)))))
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t15085 t14666)
(.stop 95 t15086 t14666))
(.left false 687500000000000000000000000
(.stop 63 t15085 t14668)
(.left true 1207871093750000000000000000
(.stop 63 t15093 t14668)
(.stop 47 t15094 t14668)))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15095 t14661)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t15096 t14869)
(.stop 95 t15097 t14869))
(.left true 310859375000000000000000000
(.stop 95 t15096 t14870)
(.stop 95 t15097 t14870))))
(.left true 215937500000000000000000000
(.stop 63 t15098 t14661)
(.right false 85750000000000000000000000
(.stop 127 t15099 t14869)
(.left true 310859375000000000000000000
(.stop 95 t15100 t14870)
(.stop 95 t15101 t14870)))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t14677)
(.left true 310859375000000000000000000
(.stop 95 t15096 t14677)
(.right true 105000000000000000000000000
(.stop 95 t15097 t14875)
(.stop 127 t15097 t14874))))
(.left true 215937500000000000000000000
(.stop 95 t15098 t14677)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t14875)
(.stop 95 t15101 t14875))
(.left true 310859375000000000000000000
(.stop 95 t15100 t14874)
(.stop 127 t15101 t14874)))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t14679)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15096 t14879)
(.stop 127 t15097 t14879))
(.left true 310859375000000000000000000
(.stop 95 t15096 t14877)
(.stop 159 t15097 t14877))))
(.left true 215937500000000000000000000
(.stop 95 t15098 t14679)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t14879)
(.stop 127 t15101 t14879))
(.left true 310859375000000000000000000
(.stop 95 t15100 t14877)
(.stop 127 t15101 t14877)))))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t14671)
(.left true 310859375000000000000000000
(.stop 95 t15096 t14671)
(.right true 61250000000000000000000000
(.stop 95 t15097 t14883)
(.stop 191 t15097 t14882))))
(.left true 215937500000000000000000000
(.stop 95 t15098 t14671)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t14883)
(.stop 95 t15101 t14883))
(.left true 310859375000000000000000000
(.stop 95 t15100 t14882)
(.stop 159 t15101 t14882)))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15102 t14684)
(.stop 95 t15102 t14685))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15096 t14684)
(.stop 95 t15096 t14685))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t15103 t14684)
(.stop 127 t15104 t14684))
(.right true 131250000000000000000000000
(.stop 159 t15097 t14998)
(.stop 159 t15097 t14997))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t14684)
(.stop 127 t15101 t14684))
(.left true 310859375000000000000000000
(.stop 95 t15100 t14685)
(.right true 131250000000000000000000000
(.stop 127 t15101 t14998)
(.stop 127 t15101 t14997)))))))
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t14673)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15096 t14832)
(.stop 95 t15097 t14832))
(.left true 310859375000000000000000000
(.stop 95 t15096 t14831)
(.stop 127 t15097 t14831))))
(.left true 215937500000000000000000000
(.stop 95 t15098 t14673)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t14832)
(.stop 95 t15101 t14832))
(.left true 310859375000000000000000000
(.stop 95 t15100 t14831)
(.stop 127 t15101 t14831)))))
(.left true 215937500000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t15102 t14889)
(.stop 127 t15102 t14888))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t15096 t14672)
(.right true 131250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t15103 t14889)
(.stop 159 t15104 t14889))
(.left true 372558593750000000000000000
(.stop 127 t15103 t14888)
(.stop 159 t15104 t14888))))
(.left true 310859375000000000000000000
(.stop 127 t15100 t14672)
(.right true 131250000000000000000000000
(.stop 159 t15101 t14889)
(.left true 372558593750000000000000000
(.stop 95 t15105 t14888)
(.stop 127 t15106 t14888)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14869)
(.stop 95 t15108 t14869))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14869)
(.stop 95 t15110 t14869)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14870)
(.right true 105000000000000000000000000
(.stop 127 t15108 t15112)
(.stop 127 t15108 t15111)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14870)
(.right true 105000000000000000000000000
(.stop 127 t15110 t15112)
(.stop 127 t15110 t15111)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15113 t14869)
(.left false 781250000000000000000000000
(.stop 95 t15114 t14869)
(.stop 95 t15115 t14869)))
(.right false 128625000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15113 t14909)
(.left false 781250000000000000000000000
(.stop 95 t15114 t14909)
(.stop 95 t15115 t14909)))
(.left true 663256835937500000000000000
(.stop 127 t15113 t14910)
(.left false 781250000000000000000000000
(.stop 95 t15114 t14910)
(.stop 127 t15115 t14910)))))
(.right false 85750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15116 t14869)
(.left true 767670898437500000000000000
(.stop 95 t15117 t14869)
(.stop 95 t15118 t14869)))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t15119 t14909)
(.stop 95 t15119 t14910))
(.right false 128625000000000000000000000
(.stop 95 t15117 t14909)
(.stop 127 t15117 t14910)))
(.left false 781250000000000000000000000
(.stop 127 t15120 t14870)
(.right false 128625000000000000000000000
(.stop 95 t15118 t14909)
(.stop 127 t15118 t14910))))))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15121 t14869)
(.stop 127 t15122 t14869))
(.left true 663256835937500000000000000
(.stop 95 t15123 t14869)
(.stop 127 t15124 t14869)))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15121 t15112)
(.stop 127 t15122 t15112))
(.left true 663256835937500000000000000
(.stop 95 t15123 t15112)
(.right false 128625000000000000000000000
(.stop 95 t15124 t15129)
(.stop 127 t15124 t15130))))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t15125 t15126)
(.stop 159 t15127 t15126))
(.left false 843750000000000000000000000
(.stop 159 t15125 t15128)
(.stop 255 t15127 t15128)))))
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t14869)
(.stop 127 t15132 t14869))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t15133 t15134)
(.stop 127 t15133 t15135))
(.right false 42875000000000000000000000
(.stop 95 t15136 t15134)
(.stop 127 t15136 t15135))))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t15131 t14909)
(.right true 105000000000000000000000000
(.stop 127 t15131 t15130)
(.stop 127 t15131 t15128)))
(.right false 128625000000000000000000000
(.stop 127 t15132 t14909)
(.right true 105000000000000000000000000
(.stop 127 t15132 t15130)
(.stop 127 t15132 t15128))))
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 159 t15133 t14909)
(.right true 105000000000000000000000000
(.stop 127 t15133 t15130)
(.stop 127 t15133 t15128)))
(.right false 128625000000000000000000000
(.stop 159 t15136 t14909)
(.right true 105000000000000000000000000
(.stop 127 t15136 t15130)
(.stop 127 t15136 t15128)))))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14875)
(.right true 61250000000000000000000000
(.stop 95 t15108 t15138)
(.stop 127 t15108 t15137)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14875)
(.right true 61250000000000000000000000
(.stop 95 t15110 t15138)
(.stop 127 t15110 t15137))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14874)
(.right false 214375000000000000000000000
(.stop 127 t15108 t14925)
(.stop 127 t15108 t14926)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14874)
(.right false 214375000000000000000000000
(.stop 127 t15110 t14925)
(.stop 127 t15110 t14926)))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14879)
(.right true 61250000000000000000000000
(.stop 95 t15108 t14932)
(.stop 127 t15108 t14931)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14879)
(.right true 61250000000000000000000000
(.stop 95 t15110 t14932)
(.stop 127 t15110 t14931))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t14877)
(.right false 300125000000000000000000000
(.stop 127 t15108 t14929)
(.stop 159 t15108 t14930)))
(.left true 524433593750000000000000000
(.stop 127 t15109 t14877)
(.right false 300125000000000000000000000
(.stop 127 t15110 t14929)
(.stop 159 t15110 t14930))))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15113 t15138)
(.stop 127 t15139 t15138))
(.left true 663256835937500000000000000
(.stop 127 t15113 t15137)
(.left false 781250000000000000000000000
(.stop 127 t15114 t15137)
(.stop 127 t15115 t15137))))
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15113 t14925)
(.stop 159 t15139 t14925))
(.left true 663256835937500000000000000
(.stop 127 t15113 t14926)
(.stop 255 t15139 t14926))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15119 t14875)
(.right true 61250000000000000000000000
(.stop 95 t15117 t15138)
(.stop 127 t15117 t15137)))
(.left false 781250000000000000000000000
(.stop 127 t15120 t14875)
(.right true 61250000000000000000000000
(.stop 95 t15118 t15138)
(.stop 127 t15118 t15137))))
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15119 t14925)
(.stop 127 t15117 t14925))
(.left false 781250000000000000000000000
(.stop 127 t15119 t14926)
(.stop 127 t15117 t14926)))
(.left false 781250000000000000000000000
(.stop 191 t15120 t14874)
(.right false 214375000000000000000000000
(.stop 127 t15118 t14925)
(.stop 127 t15118 t14926))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15121 t15138)
(.stop 127 t15122 t15138))
(.left true 663256835937500000000000000
(.stop 95 t15123 t15138)
(.stop 127 t15124 t15138)))
(.left true 663256835937500000000000000
(.stop 127 t15140 t15137)
(.left false 843750000000000000000000000
(.stop 127 t15122 t15137)
(.stop 159 t15124 t15137))))
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t14925)
(.stop 319 t15141 t14925))
(.left true 663256835937500000000000000
(.stop 127 t15140 t14926)
(.left false 843750000000000000000000000
(.stop 127 t15122 t14926)
(.stop 127 t15124 t14926)))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t15131 t15138)
(.stop 159 t15131 t15137))
(.right true 61250000000000000000000000
(.stop 127 t15132 t15138)
(.stop 159 t15132 t15137)))
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t15133 t15138)
(.right false 214375000000000000000000000
(.stop 127 t15133 t15142)
(.stop 127 t15133 t15143)))
(.right true 61250000000000000000000000
(.stop 127 t15136 t15138)
(.right false 214375000000000000000000000
(.stop 127 t15136 t15142)
(.stop 127 t15136 t15143)))))
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t14925)
(.stop 127 t15132 t14925))
(.left true 767670898437500000000000000
(.stop 127 t15133 t14925)
(.stop 127 t15136 t14925)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t15131 t14926)
(.stop 159 t15133 t14926))
(.left false 843750000000000000000000000
(.stop 127 t15132 t14926)
(.stop 159 t15136 t14926)))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15113 t14932)
(.stop 127 t15139 t14932))
(.left true 663256835937500000000000000
(.stop 127 t15113 t14931)
(.left false 781250000000000000000000000
(.stop 127 t15114 t14931)
(.stop 127 t15115 t14931))))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15113 t14929)
(.stop 191 t15113 t14930))
(.left false 781250000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15114 t14929)
(.stop 159 t15114 t14930))
(.right false 300125000000000000000000000
(.stop 127 t15115 t14929)
(.stop 159 t15115 t14930)))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t15119 t14932)
(.stop 95 t15117 t14932))
(.left false 781250000000000000000000000
(.stop 95 t15120 t14932)
(.stop 95 t15118 t14932)))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15119 t14931)
(.stop 127 t15117 t14931))
(.left false 781250000000000000000000000
(.stop 127 t15120 t14931)
(.stop 127 t15118 t14931))))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15119 t14929)
(.stop 159 t15119 t14930))
(.right false 300125000000000000000000000
(.stop 159 t15117 t14929)
(.stop 191 t15117 t14930)))
(.left false 781250000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15120 t14929)
(.stop 159 t15120 t14930))
(.right false 300125000000000000000000000
(.stop 127 t15118 t14929)
(.stop 159 t15118 t14930))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t14932)
(.left false 843750000000000000000000000
(.stop 127 t15122 t14932)
(.stop 127 t15124 t14932)))
(.left true 663256835937500000000000000
(.stop 127 t15140 t14931)
(.left false 843750000000000000000000000
(.stop 127 t15122 t14931)
(.stop 159 t15124 t14931))))
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15140 t14929)
(.left false 843750000000000000000000000
(.stop 159 t15122 t14929)
(.stop 159 t15124 t14929)))
(.left true 663256835937500000000000000
(.stop 191 t15140 t14930)
(.left false 843750000000000000000000000
(.stop 159 t15122 t14930)
(.stop 159 t15124 t14930)))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t14932)
(.stop 127 t15132 t14932))
(.left true 767670898437500000000000000
(.stop 127 t15133 t14932)
(.stop 127 t15136 t14932)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t14931)
(.right false 300125000000000000000000000
(.stop 127 t15133 t15144)
(.stop 127 t15133 t15145)))
(.left false 843750000000000000000000000
(.stop 159 t15132 t14931)
(.right false 300125000000000000000000000
(.stop 127 t15136 t15144)
(.stop 127 t15136 t15145)))))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t15131 t14929)
(.stop 191 t15131 t14930))
(.right false 300125000000000000000000000
(.stop 191 t15133 t14929)
(.stop 255 t15133 t14930)))
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t15132 t14929)
(.stop 191 t15132 t14930))
(.right false 300125000000000000000000000
(.stop 159 t15136 t14929)
(.stop 191 t15136 t14930))))))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t14869)
(.stop 95 t15147 t14869))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14869)
(.stop 95 t15149 t14869)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t14870)
(.right true 105000000000000000000000000
(.stop 127 t15147 t15112)
(.stop 127 t15147 t15111)))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14870)
(.right true 105000000000000000000000000
(.stop 127 t15149 t15112)
(.stop 127 t15149 t15111)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15150 t14869)
(.stop 127 t15151 t14869))
(.left true 663256835937500000000000000
(.stop 95 t15152 t14869)
(.stop 159 t15153 t14869)))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15150 t15112)
(.right false 128625000000000000000000000
(.stop 127 t15151 t15129)
(.stop 127 t15151 t15130)))
(.left true 663256835937500000000000000
(.stop 127 t15152 t15112)
(.right false 128625000000000000000000000
(.stop 127 t15153 t15129)
(.stop 127 t15153 t15130))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t15154 t15126)
(.left true 663256835937500000000000000
(.stop 95 t15152 t15126)
(.stop 127 t15153 t15126)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15150 t15128)
(.stop 127 t15151 t15128))
(.stop 255 t15155 t15128)))))
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t15156 t15134)
(.stop 127 t15156 t15135))
(.right false 42875000000000000000000000
(.stop 127 t15157 t15134)
(.stop 127 t15157 t15135)))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t15158 t15134)
(.left true 740677490234375000000000000
(.stop 127 t15159 t15135)
(.stop 127 t15160 t15135)))
(.right false 42875000000000000000000000
(.stop 127 t15161 t15134)
(.left true 795257568359375000000000000
(.stop 127 t15162 t15135)
(.stop 127 t15163 t15135)))))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15156 t15129)
(.stop 127 t15156 t15126))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15156 t15165)
(.stop 127 t15156 t15164))
(.stop 127 t15156 t15128)))
(.right false 128625000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15157 t15129)
(.stop 127 t15157 t15126))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15157 t15165)
(.stop 127 t15157 t15164))
(.stop 127 t15157 t15128))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t15159 t15129)
(.stop 127 t15160 t15129))
(.right true 61250000000000000000000000
(.stop 127 t15158 t15165)
(.stop 127 t15158 t15164)))
(.right false 128625000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t15162 t15129)
(.stop 127 t15163 t15129))
(.right true 61250000000000000000000000
(.stop 127 t15161 t15165)
(.stop 127 t15161 t15164))))
(.right false 128625000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15158 t15126)
(.stop 127 t15161 t15126))
(.left true 767670898437500000000000000
(.stop 127 t15158 t15128)
(.stop 127 t15161 t15128)))))))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15166 t14869)
(.right false 42875000000000000000000000
(.stop 95 t15167 t15134)
(.stop 127 t15167 t15135)))
(.left true 663256835937500000000000000
(.stop 95 t15168 t14869)
(.stop 159 t15169 t14869)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t15170 t15134)
(.left false 953125000000000000000000000
(.stop 127 t15171 t15135)
(.stop 127 t15172 t15135)))
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15134)
(.stop 127 t15174 t15134))
(.left false 953125000000000000000000000
(.stop 127 t15173 t15135)
(.stop 127 t15174 t15135))))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t15175 t15134)
(.left false 984375000000000000000000000
(.stop 127 t15176 t15135)
(.stop 127 t15177 t15135)))
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15178 t15134)
(.stop 127 t15179 t15134))
(.left false 984375000000000000000000000
(.stop 159 t15178 t15135)
(.left true 795257568359375000000000000
(.stop 127 t15180 t15135)
(.stop 127 t15181 t15135)))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t15112)
(.right false 128625000000000000000000000
(.stop 127 t15167 t15129)
(.stop 127 t15167 t15130)))
(.left true 663256835937500000000000000
(.stop 127 t15168 t15112)
(.right false 128625000000000000000000000
(.stop 127 t15169 t15129)
(.stop 127 t15169 t15130))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15182 t15126)
(.stop 127 t15183 t15126))
(.left false 968750000000000000000000000
(.stop 159 t15182 t15128)
(.stop 127 t15183 t15128))))
(.left false 968750000000000000000000000
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15171 t15129)
(.stop 127 t15172 t15129))
(.right true 61250000000000000000000000
(.stop 127 t15170 t15165)
(.stop 127 t15170 t15164)))
(.right false 128625000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15129)
(.stop 159 t15174 t15129))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15165)
(.stop 127 t15174 t15165))
(.stop 127 t15184 t15164))))
(.right false 128625000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15170 t15126)
(.stop 127 t15184 t15126))
(.left true 767670898437500000000000000
(.stop 127 t15170 t15128)
(.stop 127 t15184 t15128))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15176 t15129)
(.stop 127 t15177 t15129))
(.right true 61250000000000000000000000
(.stop 159 t15175 t15165)
(.stop 127 t15175 t15164)))
(.right false 128625000000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t15186 t15129)
(.stop 127 t15187 t15129))
(.left true 795257568359375000000000000
(.stop 127 t15180 t15129)
(.stop 127 t15181 t15129)))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15178 t15165)
(.stop 127 t15179 t15165))
(.stop 127 t15185 t15164))))
(.right false 128625000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15175 t15126)
(.stop 127 t15185 t15126))
(.left true 767670898437500000000000000
(.stop 127 t15175 t15128)
(.stop 127 t15185 t15128)))))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t14875)
(.right true 61250000000000000000000000
(.stop 95 t15147 t15138)
(.stop 127 t15147 t15137)))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14875)
(.right true 61250000000000000000000000
(.stop 95 t15149 t15138)
(.stop 127 t15149 t15137))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t14874)
(.right false 214375000000000000000000000
(.stop 127 t15147 t14925)
(.stop 127 t15147 t14926)))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14874)
(.stop 255 t15149 t14874))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t14879)
(.right true 61250000000000000000000000
(.stop 127 t15147 t14932)
(.stop 127 t15147 t14931)))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14879)
(.right true 61250000000000000000000000
(.stop 127 t15149 t14932)
(.stop 127 t15149 t14931))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t14877)
(.right false 300125000000000000000000000
(.stop 127 t15147 t14929)
(.stop 159 t15147 t14930)))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14877)
(.stop 159 t15149 t14877)))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15150 t15138)
(.stop 127 t15151 t15138))
(.left true 663256835937500000000000000
(.stop 95 t15152 t15138)
(.stop 127 t15153 t15138)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15150 t15137)
(.stop 159 t15151 t15137))
(.left true 663256835937500000000000000
(.stop 127 t15152 t15137)
(.stop 191 t15153 t15137))))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15150 t14925)
(.stop 127 t15151 t14925))
(.stop 255 t15155 t14925))
(.left true 663256835937500000000000000
(.stop 127 t15188 t14926)
(.left false 906250000000000000000000000
(.stop 127 t15151 t14926)
(.stop 127 t15153 t14926)))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t15156 t15189)
(.stop 127 t15156 t15190))
(.right false 214375000000000000000000000
(.stop 127 t15156 t15142)
(.stop 127 t15156 t15143)))
(.right true 61250000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t15191 t15138)
(.stop 127 t15192 t15138))
(.right false 214375000000000000000000000
(.stop 127 t15157 t15142)
(.stop 127 t15157 t15143))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 159 t15158 t15189)
(.stop 191 t15158 t15190))
(.left true 795257568359375000000000000
(.right false 214375000000000000000000000
(.stop 127 t15162 t15189)
(.stop 127 t15162 t15190))
(.left false 921875000000000000000000000
(.stop 127 t15193 t15138)
(.stop 127 t15194 t15138))))
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t15158 t15142)
(.stop 127 t15158 t15143))
(.right false 214375000000000000000000000
(.stop 127 t15161 t15142)
(.stop 127 t15161 t15143)))))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15156 t14925)
(.stop 127 t15157 t14925))
(.left true 767670898437500000000000000
(.stop 159 t15158 t14925)
(.stop 159 t15161 t14925)))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15156 t14926)
(.stop 159 t15157 t14926))
(.left true 767670898437500000000000000
(.stop 159 t15158 t14926)
(.stop 159 t15161 t14926))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15166 t15138)
(.stop 127 t15167 t15138))
(.left true 663256835937500000000000000
(.stop 95 t15168 t15138)
(.stop 127 t15169 t15138)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t15137)
(.stop 159 t15167 t15137))
(.left true 663256835937500000000000000
(.stop 127 t15168 t15137)
(.stop 159 t15169 t15137))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15182 t14925)
(.stop 159 t15183 t14925))
(.left false 968750000000000000000000000
(.stop 191 t15182 t14926)
(.stop 159 t15183 t14926))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 159 t15170 t15189)
(.left true 740677490234375000000000000
(.stop 127 t15195 t15190)
(.stop 127 t15196 t15190)))
(.right false 214375000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15189)
(.stop 127 t15174 t15189))
(.left false 953125000000000000000000000
(.stop 127 t15173 t15190)
(.stop 127 t15174 t15190))))
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t15170 t15142)
(.stop 159 t15170 t15143))
(.right false 214375000000000000000000000
(.stop 127 t15184 t15142)
(.stop 159 t15184 t15143))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15176 t15189)
(.stop 127 t15177 t15189))
(.left false 984375000000000000000000000
(.stop 127 t15176 t15190)
(.stop 127 t15177 t15190)))
(.left false 984375000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t15178 t15189)
(.stop 159 t15178 t15190))
(.right false 214375000000000000000000000
(.stop 127 t15179 t15189)
(.stop 159 t15179 t15190))))
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t15175 t15142)
(.stop 127 t15175 t15143))
(.right false 214375000000000000000000000
(.stop 159 t15185 t15142)
(.stop 159 t15185 t15143)))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15170 t14925)
(.stop 159 t15184 t14925))
(.left true 767670898437500000000000000
(.stop 127 t15175 t14925)
(.stop 159 t15185 t14925)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15170 t14926)
(.stop 159 t15184 t14926))
(.left true 767670898437500000000000000
(.stop 159 t15175 t14926)
(.stop 159 t15185 t14926)))))))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15150 t14932)
(.stop 127 t15151 t14932))
(.left true 663256835937500000000000000
(.stop 95 t15152 t14932)
(.stop 127 t15153 t14932)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15150 t14931)
(.stop 159 t15151 t14931))
(.left true 663256835937500000000000000
(.stop 127 t15152 t14931)
(.stop 159 t15153 t14931))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15156 t15200)
(.stop 127 t15156 t15199))
(.right true 32812500000000000000000000
(.stop 127 t15157 t15200)
(.stop 127 t15157 t15199)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15158 t15200)
(.stop 127 t15158 t15199))
(.right true 32812500000000000000000000
(.stop 127 t15161 t15200)
(.stop 127 t15161 t15199))))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15156 t15144)
(.stop 159 t15156 t15145))
(.right false 300125000000000000000000000
(.stop 127 t15157 t15144)
(.stop 127 t15157 t15145)))
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15158 t15144)
(.stop 159 t15158 t15145))
(.right false 300125000000000000000000000
(.stop 159 t15161 t15144)
(.stop 159 t15161 t15145))))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t14929)
(.left false 906250000000000000000000000
(.stop 159 t15151 t14929)
(.stop 159 t15153 t14929)))
(.left true 663256835937500000000000000
(.stop 159 t15188 t14930)
(.left false 906250000000000000000000000
(.stop 159 t15151 t14930)
(.stop 159 t15153 t14930))))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t15156 t14929)
(.right true 131250000000000000000000000
(.stop 159 t15156 t15198)
(.stop 159 t15156 t15197)))
(.right false 300125000000000000000000000
(.stop 191 t15158 t14929)
(.stop 319 t15158 t14930)))
(.left false 906250000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t15157 t14929)
(.stop 255 t15157 t14930))
(.right false 300125000000000000000000000
(.stop 191 t15161 t14929)
(.stop 191 t15161 t14930))))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15166 t14932)
(.stop 127 t15167 t14932))
(.left true 663256835937500000000000000
(.stop 95 t15168 t14932)
(.stop 127 t15169 t14932)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t14931)
(.stop 159 t15167 t14931))
(.left true 663256835937500000000000000
(.stop 127 t15168 t14931)
(.stop 127 t15169 t14931))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15170 t15200)
(.stop 127 t15170 t15199))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15200)
(.stop 127 t15174 t15200))
(.stop 159 t15184 t15199)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 159 t15175 t15200)
(.stop 127 t15175 t15199))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15178 t15200)
(.stop 127 t15179 t15200))
(.stop 159 t15185 t15199))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15170 t15144)
(.stop 159 t15170 t15145))
(.right false 300125000000000000000000000
(.stop 159 t15184 t15144)
(.stop 159 t15184 t15145)))
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15175 t15144)
(.stop 127 t15175 t15145))
(.right false 300125000000000000000000000
(.stop 159 t15185 t15144)
(.stop 159 t15185 t15145))))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t15182 t14929)
(.stop 159 t15183 t14929))
(.left true 663256835937500000000000000
(.stop 159 t15201 t14930)
(.left false 968750000000000000000000000
(.stop 159 t15167 t14930)
(.stop 127 t15169 t14930))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 191 t15170 t14929)
(.stop 191 t15170 t14930))
(.right false 300125000000000000000000000
(.stop 191 t15184 t14929)
(.stop 191 t15184 t14930)))
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15175 t14929)
(.stop 159 t15175 t14930))
(.right false 300125000000000000000000000
(.stop 159 t15185 t14929)
(.stop 191 t15185 t14930)))))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14883)
(.stop 159 t15108 t14883))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14883)
(.right false 428750000000000000000000000
(.stop 127 t15110 t15007)
(.stop 127 t15110 t14960))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t14882)
(.right false 428750000000000000000000000
(.stop 127 t15108 t14886)
(.stop 127 t15108 t14887)))
(.left true 524433593750000000000000000
(.stop 127 t15109 t14882)
(.right false 428750000000000000000000000
(.stop 127 t15110 t14886)
(.stop 127 t15110 t14887)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t15107 t14684)
(.stop 127 t15109 t14684))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t15108 t14996)
(.stop 319 t15108 t14995))
(.right true 131250000000000000000000000
(.stop 191 t15110 t14996)
(.stop 191 t15110 t14995))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t15107 t14685)
(.stop 127 t15109 t14685))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t15108 t14998)
(.left true 568334960937500000000000000
(.stop 127 t15202 t14997)
(.stop 191 t15203 t14997)))
(.right true 131250000000000000000000000
(.stop 191 t15110 t14998)
(.stop 255 t15110 t14997))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15113 t15007)
(.stop 159 t15139 t15007))
(.left true 663256835937500000000000000
(.stop 127 t15113 t14960)
(.stop 159 t15139 t14960)))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15113 t14886)
(.left false 781250000000000000000000000
(.stop 127 t15114 t14886)
(.stop 127 t15115 t14886)))
(.left true 663256835937500000000000000
(.stop 159 t15113 t14887)
(.left false 781250000000000000000000000
(.stop 159 t15114 t14887)
(.stop 159 t15115 t14887)))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 428750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15119 t15007)
(.stop 127 t15117 t15007))
(.left false 781250000000000000000000000
(.stop 95 t15119 t14960)
(.stop 127 t15117 t14960)))
(.left false 781250000000000000000000000
(.stop 127 t15120 t14883)
(.right false 428750000000000000000000000
(.stop 95 t15118 t15007)
(.stop 127 t15118 t14960))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15119 t14886)
(.stop 159 t15117 t14886))
(.left false 781250000000000000000000000
(.stop 127 t15120 t14886)
(.stop 127 t15118 t14886)))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15119 t14887)
(.stop 159 t15117 t14887))
(.left false 781250000000000000000000000
(.stop 127 t15120 t14887)
(.stop 159 t15118 t14887))))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t15007)
(.left false 843750000000000000000000000
(.stop 127 t15122 t15007)
(.stop 127 t15124 t15007)))
(.left true 663256835937500000000000000
(.stop 127 t15140 t14960)
(.left false 843750000000000000000000000
(.stop 127 t15122 t14960)
(.stop 127 t15124 t14960))))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15140 t14886)
(.left false 843750000000000000000000000
(.stop 159 t15122 t14886)
(.stop 159 t15124 t14886)))
(.left true 663256835937500000000000000
(.stop 159 t15140 t14887)
(.left false 843750000000000000000000000
(.stop 159 t15122 t14887)
(.stop 159 t15124 t14887)))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t15007)
(.stop 127 t15132 t15007))
(.left true 767670898437500000000000000
(.stop 127 t15131 t14960)
(.stop 127 t15132 t14960)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15133 t15007)
(.stop 127 t15136 t15007))
(.left true 767670898437500000000000000
(.stop 159 t15133 t14960)
(.stop 159 t15136 t14960))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t14886)
(.stop 191 t15133 t14886))
(.left false 843750000000000000000000000
(.stop 159 t15132 t14886)
(.stop 191 t15136 t14886)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t14887)
(.stop 191 t15133 t14887))
(.left false 843750000000000000000000000
(.stop 159 t15132 t14887)
(.stop 159 t15136 t14887)))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t15204 t14996)
(.stop 159 t15205 t14996))
(.left false 781250000000000000000000000
(.stop 191 t15204 t14995)
(.stop 159 t15205 t14995)))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t15114 t14996)
(.stop 359 t15114 t14995))
(.right true 131250000000000000000000000
(.stop 255 t15115 t14996)
(.stop 319 t15115 t14995))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15204 t14998)
(.stop 159 t15205 t14998))
(.left false 781250000000000000000000000
(.stop 359 t15114 t14998)
(.stop 255 t15115 t14998)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15204 t14997)
(.stop 191 t15205 t14997))
(.left false 781250000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t15114 t15005)
(.stop 255 t15114 t15006))
(.stop 359 t15115 t14997)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t15119 t14996)
(.stop 319 t15119 t14995))
(.right true 131250000000000000000000000
(.stop 255 t15117 t14996)
(.right false 385875000000000000000000000
(.stop 159 t15117 t15206)
(.stop 191 t15117 t15207))))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t15120 t14996)
(.stop 255 t15120 t14995))
(.right true 131250000000000000000000000
(.stop 191 t15118 t14996)
(.stop 319 t15118 t14995))))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 319 t15119 t14998)
(.right false 471625000000000000000000000
(.stop 191 t15119 t15005)
(.stop 255 t15119 t15006)))
(.right true 131250000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t15117 t15208)
(.stop 191 t15117 t15209))
(.right false 471625000000000000000000000
(.stop 255 t15117 t15005)
(.stop 255 t15117 t15006))))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t15120 t14998)
(.right false 471625000000000000000000000
(.stop 191 t15120 t15005)
(.stop 191 t15120 t15006)))
(.right true 131250000000000000000000000
(.stop 255 t15118 t14998)
(.right false 471625000000000000000000000
(.stop 191 t15118 t15005)
(.stop 255 t15118 t15006)))))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15140 t14996)
(.left false 843750000000000000000000000
(.stop 191 t15122 t14996)
(.stop 191 t15124 t14996)))
(.left true 663256835937500000000000000
(.stop 255 t15140 t14995)
(.left false 843750000000000000000000000
(.stop 255 t15122 t14995)
(.stop 255 t15124 t14995))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15140 t14998)
(.left false 843750000000000000000000000
(.stop 255 t15122 t14998)
(.stop 191 t15124 t14998)))
(.left true 663256835937500000000000000
(.stop 255 t15140 t14997)
(.left false 843750000000000000000000000
(.stop 255 t15122 t14997)
(.stop 255 t15124 t14997)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 319 t15131 t14996)
(.right false 385875000000000000000000000
(.stop 191 t15131 t15206)
(.stop 191 t15131 t15207)))
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t15133 t15210)
(.stop 191 t15133 t15211))
(.right false 385875000000000000000000000
(.stop 191 t15133 t15206)
(.stop 191 t15133 t15207))))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t15132 t14996)
(.stop 319 t15132 t14995))
(.right true 131250000000000000000000000
(.stop 255 t15136 t14996)
(.stop 319 t15136 t14995))))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 843750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t15131 t15208)
(.stop 191 t15131 t15209))
(.stop 319 t15133 t14998))
(.left false 843750000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t15131 t15005)
(.stop 255 t15131 t15006))
(.stop 319 t15133 t14997)))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t15132 t14998)
(.stop 319 t15132 t14997))
(.right true 131250000000000000000000000
(.stop 255 t15136 t14998)
(.stop 255 t15136 t14997)))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14832)
(.stop 127 t15108 t14832))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14832)
(.stop 127 t15110 t14832)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t14831)
(.right false 600250000000000000000000000
(.stop 159 t15108 t14969)
(.stop 159 t15108 t14970)))
(.left true 524433593750000000000000000
(.stop 127 t15109 t14831)
(.right false 600250000000000000000000000
(.stop 159 t15110 t14969)
(.stop 159 t15110 t14970)))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t15107 t14889)
(.stop 159 t15109 t14889))
(.left false 812500000000000000000000000
(.stop 255 t15107 t14888)
(.stop 159 t15109 t14888)))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t15108 t14980)
(.stop 359 t15108 t14968))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t15202 t14979)
(.stop 191 t15203 t14979))
(.left true 568334960937500000000000000
(.stop 159 t15202 t14967)
(.stop 255 t15203 t14967))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t15110 t14980)
(.stop 191 t15110 t14968))
(.right false 600250000000000000000000000
(.stop 255 t15110 t14979)
(.stop 255 t15110 t14967))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15113 t14832)
(.left false 781250000000000000000000000
(.stop 127 t15114 t14832)
(.right false 600250000000000000000000000
(.stop 127 t15115 t15226)
(.stop 127 t15115 t15227))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15113 t14969)
(.left false 781250000000000000000000000
(.stop 159 t15114 t14969)
(.stop 159 t15115 t14969)))
(.left true 663256835937500000000000000
(.stop 159 t15113 t14970)
(.left false 781250000000000000000000000
(.stop 159 t15114 t14970)
(.stop 159 t15115 t14970)))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15119 t14832)
(.right false 600250000000000000000000000
(.stop 127 t15117 t15226)
(.stop 127 t15117 t15227)))
(.left false 781250000000000000000000000
(.stop 127 t15120 t14832)
(.right false 600250000000000000000000000
(.stop 127 t15118 t15226)
(.stop 127 t15118 t15227))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15119 t14969)
(.stop 159 t15117 t14969))
(.left false 781250000000000000000000000
(.stop 159 t15120 t14969)
(.stop 159 t15118 t14969)))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15119 t14970)
(.stop 159 t15117 t14970))
(.left false 781250000000000000000000000
(.stop 159 t15120 t14970)
(.stop 159 t15118 t14970))))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t15121 t14832)
(.stop 127 t15123 t14832))
(.left false 843750000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t15122 t15226)
(.stop 127 t15122 t15227))
(.right false 600250000000000000000000000
(.stop 127 t15124 t15226)
(.stop 127 t15124 t15227))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15140 t14969)
(.left false 843750000000000000000000000
(.stop 159 t15122 t14969)
(.stop 159 t15124 t14969)))
(.left true 663256835937500000000000000
(.stop 159 t15140 t14970)
(.left false 843750000000000000000000000
(.stop 159 t15122 t14970)
(.stop 159 t15124 t14970)))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t15131 t15226)
(.stop 127 t15131 t15227))
(.right false 600250000000000000000000000
(.stop 127 t15132 t15226)
(.stop 127 t15132 t15227)))
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15133 t15229)
(.stop 127 t15133 t15228))
(.right true 32812500000000000000000000
(.stop 127 t15133 t15231)
(.stop 127 t15133 t15230)))
(.right false 600250000000000000000000000
(.stop 159 t15136 t15226)
(.right true 32812500000000000000000000
(.stop 127 t15136 t15231)
(.stop 127 t15136 t15230)))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t14969)
(.stop 159 t15133 t14969))
(.left false 843750000000000000000000000
(.stop 159 t15132 t14969)
(.stop 159 t15136 t14969)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t14970)
(.stop 159 t15133 t14970))
(.left false 843750000000000000000000000
(.stop 159 t15132 t14970)
(.stop 159 t15136 t14970)))))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15204 t14980)
(.stop 159 t15205 t14980))
(.left false 781250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t15114 t15051)
(.stop 255 t15114 t15050))
(.stop 255 t15115 t14980)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t15204 t14979)
(.stop 191 t15205 t14979))
(.left false 781250000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t15114 t15010)
(.stop 319 t15114 t15011))
(.right false 557375000000000000000000000
(.stop 255 t15115 t15010)
(.stop 255 t15115 t15011)))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15204 t14968)
(.stop 191 t15205 t14968))
(.left false 781250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t15114 t15021)
(.stop 255 t15114 t15020))
(.stop 359 t15115 t14968)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t15204 t14967)
(.stop 255 t15205 t14967))
(.left false 781250000000000000000000000
(.left true 688470458984375000000000000
(.stop 255 t15212 t14967)
(.right false 643125000000000000000000000
(.stop 255 t15213 t14981)
(.stop 255 t15213 t14982)))
(.left true 688470458984375000000000000
(.stop 255 t15214 t14967)
(.stop 255 t15215 t14967))))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15140 t14980)
(.left false 843750000000000000000000000
(.stop 255 t15122 t14980)
(.stop 191 t15124 t14980)))
(.left true 663256835937500000000000000
(.stop 255 t15140 t14968)
(.left false 843750000000000000000000000
(.stop 255 t15122 t14968)
(.stop 191 t15124 t14968))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15140 t14979)
(.left false 843750000000000000000000000
(.stop 255 t15122 t14979)
(.stop 255 t15124 t14979)))
(.left true 663256835937500000000000000
(.stop 255 t15140 t14967)
(.left false 843750000000000000000000000
(.stop 255 t15122 t14967)
(.stop 255 t15124 t14967))))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t15119 t15051)
(.stop 255 t15119 t15050))
(.right true 120312500000000000000000000
(.stop 159 t15117 t15051)
(.stop 255 t15117 t15050)))
(.left false 781250000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t15119 t15010)
(.stop 359 t15119 t15011))
(.right false 557375000000000000000000000
(.stop 255 t15117 t15010)
(.stop 319 t15117 t15011))))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.left true 795257568359375000000000000
(.stop 191 t15216 t14980)
(.stop 159 t15217 t14980))
(.left true 795257568359375000000000000
(.stop 319 t15216 t14979)
(.stop 191 t15217 t14979)))
(.right true 131250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t15118 t15051)
(.stop 191 t15118 t15050))
(.right false 557375000000000000000000000
(.stop 255 t15118 t15010)
(.stop 255 t15118 t15011)))))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t15119 t15021)
(.stop 319 t15119 t15020))
(.right true 120312500000000000000000000
(.stop 191 t15117 t15021)
(.stop 255 t15117 t15020)))
(.left false 781250000000000000000000000
(.left true 740677490234375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15218 t14981)
(.stop 319 t15218 t14982))
(.right false 643125000000000000000000000
(.stop 255 t15219 t14981)
(.stop 319 t15219 t14982)))
(.left true 740677490234375000000000000
(.stop 319 t15220 t14967)
(.stop 319 t15221 t14967))))
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t15120 t15021)
(.stop 319 t15120 t15020))
(.right true 120312500000000000000000000
(.stop 159 t15118 t15021)
(.stop 255 t15118 t15020)))
(.left false 781250000000000000000000000
(.left true 795257568359375000000000000
(.right false 643125000000000000000000000
(.stop 255 t15216 t14981)
(.stop 255 t15216 t14982))
(.stop 255 t15217 t14967))
(.left true 795257568359375000000000000
(.stop 319 t15222 t14967)
(.stop 255 t15223 t14967))))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t15131 t15051)
(.stop 191 t15131 t15050))
(.stop 319 t15133 t14980))
(.left false 843750000000000000000000000
(.stop 255 t15132 t14980)
(.stop 255 t15136 t14980)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t15131 t15010)
(.stop 255 t15131 t15011))
(.stop 319 t15133 t14979))
(.left false 843750000000000000000000000
(.stop 359 t15132 t14979)
(.stop 255 t15136 t14979))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t15131 t15021)
(.stop 255 t15131 t15020))
(.stop 255 t15133 t14968))
(.left false 843750000000000000000000000
(.stop 319 t15132 t14968)
(.stop 255 t15136 t14968)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.left true 740677490234375000000000000
(.stop 255 t15224 t14967)
(.stop 255 t15225 t14967))
(.stop 319 t15133 t14967))
(.left false 843750000000000000000000000
(.stop 359 t15132 t14967)
(.stop 255 t15136 t14967))))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t14883)
(.right false 428750000000000000000000000
(.stop 127 t15147 t15007)
(.stop 127 t15147 t14960)))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14883)
(.right false 428750000000000000000000000
(.stop 127 t15149 t15007)
(.stop 127 t15149 t14960))))
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t14886)
(.stop 127 t15147 t14886))
(.left true 524433593750000000000000000
(.stop 95 t15146 t14887)
(.stop 127 t15147 t14887)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15148 t14886)
(.stop 127 t15149 t14886))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14887)
(.stop 127 t15149 t14887)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t15146 t14684)
(.stop 127 t15148 t14684))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15147 t14996)
(.stop 159 t15147 t14995))
(.right true 131250000000000000000000000
(.stop 127 t15149 t14996)
(.stop 127 t15149 t14995))))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t15146 t14685)
(.stop 127 t15148 t14685))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15147 t14998)
(.stop 159 t15147 t14997))
(.right true 131250000000000000000000000
(.stop 159 t15149 t14998)
(.stop 159 t15149 t14997))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15150 t15007)
(.stop 127 t15151 t15007))
(.left true 663256835937500000000000000
(.stop 127 t15152 t15007)
(.stop 127 t15153 t15007)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15150 t14960)
(.stop 127 t15151 t14960))
(.left true 663256835937500000000000000
(.stop 127 t15152 t14960)
(.stop 159 t15153 t14960))))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t14886)
(.left false 906250000000000000000000000
(.stop 159 t15151 t14886)
(.stop 159 t15153 t14886)))
(.left true 663256835937500000000000000
(.stop 159 t15188 t14887)
(.left false 906250000000000000000000000
(.stop 159 t15151 t14887)
(.stop 159 t15153 t14887)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15156 t15236)
(.stop 127 t15156 t15235))
(.right true 32812500000000000000000000
(.stop 127 t15157 t15236)
(.stop 127 t15157 t15235)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15156 t15238)
(.stop 127 t15156 t15237))
(.right true 32812500000000000000000000
(.stop 127 t15157 t15238)
(.stop 127 t15157 t15237))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15158 t15236)
(.stop 127 t15158 t15235))
(.right true 32812500000000000000000000
(.stop 127 t15161 t15236)
(.stop 127 t15161 t15235)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15158 t15238)
(.stop 127 t15158 t15237))
(.right true 32812500000000000000000000
(.stop 127 t15161 t15238)
(.stop 127 t15161 t15237)))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t15156 t15234)
(.stop 159 t15156 t15233))
(.stop 255 t15157 t14886))
(.left true 767670898437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t15158 t15234)
(.stop 159 t15158 t15233))
(.right true 85312500000000000000000000
(.stop 127 t15161 t15234)
(.stop 159 t15161 t15233))))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t15156 t14887)
(.stop 191 t15157 t14887))
(.left true 767670898437500000000000000
(.stop 255 t15158 t14887)
(.stop 191 t15161 t14887))))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t15007)
(.stop 159 t15167 t15007))
(.left true 663256835937500000000000000
(.stop 127 t15168 t15007)
(.stop 127 t15169 t15007)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t14960)
(.stop 159 t15167 t14960))
(.left true 663256835937500000000000000
(.stop 127 t15168 t14960)
(.stop 159 t15169 t14960))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t14886)
(.stop 159 t15167 t14886))
(.stop 191 t15183 t14886))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t14887)
(.stop 159 t15167 t14887))
(.stop 159 t15183 t14887))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15170 t15236)
(.stop 127 t15170 t15235))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15236)
(.stop 127 t15174 t15236))
(.stop 127 t15184 t15235)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 159 t15170 t15238)
(.stop 127 t15170 t15237))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15238)
(.stop 127 t15174 t15238))
(.stop 127 t15184 t15237))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 159 t15175 t15236)
(.stop 127 t15175 t15235))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15178 t15236)
(.stop 127 t15179 t15236))
(.stop 127 t15185 t15235)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 159 t15175 t15238)
(.stop 127 t15175 t15237))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15178 t15238)
(.stop 127 t15179 t15238))
(.stop 127 t15185 t15237)))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t15170 t15234)
(.stop 159 t15170 t15233))
(.right true 85312500000000000000000000
(.stop 127 t15184 t15234)
(.stop 159 t15184 t15233)))
(.left true 767670898437500000000000000
(.stop 191 t15175 t14886)
(.stop 319 t15185 t14886)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t15170 t14887)
(.stop 191 t15184 t14887))
(.left true 767670898437500000000000000
(.stop 159 t15175 t14887)
(.stop 159 t15185 t14887)))))))
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t14996)
(.left false 906250000000000000000000000
(.stop 191 t15151 t14996)
(.stop 159 t15153 t14996)))
(.left true 663256835937500000000000000
(.stop 191 t15188 t14995)
(.left false 906250000000000000000000000
(.stop 191 t15151 t14995)
(.stop 191 t15153 t14995))))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 906250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t15156 t15210)
(.stop 191 t15156 t15211))
(.stop 255 t15158 t14996))
(.left false 906250000000000000000000000
(.stop 319 t15156 t14995)
(.stop 255 t15158 t14995)))
(.left false 906250000000000000000000000
(.right true 131250000000000000000000000
(.stop 319 t15157 t14996)
(.stop 255 t15157 t14995))
(.right true 131250000000000000000000000
(.stop 255 t15161 t14996)
(.stop 255 t15161 t14995)))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t14998)
(.left false 906250000000000000000000000
(.stop 191 t15151 t14998)
(.stop 159 t15153 t14998)))
(.left true 663256835937500000000000000
(.stop 191 t15188 t14997)
(.left false 906250000000000000000000000
(.stop 191 t15151 t14997)
(.stop 191 t15153 t14997))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15156 t14998)
(.stop 255 t15158 t14998))
(.left false 906250000000000000000000000
(.stop 255 t15157 t14998)
(.stop 191 t15161 t14998)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15156 t14997)
(.stop 255 t15158 t14997))
(.left false 906250000000000000000000000
(.stop 255 t15157 t14997)
(.stop 255 t15161 t14997))))))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15201 t14996)
(.stop 319 t15232 t14996))
(.left true 663256835937500000000000000
(.stop 159 t15201 t14995)
(.stop 255 t15232 t14995)))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t15170 t14996)
(.stop 191 t15175 t14996))
(.left false 968750000000000000000000000
(.stop 191 t15170 t14995)
(.stop 191 t15175 t14995)))
(.left false 968750000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t15184 t14996)
(.stop 255 t15184 t14995))
(.right true 131250000000000000000000000
(.stop 191 t15185 t14996)
(.stop 191 t15185 t14995)))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15201 t14998)
(.stop 255 t15232 t14998))
(.left true 663256835937500000000000000
(.stop 159 t15201 t14997)
(.stop 255 t15232 t14997)))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t15170 t14998)
(.stop 159 t15175 t14998))
(.left false 968750000000000000000000000
(.stop 191 t15184 t14998)
(.stop 191 t15185 t14998)))
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t15170 t14997)
(.stop 159 t15175 t14997))
(.left false 968750000000000000000000000
(.stop 191 t15184 t14997)
(.stop 191 t15185 t14997)))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t14832)
(.stop 159 t15147 t14832))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14832)
(.stop 159 t15149 t14832)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t14831)
(.right false 600250000000000000000000000
(.stop 127 t15147 t14969)
(.stop 127 t15147 t14970)))
(.left true 524433593750000000000000000
(.stop 127 t15148 t14831)
(.stop 159 t15149 t14831))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 359 t15239 t14889)
(.left false 937500000000000000000000000
(.stop 159 t15146 t14888)
(.stop 127 t15148 t14888)))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t15147 t14980)
(.stop 159 t15147 t14968))
(.right false 600250000000000000000000000
(.stop 191 t15147 t14979)
(.stop 191 t15147 t14967)))
(.right true 131250000000000000000000000
(.stop 255 t15149 t14889)
(.right false 600250000000000000000000000
(.stop 159 t15149 t14979)
(.stop 159 t15149 t14967))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15150 t14832)
(.right false 600250000000000000000000000
(.stop 159 t15151 t15226)
(.stop 159 t15151 t15227)))
(.left true 663256835937500000000000000
(.stop 127 t15152 t14832)
(.right false 600250000000000000000000000
(.stop 159 t15153 t15226)
(.stop 191 t15153 t15227))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t14969)
(.left false 906250000000000000000000000
(.stop 159 t15151 t14969)
(.stop 159 t15153 t14969)))
(.left true 663256835937500000000000000
(.stop 159 t15188 t14970)
(.left false 906250000000000000000000000
(.stop 159 t15151 t14970)
(.stop 159 t15153 t14970)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15156 t15229)
(.stop 127 t15156 t15228))
(.right true 32812500000000000000000000
(.stop 127 t15156 t15231)
(.stop 127 t15156 t15230)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15157 t15229)
(.stop 127 t15157 t15228))
(.right true 32812500000000000000000000
(.stop 127 t15157 t15231)
(.stop 127 t15157 t15230))))
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15158 t15229)
(.stop 127 t15158 t15228))
(.right true 32812500000000000000000000
(.stop 127 t15158 t15231)
(.stop 127 t15158 t15230)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15161 t15229)
(.stop 127 t15161 t15228))
(.right true 32812500000000000000000000
(.stop 159 t15161 t15231)
(.stop 127 t15161 t15230)))))
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t15156 t14969)
(.stop 159 t15157 t14969))
(.left true 767670898437500000000000000
(.stop 191 t15158 t14969)
(.stop 159 t15161 t14969)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t15156 t14970)
(.stop 159 t15158 t14970))
(.left false 906250000000000000000000000
(.stop 159 t15157 t14970)
(.stop 159 t15161 t14970))))))
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t14832)
(.right true 32812500000000000000000000
(.stop 127 t15167 t15243)
(.stop 127 t15167 t15242)))
(.left true 663256835937500000000000000
(.stop 127 t15168 t14832)
(.right true 32812500000000000000000000
(.stop 127 t15169 t15243)
(.stop 127 t15169 t15242))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t15170 t15229)
(.stop 127 t15170 t15228))
(.right true 32812500000000000000000000
(.stop 159 t15170 t15231)
(.stop 127 t15170 t15230)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15229)
(.stop 127 t15174 t15229))
(.stop 127 t15184 t15228))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15231)
(.stop 127 t15174 t15231))
(.stop 127 t15184 t15230))))
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t15175 t15229)
(.stop 127 t15175 t15228))
(.right true 32812500000000000000000000
(.stop 159 t15175 t15231)
(.stop 127 t15175 t15230)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15178 t15229)
(.stop 127 t15179 t15229))
(.stop 127 t15185 t15228))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15178 t15231)
(.stop 127 t15179 t15231))
(.stop 127 t15185 t15230))))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t15182 t14969)
(.stop 159 t15183 t14969))
(.left false 968750000000000000000000000
(.stop 191 t15182 t14970)
(.stop 159 t15183 t14970)))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15170 t14969)
(.stop 159 t15184 t14969))
(.left true 767670898437500000000000000
(.stop 159 t15175 t14969)
(.stop 159 t15185 t14969)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15170 t14970)
(.stop 159 t15184 t14970))
(.left true 767670898437500000000000000
(.stop 159 t15175 t14970)
(.stop 159 t15185 t14970)))))))
(.left true 714277343750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t14980)
(.left false 906250000000000000000000000
(.stop 191 t15151 t14980)
(.stop 159 t15153 t14980)))
(.left true 663256835937500000000000000
(.stop 191 t15188 t14968)
(.left false 906250000000000000000000000
(.stop 191 t15151 t14968)
(.stop 159 t15153 t14968))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t14979)
(.left false 906250000000000000000000000
(.stop 191 t15151 t14979)
(.stop 191 t15153 t14979)))
(.left true 663256835937500000000000000
(.stop 191 t15188 t14967)
(.stop 359 t15240 t14967))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15201 t14980)
(.stop 191 t15232 t14980))
(.left true 663256835937500000000000000
(.stop 159 t15201 t14968)
(.stop 191 t15232 t14968)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15201 t14979)
(.stop 255 t15232 t14979))
(.left true 663256835937500000000000000
(.stop 159 t15201 t14967)
(.stop 255 t15232 t14967)))))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15156 t14980)
(.stop 191 t15158 t14980))
(.left false 906250000000000000000000000
(.stop 191 t15157 t14980)
(.stop 191 t15161 t14980)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15156 t14979)
(.stop 255 t15158 t14979))
(.left false 906250000000000000000000000
(.stop 255 t15157 t14979)
(.stop 191 t15161 t14979))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15156 t14968)
(.stop 191 t15158 t14968))
(.left false 906250000000000000000000000
(.stop 191 t15157 t14968)
(.stop 191 t15161 t14968)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15156 t14967)
(.stop 255 t15158 t14967))
(.left false 906250000000000000000000000
(.stop 255 t15157 t14967)
(.stop 191 t15161 t14967)))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t15170 t14980)
(.stop 159 t15175 t14980))
(.left false 968750000000000000000000000
(.stop 191 t15184 t14980)
(.stop 159 t15185 t14980)))
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t15170 t14968)
(.stop 159 t15175 t14968))
(.left false 968750000000000000000000000
(.stop 191 t15184 t14968)
(.stop 159 t15185 t14968))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 359 t15241 t14979)
(.left false 968750000000000000000000000
(.stop 191 t15184 t14979)
(.stop 191 t15185 t14979)))
(.left true 767670898437500000000000000
(.stop 319 t15241 t14967)
(.left false 968750000000000000000000000
(.stop 191 t15184 t14967)
(.stop 191 t15185 t14967))))))))))))
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t14869)
(.stop 95 t15245 t14869))
(.left false 781250000000000000000000000
(.stop 127 t15244 t14870)
(.left true 881577148437500000000000000
(.stop 95 t15246 t14870)
(.stop 95 t15247 t14870))))
(.stop 95 t15248 t14661))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15249 t14869)
(.stop 95 t15250 t14869))
(.left true 881577148437500000000000000
(.stop 127 t15251 t14869)
(.stop 95 t15252 t14869)))
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t15249 t14909)
(.stop 95 t15249 t14910))
(.stop 95 t15250 t14870))
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t15251 t14909)
(.stop 127 t15251 t14910))
(.stop 95 t15252 t14870))))
(.right false 85750000000000000000000000
(.stop 95 t15253 t14869)
(.stop 127 t15253 t14870))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t15244 t14875)
(.left true 881577148437500000000000000
(.stop 127 t15246 t14875)
(.stop 95 t15247 t14875)))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t15254 t14874)
(.stop 127 t15246 t14874))
(.stop 95 t15255 t14874)))
(.right true 105000000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t15254 t14879)
(.stop 127 t15246 t14879))
(.stop 127 t15255 t14879))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15254 t14877)
(.stop 159 t15246 t14877))
(.stop 127 t15255 t14877))))
(.right false 257250000000000000000000000
(.stop 95 t15248 t14677)
(.stop 159 t15248 t14679)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15249 t14875)
(.stop 95 t15250 t14875))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t15251 t15138)
(.stop 127 t15251 t15137))
(.stop 95 t15252 t14875)))
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t15249 t14874)
(.stop 95 t15250 t14874))
(.left true 881577148437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t15251 t14925)
(.stop 127 t15251 t14926))
(.stop 127 t15252 t14874))))
(.left false 843750000000000000000000000
(.stop 95 t15256 t14677)
(.stop 95 t15257 t14677)))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t15249 t14932)
(.stop 127 t15249 t14931))
(.stop 95 t15250 t14879))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t15251 t14932)
(.stop 127 t15251 t14931))
(.stop 127 t15252 t14879)))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t15249 t14877)
(.right false 300125000000000000000000000
(.stop 127 t15251 t14929)
(.stop 159 t15251 t14930)))
(.left false 843750000000000000000000000
(.stop 95 t15250 t14877)
(.stop 127 t15252 t14877))))
(.right true 105000000000000000000000000
(.stop 159 t15253 t14879)
(.stop 159 t15253 t14877))))))
(.left false 812500000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t15258 t14661)
(.left true 1207871093750000000000000000
(.stop 63 t15259 t14662)
(.stop 47 t15260 t14662)))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15261 t14661)
(.stop 47 t15262 t14661))
(.left true 1207871093750000000000000000
(.stop 95 t15261 t14662)
(.stop 47 t15262 t14662)))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t15263 t15007)
(.left false 781250000000000000000000000
(.stop 95 t15254 t14886)
(.stop 127 t15246 t14886)))
(.stop 127 t15255 t14948))
(.right true 61250000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t14960)
(.stop 127 t15245 t14960))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15254 t14887)
(.stop 127 t15246 t14887))
(.stop 127 t15255 t14887))))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15254 t14684)
(.stop 191 t15246 t14684))
(.stop 159 t15255 t14684))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15254 t14685)
(.right true 131250000000000000000000000
(.stop 159 t15246 t14998)
(.stop 159 t15246 t14997)))
(.stop 159 t15255 t14685))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15248 t14948)
(.stop 95 t15248 t14949))
(.right false 428750000000000000000000000
(.stop 95 t15248 t14684)
(.stop 127 t15248 t14685))))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.stop 95 t15249 t15007)
(.stop 95 t15249 t14960))
(.stop 95 t15250 t14883))
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t15251 t15007)
(.stop 127 t15251 t14960))
(.stop 127 t15252 t14883)))
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15249 t14886)
(.stop 95 t15250 t14886))
(.left true 881577148437500000000000000
(.stop 127 t15251 t14886)
(.stop 95 t15252 t14886)))
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15249 t14887)
(.stop 95 t15250 t14887))
(.left true 881577148437500000000000000
(.stop 127 t15251 t14887)
(.stop 127 t15252 t14887)))))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15249 t14996)
(.stop 191 t15249 t14995))
(.right true 131250000000000000000000000
(.stop 159 t15251 t14996)
(.stop 191 t15251 t14995)))
(.left false 843750000000000000000000000
(.stop 127 t15250 t14684)
(.stop 127 t15252 t14684)))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15249 t14998)
(.stop 191 t15249 t14997))
(.right true 131250000000000000000000000
(.stop 159 t15251 t14998)
(.stop 191 t15251 t14997)))
(.left false 843750000000000000000000000
(.stop 127 t15250 t14685)
(.stop 159 t15252 t14685)))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t15256 t14948)
(.stop 95 t15257 t14948))
(.left false 843750000000000000000000000
(.stop 95 t15256 t14949)
(.stop 127 t15257 t14949)))
(.right false 428750000000000000000000000
(.stop 159 t15253 t14684)
(.left true 1004975585937500000000000000
(.stop 127 t15264 t14685)
(.stop 95 t15265 t14685))))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t15254 t14832)
(.stop 127 t15246 t14832))
(.stop 95 t15255 t14832))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t15254 t14969)
(.stop 127 t15246 t14969))
(.left false 781250000000000000000000000
(.stop 127 t15254 t14970)
(.stop 127 t15246 t14970)))
(.left false 781250000000000000000000000
(.stop 95 t15266 t14831)
(.stop 127 t15247 t14831))))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15254 t14980)
(.stop 191 t15254 t14979))
(.right true 131250000000000000000000000
(.stop 159 t15246 t14980)
(.stop 191 t15246 t14979)))
(.stop 191 t15255 t14825))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15254 t14968)
(.stop 191 t15254 t14967))
(.right true 131250000000000000000000000
(.stop 159 t15246 t14968)
(.stop 191 t15246 t14967)))
(.left false 781250000000000000000000000
(.stop 127 t15266 t14826)
(.stop 127 t15247 t14826)))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15248 t14832)
(.stop 127 t15248 t14831))
(.right false 600250000000000000000000000
(.stop 127 t15248 t14825)
(.stop 127 t15248 t14826))))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15249 t14832)
(.stop 95 t15250 t14832))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t15251 t15226)
(.stop 127 t15251 t15227))
(.stop 127 t15252 t14832)))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t15249 t14969)
(.stop 159 t15251 t14969))
(.left false 843750000000000000000000000
(.stop 127 t15249 t14970)
(.stop 159 t15251 t14970)))
(.left false 843750000000000000000000000
(.stop 127 t15250 t14831)
(.stop 159 t15252 t14831))))
(.right true 61250000000000000000000000
(.stop 127 t15253 t14832)
(.left false 843750000000000000000000000
(.stop 95 t15256 t14831)
(.stop 127 t15257 t14831))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15249 t14980)
(.stop 191 t15249 t14979))
(.right true 131250000000000000000000000
(.stop 191 t15251 t14980)
(.stop 191 t15251 t14979)))
(.left false 843750000000000000000000000
(.stop 127 t15250 t14825)
(.stop 159 t15252 t14825)))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t15249 t14968)
(.stop 191 t15251 t14968))
(.left false 843750000000000000000000000
(.stop 191 t15249 t14967)
(.stop 191 t15251 t14967)))
(.left false 843750000000000000000000000
(.stop 159 t15250 t14826)
(.stop 159 t15252 t14826))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t15264 t14825)
(.stop 95 t15265 t14825))
(.left true 1004975585937500000000000000
(.stop 127 t15264 t14826)
(.stop 95 t15265 t14826)))))))
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t14666)
(.stop 47 t15260 t14666))
(.left true 1207871093750000000000000000
(.stop 95 t15261 t14666)
(.stop 47 t15262 t14666)))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t14668)
(.stop 47 t15260 t14668))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15261 t14673)
(.stop 95 t15261 t14672))
(.stop 47 t15262 t14668))))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t15267 t15134)
(.stop 127 t15267 t15135))
(.stop 95 t15268 t14869))
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t15269 t15134)
(.left false 921875000000000000000000000
(.stop 127 t15270 t15135)
(.stop 127 t15271 t15135)))
(.stop 95 t15272 t14869)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 159 t15267 t14909)
(.right true 105000000000000000000000000
(.stop 127 t15267 t15130)
(.stop 127 t15267 t15128)))
(.stop 159 t15268 t14870))
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.right true 105000000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t15270 t15129)
(.stop 127 t15271 t15129))
(.stop 127 t15269 t15126))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15269 t15165)
(.stop 127 t15269 t15164))
(.stop 127 t15269 t15128)))
(.right false 128625000000000000000000000
(.stop 95 t15272 t14909)
(.stop 127 t15272 t14910)))))
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t15273 t14869)
(.stop 95 t15274 t14869))
(.left false 906250000000000000000000000
(.stop 95 t15273 t14870)
(.stop 319 t15274 t14870))))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15134)
(.stop 127 t15276 t15134))
(.left false 953125000000000000000000000
(.stop 127 t15275 t15135)
(.stop 127 t15276 t15135)))
(.stop 159 t15277 t14869))
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15278 t15134)
(.stop 127 t15279 t15134))
(.left false 984375000000000000000000000
(.stop 159 t15278 t15135)
(.stop 159 t15279 t15135)))
(.right false 42875000000000000000000000
(.stop 95 t15280 t15134)
(.stop 127 t15280 t15135))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.right true 105000000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15129)
(.stop 159 t15276 t15129))
(.stop 127 t15281 t15126))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15165)
(.stop 127 t15276 t15165))
(.stop 127 t15281 t15164))
(.stop 127 t15281 t15128)))
(.right false 128625000000000000000000000
(.stop 127 t15277 t14909)
(.right true 105000000000000000000000000
(.stop 127 t15277 t15130)
(.stop 95 t15277 t15128))))
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.right true 105000000000000000000000000
(.left false 984375000000000000000000000
(.stop 191 t15278 t15129)
(.left true 852210693359375000000000000
(.stop 127 t15283 t15129)
(.stop 127 t15284 t15129)))
(.stop 127 t15282 t15126))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15278 t15165)
(.stop 127 t15279 t15165))
(.stop 127 t15282 t15164))
(.stop 127 t15282 t15128)))
(.right false 128625000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15280 t15129)
(.stop 95 t15280 t15126))
(.right true 105000000000000000000000000
(.stop 159 t15280 t15130)
(.stop 127 t15280 t15128))))))
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15285 t14869)
(.left true 1004975585937500000000000000
(.stop 95 t15286 t14869)
(.stop 95 t15287 t14869)))
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t15288 t14870)
(.stop 95 t15289 t14870))
(.left true 1004975585937500000000000000
(.stop 127 t15286 t14870)
(.stop 95 t15287 t14870))))))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t15267 t15138)
(.right false 214375000000000000000000000
(.stop 127 t15267 t15142)
(.stop 127 t15267 t15143)))
(.stop 127 t15268 t14875))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.left true 852210693359375000000000000
(.stop 159 t15290 t15138)
(.stop 127 t15291 t15138))
(.right false 214375000000000000000000000
(.stop 127 t15269 t15142)
(.stop 127 t15269 t15143)))
(.right true 61250000000000000000000000
(.stop 127 t15272 t15138)
(.stop 127 t15272 t15137))))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t15267 t14925)
(.stop 127 t15267 t14926))
(.stop 127 t15268 t14874))
(.left true 881577148437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t15269 t14925)
(.stop 159 t15269 t14926))
(.stop 191 t15272 t14874))))
(.left false 906250000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15273 t14875)
(.stop 95 t15273 t14874))
(.right true 105000000000000000000000000
(.stop 159 t15274 t14875)
(.stop 127 t15274 t14874))))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 159 t15267 t14932)
(.stop 191 t15267 t14931))
(.right true 61250000000000000000000000
(.stop 95 t15268 t14932)
(.stop 127 t15268 t14931)))
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t15269 t15200)
(.stop 127 t15269 t15199))
(.stop 127 t15272 t14932))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15269 t15144)
(.stop 127 t15269 t15145))
(.stop 127 t15272 t14931))))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15267 t14929)
(.stop 159 t15267 t14930))
(.stop 159 t15268 t14877))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15269 t14929)
(.stop 191 t15269 t14930))
(.stop 159 t15272 t14877))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15273 t14879)
(.left true 1004975585937500000000000000
(.stop 95 t15292 t14879)
(.stop 95 t15293 t14879)))
(.left false 906250000000000000000000000
(.stop 127 t15273 t14877)
(.stop 127 t15274 t14877)))))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.left true 852210693359375000000000000
(.stop 127 t15294 t15138)
(.stop 127 t15295 t15138))
(.left true 852210693359375000000000000
(.stop 127 t15296 t15138)
(.stop 127 t15297 t15138)))
(.right false 214375000000000000000000000
(.stop 127 t15281 t15142)
(.stop 127 t15281 t15143)))
(.right true 61250000000000000000000000
(.stop 127 t15277 t15138)
(.stop 127 t15277 t15137)))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 852210693359375000000000000
(.stop 159 t15298 t15138)
(.stop 127 t15299 t15138))
(.left true 852210693359375000000000000
(.stop 159 t15283 t15138)
(.stop 127 t15284 t15138)))
(.right false 214375000000000000000000000
(.stop 127 t15282 t15142)
(.stop 159 t15282 t15143)))
(.right true 61250000000000000000000000
(.stop 159 t15280 t15138)
(.stop 159 t15280 t15137))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 214375000000000000000000000
(.stop 159 t15281 t14925)
(.stop 159 t15281 t14926))
(.right false 214375000000000000000000000
(.stop 127 t15277 t14925)
(.stop 127 t15277 t14926)))
(.right false 214375000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15282 t14925)
(.stop 127 t15280 t14925))
(.left true 881577148437500000000000000
(.stop 159 t15282 t14926)
(.stop 127 t15280 t14926)))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t15288 t14875)
(.stop 95 t15289 t14875))
(.left true 1004975585937500000000000000
(.stop 127 t15286 t14875)
(.stop 95 t15287 t14875)))
(.left false 968750000000000000000000000
(.stop 159 t15285 t14874)
(.left true 1004975585937500000000000000
(.stop 127 t15286 t14874)
(.stop 95 t15287 t14874)))))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15200)
(.stop 127 t15276 t15200))
(.stop 159 t15281 t15199))
(.stop 127 t15277 t14932))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15281 t15144)
(.stop 159 t15281 t15145))
(.stop 127 t15277 t14931)))
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15278 t15200)
(.stop 127 t15279 t15200))
(.stop 159 t15282 t15199))
(.left false 984375000000000000000000000
(.stop 127 t15300 t14932)
(.stop 127 t15301 t14932)))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15282 t15144)
(.stop 159 t15282 t15145))
(.stop 127 t15280 t14931))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15281 t14929)
(.stop 191 t15281 t14930))
(.stop 191 t15277 t14877))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15282 t14929)
(.stop 159 t15282 t14930))
(.stop 319 t15280 t14877))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t15288 t14879)
(.stop 95 t15289 t14879))
(.left true 1004975585937500000000000000
(.stop 191 t15286 t14879)
(.stop 95 t15287 t14879)))
(.left false 968750000000000000000000000
(.stop 159 t15285 t14877)
(.stop 191 t15302 t14877)))))))
(.left false 937500000000000000000000000
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15303 t14661)
(.stop 47 t15304 t14661))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15303 t14677)
(.stop 95 t15303 t14679))
(.stop 47 t15304 t14662)))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15305 t14661)
(.stop 47 t15306 t14661))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15305 t14677)
(.right true 105000000000000000000000000
(.stop 95 t15305 t14879)
(.stop 95 t15305 t14877)))
(.stop 63 t15306 t14662)))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15267 t15236)
(.stop 127 t15267 t15235))
(.right true 32812500000000000000000000
(.stop 127 t15267 t15238)
(.stop 127 t15267 t15237)))
(.right false 428750000000000000000000000
(.stop 95 t15268 t15007)
(.stop 95 t15268 t14960)))
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15269 t15236)
(.stop 127 t15269 t15235))
(.right true 32812500000000000000000000
(.stop 127 t15269 t15238)
(.stop 127 t15269 t15237)))
(.right false 428750000000000000000000000
(.stop 127 t15272 t15007)
(.stop 127 t15272 t14960))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15267 t14886)
(.stop 127 t15268 t14886))
(.left true 881577148437500000000000000
(.stop 191 t15269 t14886)
(.stop 127 t15272 t14886)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15267 t14887)
(.stop 127 t15268 t14887))
(.left true 881577148437500000000000000
(.stop 159 t15269 t14887)
(.stop 127 t15272 t14887)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15273 t14883)
(.left true 1004975585937500000000000000
(.stop 95 t15292 t14883)
(.stop 95 t15293 t14883)))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t15273 t14886)
(.stop 127 t15274 t14886))
(.left false 906250000000000000000000000
(.stop 95 t15273 t14887)
(.stop 127 t15274 t14887)))))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t15267 t14996)
(.stop 191 t15267 t14995))
(.right true 131250000000000000000000000
(.stop 191 t15269 t14996)
(.stop 191 t15269 t14995)))
(.left false 906250000000000000000000000
(.stop 159 t15268 t14684)
(.stop 159 t15272 t14684)))
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t15267 t14998)
(.stop 191 t15267 t14997))
(.right true 131250000000000000000000000
(.stop 191 t15269 t14998)
(.stop 191 t15269 t14997)))
(.left false 906250000000000000000000000
(.stop 159 t15268 t14685)
(.stop 191 t15272 t14685))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15273 t14684)
(.stop 127 t15274 t14684))
(.left false 906250000000000000000000000
(.stop 127 t15273 t14685)
(.stop 159 t15274 t14685)))))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15236)
(.stop 127 t15276 t15236))
(.stop 127 t15281 t15235))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15238)
(.stop 127 t15276 t15238))
(.stop 127 t15281 t15237)))
(.right false 428750000000000000000000000
(.stop 127 t15277 t15007)
(.stop 159 t15277 t14960)))
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15278 t15236)
(.stop 127 t15279 t15236))
(.stop 127 t15282 t15235))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15278 t15238)
(.stop 127 t15279 t15238))
(.stop 127 t15282 t15237)))
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15280 t15236)
(.stop 127 t15280 t15235))
(.right true 32812500000000000000000000
(.stop 127 t15280 t15238)
(.stop 127 t15280 t15237)))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t15281 t14886)
(.stop 127 t15277 t14886))
(.left true 881577148437500000000000000
(.stop 191 t15282 t14886)
(.stop 127 t15280 t14886)))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15281 t14887)
(.stop 127 t15277 t14887))
(.left true 881577148437500000000000000
(.stop 159 t15282 t14887)
(.stop 127 t15280 t14887)))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t15288 t14883)
(.stop 95 t15289 t14883))
(.left true 1004975585937500000000000000
(.stop 127 t15286 t14883)
(.stop 95 t15287 t14883)))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15285 t14886)
(.stop 127 t15302 t14886))
(.left false 968750000000000000000000000
(.stop 127 t15285 t14887)
(.stop 127 t15302 t14887)))))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 191 t15281 t14996)
(.stop 191 t15281 t14995))
(.stop 191 t15277 t14684))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 191 t15282 t14996)
(.stop 159 t15282 t14995))
(.stop 255 t15280 t14684)))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t15281 t14998)
(.stop 159 t15282 t14998))
(.left false 968750000000000000000000000
(.stop 191 t15281 t14997)
(.stop 159 t15282 t14997)))
(.left false 968750000000000000000000000
(.stop 191 t15277 t14685)
(.stop 255 t15280 t14685))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15285 t14684)
(.stop 191 t15302 t14684))
(.left false 968750000000000000000000000
(.stop 159 t15285 t14685)
(.stop 191 t15302 t14685))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15267 t15229)
(.stop 127 t15267 t15228))
(.right true 32812500000000000000000000
(.stop 127 t15267 t15231)
(.stop 127 t15267 t15230)))
(.stop 127 t15268 t14832))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15269 t15229)
(.stop 127 t15269 t15228))
(.right true 32812500000000000000000000
(.stop 127 t15269 t15231)
(.stop 127 t15269 t15230)))
(.right false 600250000000000000000000000
(.stop 127 t15272 t15226)
(.stop 127 t15272 t15227))))
(.left false 906250000000000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15267 t14969)
(.stop 127 t15268 t14969))
(.left true 881577148437500000000000000
(.stop 159 t15267 t14970)
(.stop 127 t15268 t14970)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15269 t14969)
(.stop 127 t15272 t14969))
(.left true 881577148437500000000000000
(.stop 159 t15269 t14970)
(.stop 127 t15272 t14970)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15273 t14832)
(.stop 159 t15274 t14832))
(.left false 906250000000000000000000000
(.stop 127 t15273 t14831)
(.stop 159 t15274 t14831))))
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15229)
(.stop 127 t15276 t15229))
(.stop 127 t15281 t15228))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15231)
(.stop 127 t15276 t15231))
(.stop 127 t15281 t15230)))
(.right false 600250000000000000000000000
(.stop 159 t15277 t15226)
(.right true 32812500000000000000000000
(.stop 127 t15277 t15231)
(.stop 95 t15277 t15230))))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15278 t15229)
(.stop 127 t15279 t15229))
(.stop 127 t15282 t15228))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15278 t15231)
(.stop 127 t15279 t15231))
(.stop 127 t15282 t15230)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t15280 t15229)
(.stop 127 t15280 t15228))
(.right true 32812500000000000000000000
(.stop 127 t15280 t15231)
(.stop 127 t15280 t15230)))))
(.left false 968750000000000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15281 t14969)
(.stop 127 t15277 t14969))
(.left true 881577148437500000000000000
(.stop 159 t15281 t14970)
(.stop 127 t15277 t14970)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15282 t14969)
(.stop 127 t15280 t14969))
(.left true 881577148437500000000000000
(.stop 159 t15282 t14970)
(.stop 127 t15280 t14970)))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t15288 t14832)
(.stop 95 t15289 t14832))
(.left true 1004975585937500000000000000
(.stop 127 t15286 t14832)
(.stop 95 t15287 t14832)))
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t15288 t14831)
(.stop 95 t15289 t14831))
(.left true 1004975585937500000000000000
(.stop 127 t15286 t14831)
(.stop 95 t15287 t14831))))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t15267 t14980)
(.stop 191 t15269 t14980))
(.left false 906250000000000000000000000
(.stop 191 t15267 t14979)
(.stop 191 t15269 t14979)))
(.left false 906250000000000000000000000
(.stop 159 t15268 t14825)
(.stop 191 t15272 t14825)))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t15267 t14968)
(.stop 159 t15269 t14968))
(.left false 906250000000000000000000000
(.stop 191 t15267 t14967)
(.stop 191 t15269 t14967)))
(.left false 906250000000000000000000000
(.stop 191 t15268 t14826)
(.stop 191 t15272 t14826))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t15307 t14825)
(.stop 95 t15308 t14825))
(.left true 1004975585937500000000000000
(.stop 159 t15307 t14826)
(.stop 95 t15308 t14826))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15281 t14980)
(.stop 159 t15277 t14980))
(.left true 881577148437500000000000000
(.stop 159 t15282 t14980)
(.stop 159 t15280 t14980)))
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t15281 t14979)
(.stop 159 t15282 t14979))
(.stop 255 t15309 t14979)))
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15281 t14968)
(.stop 159 t15277 t14968))
(.stop 255 t15311 t14968))
(.left true 881577148437500000000000000
(.stop 319 t15310 t14967)
(.stop 255 t15309 t14967))))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15285 t14825)
(.stop 191 t15302 t14825))
(.left true 1004975585937500000000000000
(.left false 968750000000000000000000000
(.stop 127 t15288 t14826)
(.stop 127 t15286 t14826))
(.stop 127 t15312 t14826)))))))
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15303 t14671)
(.stop 95 t15303 t14670))
(.stop 63 t15304 t14666))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t15313 t14671)
(.stop 95 t15314 t14671))
(.stop 159 t15305 t14670))
(.stop 63 t15306 t14666)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15303 t14673)
(.stop 95 t15303 t14672))
(.stop 63 t15304 t14668))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t15313 t14673)
(.stop 95 t15314 t14673))
(.stop 127 t15305 t14672))
(.stop 95 t15306 t14668))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t15315 t14760)
(.stop 23 t15316 t14760))
(.left true 1677734375000000000000000000
(.stop 47 t15315 t14774)
(.stop 23 t15316 t14774)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t15317 t14760)
(.stop 31 t15318 t14760))
(.left true 1677734375000000000000000000
(.stop 47 t15317 t14774)
(.stop 31 t15318 t14774))))
(.left false 625000000000000000000000000
(.stop 23 t15319 t14855)
(.stop 31 t15320 t14855)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t15321 t14855)
(.stop 23 t15322 t14855))
(.left false 625000000000000000000000000
(.stop 15 t15323 t14855)
(.stop 15 t15324 t14855))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 95 t15325 t14760)
(.stop 31 t15326 t14760))
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t15327 t14774)
(.stop 47 t15328 t14774))
(.stop 31 t15326 t14774)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t15329 t14760)
(.stop 63 t15330 t14760))
(.stop 47 t15331 t14760))
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15329 t14666)
(.stop 47 t15329 t14668))
(.right false 514500000000000000000000000
(.stop 47 t15330 t14666)
(.stop 63 t15330 t14668)))
(.stop 47 t15331 t14774))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t15332 t14855)
(.stop 23 t15333 t14855))
(.left true 2437109375000000000000000000
(.stop 31 t15334 t14855)
(.stop 23 t15335 t14855))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t15336 t14855)
(.stop 15 t15337 t14855))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t15338 t14855)
(.stop 15 t15339 t14855))
(.left true 4411484375000000000000000000
(.stop 15 t15340 t14855)
(.stop 11 t15341 t14855))))))))

theorem tree01_ok : Route.test 92 359 61500805362243 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14747 t15342)
(.stop 95 t14748 t15342))
(.left true 215937500000000000000000000
(.stop 127 t14751 t15342)
(.left true 310859375000000000000000000
(.stop 63 t14753 t15342)
(.stop 63 t14754 t15342))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14747 t14690)
(.stop 95 t14747 t14691))
(.right false 257250000000000000000000000
(.stop 95 t14748 t14690)
(.left true 310859375000000000000000000
(.stop 95 t14749 t14691)
(.stop 63 t14750 t14691))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t15343 t14690)
(.stop 95 t15344 t14690))
(.left false 187500000000000000000000000
(.stop 95 t15343 t14691)
(.stop 127 t15344 t14691)))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14753 t14690)
(.left false 187500000000000000000000000
(.stop 95 t14755 t14691)
(.stop 95 t14756 t14691)))
(.right false 257250000000000000000000000
(.stop 63 t14754 t14690)
(.stop 191 t14754 t14691))))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t14747 t14698)
(.left false 62500000000000000000000000
(.stop 95 t15345 t14699)
(.stop 127 t15346 t14699)))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14749 t14698)
(.left false 62500000000000000000000000
(.stop 95 t15347 t14699)
(.stop 95 t15348 t14699)))
(.right false 428750000000000000000000000
(.stop 95 t14750 t14698)
(.left false 62500000000000000000000000
(.stop 63 t15349 t14699)
(.stop 95 t15350 t14699)))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t15343 t14698)
(.stop 159 t15344 t14698))
(.left false 187500000000000000000000000
(.stop 159 t15343 t14699)
(.right true 163750000000000000000000000
(.stop 95 t15344 t14706)
(.stop 127 t15344 t14707))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14755 t14698)
(.stop 127 t14756 t14698))
(.left false 187500000000000000000000000
(.stop 127 t14755 t14699)
(.left true 258652343750000000000000000
(.stop 95 t15351 t14699)
(.stop 95 t15352 t14699))))
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14757 t14698)
(.stop 95 t14757 t14699))
(.right false 428750000000000000000000000
(.stop 95 t14758 t14698)
(.stop 127 t14758 t14699))))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t15345 t14710)
(.stop 127 t15345 t14711))
(.right false 600250000000000000000000000
(.stop 127 t15346 t14710)
(.stop 127 t15346 t14711)))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t15347 t14710)
(.stop 95 t15347 t14711))
(.right false 600250000000000000000000000
(.stop 95 t15348 t14710)
(.left true 258652343750000000000000000
(.stop 95 t15353 t14711)
(.stop 95 t15354 t14711))))
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t15349 t14710)
(.stop 95 t15349 t14711))
(.right false 600250000000000000000000000
(.stop 95 t15350 t14710)
(.left true 372558593750000000000000000
(.stop 95 t15355 t14711)
(.stop 95 t15356 t14711))))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 95 t15357 t14710)
(.stop 127 t15358 t14710))
(.left true 158984375000000000000000000
(.stop 95 t15357 t14711)
(.stop 127 t15358 t14711)))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t15359 t14710)
(.stop 127 t15360 t14710))
(.left true 158984375000000000000000000
(.stop 127 t15359 t14711)
(.stop 127 t15360 t14711))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 95 t15361 t14710)
(.stop 95 t15362 t14710))
(.left true 258652343750000000000000000
(.stop 95 t15361 t14711)
(.stop 95 t15362 t14711)))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t15351 t14710)
(.stop 127 t15352 t14710))
(.left true 258652343750000000000000000
(.stop 127 t15351 t14711)
(.stop 127 t15352 t14711))))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t15363 t14710)
(.stop 95 t15364 t14710))
(.left true 372558593750000000000000000
(.stop 95 t15363 t14711)
(.stop 95 t15364 t14711)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t15365 t14710)
(.stop 95 t15366 t14710))
(.left true 372558593750000000000000000
(.stop 127 t15365 t14711)
(.stop 95 t15366 t14711)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t15367 t15342)
(.left true 614609375000000000000000000
(.stop 63 t14759 t15368)
(.stop 47 t14761 t15368)))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t14762 t15342)
(.stop 95 t14762 t15368))
(.right false 171500000000000000000000000
(.stop 47 t14763 t15342)
(.stop 63 t14763 t15368))))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t14773 t15369)
(.stop 31 t14775 t15369))
(.left true 1070234375000000000000000000
(.stop 47 t14771 t15369)
(.stop 31 t14772 t15369))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14759 t14698)
(.stop 63 t14759 t14699))
(.stop 47 t14761 t15370))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14764 t15370)
(.right false 428750000000000000000000000
(.stop 63 t14765 t14698)
(.stop 63 t14765 t14699)))
(.left false 187500000000000000000000000
(.stop 47 t14768 t15370)
(.stop 63 t14769 t15370))))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t15371 t14713)
(.right false 600250000000000000000000000
(.stop 63 t15372 t14710)
(.stop 63 t15372 t14711)))
(.stop 63 t14761 t14713))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.stop 63 t14764 t14710)
(.stop 95 t14764 t14711))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t14766 t14710)
(.stop 95 t14766 t14711))
(.stop 63 t14767 t14713)))
(.left false 187500000000000000000000000
(.stop 63 t14768 t14713)
(.stop 95 t14769 t14713)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t14773 t15370)
(.stop 31 t14775 t15370))
(.left true 1070234375000000000000000000
(.stop 47 t14773 t14713)
(.stop 31 t14775 t14713)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t14771 t15370)
(.stop 47 t14771 t14713))
(.stop 47 t14772 t15373))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14776 t14688)
(.stop 95 t14776 t14689))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t14777 t14688)
(.stop 95 t14777 t14689))
(.left false 312500000000000000000000000
(.stop 63 t14779 t15342)
(.stop 63 t14780 t15342))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t15374 t14690)
(.stop 127 t15375 t14690))
(.left false 312500000000000000000000000
(.stop 159 t15374 t14691)
(.right true 163750000000000000000000000
(.stop 95 t15375 t14695)
(.stop 127 t15375 t14696))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t14785 t14690)
(.stop 95 t14786 t14690))
(.left false 312500000000000000000000000
(.stop 63 t14779 t14690)
(.stop 95 t14780 t14690)))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t14785 t14691)
(.stop 191 t14786 t14691))
(.left false 312500000000000000000000000
(.stop 95 t14779 t14691)
(.stop 95 t14780 t14691))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14781 t14688)
(.stop 127 t14781 t14689))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14782 t14688)
(.stop 95 t15376 t14688))
(.left true 310859375000000000000000000
(.stop 159 t14782 t14689)
(.stop 127 t15376 t14689))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t14781 t14692)
(.stop 127 t14781 t14693))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t14782 t14692)
(.left false 437500000000000000000000000
(.stop 95 t14789 t14693)
(.stop 95 t14790 t14693)))
(.left false 437500000000000000000000000
(.stop 95 t14783 t14690)
(.stop 127 t14784 t14690))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14781 t14695)
(.right false 300125000000000000000000000
(.stop 127 t14781 t15377)
(.stop 127 t14781 t15378)))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14789 t14695)
(.stop 127 t14789 t14696))
(.right true 163750000000000000000000000
(.stop 95 t14790 t14695)
(.stop 127 t14790 t14696)))
(.left false 437500000000000000000000000
(.stop 127 t14783 t14691)
(.left true 372558593750000000000000000
(.stop 127 t14793 t14691)
(.stop 95 t14794 t14691))))))))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15374 t14704)
(.stop 127 t15374 t14705))
(.right true 163750000000000000000000000
(.stop 95 t15375 t14704)
(.stop 127 t15375 t14705)))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15374 t14706)
(.stop 159 t15374 t14707))
(.right true 163750000000000000000000000
(.stop 95 t15375 t14706)
(.stop 159 t15375 t14707))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14785 t14704)
(.stop 127 t14785 t14705))
(.right true 163750000000000000000000000
(.stop 95 t14786 t14704)
(.stop 127 t14786 t14705)))
(.left false 312500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t15379 t14699)
(.stop 127 t15380 t14699))
(.left true 258652343750000000000000000
(.stop 127 t15381 t14699)
(.stop 127 t15382 t14699))))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14779 t14698)
(.left true 372558593750000000000000000
(.stop 95 t15383 t14699)
(.stop 95 t15384 t14699)))
(.right false 428750000000000000000000000
(.stop 159 t14780 t14698)
(.left true 372558593750000000000000000
(.stop 127 t14787 t14699)
(.stop 95 t14788 t14699))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14781 t14704)
(.left false 437500000000000000000000000
(.stop 159 t15385 t14705)
(.stop 159 t15386 t14705)))
(.right true 163750000000000000000000000
(.stop 95 t14781 t14706)
(.left false 437500000000000000000000000
(.stop 159 t15385 t14707)
(.stop 191 t15386 t14707))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14789 t14704)
(.stop 159 t14789 t14705))
(.right true 163750000000000000000000000
(.stop 95 t14790 t14704)
(.left true 258652343750000000000000000
(.stop 127 t15387 t14705)
(.stop 127 t15388 t14705))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14789 t14706)
(.left true 258652343750000000000000000
(.stop 127 t15389 t14707)
(.stop 127 t15390 t14707)))
(.right true 163750000000000000000000000
(.stop 95 t14790 t14706)
(.left true 258652343750000000000000000
(.stop 127 t15387 t14707)
(.stop 127 t15388 t14707)))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t14791 t14698)
(.stop 95 t14792 t14698))
(.left true 372558593750000000000000000
(.stop 159 t14793 t14698)
(.stop 127 t14794 t14698)))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t14791 t14699)
(.stop 127 t14792 t14699))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14793 t14706)
(.stop 127 t14793 t14707))
(.stop 159 t14794 t14699)))))))
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t15391 t14710)
(.stop 159 t15392 t14710))
(.left true 158984375000000000000000000
(.stop 127 t15391 t14711)
(.stop 159 t15392 t14711)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15375 t14717)
(.stop 191 t15375 t14719))
(.left true 158984375000000000000000000
(.stop 127 t15393 t14711)
(.stop 159 t15394 t14711))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t15379 t14710)
(.stop 127 t15380 t14710))
(.left true 258652343750000000000000000
(.stop 127 t15379 t14711)
(.stop 159 t15380 t14711)))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t15381 t14710)
(.stop 159 t15382 t14710))
(.left true 258652343750000000000000000
(.stop 127 t15381 t14711)
(.stop 159 t15382 t14711))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t15383 t14710)
(.stop 95 t15384 t14710))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15383 t14745)
(.stop 127 t15383 t14746))
(.stop 127 t15384 t14711)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 191 t14787 t14710)
(.stop 127 t14788 t14710))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14787 t14745)
(.stop 159 t14787 t14746))
(.right true 163750000000000000000000000
(.stop 95 t14788 t14745)
(.stop 127 t14788 t14746)))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15385 t14717)
(.stop 191 t15385 t14719))
(.right true 163750000000000000000000000
(.stop 95 t15386 t14717)
(.stop 159 t15386 t14719)))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15385 t14745)
(.stop 159 t15385 t14746))
(.right true 163750000000000000000000000
(.stop 95 t15386 t14745)
(.stop 159 t15386 t14746))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t15389 t14710)
(.stop 159 t15390 t14710))
(.left true 258652343750000000000000000
(.stop 159 t15389 t14711)
(.stop 159 t15390 t14711)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14790 t14717)
(.left true 258652343750000000000000000
(.stop 127 t15387 t14719)
(.stop 127 t15388 t14719)))
(.left true 258652343750000000000000000
(.stop 159 t15387 t14711)
(.stop 159 t15388 t14711))))
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14791 t14717)
(.stop 159 t14791 t14719))
(.stop 159 t14792 t14710))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14791 t14745)
(.stop 159 t14791 t14746))
(.right true 163750000000000000000000000
(.stop 95 t14792 t14745)
(.stop 191 t14792 t14746))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14793 t14717)
(.stop 159 t14793 t14719))
(.right true 163750000000000000000000000
(.stop 95 t14794 t14717)
(.stop 159 t14794 t14719)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14793 t14745)
(.stop 159 t14793 t14746))
(.right true 163750000000000000000000000
(.stop 95 t14794 t14745)
(.stop 191 t14794 t14746))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t14796 t15342)
(.stop 63 t14797 t15342))
(.stop 63 t14798 t15342))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t14796 t15368)
(.right false 257250000000000000000000000
(.stop 63 t14797 t14690)
(.stop 95 t14797 t14691)))
(.left false 312500000000000000000000000
(.stop 63 t14799 t15368)
(.stop 95 t14800 t15368))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14801 t15342)
(.right false 85750000000000000000000000
(.stop 63 t14802 t14688)
(.stop 95 t14802 t14689)))
(.left false 437500000000000000000000000
(.stop 63 t14805 t15342)
(.left true 714277343750000000000000000
(.stop 63 t14809 t15342)
(.stop 63 t14810 t15342))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14801 t14690)
(.left true 524433593750000000000000000
(.stop 95 t14803 t14690)
(.stop 95 t14804 t14690)))
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14823 t14691)
(.stop 63 t14824 t14691))
(.left true 524433593750000000000000000
(.stop 95 t14803 t14691)
(.stop 95 t14804 t14691))))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14805 t14690)
(.stop 95 t14805 t14691))
(.right false 257250000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14809 t14690)
(.stop 63 t14810 t14690))
(.left true 714277343750000000000000000
(.stop 95 t14809 t14691)
(.stop 63 t14810 t14691)))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t14841 t15342)
(.stop 47 t14841 t15368))
(.stop 47 t14842 t15369))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t14845 t15342)
(.stop 47 t14846 t15342))
(.left false 437500000000000000000000000
(.stop 47 t14845 t15368)
(.stop 95 t14846 t15368)))
(.stop 47 t14847 t15369))))
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14796 t14698)
(.stop 95 t14796 t14699))
(.right false 428750000000000000000000000
(.stop 95 t14797 t14698)
(.left true 524433593750000000000000000
(.stop 95 t14813 t14699)
(.stop 95 t14816 t14699))))
(.left false 312500000000000000000000000
(.stop 159 t14799 t15370)
(.left true 714277343750000000000000000
(.stop 95 t14817 t15370)
(.stop 63 t14818 t15370))))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t14811 t14710)
(.stop 95 t14811 t14711))
(.stop 95 t14812 t14713))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t14813 t14710)
(.stop 127 t14813 t14711))
(.right false 600250000000000000000000000
(.stop 95 t14816 t14710)
(.stop 95 t14816 t14711))))
(.left false 312500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14819 t14713)
(.stop 63 t14820 t14713))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t14817 t14710)
(.stop 95 t14817 t14711))
(.stop 95 t14818 t14713)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14823 t14698)
(.stop 95 t14824 t14698))
(.left true 524433593750000000000000000
(.stop 95 t14823 t14699)
(.stop 95 t14824 t14699)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14803 t14698)
(.stop 159 t14804 t14698))
(.left true 524433593750000000000000000
(.stop 127 t14803 t14699)
(.right true 163750000000000000000000000
(.stop 127 t14804 t14706)
(.stop 95 t14804 t14707)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14807 t14698)
(.stop 95 t14807 t14699))
(.right false 428750000000000000000000000
(.stop 63 t14808 t14698)
(.stop 63 t14808 t14699)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14809 t14698)
(.stop 95 t14810 t14698))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14809 t14706)
(.stop 95 t14809 t14707))
(.stop 95 t14810 t14699)))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14823 t14710)
(.right true 163750000000000000000000000
(.stop 95 t14823 t14745)
(.stop 127 t14823 t14746)))
(.right false 600250000000000000000000000
(.stop 191 t14824 t14710)
(.left false 406250000000000000000000000
(.stop 95 t15395 t14711)
(.stop 191 t15396 t14711))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 191 t14803 t14710)
(.right true 163750000000000000000000000
(.stop 127 t14803 t14745)
(.stop 159 t14803 t14746)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 95 t14827 t14717)
(.stop 127 t14828 t14717))
(.stop 127 t14804 t14719))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14827 t14745)
(.stop 159 t14828 t14745))
(.left true 568334960937500000000000000
(.stop 127 t14827 t14746)
(.stop 127 t14828 t14746))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14807 t14710)
(.left false 406250000000000000000000000
(.stop 95 t15397 t14711)
(.stop 127 t15398 t14711)))
(.right false 600250000000000000000000000
(.stop 95 t14808 t14710)
(.stop 95 t14808 t14711)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.right true 163750000000000000000000000
(.stop 127 t14833 t14717)
(.stop 95 t14833 t14719))
(.right true 163750000000000000000000000
(.stop 95 t14834 t14717)
(.stop 95 t14834 t14719)))
(.left true 663256835937500000000000000
(.right true 163750000000000000000000000
(.stop 255 t14833 t14745)
(.stop 95 t14833 t14746))
(.left false 468750000000000000000000000
(.stop 127 t14837 t14711)
(.right true 163750000000000000000000000
(.stop 127 t14838 t14745)
(.stop 95 t14838 t14746)))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14839 t14710)
(.stop 95 t14840 t14710))
(.left true 767670898437500000000000000
(.left false 468750000000000000000000000
(.stop 95 t15399 t14711)
(.stop 127 t15400 t14711))
(.stop 95 t14840 t14711))))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t14843 t15370)
(.stop 47 t14844 t15370))
(.left false 312500000000000000000000000
(.stop 47 t14843 t14713)
(.stop 63 t14844 t14713)))
(.right false 514500000000000000000000000
(.stop 47 t14842 t15370)
(.stop 47 t14842 t14713)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14845 t15370)
(.left true 942089843750000000000000000
(.stop 95 t14848 t15370)
(.stop 47 t14849 t15370)))
(.left false 437500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t14850 t14713)
(.stop 47 t14851 t14713))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t14848 t14710)
(.stop 63 t14848 t14711))
(.stop 47 t14849 t14713))))
(.right false 514500000000000000000000000
(.stop 47 t14847 t15370)
(.stop 47 t14847 t14713))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t14852 t15369)
(.stop 31 t14853 t15369))
(.left false 125000000000000000000000000
(.stop 31 t14852 t15373)
(.stop 31 t14853 t15373)))
(.right false 343000000000000000000000000
(.stop 23 t14854 t15369)
(.stop 23 t14854 t15373)))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t14856 t15369)
(.stop 47 t14856 t15373))
(.right false 343000000000000000000000000
(.stop 47 t14857 t15369)
(.left true 1677734375000000000000000000
(.stop 31 t14858 t15373)
(.stop 23 t14859 t15373))))
(.left false 375000000000000000000000000
(.stop 23 t14860 t15401)
(.stop 23 t14861 t15401))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t14862 t15401)
(.stop 23 t14863 t15401))
(.left true 3860937500000000000000000000
(.stop 23 t14864 t15401)
(.stop 23 t14865 t15401)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14866 t14688)
(.stop 127 t14866 t14689))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14867 t14688)
(.stop 95 t14868 t14688))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14867 t15402)
(.stop 95 t14867 t15403))
(.left false 562500000000000000000000000
(.stop 95 t14876 t14689)
(.stop 127 t14878 t14689)))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14871 t14688)
(.left true 310859375000000000000000000
(.stop 95 t14872 t14688)
(.left false 687500000000000000000000000
(.stop 95 t14880 t14688)
(.stop 95 t14881 t14688))))
(.left true 215937500000000000000000000
(.stop 159 t14871 t14689)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14872 t15402)
(.stop 95 t14872 t15403))
(.right true 163750000000000000000000000
(.stop 95 t14873 t15402)
(.left false 687500000000000000000000000
(.stop 95 t14880 t15403)
(.stop 95 t14881 t15403)))))))
(.left false 625000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t14866 t14692)
(.stop 127 t14866 t14693))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.stop 159 t14867 t14692)
(.right true 163750000000000000000000000
(.stop 95 t14867 t15404)
(.stop 127 t14867 t15405)))
(.right false 214375000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t14876 t14692)
(.stop 95 t14878 t14692))
(.left false 562500000000000000000000000
(.stop 95 t14876 t14693)
(.stop 127 t14878 t14693)))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14866 t14695)
(.right false 300125000000000000000000000
(.stop 127 t14866 t15377)
(.stop 127 t14866 t15378)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14867 t14695)
(.right false 300125000000000000000000000
(.stop 127 t14867 t15377)
(.left false 562500000000000000000000000
(.stop 127 t15406 t15378)
(.stop 127 t15407 t15378))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14876 t14695)
(.stop 159 t14876 t14696))
(.right true 163750000000000000000000000
(.stop 127 t14878 t14695)
(.left true 372558593750000000000000000
(.stop 127 t14892 t14696)
(.stop 95 t14893 t14696)))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t14871 t14692)
(.stop 159 t14871 t14693))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.stop 191 t14872 t14692)
(.right true 163750000000000000000000000
(.stop 95 t14872 t15404)
(.stop 127 t14872 t15405)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14873 t15408)
(.stop 127 t14873 t15409))
(.right true 163750000000000000000000000
(.stop 127 t14873 t15404)
(.left false 687500000000000000000000000
(.stop 95 t14880 t15405)
(.stop 127 t14881 t15405))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14871 t14695)
(.right false 300125000000000000000000000
(.stop 127 t14871 t15377)
(.stop 127 t14871 t15378)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14872 t14695)
(.right false 300125000000000000000000000
(.stop 127 t14872 t15377)
(.stop 159 t14872 t15378)))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t14880 t14695)
(.stop 127 t14881 t14695))
(.left false 687500000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t14880 t15377)
(.stop 127 t14880 t15378))
(.right false 300125000000000000000000000
(.stop 127 t14881 t15377)
(.stop 127 t14881 t15378)))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14866 t14704)
(.right true 193437500000000000000000000
(.stop 95 t14866 t14730)
(.stop 159 t14866 t14731)))
(.right true 163750000000000000000000000
(.stop 95 t14866 t14706)
(.right true 193437500000000000000000000
(.stop 127 t14866 t15410)
(.stop 159 t14866 t15411))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14867 t14704)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15406 t14730)
(.stop 127 t15406 t14731))
(.right true 193437500000000000000000000
(.stop 95 t15407 t14730)
(.stop 127 t15407 t14731))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14890 t14704)
(.stop 127 t14890 t14705))
(.stop 159 t14891 t14698))
(.right true 163750000000000000000000000
(.stop 127 t14878 t14704)
(.left true 372558593750000000000000000
(.stop 127 t14892 t14705)
(.stop 127 t14893 t14705)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14867 t14706)
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t15412 t14707)
(.stop 127 t15413 t14707))
(.right true 193437500000000000000000000
(.stop 127 t15407 t15410)
(.stop 159 t15407 t15411))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14890 t14706)
(.stop 127 t14890 t14707))
(.right true 163750000000000000000000000
(.stop 95 t14891 t14706)
(.stop 127 t14891 t14707)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14892 t14706)
(.stop 127 t14892 t14707))
(.right true 163750000000000000000000000
(.stop 95 t14893 t14706)
(.stop 127 t14893 t14707)))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14871 t14704)
(.right true 193437500000000000000000000
(.stop 95 t14871 t14730)
(.stop 159 t14871 t14731)))
(.right true 163750000000000000000000000
(.stop 95 t14871 t14706)
(.right true 193437500000000000000000000
(.stop 95 t14871 t15410)
(.stop 159 t14871 t15411))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14872 t14704)
(.right true 193437500000000000000000000
(.stop 127 t14872 t14730)
(.right false 385875000000000000000000000
(.stop 127 t14872 t15414)
(.stop 127 t14872 t15415))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t14884 t14704)
(.stop 127 t14885 t14704))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t15416 t14705)
(.stop 159 t15417 t14705))
(.left false 687500000000000000000000000
(.stop 127 t14894 t14705)
(.stop 127 t14895 t14705)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14872 t14706)
(.right true 193437500000000000000000000
(.stop 127 t14872 t15410)
(.stop 191 t14872 t15411)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14884 t14706)
(.left false 687500000000000000000000000
(.stop 159 t15416 t14707)
(.stop 127 t15417 t14707)))
(.right true 163750000000000000000000000
(.stop 159 t14885 t14706)
(.left false 687500000000000000000000000
(.stop 127 t14894 t14707)
(.stop 127 t14895 t14707))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14866 t14717)
(.right true 193437500000000000000000000
(.stop 127 t14866 t15418)
(.stop 159 t14866 t15419)))
(.right true 163750000000000000000000000
(.stop 95 t14866 t14745)
(.left true 158984375000000000000000000
(.stop 127 t15420 t14746)
(.stop 159 t15421 t14746))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14867 t14717)
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t15412 t14719)
(.stop 127 t15413 t14719))
(.stop 191 t15407 t14719)))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t15412 t14711)
(.stop 159 t15413 t14711))
(.right true 163750000000000000000000000
(.stop 95 t15407 t14745)
(.stop 159 t15407 t14746))))
(.left false 562500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 255 t14890 t14710)
(.right true 163750000000000000000000000
(.stop 95 t14891 t14717)
(.stop 159 t14891 t14719)))
(.left true 372558593750000000000000000
(.stop 191 t14890 t14711)
(.right true 163750000000000000000000000
(.stop 127 t14891 t14745)
(.stop 191 t14891 t14746))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 191 t14892 t14710)
(.right true 163750000000000000000000000
(.stop 127 t14893 t14717)
(.stop 159 t14893 t14719)))
(.left true 372558593750000000000000000
(.stop 159 t14892 t14711)
(.stop 255 t14893 t14711))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14871 t14717)
(.right true 193437500000000000000000000
(.stop 127 t14871 t15418)
(.stop 159 t14871 t15419)))
(.right true 163750000000000000000000000
(.stop 95 t14871 t14745)
(.stop 159 t14871 t14746)))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14872 t14717)
(.left true 258652343750000000000000000
(.stop 159 t15422 t14719)
(.stop 159 t15423 t14719)))
(.right true 163750000000000000000000000
(.stop 127 t14872 t14745)
(.left true 258652343750000000000000000
(.stop 159 t15422 t14746)
(.stop 159 t15423 t14746))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14884 t14717)
(.left false 687500000000000000000000000
(.stop 127 t15416 t14719)
(.stop 127 t15417 t14719)))
(.left false 687500000000000000000000000
(.stop 191 t14894 t14710)
(.stop 159 t14895 t14710)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14884 t14745)
(.stop 191 t14884 t14746))
(.left false 687500000000000000000000000
(.stop 191 t14894 t14711)
(.stop 159 t14895 t14711)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t15424 t14688)
(.left true 524433593750000000000000000
(.stop 95 t14899 t14688)
(.stop 95 t14900 t14688)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14896 t14689)
(.stop 95 t14897 t14689))
(.left true 524433593750000000000000000
(.stop 95 t14899 t14689)
(.right true 163750000000000000000000000
(.stop 95 t14900 t15402)
(.stop 95 t14900 t15403)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t14901 t14688)
(.stop 63 t14901 t14689))
(.stop 95 t14902 t15342))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14903 t14688)
(.stop 63 t14904 t14688))
(.left true 714277343750000000000000000
(.stop 127 t14903 t14689)
(.stop 95 t14904 t14689)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14896 t14690)
(.stop 127 t14897 t14690))
(.left true 524433593750000000000000000
(.stop 127 t14899 t14690)
(.right true 163750000000000000000000000
(.stop 95 t14900 t15425)
(.stop 95 t14900 t15426))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14896 t14691)
(.right true 163750000000000000000000000
(.stop 95 t14897 t14695)
(.stop 95 t14897 t14696)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14899 t14695)
(.stop 95 t14899 t14696))
(.right true 163750000000000000000000000
(.stop 159 t14900 t14695)
(.stop 95 t14900 t14696)))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14901 t14690)
(.stop 95 t14902 t14690))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14903 t15425)
(.stop 95 t14903 t15426))
(.right true 163750000000000000000000000
(.stop 95 t14904 t15425)
(.stop 63 t14904 t15426))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14901 t14695)
(.stop 95 t14901 t14696))
(.stop 95 t14902 t14691))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14954 t14695)
(.stop 95 t14955 t14695))
(.stop 95 t14903 t14696))
(.right true 163750000000000000000000000
(.stop 159 t14904 t14695)
(.stop 95 t14904 t14696)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t14688)
(.stop 127 t14906 t14688))
(.left true 524433593750000000000000000
(.stop 95 t14907 t14688)
(.right true 163750000000000000000000000
(.stop 95 t14908 t15427)
(.stop 95 t14908 t15428))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t14689)
(.right true 163750000000000000000000000
(.stop 95 t14906 t15402)
(.stop 95 t14906 t15403)))
(.left true 524433593750000000000000000
(.stop 127 t14907 t14689)
(.right true 163750000000000000000000000
(.stop 127 t14908 t15402)
(.stop 95 t14908 t15403)))))
(.left false 687500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14911 t15427)
(.stop 63 t14911 t15428))
(.right true 163750000000000000000000000
(.stop 95 t14914 t15427)
(.stop 63 t14914 t15428)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14911 t15402)
(.stop 95 t14911 t15403))
(.right true 163750000000000000000000000
(.stop 95 t14914 t15402)
(.stop 63 t14914 t15403))))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t14916 t15427)
(.stop 95 t14935 t15427))
(.stop 95 t14915 t15428))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t14919 t15427)
(.stop 95 t14920 t15427))
(.stop 63 t15429 t15428)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t14915 t15430)
(.left true 663256835937500000000000000
(.stop 95 t14916 t15431)
(.stop 95 t14935 t15431)))
(.stop 95 t14915 t15403))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t14921 t15402)
(.stop 95 t14922 t15402))
(.stop 127 t14920 t15402))
(.stop 95 t15429 t15403))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.stop 95 t14905 t14692)
(.stop 95 t14905 t14693))
(.right true 163750000000000000000000000
(.stop 191 t14906 t15425)
(.stop 95 t14906 t15426)))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14907 t14692)
(.right true 163750000000000000000000000
(.stop 95 t14908 t15408)
(.stop 95 t14908 t15409)))
(.left true 524433593750000000000000000
(.stop 95 t14907 t14693)
(.right true 163750000000000000000000000
(.stop 127 t14908 t15404)
(.stop 95 t14908 t15405)))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14905 t14695)
(.stop 127 t14905 t14696))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t14906 t15432)
(.stop 127 t14906 t15433))
(.stop 127 t14906 t14696)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14907 t14695)
(.stop 127 t14907 t14696))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t14908 t15432)
(.stop 159 t14908 t15433))
(.right false 300125000000000000000000000
(.stop 95 t14908 t15377)
(.stop 127 t14908 t15378))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t14911 t15408)
(.stop 159 t14911 t15404))
(.stop 95 t14911 t15426))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14933 t15425)
(.stop 95 t14934 t15425))
(.stop 95 t14914 t15426)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t14916 t15408)
(.stop 127 t14935 t15408))
(.left true 663256835937500000000000000
(.stop 127 t14916 t15404)
(.stop 159 t14935 t15404)))
(.stop 127 t14915 t15426))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14919 t15408)
(.stop 127 t14920 t15408))
(.left true 767670898437500000000000000
(.stop 127 t14919 t15404)
(.stop 127 t14920 t15404)))
(.stop 95 t15429 t15426))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 127 t14912 t15432)
(.stop 127 t14912 t15433))
(.left false 656250000000000000000000000
(.stop 127 t14938 t14695)
(.stop 127 t14939 t14695)))
(.stop 95 t14911 t14696))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 95 t14940 t14695)
(.stop 127 t14941 t14695))
(.stop 127 t14934 t14695))
(.stop 95 t14914 t14696)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 127 t14916 t15432)
(.stop 159 t14916 t15433))
(.right false 300125000000000000000000000
(.stop 191 t14935 t15432)
(.stop 359 t14935 t15433)))
(.stop 191 t14915 t14696))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 159 t14921 t14695)
(.stop 255 t14922 t14695))
(.left false 718750000000000000000000000
(.stop 127 t14923 t14695)
(.stop 191 t14924 t14695)))
(.stop 127 t15429 t14696))))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t15070 t15342)
(.left true 942089843750000000000000000
(.stop 63 t15071 t15342)
(.stop 47 t15072 t15342)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t15073 t15368)
(.stop 47 t15074 t15368))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t15071 t14690)
(.stop 95 t15071 t14691))
(.stop 63 t15072 t15368))))
(.right false 171500000000000000000000000
(.stop 47 t15434 t15342)
(.stop 63 t15434 t15368)))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t15079 t14688)
(.stop 95 t15079 t14689))
(.stop 63 t15080 t15342))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15082 t14688)
(.stop 63 t15083 t14688))
(.right true 163750000000000000000000000
(.stop 127 t15081 t15402)
(.stop 63 t15081 t15403)))
(.stop 95 t15084 t15342)))
(.left false 687500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15079 t15425)
(.stop 63 t15079 t15426))
(.stop 63 t15080 t14690))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15079 t14695)
(.stop 63 t15079 t14696))
(.stop 63 t15080 t14691)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15082 t15425)
(.stop 95 t15083 t15425))
(.stop 63 t15081 t15426))
(.stop 63 t15084 t14690))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15082 t14695)
(.stop 95 t15083 t14695))
(.stop 95 t15081 t14696))
(.stop 95 t15084 t14691)))))
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t15085 t15342)
(.stop 63 t15086 t15342))
(.left false 687500000000000000000000000
(.stop 47 t15085 t15368)
(.stop 127 t15086 t15368))))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t14896 t14698)
(.right true 163750000000000000000000000
(.stop 159 t14897 t14704)
(.stop 95 t14897 t14705)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14899 t14704)
(.stop 127 t14899 t14705))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14944 t14704)
(.stop 127 t14945 t14704))
(.stop 127 t14900 t14705))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14896 t14706)
(.stop 127 t14896 t14707))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14942 t14706)
(.stop 127 t14943 t14706))
(.stop 127 t14897 t14707)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14899 t14706)
(.stop 127 t14899 t14707))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14944 t14706)
(.stop 191 t14945 t14706))
(.stop 255 t14900 t14707)))))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14901 t14704)
(.stop 95 t14901 t14705))
(.right true 163750000000000000000000000
(.stop 95 t14902 t14704)
(.stop 63 t14902 t14705)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t14950 t14706)
(.stop 127 t14951 t14706))
(.stop 95 t14901 t14707))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t14952 t14706)
(.stop 63 t14952 t14707))
(.stop 95 t14953 t14699))))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t14954 t14704)
(.stop 159 t14955 t14704))
(.stop 95 t14903 t14705))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t14961 t14704)
(.stop 95 t14962 t14704))
(.stop 95 t14904 t14705)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 127 t14956 t14706)
(.stop 159 t14957 t14706))
(.left false 593750000000000000000000000
(.stop 127 t14958 t14706)
(.stop 159 t14959 t14706)))
(.stop 159 t14903 t14707))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 593750000000000000000000000
(.stop 127 t14963 t14706)
(.stop 159 t14964 t14706))
(.stop 127 t14962 t14706))
(.stop 95 t14904 t14707))))))
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14896 t14717)
(.stop 159 t14896 t14719))
(.right true 163750000000000000000000000
(.stop 159 t14896 t14745)
(.stop 191 t14896 t14746)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14942 t14717)
(.stop 191 t14943 t14717))
(.left true 568334960937500000000000000
(.stop 127 t14942 t14719)
(.stop 127 t14943 t14719)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14942 t14745)
(.left false 531250000000000000000000000
(.stop 159 t14965 t14745)
(.stop 159 t14966 t14745)))
(.left true 568334960937500000000000000
(.stop 159 t14942 t14746)
(.stop 159 t14943 t14746)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14899 t14717)
(.stop 159 t14899 t14719))
(.right true 163750000000000000000000000
(.stop 159 t14899 t14745)
(.stop 191 t14899 t14746)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14944 t14717)
(.stop 319 t14945 t14717))
(.left true 568334960937500000000000000
(.stop 159 t14944 t14719)
(.stop 159 t14945 t14719)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t14944 t14745)
(.left false 593750000000000000000000000
(.stop 191 t14946 t14745)
(.stop 191 t14947 t14745)))
(.left true 568334960937500000000000000
(.stop 159 t14944 t14746)
(.stop 191 t14945 t14746))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 531250000000000000000000000
(.stop 127 t14971 t14717)
(.stop 159 t14972 t14717))
(.left false 531250000000000000000000000
(.stop 127 t14973 t14717)
(.stop 127 t14974 t14717)))
(.stop 159 t14901 t14719))
(.left true 663256835937500000000000000
(.right true 163750000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t14971 t14745)
(.stop 359 t14972 t14745))
(.stop 159 t14950 t14746))
(.right true 163750000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t14973 t14745)
(.stop 255 t14974 t14745))
(.stop 127 t14951 t14746))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.stop 191 t14952 t14717)
(.stop 95 t14952 t14719))
(.stop 191 t14953 t14710))
(.left true 767670898437500000000000000
(.left false 531250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14975 t14745)
(.stop 95 t14975 t14746))
(.right true 163750000000000000000000000
(.stop 159 t14976 t14745)
(.stop 95 t14976 t14746)))
(.left false 531250000000000000000000000
(.stop 95 t15435 t14711)
(.stop 159 t15436 t14711)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 191 t14956 t14717)
(.stop 319 t14957 t14717))
(.left false 593750000000000000000000000
(.stop 159 t14958 t14717)
(.right false 557375000000000000000000000
(.stop 159 t14959 t15437)
(.stop 191 t14959 t15438))))
(.left true 663256835937500000000000000
(.stop 159 t14954 t14719)
(.stop 127 t14955 t14719)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t14956 t15439)
(.stop 319 t14956 t15440))
(.right false 643125000000000000000000000
(.stop 255 t14957 t15439)
(.left true 638636474609375000000000000
(.stop 191 t14983 t15440)
(.stop 255 t14984 t15440))))
(.left false 593750000000000000000000000
(.right false 643125000000000000000000000
(.stop 159 t14958 t15439)
(.stop 255 t14958 t15440))
(.right false 643125000000000000000000000
(.stop 319 t14959 t15439)
(.left true 688470458984375000000000000
(.stop 319 t14985 t15440)
(.stop 319 t14986 t15440)))))
(.left true 663256835937500000000000000
(.stop 191 t14954 t14746)
(.stop 159 t14955 t14746))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t14963 t14717)
(.stop 319 t14964 t14717))
(.stop 95 t14961 t14719))
(.left false 593750000000000000000000000
(.stop 159 t14987 t14710)
(.right true 163750000000000000000000000
(.stop 127 t14988 t14717)
(.stop 95 t14988 t14719))))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.left false 593750000000000000000000000
(.right false 643125000000000000000000000
(.stop 159 t14963 t15439)
(.stop 255 t14963 t15440))
(.right false 643125000000000000000000000
(.stop 255 t14964 t15439)
(.left true 740677490234375000000000000
(.stop 255 t14991 t15440)
(.stop 191 t14992 t15440))))
(.stop 127 t14961 t14746))
(.left false 593750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14987 t14745)
(.stop 95 t14987 t14746))
(.right true 163750000000000000000000000
(.stop 191 t14988 t14745)
(.stop 95 t14988 t14746)))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14905 t14704)
(.stop 127 t14905 t14705))
(.right true 163750000000000000000000000
(.stop 127 t14907 t14704)
(.stop 127 t14907 t14705)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14927 t14704)
(.stop 159 t14928 t14704))
(.stop 191 t14906 t14705))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14993 t14704)
(.stop 191 t14994 t14704))
(.right true 193437500000000000000000000
(.stop 127 t14908 t14730)
(.stop 95 t14908 t14731)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14905 t14706)
(.stop 127 t14905 t14707))
(.right true 163750000000000000000000000
(.stop 127 t14907 t14706)
(.stop 127 t14907 t14707)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14927 t14706)
(.stop 255 t14928 t14706))
(.right true 193437500000000000000000000
(.stop 159 t14906 t15410)
(.stop 95 t14906 t15411)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14993 t14706)
(.stop 255 t14994 t14706))
(.right true 193437500000000000000000000
(.stop 159 t14908 t15410)
(.stop 95 t14908 t15411))))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t14936 t14704)
(.stop 191 t14937 t14704))
(.left false 656250000000000000000000000
(.stop 159 t14938 t14704)
(.stop 191 t14939 t14704)))
(.stop 127 t14911 t14705))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 127 t14940 t14704)
(.stop 191 t14941 t14704))
(.left false 656250000000000000000000000
(.stop 95 t15001 t14704)
(.stop 127 t15002 t14704)))
(.stop 95 t14914 t14705)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t15003 t14704)
(.stop 191 t15004 t14704))
(.left false 718750000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t14917 t15441)
(.stop 159 t14917 t15442))
(.right false 385875000000000000000000000
(.stop 159 t14918 t15441)
(.stop 191 t14918 t15442))))
(.right true 193437500000000000000000000
(.stop 127 t14915 t14730)
(.stop 95 t14915 t14731)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 255 t14921 t14704)
(.right false 385875000000000000000000000
(.stop 159 t14922 t15441)
(.stop 159 t14922 t15442)))
(.left false 718750000000000000000000000
(.stop 159 t14923 t14704)
(.stop 255 t14924 t14704)))
(.stop 159 t15429 t14705))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 191 t14936 t14706)
(.stop 255 t14937 t14706))
(.left false 656250000000000000000000000
(.stop 255 t14938 t14706)
(.right false 471625000000000000000000000
(.stop 159 t14939 t15443)
(.stop 191 t14939 t15444))))
(.stop 255 t14911 t14707))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 191 t14940 t14706)
(.right false 471625000000000000000000000
(.stop 159 t14941 t15443)
(.stop 191 t14941 t15444)))
(.left false 656250000000000000000000000
(.stop 127 t15001 t14706)
(.stop 159 t15002 t14706)))
(.stop 159 t14914 t14707)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 255 t15003 t14706)
(.stop 255 t15004 t14706))
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t14917 t15443)
(.stop 255 t14917 t15444))
(.right false 471625000000000000000000000
(.stop 255 t14918 t15443)
(.stop 255 t14918 t15444))))
(.left true 663256835937500000000000000
(.stop 159 t14916 t14707)
(.stop 159 t14935 t14707)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t14921 t15443)
(.stop 191 t14921 t15444))
(.right false 471625000000000000000000000
(.stop 191 t14922 t15443)
(.stop 255 t14922 t15444)))
(.left false 718750000000000000000000000
(.stop 319 t14923 t14706)
(.right false 471625000000000000000000000
(.stop 191 t14924 t15443)
(.stop 191 t14924 t15444))))
(.stop 255 t15429 t14707))))))
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14905 t14717)
(.stop 159 t14905 t14719))
(.right true 163750000000000000000000000
(.stop 159 t14907 t14717)
(.stop 159 t14907 t14719)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14905 t14745)
(.stop 191 t14905 t14746))
(.right true 163750000000000000000000000
(.stop 159 t14907 t14745)
(.stop 159 t14907 t14746))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14927 t14717)
(.left false 656250000000000000000000000
(.stop 191 t15008 t14717)
(.stop 191 t15009 t14717)))
(.left true 568334960937500000000000000
(.stop 159 t14927 t14719)
(.stop 191 t14928 t14719)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t14927 t14745)
(.left false 656250000000000000000000000
(.stop 255 t15008 t14745)
(.stop 191 t15009 t14745)))
(.left true 568334960937500000000000000
(.stop 191 t14927 t14746)
(.stop 255 t14928 t14746))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14993 t14717)
(.stop 255 t14994 t14717))
(.right true 193437500000000000000000000
(.stop 191 t14908 t15418)
(.stop 127 t14908 t15419)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14993 t14745)
(.stop 319 t14994 t14745))
(.left true 568334960937500000000000000
(.stop 159 t14993 t14746)
(.stop 191 t14994 t14746))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t14936 t15437)
(.stop 191 t14936 t15438))
(.right false 557375000000000000000000000
(.stop 191 t14937 t15437)
(.stop 255 t14937 t15438)))
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t14938 t15437)
(.stop 319 t14938 t15438))
(.right false 557375000000000000000000000
(.stop 255 t14939 t15437)
(.left true 688470458984375000000000000
(.stop 255 t15012 t15438)
(.stop 255 t15013 t15438)))))
(.left true 663256835937500000000000000
(.stop 191 t14912 t14719)
(.stop 159 t14913 t14719)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t14936 t15439)
(.left true 638636474609375000000000000
(.stop 191 t15016 t15440)
(.stop 255 t15017 t15440)))
(.right false 643125000000000000000000000
(.stop 319 t14937 t15439)
(.left true 638636474609375000000000000
(.stop 191 t15018 t15440)
(.stop 255 t15019 t15440))))
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.left true 688470458984375000000000000
(.stop 255 t15022 t15439)
(.stop 255 t15023 t15439))
(.left true 688470458984375000000000000
(.stop 359 t15022 t15440)
(.left false 640625000000000000000000000
(.stop 255 t15024 t15440)
(.stop 255 t15025 t15440))))
(.right false 643125000000000000000000000
(.left true 688470458984375000000000000
(.stop 255 t15012 t15439)
(.stop 319 t15013 t15439))
(.left true 688470458984375000000000000
(.left false 671875000000000000000000000
(.stop 255 t15028 t15440)
(.stop 255 t15029 t15440))
(.left false 671875000000000000000000000
(.stop 319 t15030 t15440)
(.stop 319 t15031 t15440))))))
(.left true 663256835937500000000000000
(.stop 319 t14912 t14746)
(.stop 191 t14913 t14746))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t14940 t15437)
(.stop 255 t14940 t15438))
(.right false 557375000000000000000000000
(.stop 255 t14941 t15437)
(.left true 740677490234375000000000000
(.stop 191 t15036 t15438)
(.stop 191 t15039 t15438))))
(.left false 656250000000000000000000000
(.stop 191 t15001 t14717)
(.right false 557375000000000000000000000
(.stop 159 t15002 t15437)
(.stop 191 t15002 t15438))))
(.stop 255 t14914 t14719))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.left true 740677490234375000000000000
(.stop 255 t15032 t15439)
(.stop 191 t15035 t15439))
(.left true 740677490234375000000000000
(.left false 640625000000000000000000000
(.stop 255 t15033 t15440)
(.stop 255 t15034 t15440))
(.stop 319 t15035 t15440)))
(.right false 643125000000000000000000000
(.left true 740677490234375000000000000
(.stop 319 t15036 t15439)
(.stop 255 t15039 t15439))
(.left true 740677490234375000000000000
(.left false 671875000000000000000000000
(.stop 255 t15037 t15440)
(.stop 319 t15038 t15440))
(.left false 671875000000000000000000000
(.stop 255 t15040 t15440)
(.stop 255 t15041 t15440)))))
(.stop 159 t14933 t14746))
(.right true 163750000000000000000000000
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 159 t15001 t15439)
(.stop 255 t15001 t15440))
(.right false 643125000000000000000000000
(.stop 255 t15002 t15439)
(.left true 795257568359375000000000000
(.stop 255 t15044 t15440)
(.stop 159 t15045 t15440))))
(.stop 95 t14934 t14746)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t15003 t15437)
(.stop 255 t15003 t15438))
(.stop 319 t15004 t14717))
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 319 t14917 t15437)
(.left true 688470458984375000000000000
(.stop 255 t15046 t15438)
(.stop 255 t15047 t15438)))
(.right false 557375000000000000000000000
(.stop 319 t14918 t15437)
(.left true 688470458984375000000000000
(.stop 255 t15048 t15438)
(.stop 255 t15049 t15438)))))
(.left true 663256835937500000000000000
(.stop 191 t14916 t14719)
(.stop 191 t14935 t14719)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t15003 t15439)
(.stop 319 t15003 t15440))
(.stop 359 t15004 t14745))
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.left true 688470458984375000000000000
(.stop 255 t15046 t15439)
(.stop 319 t15047 t15439))
(.left true 688470458984375000000000000
(.stop 319 t15046 t15440)
(.left false 703125000000000000000000000
(.stop 319 t15052 t15440)
(.stop 319 t15053 t15440))))
(.right false 643125000000000000000000000
(.left true 688470458984375000000000000
(.stop 255 t15048 t15439)
(.stop 319 t15049 t15439))
(.left true 688470458984375000000000000
(.stop 255 t15048 t15440)
(.stop 359 t15049 t15440)))))
(.left true 663256835937500000000000000
(.stop 255 t14916 t14746)
(.stop 191 t14935 t14746))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t14921 t15437)
(.left true 740677490234375000000000000
(.stop 255 t15054 t15438)
(.stop 255 t15055 t15438)))
(.right false 557375000000000000000000000
(.stop 319 t14922 t15437)
(.left true 740677490234375000000000000
(.stop 255 t15056 t15438)
(.stop 255 t15057 t15438))))
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t14923 t15437)
(.stop 255 t14923 t15438))
(.right false 557375000000000000000000000
(.stop 255 t14924 t15437)
(.stop 319 t14924 t15438))))
(.left true 767670898437500000000000000
(.stop 159 t14919 t14719)
(.stop 127 t14920 t14719)))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.left true 740677490234375000000000000
(.stop 319 t15054 t15439)
(.stop 319 t15055 t15439))
(.left true 740677490234375000000000000
(.left false 703125000000000000000000000
(.stop 319 t15062 t15440)
(.stop 319 t15063 t15440))
(.left false 703125000000000000000000000
(.stop 255 t15064 t15440)
(.stop 255 t15065 t15440))))
(.right false 643125000000000000000000000
(.left true 740677490234375000000000000
(.stop 319 t15056 t15439)
(.stop 319 t15057 t15439))
(.left true 740677490234375000000000000
(.left false 734375000000000000000000000
(.stop 319 t15066 t15440)
(.stop 255 t15067 t15440))
(.left false 734375000000000000000000000
(.stop 255 t15068 t15440)
(.stop 255 t15069 t15440)))))
(.stop 191 t14919 t14746))
(.right true 163750000000000000000000000
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.left true 795257568359375000000000000
(.stop 191 t15058 t15439)
(.stop 159 t15059 t15439))
(.left true 795257568359375000000000000
(.stop 255 t15058 t15440)
(.stop 191 t15059 t15440)))
(.right false 643125000000000000000000000
(.left true 795257568359375000000000000
(.stop 255 t15060 t15439)
(.stop 191 t15061 t15439))
(.left true 795257568359375000000000000
(.stop 319 t15060 t15440)
(.stop 191 t15061 t15440))))
(.stop 127 t14920 t14746)))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t15073 t14698)
(.stop 95 t15073 t14699))
(.stop 63 t15074 t15370))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t15071 t14698)
(.left true 881577148437500000000000000
(.stop 127 t15077 t14699)
(.stop 63 t15078 t14699)))
(.stop 63 t15072 t15370)))
(.left false 562500000000000000000000000
(.stop 47 t15075 t15370)
(.stop 47 t15076 t15370)))
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t15073 t14710)
(.stop 319 t15073 t14711))
(.stop 63 t15074 t14713))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15077 t14710)
(.stop 95 t15078 t14710))
(.left true 881577148437500000000000000
(.left false 593750000000000000000000000
(.stop 95 t15445 t14711)
(.stop 127 t15446 t14711))
(.stop 95 t15078 t14711)))
(.stop 95 t15072 t14713)))
(.left false 562500000000000000000000000
(.stop 47 t15075 t14713)
(.stop 63 t15076 t14713))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t15087 t14704)
(.stop 63 t15087 t14705))
(.stop 95 t15088 t14698))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t15087 t14706)
(.stop 63 t15087 t14707))
(.stop 95 t15088 t14699)))
(.right false 428750000000000000000000000
(.stop 63 t15080 t14698)
(.stop 63 t15080 t14699)))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t15089 t14704)
(.stop 127 t15090 t14704))
(.stop 95 t15083 t14704))
(.stop 95 t15081 t14705))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t15089 t14706)
(.stop 159 t15090 t14706))
(.stop 95 t15082 t14707))
(.right true 163750000000000000000000000
(.stop 127 t15083 t14706)
(.stop 63 t15083 t14707))))
(.right false 428750000000000000000000000
(.stop 95 t15084 t14698)
(.stop 95 t15084 t14699))))
(.left false 687500000000000000000000000
(.stop 63 t15085 t15370)
(.left true 1207871093750000000000000000
(.stop 63 t15093 t15370)
(.stop 47 t15094 t15370))))
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 656250000000000000000000000
(.stop 159 t15091 t14710)
(.right true 163750000000000000000000000
(.stop 127 t15092 t14717)
(.stop 63 t15092 t14719)))
(.stop 127 t15088 t14710))
(.left true 881577148437500000000000000
(.left false 656250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15091 t14745)
(.stop 63 t15091 t14746))
(.right true 163750000000000000000000000
(.stop 159 t15092 t14745)
(.stop 95 t15092 t14746)))
(.stop 127 t15088 t14711)))
(.right false 600250000000000000000000000
(.stop 95 t15080 t14710)
(.stop 95 t15080 t14711)))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t15089 t14717)
(.stop 159 t15090 t14717))
(.stop 95 t15082 t14719))
(.left false 718750000000000000000000000
(.stop 127 t15447 t14710)
(.stop 127 t15448 t14710)))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t15089 t14745)
(.stop 191 t15090 t14745))
(.stop 95 t15082 t14746))
(.left false 718750000000000000000000000
(.stop 127 t15447 t14711)
(.stop 159 t15448 t14711))))
(.right false 600250000000000000000000000
(.stop 127 t15084 t14710)
(.stop 127 t15084 t14711))))
(.left false 687500000000000000000000000
(.stop 63 t15085 t14713)
(.stop 127 t15086 t14713))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t14688)
(.left true 310859375000000000000000000
(.stop 95 t15096 t14688)
(.left false 812500000000000000000000000
(.stop 95 t15449 t14688)
(.stop 95 t15450 t14688))))
(.left true 215937500000000000000000000
(.stop 191 t15095 t14689)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t15402)
(.stop 127 t15096 t15403))
(.right true 163750000000000000000000000
(.stop 95 t15097 t15402)
(.right false 128625000000000000000000000
(.stop 95 t15097 t15451)
(.stop 127 t15097 t15452))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15098 t14688)
(.left true 310859375000000000000000000
(.stop 95 t15100 t14688)
(.left false 937500000000000000000000000
(.stop 95 t15453 t14688)
(.stop 127 t15454 t14688))))
(.left true 215937500000000000000000000
(.stop 159 t15098 t14689)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t15402)
(.stop 127 t15100 t15403))
(.right true 163750000000000000000000000
(.stop 95 t15101 t15402)
(.right false 128625000000000000000000000
(.stop 127 t15101 t15451)
(.stop 127 t15101 t15452)))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t15095 t14692)
(.stop 127 t15095 t14693))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.stop 255 t15096 t14692)
(.right true 163750000000000000000000000
(.stop 95 t15096 t15404)
(.stop 127 t15096 t15405)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15097 t15408)
(.stop 159 t15097 t15409))
(.right true 163750000000000000000000000
(.stop 127 t15097 t15404)
(.left false 812500000000000000000000000
(.stop 127 t15449 t15405)
(.stop 127 t15450 t15405))))))
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t15098 t14692)
(.stop 127 t15098 t14693))
(.right false 214375000000000000000000000
(.left true 310859375000000000000000000
(.stop 191 t15100 t14692)
(.right true 163750000000000000000000000
(.stop 95 t15101 t15408)
(.left false 937500000000000000000000000
(.stop 95 t15453 t15409)
(.stop 95 t15454 t15409))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t15404)
(.stop 127 t15100 t15405))
(.right true 163750000000000000000000000
(.stop 127 t15101 t15404)
(.left false 937500000000000000000000000
(.stop 127 t15453 t15405)
(.stop 127 t15454 t15405)))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t14695)
(.right false 300125000000000000000000000
(.stop 127 t15095 t15377)
(.stop 127 t15095 t15378)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t14695)
(.right false 300125000000000000000000000
(.stop 127 t15096 t15377)
(.stop 159 t15096 t15378)))
(.right true 163750000000000000000000000
(.stop 159 t15097 t14695)
(.right false 300125000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t15449 t15377)
(.stop 127 t15450 t15377))
(.left false 812500000000000000000000000
(.stop 127 t15449 t15378)
(.stop 127 t15450 t15378))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15098 t14695)
(.right false 300125000000000000000000000
(.stop 127 t15098 t15377)
(.stop 127 t15098 t15378)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t14695)
(.right false 300125000000000000000000000
(.stop 127 t15100 t15377)
(.stop 159 t15100 t15378)))
(.right true 163750000000000000000000000
(.stop 127 t15101 t14695)
(.right false 300125000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t15453 t15377)
(.stop 127 t15454 t15377))
(.left false 937500000000000000000000000
(.stop 127 t15453 t15378)
(.stop 127 t15454 t15378)))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t14704)
(.right true 193437500000000000000000000
(.stop 95 t15095 t14730)
(.stop 127 t15095 t14731)))
(.right true 163750000000000000000000000
(.stop 95 t15098 t14704)
(.right true 193437500000000000000000000
(.stop 95 t15098 t14730)
(.stop 127 t15098 t14731))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t14706)
(.right true 193437500000000000000000000
(.stop 95 t15095 t15410)
(.stop 159 t15095 t15411)))
(.right true 163750000000000000000000000
(.stop 95 t15098 t14706)
(.right true 193437500000000000000000000
(.stop 95 t15098 t15410)
(.stop 127 t15098 t15411)))))
(.left false 875000000000000000000000000
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t14704)
(.right true 193437500000000000000000000
(.stop 127 t15096 t14730)
(.stop 159 t15096 t14731)))
(.right true 163750000000000000000000000
(.stop 159 t15097 t14704)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15103 t14730)
(.stop 159 t15103 t14731))
(.left false 812500000000000000000000000
(.stop 127 t15455 t14705)
(.stop 127 t15456 t14705)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t14706)
(.right true 193437500000000000000000000
(.stop 127 t15096 t15410)
(.stop 159 t15096 t15411)))
(.right true 163750000000000000000000000
(.stop 191 t15097 t14706)
(.left true 372558593750000000000000000
(.stop 191 t15103 t14707)
(.left false 812500000000000000000000000
(.stop 127 t15455 t14707)
(.stop 127 t15456 t14707))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t14704)
(.right true 193437500000000000000000000
(.stop 127 t15100 t14730)
(.stop 159 t15100 t14731)))
(.right true 163750000000000000000000000
(.stop 127 t15101 t14704)
(.right true 193437500000000000000000000
(.stop 159 t15101 t14730)
(.left false 937500000000000000000000000
(.stop 127 t15453 t14731)
(.stop 127 t15454 t14731)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t14706)
(.right true 193437500000000000000000000
(.stop 127 t15100 t15410)
(.stop 159 t15100 t15411)))
(.right true 163750000000000000000000000
(.stop 127 t15101 t14706)
(.left true 372558593750000000000000000
(.stop 159 t15105 t14707)
(.stop 191 t15106 t14707)))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t14717)
(.stop 191 t15095 t14719))
(.right true 163750000000000000000000000
(.stop 95 t15098 t14717)
(.stop 159 t15098 t14719)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t14745)
(.stop 159 t15095 t14746))
(.right true 163750000000000000000000000
(.stop 95 t15098 t14745)
(.stop 159 t15098 t14746))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t14717)
(.stop 191 t15096 t14719))
(.right true 163750000000000000000000000
(.stop 95 t15096 t14745)
(.stop 159 t15096 t14746)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t15097 t14717)
(.left true 372558593750000000000000000
(.stop 159 t15103 t14719)
(.stop 191 t15104 t14719)))
(.left true 372558593750000000000000000
(.stop 191 t15103 t14711)
(.right true 163750000000000000000000000
(.stop 127 t15104 t14745)
(.stop 159 t15104 t14746)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t14717)
(.stop 159 t15100 t14719))
(.stop 191 t15100 t14711))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15101 t14717)
(.left true 372558593750000000000000000
(.stop 159 t15105 t14719)
(.stop 159 t15106 t14719)))
(.right true 163750000000000000000000000
(.stop 127 t15101 t14745)
(.stop 191 t15101 t14746))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14688)
(.right true 163750000000000000000000000
(.stop 95 t15108 t15427)
(.stop 95 t15108 t15428)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14688)
(.right true 163750000000000000000000000
(.stop 95 t15110 t15427)
(.stop 95 t15110 t15428))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t15402)
(.stop 127 t15108 t15402))
(.left true 524433593750000000000000000
(.stop 95 t15107 t15403)
(.stop 95 t15108 t15403)))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15109 t15402)
(.stop 191 t15110 t15402))
(.left true 524433593750000000000000000
(.stop 95 t15109 t15403)
(.stop 127 t15110 t15403)))))
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15113 t15427)
(.left false 781250000000000000000000000
(.stop 95 t15114 t15427)
(.stop 95 t15115 t15427)))
(.stop 95 t15457 t15428))
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t15116 t15427)
(.left true 767670898437500000000000000
(.stop 95 t15117 t15427)
(.stop 95 t15118 t15427)))
(.stop 95 t15458 t15428)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15121 t15427)
(.stop 127 t15122 t15427))
(.left true 663256835937500000000000000
(.stop 95 t15123 t15427)
(.stop 127 t15124 t15427)))
(.stop 95 t15459 t15428))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t15427)
(.stop 127 t15132 t15427))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t15133 t15460)
(.stop 127 t15133 t15461))
(.right false 42875000000000000000000000
(.stop 95 t15136 t15460)
(.stop 127 t15136 t15461))))
(.stop 95 t15462 t15428))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15113 t15430)
(.stop 127 t15139 t15430))
(.left true 663256835937500000000000000
(.stop 95 t15113 t15431)
(.stop 127 t15139 t15431)))
(.stop 95 t15457 t15403))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 159 t15463 t15430)
(.left false 781250000000000000000000000
(.stop 95 t15119 t15431)
(.stop 95 t15117 t15431)))
(.left false 781250000000000000000000000
(.stop 95 t15120 t15402)
(.right false 128625000000000000000000000
(.stop 95 t15118 t15430)
(.stop 95 t15118 t15431))))
(.stop 95 t15458 t15403)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t15125 t15430)
(.left true 663256835937500000000000000
(.stop 95 t15123 t15430)
(.stop 127 t15124 t15430)))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15121 t15431)
(.stop 127 t15122 t15431))
(.left true 663256835937500000000000000
(.stop 95 t15123 t15431)
(.stop 127 t15124 t15431))))
(.right false 128625000000000000000000000
(.stop 95 t15459 t15451)
(.stop 95 t15459 t15452)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t15430)
(.stop 95 t15132 t15430))
(.left true 767670898437500000000000000
(.stop 127 t15133 t15430)
(.stop 127 t15136 t15430)))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t15431)
(.stop 127 t15132 t15431))
(.left true 767670898437500000000000000
(.stop 127 t15133 t15431)
(.stop 127 t15136 t15431))))
(.stop 191 t15462 t15403))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right false 214375000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t14692)
(.right true 163750000000000000000000000
(.stop 127 t15108 t15408)
(.stop 95 t15108 t15409)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14692)
(.right true 163750000000000000000000000
(.stop 127 t15110 t15408)
(.stop 95 t15110 t15409))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t14693)
(.right true 163750000000000000000000000
(.stop 127 t15108 t15404)
(.stop 95 t15108 t15405)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t14693)
(.right true 163750000000000000000000000
(.stop 127 t15110 t15404)
(.stop 95 t15110 t15405)))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t14695)
(.right false 300125000000000000000000000
(.stop 127 t15108 t15432)
(.stop 159 t15108 t15433)))
(.left true 524433593750000000000000000
(.stop 127 t15107 t14696)
(.right false 300125000000000000000000000
(.stop 127 t15108 t15377)
(.stop 127 t15108 t15378))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15109 t14695)
(.right false 300125000000000000000000000
(.stop 127 t15110 t15432)
(.stop 127 t15110 t15433)))
(.left true 524433593750000000000000000
(.stop 127 t15109 t14696)
(.right false 300125000000000000000000000
(.stop 127 t15110 t15377)
(.stop 127 t15110 t15378))))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15113 t15408)
(.stop 159 t15139 t15408))
(.stop 95 t15457 t15409))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15113 t15404)
(.stop 191 t15139 t15404))
(.stop 95 t15457 t15405)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t15119 t15408)
(.stop 127 t15117 t15408))
(.left false 781250000000000000000000000
(.stop 95 t15120 t15408)
(.stop 127 t15118 t15408)))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15119 t15404)
(.stop 127 t15117 t15404))
(.left false 781250000000000000000000000
(.stop 127 t15120 t15404)
(.stop 127 t15118 t15404))))
(.stop 159 t15458 t15426)))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t15408)
(.stop 319 t15141 t15408))
(.stop 95 t15459 t15409))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t15404)
(.left false 843750000000000000000000000
(.stop 127 t15122 t15404)
(.stop 127 t15124 t15404)))
(.stop 127 t15459 t15405)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t15408)
(.stop 127 t15132 t15408))
(.left true 767670898437500000000000000
(.stop 127 t15133 t15408)
(.stop 127 t15136 t15408)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t15131 t15404)
(.stop 159 t15133 t15404))
(.left false 843750000000000000000000000
(.stop 127 t15132 t15404)
(.stop 127 t15136 t15404))))
(.right false 214375000000000000000000000
(.stop 95 t15462 t15409)
(.stop 95 t15462 t15405)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15113 t15432)
(.stop 255 t15139 t15432))
(.left true 663256835937500000000000000
(.stop 159 t15113 t15433)
(.left false 781250000000000000000000000
(.stop 159 t15114 t15433)
(.stop 159 t15115 t15433))))
(.right false 300125000000000000000000000
(.stop 127 t15457 t15377)
(.stop 127 t15457 t15378)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15119 t15432)
(.stop 159 t15119 t15433))
(.right false 300125000000000000000000000
(.stop 159 t15117 t15432)
(.stop 159 t15117 t15433)))
(.left false 781250000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15120 t15432)
(.stop 159 t15120 t15433))
(.right false 300125000000000000000000000
(.stop 127 t15118 t15432)
(.stop 159 t15118 t15433))))
(.stop 191 t15458 t14696)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15140 t15432)
(.left false 843750000000000000000000000
(.stop 159 t15122 t15432)
(.stop 127 t15124 t15432)))
(.left true 663256835937500000000000000
(.stop 159 t15140 t15433)
(.left false 843750000000000000000000000
(.stop 159 t15122 t15433)
(.stop 159 t15124 t15433))))
(.right false 300125000000000000000000000
(.stop 127 t15459 t15377)
(.stop 127 t15459 t15378)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t15432)
(.stop 159 t15133 t15432))
(.left false 843750000000000000000000000
(.stop 191 t15131 t15433)
(.stop 191 t15133 t15433)))
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t15132 t15432)
(.stop 159 t15132 t15433))
(.right false 300125000000000000000000000
(.stop 159 t15136 t15432)
(.stop 159 t15136 t15433))))
(.right false 300125000000000000000000000
(.stop 127 t15462 t15377)
(.stop 127 t15462 t15378))))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t14688)
(.right true 163750000000000000000000000
(.stop 95 t15147 t15427)
(.stop 95 t15147 t15428)))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14688)
(.right true 163750000000000000000000000
(.stop 95 t15149 t15427)
(.stop 95 t15149 t15428))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t15402)
(.stop 255 t15147 t15402))
(.left true 524433593750000000000000000
(.stop 95 t15146 t15403)
(.stop 159 t15147 t15403)))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15148 t15402)
(.stop 127 t15149 t15402))
(.left true 524433593750000000000000000
(.stop 95 t15148 t15403)
(.stop 159 t15149 t15403)))))
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15150 t15427)
(.stop 159 t15151 t15427))
(.left true 663256835937500000000000000
(.stop 95 t15152 t15427)
(.right false 42875000000000000000000000
(.stop 95 t15153 t15460)
(.stop 95 t15153 t15461))))
(.stop 127 t15464 t15428))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t15156 t15460)
(.stop 127 t15156 t15461))
(.right false 42875000000000000000000000
(.stop 127 t15157 t15460)
(.stop 127 t15157 t15461)))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t15158 t15460)
(.stop 159 t15158 t15461))
(.right false 42875000000000000000000000
(.stop 159 t15161 t15460)
(.stop 159 t15161 t15461))))
(.stop 95 t15465 t15428)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.right false 42875000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15166 t15460)
(.stop 95 t15167 t15460))
(.left true 663256835937500000000000000
(.stop 95 t15166 t15461)
(.stop 95 t15167 t15461)))
(.right false 42875000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15168 t15460)
(.stop 95 t15169 t15460))
(.stop 159 t15183 t15461)))
(.right false 42875000000000000000000000
(.stop 95 t15466 t15467)
(.stop 95 t15466 t15468)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15171 t15460)
(.stop 127 t15172 t15460))
(.stop 159 t15170 t15461))
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15173 t15460)
(.stop 127 t15174 t15460))
(.left false 953125000000000000000000000
(.stop 127 t15173 t15461)
(.stop 127 t15174 t15461))))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15176 t15460)
(.stop 127 t15177 t15460))
(.stop 159 t15175 t15461))
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15178 t15460)
(.stop 127 t15179 t15460))
(.left false 984375000000000000000000000
(.stop 127 t15178 t15461)
(.stop 127 t15179 t15461)))))
(.left false 968750000000000000000000000
(.stop 95 t15469 t15428)
(.stop 95 t15470 t15428)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15150 t15430)
(.stop 127 t15151 t15430))
(.left true 663256835937500000000000000
(.stop 95 t15152 t15430)
(.stop 127 t15153 t15430)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15150 t15431)
(.stop 127 t15151 t15431))
(.stop 255 t15155 t15431)))
(.right false 128625000000000000000000000
(.stop 95 t15464 t15451)
(.stop 95 t15464 t15452)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15156 t15430)
(.stop 127 t15157 t15430))
(.left true 767670898437500000000000000
(.stop 127 t15158 t15430)
(.stop 127 t15161 t15430)))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15156 t15431)
(.stop 127 t15157 t15431))
(.left true 767670898437500000000000000
(.stop 127 t15158 t15431)
(.stop 127 t15161 t15431))))
(.right false 128625000000000000000000000
(.stop 95 t15465 t15451)
(.stop 95 t15465 t15452))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15166 t15430)
(.stop 127 t15167 t15430))
(.stop 127 t15183 t15430))
(.left false 968750000000000000000000000
(.stop 159 t15182 t15431)
(.stop 127 t15183 t15431)))
(.right false 128625000000000000000000000
(.stop 95 t15466 t15451)
(.stop 127 t15466 t15452)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15170 t15430)
(.stop 127 t15184 t15430))
(.left true 767670898437500000000000000
(.stop 127 t15175 t15430)
(.stop 159 t15185 t15430)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15170 t15431)
(.stop 127 t15184 t15431))
(.left true 767670898437500000000000000
(.stop 127 t15175 t15431)
(.stop 127 t15185 t15431))))
(.right false 128625000000000000000000000
(.stop 95 t15471 t15451)
(.stop 95 t15471 t15452)))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t15408)
(.stop 127 t15147 t15408))
(.left true 524433593750000000000000000
(.stop 95 t15146 t15409)
(.stop 95 t15147 t15409)))
(.right true 163750000000000000000000000
(.stop 159 t15472 t15408)
(.stop 255 t15472 t15409)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t15404)
(.stop 127 t15147 t15404))
(.left true 524433593750000000000000000
(.stop 95 t15146 t15405)
(.stop 95 t15147 t15405)))
(.right true 163750000000000000000000000
(.stop 159 t15472 t15404)
(.stop 159 t15472 t15405))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t15154 t15408)
(.stop 159 t15155 t15408))
(.stop 127 t15464 t15409))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15188 t15404)
(.stop 255 t15240 t15404))
(.stop 127 t15464 t15405)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15156 t15408)
(.stop 127 t15157 t15408))
(.left true 767670898437500000000000000
(.stop 159 t15158 t15408)
(.stop 127 t15161 t15408)))
(.stop 95 t15465 t15409))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15156 t15404)
(.stop 159 t15157 t15404))
(.left true 767670898437500000000000000
(.stop 159 t15158 t15404)
(.stop 127 t15161 t15404)))
(.stop 127 t15465 t15405))))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15182 t15408)
(.stop 127 t15183 t15408))
(.stop 127 t15466 t15409))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15182 t15404)
(.stop 127 t15183 t15404))
(.stop 127 t15466 t15405)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15170 t15408)
(.stop 127 t15184 t15408))
(.left true 767670898437500000000000000
(.stop 127 t15175 t15408)
(.stop 127 t15185 t15408)))
(.stop 127 t15471 t15409))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15170 t15404)
(.stop 127 t15184 t15404))
(.left true 767670898437500000000000000
(.stop 127 t15175 t15404)
(.stop 127 t15185 t15404)))
(.stop 127 t15471 t15405))))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t14695)
(.stop 159 t15147 t14695))
(.left true 524433593750000000000000000
(.stop 95 t15148 t14695)
(.stop 127 t15149 t14695)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t14696)
(.right false 300125000000000000000000000
(.stop 127 t15147 t15377)
(.stop 127 t15147 t15378)))
(.left true 524433593750000000000000000
(.stop 127 t15148 t14696)
(.stop 159 t15149 t14696))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15188 t15432)
(.stop 255 t15240 t15432))
(.left true 663256835937500000000000000
(.stop 127 t15188 t15433)
(.stop 255 t15240 t15433)))
(.right false 300125000000000000000000000
(.stop 127 t15464 t15377)
(.stop 127 t15464 t15378)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15156 t15432)
(.stop 159 t15157 t15432))
(.left true 767670898437500000000000000
(.stop 159 t15158 t15432)
(.stop 159 t15161 t15432)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t15156 t15433)
(.stop 159 t15158 t15433))
(.left false 906250000000000000000000000
(.stop 159 t15157 t15433)
(.stop 159 t15161 t15433))))
(.right false 300125000000000000000000000
(.stop 127 t15465 t15377)
(.stop 127 t15465 t15378))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 319 t15466 t15432)
(.stop 255 t15466 t15433))
(.right false 300125000000000000000000000
(.stop 127 t15466 t15377)
(.stop 127 t15466 t15378)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15170 t15432)
(.stop 159 t15184 t15432))
(.stop 255 t15470 t15432))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15170 t15433)
(.stop 159 t15184 t15433))
(.stop 255 t15470 t15433)))
(.right false 300125000000000000000000000
(.stop 127 t15471 t15377)
(.stop 127 t15471 t15378)))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t15427)
(.stop 95 t15245 t15427))
(.stop 63 t15473 t15428))
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t15402)
(.left true 881577148437500000000000000
(.stop 95 t15246 t15402)
(.stop 95 t15247 t15402)))
(.stop 63 t15473 t15403)))
(.right false 85750000000000000000000000
(.stop 95 t15248 t14688)
(.stop 95 t15248 t14689)))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15249 t15427)
(.stop 95 t15250 t15427))
(.left true 881577148437500000000000000
(.stop 127 t15251 t15427)
(.stop 95 t15252 t15427)))
(.stop 95 t15474 t15428))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15249 t15402)
(.stop 95 t15250 t15402))
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t15251 t15430)
(.stop 127 t15251 t15431))
(.stop 95 t15252 t15402)))
(.stop 95 t15474 t15403)))
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t15256 t14688)
(.stop 95 t15257 t14688))
(.left false 843750000000000000000000000
(.stop 95 t15256 t14689)
(.right true 163750000000000000000000000
(.stop 95 t15257 t15402)
(.stop 63 t15257 t15403))))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t15254 t15425)
(.stop 127 t15246 t15425))
(.stop 95 t15255 t15425))
(.stop 95 t15473 t15426))
(.left false 781250000000000000000000000
(.stop 95 t15475 t14690)
(.stop 95 t15476 t14690)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.right false 214375000000000000000000000
(.stop 95 t15249 t15408)
(.stop 127 t15249 t15404))
(.stop 95 t15250 t15425))
(.left true 881577148437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t15251 t15408)
(.stop 127 t15251 t15404))
(.stop 127 t15252 t15425)))
(.stop 95 t15474 t15426))
(.right true 163750000000000000000000000
(.stop 159 t15253 t15425)
(.stop 63 t15253 t15426))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15254 t14695)
(.stop 159 t15246 t14695))
(.stop 127 t15255 t14695))
(.stop 95 t15473 t14696))
(.left false 781250000000000000000000000
(.stop 95 t15475 t14691)
(.stop 95 t15476 t14691)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t15249 t14695)
(.right false 300125000000000000000000000
(.stop 127 t15251 t15432)
(.stop 127 t15251 t15433)))
(.left false 843750000000000000000000000
(.stop 127 t15250 t14695)
(.stop 127 t15252 t14695)))
(.stop 95 t15474 t14696))
(.right true 163750000000000000000000000
(.stop 159 t15253 t14695)
(.stop 63 t15253 t14696))))))
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t15342)
(.stop 47 t15260 t15342))
(.left true 1207871093750000000000000000
(.stop 63 t15261 t15342)
(.stop 47 t15262 t15342)))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t15368)
(.stop 47 t15260 t15368))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t15261 t14690)
(.stop 63 t15261 t14691))
(.stop 47 t15262 t15368)))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t15267 t15460)
(.stop 127 t15267 t15461))
(.stop 95 t15268 t15427))
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t15269 t15460)
(.stop 127 t15269 t15461))
(.stop 127 t15272 t15427)))
(.stop 95 t15477 t15428))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t15267 t15430)
(.stop 127 t15267 t15431))
(.stop 127 t15268 t15402))
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t15269 t15430)
(.stop 127 t15269 t15431))
(.stop 159 t15272 t15402)))
(.stop 95 t15477 t15403)))
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t15478 t14688)
(.stop 63 t15479 t14688))
(.left true 1004975585937500000000000000
(.stop 95 t15292 t14688)
(.stop 95 t15293 t14688)))
(.left false 906250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15273 t15402)
(.stop 63 t15273 t15403))
(.right true 163750000000000000000000000
(.stop 95 t15274 t15402)
(.stop 63 t15274 t15403)))))
(.right false 85750000000000000000000000
(.left true 942089843750000000000000000
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t15275 t15460)
(.stop 127 t15276 t15460))
(.left false 953125000000000000000000000
(.stop 127 t15275 t15461)
(.stop 127 t15276 t15461)))
(.right false 42875000000000000000000000
(.stop 95 t15277 t15460)
(.stop 95 t15277 t15461)))
(.stop 95 t15480 t15428))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t15278 t15460)
(.stop 127 t15279 t15460))
(.left false 984375000000000000000000000
(.stop 127 t15278 t15461)
(.stop 127 t15279 t15461)))
(.right false 42875000000000000000000000
(.stop 127 t15280 t15460)
(.stop 95 t15280 t15461)))
(.stop 95 t15311 t15428)))
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right true 163750000000000000000000000
(.stop 95 t15288 t15427)
(.stop 63 t15288 t15428))
(.stop 95 t15289 t14688))
(.left true 1004975585937500000000000000
(.right true 163750000000000000000000000
(.stop 95 t15286 t15427)
(.stop 63 t15286 t15428))
(.stop 95 t15287 t14688))))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t15281 t15430)
(.stop 127 t15281 t15431))
(.right false 128625000000000000000000000
(.stop 95 t15277 t15430)
(.stop 95 t15277 t15431)))
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 159 t15282 t15430)
(.stop 127 t15282 t15431))
(.right false 128625000000000000000000000
(.stop 95 t15280 t15430)
(.stop 95 t15280 t15431))))
(.left false 968750000000000000000000000
(.stop 95 t15480 t15403)
(.stop 95 t15311 t15403)))
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15285 t15402)
(.stop 63 t15285 t15403))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t15286 t15402)
(.stop 95 t15287 t15402))
(.stop 63 t15302 t15403))))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t15408)
(.stop 95 t15268 t15408))
(.left true 881577148437500000000000000
(.stop 127 t15269 t15408)
(.stop 95 t15272 t15408)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t15404)
(.stop 95 t15268 t15404))
(.left true 881577148437500000000000000
(.stop 127 t15269 t15404)
(.stop 95 t15272 t15404))))
(.stop 127 t15477 t15426))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t15273 t15425)
(.stop 127 t15274 t15425))
(.stop 63 t15481 t15426)))
(.left true 942089843750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15281 t15408)
(.stop 95 t15277 t15408))
(.left true 881577148437500000000000000
(.stop 127 t15282 t15408)
(.stop 127 t15280 t15408)))
(.stop 95 t15482 t15409))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15281 t15404)
(.stop 127 t15277 t15404))
(.left true 881577148437500000000000000
(.stop 127 t15282 t15404)
(.stop 127 t15280 t15404)))
(.stop 95 t15482 t15405)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15285 t15425)
(.left true 1004975585937500000000000000
(.stop 95 t15286 t15425)
(.stop 95 t15287 t15425)))
(.stop 95 t15483 t15426))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15267 t15432)
(.stop 159 t15267 t15433))
(.stop 127 t15268 t14695))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15269 t15432)
(.stop 159 t15269 t15433))
(.stop 159 t15272 t14695)))
(.stop 127 t15477 t14696))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15273 t14695)
(.stop 127 t15274 t14695))
(.stop 95 t15481 t14696)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15281 t15432)
(.stop 159 t15281 t15433))
(.stop 159 t15277 t14695))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15282 t15432)
(.stop 127 t15282 t15433))
(.stop 159 t15280 t14695)))
(.stop 159 t15482 t14696))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15285 t14695)
(.stop 159 t15302 t14695))
(.stop 95 t15483 t14696))))))
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t15303 t14688)
(.stop 63 t15303 t14689))
(.stop 47 t15304 t15342))
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t15305 t14688)
(.stop 95 t15305 t14689))
(.stop 63 t15306 t15342)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15303 t14690)
(.stop 95 t15303 t14691))
(.stop 47 t15304 t15368))
(.right false 257250000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15305 t14690)
(.stop 47 t15306 t14690))
(.left true 1207871093750000000000000000
(.stop 95 t15305 t14691)
(.stop 47 t15306 t14691))))))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t15484 t14704)
(.left false 812500000000000000000000000
(.stop 127 t15107 t14705)
(.stop 127 t15109 t14705)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t15202 t14704)
(.stop 159 t15203 t14704))
(.right true 193437500000000000000000000
(.stop 127 t15108 t14730)
(.stop 95 t15108 t14731)))
(.right true 163750000000000000000000000
(.stop 255 t15110 t14704)
(.stop 255 t15110 t14705))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t15484 t14706)
(.left false 812500000000000000000000000
(.stop 127 t15107 t14707)
(.stop 127 t15109 t14707)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t15202 t14706)
(.stop 191 t15203 t14706))
(.right true 193437500000000000000000000
(.stop 159 t15108 t15410)
(.stop 127 t15108 t15411)))
(.right true 163750000000000000000000000
(.stop 255 t15110 t14706)
(.stop 191 t15110 t14707)))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15204 t14704)
(.stop 191 t15205 t14704))
(.left false 781250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t15114 t15441)
(.stop 191 t15114 t15442))
(.right false 385875000000000000000000000
(.stop 191 t15115 t15441)
(.stop 191 t15115 t15442))))
(.right true 193437500000000000000000000
(.stop 159 t15457 t14730)
(.stop 95 t15457 t14731)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t15119 t15441)
(.stop 191 t15119 t15442))
(.right false 385875000000000000000000000
(.stop 191 t15117 t15441)
(.stop 191 t15117 t15442)))
(.left false 781250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t15120 t15441)
(.stop 191 t15120 t15442))
(.right false 385875000000000000000000000
(.stop 159 t15118 t15441)
(.stop 191 t15118 t15442))))
(.left true 767670898437500000000000000
(.stop 127 t15463 t14705)
(.stop 95 t15485 t14705))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 385875000000000000000000000
(.stop 159 t15140 t15441)
(.stop 191 t15140 t15442))
(.left false 843750000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t15122 t15441)
(.stop 191 t15122 t15442))
(.stop 319 t15124 t14704)))
(.right true 193437500000000000000000000
(.stop 159 t15459 t14730)
(.stop 95 t15459 t14731)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t15131 t15441)
(.stop 255 t15131 t15442))
(.right false 385875000000000000000000000
(.stop 191 t15133 t15441)
(.stop 191 t15133 t15442)))
(.left false 843750000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t15132 t15441)
(.stop 191 t15132 t15442))
(.right false 385875000000000000000000000
(.stop 191 t15136 t15441)
(.stop 191 t15136 t15442))))
(.left true 767670898437500000000000000
(.stop 127 t15486 t14705)
(.stop 127 t15487 t14705)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t15204 t14706)
(.stop 191 t15205 t14706))
(.left false 781250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t15114 t15443)
(.stop 255 t15114 t15444))
(.right false 471625000000000000000000000
(.stop 255 t15115 t15443)
(.stop 255 t15115 t15444))))
(.right true 193437500000000000000000000
(.stop 191 t15457 t15410)
(.stop 95 t15457 t15411)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t15119 t15443)
(.stop 255 t15119 t15444))
(.right false 471625000000000000000000000
(.stop 255 t15117 t15443)
(.stop 255 t15117 t15444)))
(.left false 781250000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t15120 t15443)
(.stop 255 t15120 t15444))
(.right false 471625000000000000000000000
(.stop 191 t15118 t15443)
(.stop 255 t15118 t15444))))
(.left true 767670898437500000000000000
(.stop 159 t15463 t14707)
(.stop 127 t15485 t14707))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 319 t15140 t14706)
(.left false 843750000000000000000000000
(.stop 319 t15122 t14706)
(.stop 255 t15124 t14706)))
(.right true 193437500000000000000000000
(.stop 191 t15459 t15410)
(.stop 95 t15459 t15411)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t15131 t15443)
(.stop 255 t15131 t15444))
(.right false 471625000000000000000000000
(.stop 255 t15133 t15443)
(.stop 255 t15133 t15444)))
(.left false 843750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t15132 t15443)
(.stop 255 t15132 t15444))
(.stop 359 t15136 t14706)))
(.left true 767670898437500000000000000
(.stop 159 t15486 t14707)
(.stop 127 t15487 t14707)))))))
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t15239 t14704)
(.left false 937500000000000000000000000
(.stop 159 t15147 t14704)
(.stop 127 t15149 t14704)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t14705)
(.stop 159 t15147 t14705))
(.left true 524433593750000000000000000
(.stop 127 t15148 t14705)
(.stop 127 t15149 t14705))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15239 t14706)
(.stop 191 t15239 t14707))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15147 t14706)
(.stop 159 t15147 t14707))
(.right true 163750000000000000000000000
(.stop 127 t15149 t14706)
(.stop 127 t15149 t14707)))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t14704)
(.left false 906250000000000000000000000
(.stop 255 t15151 t14704)
(.stop 191 t15153 t14704)))
(.right true 193437500000000000000000000
(.stop 159 t15464 t14730)
(.stop 95 t15464 t14731)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t15156 t15441)
(.stop 191 t15156 t15442))
(.stop 319 t15158 t14704))
(.left false 906250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t15157 t15441)
(.stop 191 t15157 t15442))
(.stop 319 t15161 t14704)))
(.right true 193437500000000000000000000
(.stop 127 t15465 t14730)
(.stop 95 t15465 t14731))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15201 t14704)
(.stop 255 t15232 t14704))
(.right true 193437500000000000000000000
(.stop 127 t15466 t14730)
(.stop 95 t15466 t14731)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t15170 t14704)
(.stop 191 t15175 t14704))
(.left false 968750000000000000000000000
(.stop 255 t15184 t14704)
(.stop 191 t15185 t14704)))
(.stop 191 t15471 t14705))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t14706)
(.left false 906250000000000000000000000
(.stop 255 t15151 t14706)
(.stop 191 t15153 t14706)))
(.right true 193437500000000000000000000
(.stop 159 t15464 t15410)
(.stop 95 t15464 t15411)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 319 t15156 t14706)
(.stop 255 t15158 t14706))
(.left false 906250000000000000000000000
(.stop 255 t15157 t14706)
(.stop 255 t15161 t14706)))
(.stop 255 t15465 t14707)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15201 t14706)
(.stop 255 t15232 t14706))
(.stop 191 t15466 t14707))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t15170 t14706)
(.stop 191 t15175 t14706))
(.left false 968750000000000000000000000
(.stop 191 t15184 t14706)
(.stop 191 t15185 t14706)))
(.stop 159 t15471 t14707)))))))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t15107 t14710)
(.stop 159 t15109 t14710))
(.left false 812500000000000000000000000
(.stop 191 t15107 t14711)
(.stop 159 t15109 t14711)))
(.right false 600250000000000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t15202 t14717)
(.stop 191 t15203 t14717))
(.right true 193437500000000000000000000
(.stop 191 t15108 t15418)
(.stop 127 t15108 t15419)))
(.right true 163750000000000000000000000
(.stop 255 t15110 t14717)
(.stop 191 t15110 t14719)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t15202 t14745)
(.stop 255 t15203 t14745))
(.left true 568334960937500000000000000
(.stop 127 t15202 t14746)
(.stop 159 t15203 t14746)))
(.right true 163750000000000000000000000
(.stop 255 t15110 t14745)
(.stop 191 t15110 t14746)))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t15204 t14717)
(.stop 255 t15205 t14717))
(.left false 781250000000000000000000000
(.right false 557375000000000000000000000
(.stop 319 t15114 t15437)
(.stop 319 t15114 t15438))
(.right false 557375000000000000000000000
(.stop 255 t15115 t15437)
(.stop 255 t15115 t15438))))
(.left true 663256835937500000000000000
(.stop 191 t15113 t14719)
(.stop 191 t15139 t14719)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t15204 t14745)
(.stop 255 t15205 t14745))
(.left false 781250000000000000000000000
(.right false 643125000000000000000000000
(.stop 359 t15114 t15439)
(.left true 688470458984375000000000000
(.stop 255 t15212 t15440)
(.stop 255 t15213 t15440)))
(.right false 643125000000000000000000000
(.stop 255 t15115 t15439)
(.stop 319 t15115 t15440))))
(.left true 663256835937500000000000000
(.stop 191 t15113 t14746)
(.stop 191 t15139 t14746))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15140 t14717)
(.left false 843750000000000000000000000
(.stop 319 t15122 t14717)
(.stop 255 t15124 t14717)))
(.left true 663256835937500000000000000
(.stop 159 t15140 t14719)
(.stop 191 t15141 t14719)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15140 t14745)
(.left false 843750000000000000000000000
(.stop 319 t15122 t14745)
(.stop 255 t15124 t14745)))
(.left true 663256835937500000000000000
(.stop 191 t15140 t14746)
(.stop 191 t15141 t14746)))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right false 557375000000000000000000000
(.stop 319 t15119 t15437)
(.stop 359 t15119 t15438))
(.right false 557375000000000000000000000
(.stop 319 t15117 t15437)
(.stop 319 t15117 t15438)))
(.left false 781250000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t15120 t15437)
(.stop 319 t15120 t15438))
(.right false 557375000000000000000000000
(.stop 255 t15118 t15437)
(.stop 319 t15118 t15438))))
(.left true 767670898437500000000000000
(.stop 159 t15463 t14719)
(.stop 127 t15485 t14719)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right false 643125000000000000000000000
(.left true 740677490234375000000000000
(.stop 319 t15218 t15439)
(.stop 255 t15219 t15439))
(.left true 740677490234375000000000000
(.stop 319 t15218 t15440)
(.stop 319 t15219 t15440)))
(.right false 643125000000000000000000000
(.stop 319 t15117 t15439)
(.stop 359 t15117 t15440)))
(.left false 781250000000000000000000000
(.right false 643125000000000000000000000
(.left true 795257568359375000000000000
(.stop 255 t15216 t15439)
(.stop 191 t15217 t15439))
(.left true 795257568359375000000000000
(.stop 255 t15216 t15440)
(.stop 191 t15217 t15440)))
(.right false 643125000000000000000000000
(.stop 319 t15118 t15439)
(.stop 319 t15118 t15440))))
(.left true 767670898437500000000000000
(.stop 191 t15463 t14746)
(.stop 159 t15485 t14746))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t15131 t15437)
(.stop 255 t15131 t15438))
(.stop 319 t15133 t14717))
(.left false 843750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t15132 t15437)
(.stop 255 t15132 t15438))
(.stop 255 t15136 t14717)))
(.left true 767670898437500000000000000
(.stop 159 t15486 t14719)
(.stop 127 t15487 t14719)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t15131 t15439)
(.stop 319 t15131 t15440))
(.stop 319 t15133 t14745))
(.left false 843750000000000000000000000
(.stop 359 t15132 t14745)
(.stop 255 t15136 t14745)))
(.left true 767670898437500000000000000
(.stop 159 t15486 t14746)
(.stop 159 t15487 t14746)))))))
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15239 t14717)
(.stop 159 t15239 t14719))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t15147 t14717)
(.stop 159 t15147 t14719))
(.right true 163750000000000000000000000
(.stop 127 t15149 t14717)
(.stop 127 t15149 t14719))))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t15146 t14711)
(.stop 127 t15148 t14711))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t15147 t14745)
(.stop 159 t15147 t14746))
(.stop 255 t15149 t14711))))
(.left true 714277343750000000000000000
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t14717)
(.stop 359 t15240 t14717))
(.right true 193437500000000000000000000
(.stop 159 t15464 t15418)
(.stop 95 t15464 t15419)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t14745)
(.stop 319 t15240 t14745))
(.stop 255 t15464 t14746)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15201 t14717)
(.stop 255 t15232 t14717))
(.stop 191 t15466 t14719))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15201 t14745)
(.stop 191 t15232 t14745))
(.stop 191 t15466 t14746))))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15156 t14717)
(.stop 255 t15158 t14717))
(.left false 906250000000000000000000000
(.stop 255 t15157 t14717)
(.stop 255 t15161 t14717)))
(.stop 191 t15465 t14719))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15156 t14745)
(.stop 191 t15158 t14745))
(.left false 906250000000000000000000000
(.stop 255 t15157 t14745)
(.stop 191 t15161 t14745)))
(.stop 191 t15465 t14746)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 319 t15241 t14717)
(.left false 968750000000000000000000000
(.stop 191 t15184 t14717)
(.stop 191 t15185 t14717)))
(.stop 159 t15471 t14719))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t15241 t14745)
(.stop 319 t15488 t14745))
(.stop 159 t15471 t14746))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15254 t14704)
(.stop 191 t15246 t14704))
(.stop 159 t15255 t14704))
(.stop 95 t15473 t14705))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15254 t14706)
(.stop 191 t15246 t14706))
(.stop 159 t15255 t14706))
(.stop 95 t15473 t14707)))
(.right false 428750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t15489 t14698)
(.stop 63 t15490 t14698))
(.left true 1004975585937500000000000000
(.stop 127 t15489 t14699)
(.stop 63 t15490 t14699))))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t15249 t14704)
(.stop 255 t15251 t14704))
(.stop 255 t15491 t14704))
(.stop 95 t15474 t14705))
(.right true 163750000000000000000000000
(.stop 159 t15253 t14704)
(.stop 63 t15253 t14705)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t15249 t14706)
(.stop 255 t15251 t14706))
(.stop 191 t15491 t14706))
(.stop 127 t15474 t14707))
(.left true 1004975585937500000000000000
(.stop 159 t15264 t14699)
(.stop 95 t15265 t14699)))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t15370)
(.stop 47 t15260 t15370))
(.left true 1207871093750000000000000000
(.stop 127 t15261 t15370)
(.stop 47 t15262 t15370))))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t15254 t14717)
(.stop 191 t15246 t14717))
(.stop 95 t15263 t14719))
(.right true 163750000000000000000000000
(.stop 159 t15255 t14717)
(.stop 95 t15255 t14719)))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t15254 t14745)
(.stop 255 t15246 t14745))
(.stop 95 t15263 t14746))
(.left false 781250000000000000000000000
(.stop 159 t15266 t14711)
(.stop 191 t15247 t14711))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t15489 t14710)
(.stop 95 t15490 t14710))
(.left true 1004975585937500000000000000
(.stop 127 t15489 t14711)
(.stop 95 t15490 t14711))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t15249 t14717)
(.stop 255 t15251 t14717))
(.stop 191 t15491 t14717))
(.stop 127 t15474 t14719))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t15249 t14745)
(.stop 255 t15251 t14745))
(.stop 127 t15492 t14746))
(.right true 163750000000000000000000000
(.stop 255 t15491 t14745)
(.stop 95 t15491 t14746))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t15264 t14710)
(.stop 95 t15265 t14710))
(.left true 1004975585937500000000000000
(.stop 159 t15264 t14711)
(.stop 95 t15265 t14711)))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t14713)
(.stop 47 t15260 t14713))
(.left true 1207871093750000000000000000
(.stop 95 t15261 t14713)
(.stop 47 t15262 t14713)))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15267 t14704)
(.stop 255 t15269 t14704))
(.left false 906250000000000000000000000
(.stop 127 t15268 t14704)
(.stop 159 t15272 t14704)))
(.stop 127 t15477 t14705))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15273 t14704)
(.stop 127 t15274 t14704))
(.stop 95 t15481 t14705)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t15267 t14706)
(.stop 191 t15269 t14706))
(.left false 906250000000000000000000000
(.stop 159 t15268 t14706)
(.stop 159 t15272 t14706)))
(.stop 127 t15477 t14707))
(.right true 163750000000000000000000000
(.stop 255 t15481 t14706)
(.stop 95 t15481 t14707))))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t15281 t14704)
(.stop 159 t15277 t14704))
(.left true 881577148437500000000000000
(.stop 191 t15282 t14704)
(.stop 159 t15280 t14704)))
(.stop 127 t15482 t14705))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15285 t14704)
(.stop 159 t15302 t14704))
(.stop 95 t15483 t14705)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t15281 t14706)
(.stop 159 t15282 t14706))
(.left false 968750000000000000000000000
(.stop 159 t15277 t14706)
(.stop 159 t15280 t14706)))
(.stop 127 t15482 t14707))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15285 t14706)
(.stop 159 t15302 t14706))
(.stop 95 t15483 t14707)))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15303 t14698)
(.stop 95 t15303 t14699))
(.stop 63 t15304 t15370))
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15305 t14698)
(.stop 95 t15305 t14699))
(.stop 63 t15306 t15370))))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t15267 t14717)
(.stop 191 t15269 t14717))
(.stop 319 t15493 t14717))
(.stop 159 t15477 t14719))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t15267 t14745)
(.stop 191 t15269 t14745))
(.stop 255 t15493 t14745))
(.stop 159 t15477 t14746)))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.right true 163750000000000000000000000
(.stop 127 t15307 t14717)
(.stop 95 t15307 t14719))
(.stop 95 t15308 t14710))
(.left true 1004975585937500000000000000
(.stop 191 t15307 t14711)
(.stop 127 t15308 t14711))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t15281 t14717)
(.stop 159 t15282 t14717))
(.stop 255 t15309 t14717))
(.stop 159 t15482 t14719))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 319 t15310 t14745)
(.stop 255 t15309 t14745))
(.stop 159 t15482 t14746)))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t15288 t14710)
(.stop 95 t15289 t14710))
(.right true 163750000000000000000000000
(.stop 159 t15302 t14717)
(.stop 95 t15302 t14719)))
(.left true 1004975585937500000000000000
(.stop 319 t15494 t14711)
(.stop 127 t15312 t14711)))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 127 t15303 t14713)
(.stop 47 t15304 t14713))
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t15305 t14710)
(.stop 95 t15305 t14711))
(.stop 63 t15306 t14713))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t15315 t15369)
(.stop 23 t15316 t15369))
(.left true 1677734375000000000000000000
(.stop 47 t15315 t15373)
(.stop 23 t15316 t15373)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t15317 t15369)
(.stop 31 t15318 t15369))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15317 t15370)
(.stop 47 t15317 t14713))
(.stop 31 t15318 t15373))))
(.left false 625000000000000000000000000
(.stop 31 t15319 t15401)
(.left true 2437109375000000000000000000
(.stop 23 t15495 t15401)
(.stop 23 t15496 t15401))))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t15321 t15401)
(.stop 23 t15322 t15401))
(.left false 625000000000000000000000000
(.stop 15 t15323 t15401)
(.stop 15 t15324 t15401))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t15327 t15369)
(.stop 47 t15328 t15369))
(.stop 31 t15326 t15369))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15325 t15370)
(.stop 47 t15325 t14713))
(.stop 31 t15326 t15373)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t15329 t15369)
(.right false 171500000000000000000000000
(.stop 47 t15330 t15342)
(.stop 47 t15330 t15368)))
(.stop 47 t15331 t15369))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t15329 t15370)
(.stop 47 t15330 t15370))
(.left false 937500000000000000000000000
(.stop 47 t15329 t14713)
(.stop 47 t15330 t14713)))
(.stop 47 t15331 t15373))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 31 t15332 t15401)
(.stop 23 t15333 t15401))
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t15334 t15369)
(.stop 23 t15334 t15373))
(.stop 23 t15335 t15401))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t15336 t15401)
(.stop 23 t15337 t15401))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t15338 t15401)
(.stop 15 t15339 t15401))
(.left true 4411484375000000000000000000
(.stop 15 t15340 t15401)
(.stop 15 t15341 t15401))))))))

theorem tree00_ok : Route.test 92 359 61500805362243 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R032
