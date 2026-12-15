import Subthree.CheckedTree
import Subthree.Sides.Part067
import Subthree.Sides.Part068
import Subthree.Sides.Part079
import Subthree.Sides.Part080
import Subthree.Sides.Part081
import Subthree.Sides.Part082
import Subthree.Sides.Part083

/-! All 1456 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R013
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,14,3,-19,85228120,59973962731976⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,0,190⟩
def gy : Grid := ⟨60,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,0,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,0,0,55000000000000000000000000,0,332000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t04705 : Card gx false := ⟨Group079.side04705,Group079.side04705_sound⟩
def t04044 : Card gy true := ⟨Group067.side04044,Group067.side04044_sound⟩
def t04706 : Card gx false := ⟨Group079.side04706,Group079.side04706_sound⟩
def t04707 : Card gx false := ⟨Group079.side04707,Group079.side04707_sound⟩
def t04046 : Card gy true := ⟨Group067.side04046,Group067.side04046_sound⟩
def t04708 : Card gx false := ⟨Group079.side04708,Group079.side04708_sound⟩
def t04709 : Card gx false := ⟨Group079.side04709,Group079.side04709_sound⟩
def t04048 : Card gy true := ⟨Group067.side04048,Group067.side04048_sound⟩
def t04049 : Card gy true := ⟨Group067.side04049,Group067.side04049_sound⟩
def t04050 : Card gy true := ⟨Group067.side04050,Group067.side04050_sound⟩
def t04710 : Card gx false := ⟨Group079.side04710,Group079.side04710_sound⟩
def t04711 : Card gx false := ⟨Group079.side04711,Group079.side04711_sound⟩
def t04053 : Card gy true := ⟨Group067.side04053,Group067.side04053_sound⟩
def t04712 : Card gx false := ⟨Group079.side04712,Group079.side04712_sound⟩
def t04713 : Card gx false := ⟨Group079.side04713,Group079.side04713_sound⟩
def t04714 : Card gx false := ⟨Group079.side04714,Group079.side04714_sound⟩
def t04057 : Card gy true := ⟨Group067.side04057,Group067.side04057_sound⟩
def t04715 : Card gx false := ⟨Group079.side04715,Group079.side04715_sound⟩
def t04716 : Card gx false := ⟨Group079.side04716,Group079.side04716_sound⟩
def t04060 : Card gy true := ⟨Group067.side04060,Group067.side04060_sound⟩
def t04061 : Card gy true := ⟨Group067.side04061,Group067.side04061_sound⟩
def t04062 : Card gy true := ⟨Group067.side04062,Group067.side04062_sound⟩
def t04717 : Card gx false := ⟨Group079.side04717,Group079.side04717_sound⟩
def t04064 : Card gy true := ⟨Group067.side04064,Group067.side04064_sound⟩
def t04718 : Card gx false := ⟨Group079.side04718,Group079.side04718_sound⟩
def t04068 : Card gy true := ⟨Group067.side04068,Group067.side04068_sound⟩
def t04069 : Card gy true := ⟨Group067.side04069,Group067.side04069_sound⟩
def t04104 : Card gy true := ⟨Group068.side04104,Group068.side04104_sound⟩
def t04105 : Card gy true := ⟨Group068.side04105,Group068.side04105_sound⟩
def t04071 : Card gy true := ⟨Group068.side04071,Group068.side04071_sound⟩
def t04070 : Card gy true := ⟨Group068.side04070,Group068.side04070_sound⟩
def t04719 : Card gx false := ⟨Group079.side04719,Group079.side04719_sound⟩
def t04720 : Card gx false := ⟨Group079.side04720,Group079.side04720_sound⟩
def t04721 : Card gx false := ⟨Group079.side04721,Group079.side04721_sound⟩
def t04077 : Card gy true := ⟨Group068.side04077,Group068.side04077_sound⟩
def t04722 : Card gx false := ⟨Group079.side04722,Group079.side04722_sound⟩
def t04079 : Card gy true := ⟨Group068.side04079,Group068.side04079_sound⟩
def t04723 : Card gx false := ⟨Group079.side04723,Group079.side04723_sound⟩
def t04081 : Card gy true := ⟨Group068.side04081,Group068.side04081_sound⟩
def t04724 : Card gx false := ⟨Group079.side04724,Group079.side04724_sound⟩
def t04083 : Card gy true := ⟨Group068.side04083,Group068.side04083_sound⟩
def t04725 : Card gx false := ⟨Group079.side04725,Group079.side04725_sound⟩
def t04726 : Card gx false := ⟨Group079.side04726,Group079.side04726_sound⟩
def t04727 : Card gx false := ⟨Group080.side04727,Group080.side04727_sound⟩
def t04728 : Card gx false := ⟨Group080.side04728,Group080.side04728_sound⟩
def t04729 : Card gx false := ⟨Group080.side04729,Group080.side04729_sound⟩
def t04730 : Card gx false := ⟨Group080.side04730,Group080.side04730_sound⟩
def t04731 : Card gx false := ⟨Group080.side04731,Group080.side04731_sound⟩
def t04732 : Card gx false := ⟨Group080.side04732,Group080.side04732_sound⟩
def t04733 : Card gx false := ⟨Group080.side04733,Group080.side04733_sound⟩
def t04734 : Card gx false := ⟨Group080.side04734,Group080.side04734_sound⟩
def t04735 : Card gx false := ⟨Group080.side04735,Group080.side04735_sound⟩
def t04736 : Card gx false := ⟨Group080.side04736,Group080.side04736_sound⟩
def t04737 : Card gx false := ⟨Group080.side04737,Group080.side04737_sound⟩
def t04738 : Card gx false := ⟨Group080.side04738,Group080.side04738_sound⟩
def t04739 : Card gx false := ⟨Group080.side04739,Group080.side04739_sound⟩
def t04098 : Card gy true := ⟨Group068.side04098,Group068.side04098_sound⟩
def t04099 : Card gy true := ⟨Group068.side04099,Group068.side04099_sound⟩
def t04058 : Card gy true := ⟨Group067.side04058,Group067.side04058_sound⟩
def t04059 : Card gy true := ⟨Group067.side04059,Group067.side04059_sound⟩
def t04740 : Card gx false := ⟨Group080.side04740,Group080.side04740_sound⟩
def t04741 : Card gx false := ⟨Group080.side04741,Group080.side04741_sound⟩
def t04102 : Card gy true := ⟨Group068.side04102,Group068.side04102_sound⟩
def t04103 : Card gy true := ⟨Group068.side04103,Group068.side04103_sound⟩
def t04742 : Card gx false := ⟨Group080.side04742,Group080.side04742_sound⟩
def t04743 : Card gx false := ⟨Group080.side04743,Group080.side04743_sound⟩
def t04744 : Card gx false := ⟨Group080.side04744,Group080.side04744_sound⟩
def t04084 : Card gy true := ⟨Group068.side04084,Group068.side04084_sound⟩
def t04745 : Card gx false := ⟨Group080.side04745,Group080.side04745_sound⟩
def t04746 : Card gx false := ⟨Group080.side04746,Group080.side04746_sound⟩
def t04747 : Card gx false := ⟨Group080.side04747,Group080.side04747_sound⟩
def t04748 : Card gx false := ⟨Group080.side04748,Group080.side04748_sound⟩
def t04749 : Card gx false := ⟨Group080.side04749,Group080.side04749_sound⟩
def t04750 : Card gx false := ⟨Group080.side04750,Group080.side04750_sound⟩
def t04751 : Card gx false := ⟨Group080.side04751,Group080.side04751_sound⟩
def t04752 : Card gx false := ⟨Group080.side04752,Group080.side04752_sound⟩
def t04753 : Card gx false := ⟨Group080.side04753,Group080.side04753_sound⟩
def t04754 : Card gx false := ⟨Group080.side04754,Group080.side04754_sound⟩
def t04755 : Card gx false := ⟨Group080.side04755,Group080.side04755_sound⟩
def t04756 : Card gx false := ⟨Group080.side04756,Group080.side04756_sound⟩
def t04757 : Card gx false := ⟨Group080.side04757,Group080.side04757_sound⟩
def t04758 : Card gx false := ⟨Group080.side04758,Group080.side04758_sound⟩
def t04759 : Card gx false := ⟨Group080.side04759,Group080.side04759_sound⟩
def t04760 : Card gx false := ⟨Group080.side04760,Group080.side04760_sound⟩
def t04761 : Card gx false := ⟨Group080.side04761,Group080.side04761_sound⟩
def t04762 : Card gx false := ⟨Group080.side04762,Group080.side04762_sound⟩
def t04763 : Card gx false := ⟨Group080.side04763,Group080.side04763_sound⟩
def t04764 : Card gx false := ⟨Group080.side04764,Group080.side04764_sound⟩
def t04765 : Card gx false := ⟨Group080.side04765,Group080.side04765_sound⟩
def t04766 : Card gx false := ⟨Group080.side04766,Group080.side04766_sound⟩
def t04767 : Card gx false := ⟨Group080.side04767,Group080.side04767_sound⟩
def t04768 : Card gx false := ⟨Group080.side04768,Group080.side04768_sound⟩
def t04769 : Card gx false := ⟨Group080.side04769,Group080.side04769_sound⟩
def t04770 : Card gx false := ⟨Group080.side04770,Group080.side04770_sound⟩
def t04089 : Card gy true := ⟨Group068.side04089,Group068.side04089_sound⟩
def t04771 : Card gx false := ⟨Group080.side04771,Group080.side04771_sound⟩
def t04772 : Card gx false := ⟨Group080.side04772,Group080.side04772_sound⟩
def t04773 : Card gx false := ⟨Group080.side04773,Group080.side04773_sound⟩
def t04774 : Card gx false := ⟨Group080.side04774,Group080.side04774_sound⟩
def t04775 : Card gx false := ⟨Group080.side04775,Group080.side04775_sound⟩
def t04776 : Card gx false := ⟨Group080.side04776,Group080.side04776_sound⟩
def t04777 : Card gx false := ⟨Group080.side04777,Group080.side04777_sound⟩
def t04778 : Card gx false := ⟨Group080.side04778,Group080.side04778_sound⟩
def t04779 : Card gx false := ⟨Group080.side04779,Group080.side04779_sound⟩
def t04780 : Card gx false := ⟨Group080.side04780,Group080.side04780_sound⟩
def t04781 : Card gx false := ⟨Group080.side04781,Group080.side04781_sound⟩
def t04782 : Card gx false := ⟨Group080.side04782,Group080.side04782_sound⟩
def t04783 : Card gx false := ⟨Group080.side04783,Group080.side04783_sound⟩
def t04784 : Card gx false := ⟨Group080.side04784,Group080.side04784_sound⟩
def t04785 : Card gx false := ⟨Group080.side04785,Group080.side04785_sound⟩
def t04786 : Card gx false := ⟨Group080.side04786,Group080.side04786_sound⟩
def t04787 : Card gx false := ⟨Group080.side04787,Group080.side04787_sound⟩
def t04788 : Card gx false := ⟨Group080.side04788,Group080.side04788_sound⟩
def t04789 : Card gx false := ⟨Group080.side04789,Group080.side04789_sound⟩
def t04790 : Card gx false := ⟨Group080.side04790,Group080.side04790_sound⟩
def t04791 : Card gx false := ⟨Group080.side04791,Group080.side04791_sound⟩
def t04792 : Card gx false := ⟨Group080.side04792,Group080.side04792_sound⟩
def t04793 : Card gx false := ⟨Group080.side04793,Group080.side04793_sound⟩
def t04794 : Card gx false := ⟨Group080.side04794,Group080.side04794_sound⟩
def t04795 : Card gx false := ⟨Group080.side04795,Group080.side04795_sound⟩
def t04796 : Card gx false := ⟨Group080.side04796,Group080.side04796_sound⟩
def t04797 : Card gx false := ⟨Group080.side04797,Group080.side04797_sound⟩
def t04798 : Card gx false := ⟨Group080.side04798,Group080.side04798_sound⟩
def t04799 : Card gx false := ⟨Group080.side04799,Group080.side04799_sound⟩
def t04800 : Card gx false := ⟨Group080.side04800,Group080.side04800_sound⟩
def t04801 : Card gx false := ⟨Group080.side04801,Group080.side04801_sound⟩
def t04802 : Card gx false := ⟨Group080.side04802,Group080.side04802_sound⟩
def t04803 : Card gx false := ⟨Group080.side04803,Group080.side04803_sound⟩
def t04804 : Card gx false := ⟨Group080.side04804,Group080.side04804_sound⟩
def t04805 : Card gx false := ⟨Group080.side04805,Group080.side04805_sound⟩
def t04806 : Card gx false := ⟨Group080.side04806,Group080.side04806_sound⟩
def t04807 : Card gx false := ⟨Group080.side04807,Group080.side04807_sound⟩
def t04808 : Card gx false := ⟨Group080.side04808,Group080.side04808_sound⟩
def t04809 : Card gx false := ⟨Group080.side04809,Group080.side04809_sound⟩
def t04810 : Card gx false := ⟨Group080.side04810,Group080.side04810_sound⟩
def t04811 : Card gx false := ⟨Group080.side04811,Group080.side04811_sound⟩
def t04812 : Card gx false := ⟨Group080.side04812,Group080.side04812_sound⟩
def t04813 : Card gx false := ⟨Group080.side04813,Group080.side04813_sound⟩
def t04814 : Card gx false := ⟨Group080.side04814,Group080.side04814_sound⟩
def t04815 : Card gx false := ⟨Group080.side04815,Group080.side04815_sound⟩
def t04816 : Card gx false := ⟨Group080.side04816,Group080.side04816_sound⟩
def t04817 : Card gx false := ⟨Group080.side04817,Group080.side04817_sound⟩
def t04818 : Card gx false := ⟨Group080.side04818,Group080.side04818_sound⟩
def t04819 : Card gx false := ⟨Group080.side04819,Group080.side04819_sound⟩
def t04820 : Card gx false := ⟨Group080.side04820,Group080.side04820_sound⟩
def t04821 : Card gx false := ⟨Group080.side04821,Group080.side04821_sound⟩
def t04822 : Card gx false := ⟨Group080.side04822,Group080.side04822_sound⟩
def t04823 : Card gx false := ⟨Group080.side04823,Group080.side04823_sound⟩
def t04824 : Card gx false := ⟨Group080.side04824,Group080.side04824_sound⟩
def t04825 : Card gx false := ⟨Group080.side04825,Group080.side04825_sound⟩
def t04826 : Card gx false := ⟨Group080.side04826,Group080.side04826_sound⟩
def t04827 : Card gx false := ⟨Group080.side04827,Group080.side04827_sound⟩
def t04828 : Card gx false := ⟨Group080.side04828,Group080.side04828_sound⟩
def t04829 : Card gx false := ⟨Group080.side04829,Group080.side04829_sound⟩
def t04830 : Card gx false := ⟨Group080.side04830,Group080.side04830_sound⟩
def t04831 : Card gx false := ⟨Group080.side04831,Group080.side04831_sound⟩
def t04832 : Card gx false := ⟨Group080.side04832,Group080.side04832_sound⟩
def t04833 : Card gx false := ⟨Group080.side04833,Group080.side04833_sound⟩
def t04834 : Card gx false := ⟨Group080.side04834,Group080.side04834_sound⟩
def t04835 : Card gx false := ⟨Group080.side04835,Group080.side04835_sound⟩
def t04836 : Card gx false := ⟨Group080.side04836,Group080.side04836_sound⟩
def t04837 : Card gx false := ⟨Group080.side04837,Group080.side04837_sound⟩
def t04838 : Card gx false := ⟨Group080.side04838,Group080.side04838_sound⟩
def t04839 : Card gx false := ⟨Group080.side04839,Group080.side04839_sound⟩
def t04840 : Card gx false := ⟨Group080.side04840,Group080.side04840_sound⟩
def t04841 : Card gx false := ⟨Group080.side04841,Group080.side04841_sound⟩
def t04842 : Card gx false := ⟨Group080.side04842,Group080.side04842_sound⟩
def t04843 : Card gx false := ⟨Group080.side04843,Group080.side04843_sound⟩
def t04844 : Card gx false := ⟨Group080.side04844,Group080.side04844_sound⟩
def t04845 : Card gx false := ⟨Group080.side04845,Group080.side04845_sound⟩
def t04846 : Card gx false := ⟨Group080.side04846,Group080.side04846_sound⟩
def t04847 : Card gx false := ⟨Group080.side04847,Group080.side04847_sound⟩
def t04848 : Card gx false := ⟨Group080.side04848,Group080.side04848_sound⟩
def t04849 : Card gx false := ⟨Group080.side04849,Group080.side04849_sound⟩
def t04850 : Card gx false := ⟨Group080.side04850,Group080.side04850_sound⟩
def t04851 : Card gx false := ⟨Group080.side04851,Group080.side04851_sound⟩
def t04852 : Card gx false := ⟨Group080.side04852,Group080.side04852_sound⟩
def t04853 : Card gx false := ⟨Group080.side04853,Group080.side04853_sound⟩
def t04854 : Card gx false := ⟨Group080.side04854,Group080.side04854_sound⟩
def t04855 : Card gx false := ⟨Group080.side04855,Group080.side04855_sound⟩
def t04856 : Card gx false := ⟨Group080.side04856,Group080.side04856_sound⟩
def t04857 : Card gx false := ⟨Group080.side04857,Group080.side04857_sound⟩
def t04858 : Card gx false := ⟨Group080.side04858,Group080.side04858_sound⟩
def t04859 : Card gx false := ⟨Group080.side04859,Group080.side04859_sound⟩
def t04860 : Card gx false := ⟨Group080.side04860,Group080.side04860_sound⟩
def t04861 : Card gx false := ⟨Group080.side04861,Group080.side04861_sound⟩
def t04862 : Card gx false := ⟨Group080.side04862,Group080.side04862_sound⟩
def t04863 : Card gx false := ⟨Group080.side04863,Group080.side04863_sound⟩
def t04864 : Card gx false := ⟨Group080.side04864,Group080.side04864_sound⟩
def t04865 : Card gx false := ⟨Group080.side04865,Group080.side04865_sound⟩
def t04866 : Card gx false := ⟨Group080.side04866,Group080.side04866_sound⟩
def t04867 : Card gx false := ⟨Group080.side04867,Group080.side04867_sound⟩
def t04868 : Card gx false := ⟨Group080.side04868,Group080.side04868_sound⟩
def t04869 : Card gx false := ⟨Group080.side04869,Group080.side04869_sound⟩
def t04870 : Card gx false := ⟨Group080.side04870,Group080.side04870_sound⟩
def t04871 : Card gx false := ⟨Group080.side04871,Group080.side04871_sound⟩
def t04872 : Card gx false := ⟨Group080.side04872,Group080.side04872_sound⟩
def t04873 : Card gx false := ⟨Group081.side04873,Group081.side04873_sound⟩
def t04874 : Card gx false := ⟨Group081.side04874,Group081.side04874_sound⟩
def t04875 : Card gx false := ⟨Group081.side04875,Group081.side04875_sound⟩
def t04876 : Card gx false := ⟨Group081.side04876,Group081.side04876_sound⟩
def t04877 : Card gx false := ⟨Group081.side04877,Group081.side04877_sound⟩
def t04878 : Card gx false := ⟨Group081.side04878,Group081.side04878_sound⟩
def t04879 : Card gx false := ⟨Group081.side04879,Group081.side04879_sound⟩
def t04880 : Card gx false := ⟨Group081.side04880,Group081.side04880_sound⟩
def t04881 : Card gx false := ⟨Group081.side04881,Group081.side04881_sound⟩
def t04882 : Card gx false := ⟨Group081.side04882,Group081.side04882_sound⟩
def t04883 : Card gx false := ⟨Group081.side04883,Group081.side04883_sound⟩
def t04884 : Card gx false := ⟨Group081.side04884,Group081.side04884_sound⟩
def t04885 : Card gx false := ⟨Group081.side04885,Group081.side04885_sound⟩
def t04886 : Card gx false := ⟨Group081.side04886,Group081.side04886_sound⟩
def t04887 : Card gx false := ⟨Group081.side04887,Group081.side04887_sound⟩
def t04888 : Card gx false := ⟨Group081.side04888,Group081.side04888_sound⟩
def t04889 : Card gx false := ⟨Group081.side04889,Group081.side04889_sound⟩
def t04890 : Card gx false := ⟨Group081.side04890,Group081.side04890_sound⟩
def t04891 : Card gx false := ⟨Group081.side04891,Group081.side04891_sound⟩
def t04892 : Card gx false := ⟨Group081.side04892,Group081.side04892_sound⟩
def t04893 : Card gx false := ⟨Group081.side04893,Group081.side04893_sound⟩
def t04894 : Card gx false := ⟨Group081.side04894,Group081.side04894_sound⟩
def t04895 : Card gx false := ⟨Group081.side04895,Group081.side04895_sound⟩
def t04896 : Card gx false := ⟨Group081.side04896,Group081.side04896_sound⟩
def t04897 : Card gx false := ⟨Group081.side04897,Group081.side04897_sound⟩
def t04898 : Card gx false := ⟨Group081.side04898,Group081.side04898_sound⟩
def t04899 : Card gx false := ⟨Group081.side04899,Group081.side04899_sound⟩
def t04900 : Card gx false := ⟨Group081.side04900,Group081.side04900_sound⟩
def t04901 : Card gx false := ⟨Group081.side04901,Group081.side04901_sound⟩
def t04902 : Card gx false := ⟨Group081.side04902,Group081.side04902_sound⟩
def t04903 : Card gx false := ⟨Group081.side04903,Group081.side04903_sound⟩
def t04904 : Card gx false := ⟨Group081.side04904,Group081.side04904_sound⟩
def t04905 : Card gx false := ⟨Group081.side04905,Group081.side04905_sound⟩
def t04906 : Card gx false := ⟨Group081.side04906,Group081.side04906_sound⟩
def t04907 : Card gx false := ⟨Group081.side04907,Group081.side04907_sound⟩
def t04908 : Card gx false := ⟨Group081.side04908,Group081.side04908_sound⟩
def t04909 : Card gx false := ⟨Group081.side04909,Group081.side04909_sound⟩
def t04910 : Card gx false := ⟨Group081.side04910,Group081.side04910_sound⟩
def t04911 : Card gx false := ⟨Group081.side04911,Group081.side04911_sound⟩
def t04912 : Card gx false := ⟨Group081.side04912,Group081.side04912_sound⟩
def t04913 : Card gx false := ⟨Group081.side04913,Group081.side04913_sound⟩
def t04914 : Card gx false := ⟨Group081.side04914,Group081.side04914_sound⟩
def t04915 : Card gx false := ⟨Group081.side04915,Group081.side04915_sound⟩
def t04916 : Card gx false := ⟨Group081.side04916,Group081.side04916_sound⟩
def t04917 : Card gx false := ⟨Group081.side04917,Group081.side04917_sound⟩
def t04918 : Card gx false := ⟨Group081.side04918,Group081.side04918_sound⟩
def t04919 : Card gx false := ⟨Group081.side04919,Group081.side04919_sound⟩
def t04920 : Card gx false := ⟨Group081.side04920,Group081.side04920_sound⟩
def t04921 : Card gx false := ⟨Group081.side04921,Group081.side04921_sound⟩
def t04922 : Card gx false := ⟨Group081.side04922,Group081.side04922_sound⟩
def t04923 : Card gx false := ⟨Group081.side04923,Group081.side04923_sound⟩
def t04924 : Card gx false := ⟨Group081.side04924,Group081.side04924_sound⟩
def t04925 : Card gx false := ⟨Group081.side04925,Group081.side04925_sound⟩
def t04926 : Card gx false := ⟨Group081.side04926,Group081.side04926_sound⟩
def t04927 : Card gx false := ⟨Group081.side04927,Group081.side04927_sound⟩
def t04928 : Card gx false := ⟨Group081.side04928,Group081.side04928_sound⟩
def t04929 : Card gx false := ⟨Group081.side04929,Group081.side04929_sound⟩
def t04930 : Card gx false := ⟨Group081.side04930,Group081.side04930_sound⟩
def t04931 : Card gx false := ⟨Group081.side04931,Group081.side04931_sound⟩
def t04932 : Card gx false := ⟨Group081.side04932,Group081.side04932_sound⟩
def t04933 : Card gx false := ⟨Group081.side04933,Group081.side04933_sound⟩
def t04934 : Card gx false := ⟨Group081.side04934,Group081.side04934_sound⟩
def t04935 : Card gx false := ⟨Group081.side04935,Group081.side04935_sound⟩
def t04936 : Card gx false := ⟨Group081.side04936,Group081.side04936_sound⟩
def t04937 : Card gx false := ⟨Group081.side04937,Group081.side04937_sound⟩
def t04938 : Card gx false := ⟨Group081.side04938,Group081.side04938_sound⟩
def t04939 : Card gx false := ⟨Group081.side04939,Group081.side04939_sound⟩
def t04940 : Card gx false := ⟨Group081.side04940,Group081.side04940_sound⟩
def t04941 : Card gx false := ⟨Group081.side04941,Group081.side04941_sound⟩
def t04942 : Card gx false := ⟨Group081.side04942,Group081.side04942_sound⟩
def t04943 : Card gx false := ⟨Group081.side04943,Group081.side04943_sound⟩
def t04944 : Card gx false := ⟨Group081.side04944,Group081.side04944_sound⟩
def t04945 : Card gx false := ⟨Group081.side04945,Group081.side04945_sound⟩
def t04946 : Card gx false := ⟨Group081.side04946,Group081.side04946_sound⟩
def t04947 : Card gx false := ⟨Group081.side04947,Group081.side04947_sound⟩
def t04948 : Card gx false := ⟨Group081.side04948,Group081.side04948_sound⟩
def t04949 : Card gx false := ⟨Group081.side04949,Group081.side04949_sound⟩
def t04950 : Card gx false := ⟨Group081.side04950,Group081.side04950_sound⟩
def t04951 : Card gx false := ⟨Group081.side04951,Group081.side04951_sound⟩
def t04952 : Card gx false := ⟨Group081.side04952,Group081.side04952_sound⟩
def t04953 : Card gx false := ⟨Group081.side04953,Group081.side04953_sound⟩
def t04954 : Card gx false := ⟨Group081.side04954,Group081.side04954_sound⟩
def t04955 : Card gx false := ⟨Group081.side04955,Group081.side04955_sound⟩
def t04956 : Card gx false := ⟨Group081.side04956,Group081.side04956_sound⟩
def t04957 : Card gx false := ⟨Group081.side04957,Group081.side04957_sound⟩
def t04958 : Card gx false := ⟨Group081.side04958,Group081.side04958_sound⟩
def t04959 : Card gx false := ⟨Group081.side04959,Group081.side04959_sound⟩
def t04960 : Card gx false := ⟨Group081.side04960,Group081.side04960_sound⟩
def t04961 : Card gx false := ⟨Group081.side04961,Group081.side04961_sound⟩
def t04962 : Card gx false := ⟨Group081.side04962,Group081.side04962_sound⟩
def t04963 : Card gx false := ⟨Group081.side04963,Group081.side04963_sound⟩
def t04964 : Card gx false := ⟨Group081.side04964,Group081.side04964_sound⟩
def t04965 : Card gx false := ⟨Group081.side04965,Group081.side04965_sound⟩
def t04966 : Card gx false := ⟨Group081.side04966,Group081.side04966_sound⟩
def t04967 : Card gx false := ⟨Group081.side04967,Group081.side04967_sound⟩
def t04968 : Card gx false := ⟨Group081.side04968,Group081.side04968_sound⟩
def t04969 : Card gx false := ⟨Group081.side04969,Group081.side04969_sound⟩
def t04970 : Card gx false := ⟨Group081.side04970,Group081.side04970_sound⟩
def t04971 : Card gx false := ⟨Group081.side04971,Group081.side04971_sound⟩
def t04972 : Card gx false := ⟨Group081.side04972,Group081.side04972_sound⟩
def t04973 : Card gx false := ⟨Group081.side04973,Group081.side04973_sound⟩
def t04974 : Card gx false := ⟨Group081.side04974,Group081.side04974_sound⟩
def t04975 : Card gx false := ⟨Group081.side04975,Group081.side04975_sound⟩
def t04976 : Card gx false := ⟨Group081.side04976,Group081.side04976_sound⟩
def t04977 : Card gx false := ⟨Group081.side04977,Group081.side04977_sound⟩
def t04978 : Card gx false := ⟨Group081.side04978,Group081.side04978_sound⟩
def t04979 : Card gx false := ⟨Group081.side04979,Group081.side04979_sound⟩
def t04980 : Card gx false := ⟨Group081.side04980,Group081.side04980_sound⟩
def t04981 : Card gx false := ⟨Group081.side04981,Group081.side04981_sound⟩
def t04982 : Card gx false := ⟨Group081.side04982,Group081.side04982_sound⟩
def t04983 : Card gx false := ⟨Group081.side04983,Group081.side04983_sound⟩
def t04984 : Card gx false := ⟨Group081.side04984,Group081.side04984_sound⟩
def t04985 : Card gx false := ⟨Group081.side04985,Group081.side04985_sound⟩
def t04986 : Card gx false := ⟨Group081.side04986,Group081.side04986_sound⟩
def t04987 : Card gx false := ⟨Group081.side04987,Group081.side04987_sound⟩
def t04988 : Card gx false := ⟨Group081.side04988,Group081.side04988_sound⟩
def t04989 : Card gx false := ⟨Group081.side04989,Group081.side04989_sound⟩
def t04990 : Card gx false := ⟨Group081.side04990,Group081.side04990_sound⟩
def t04991 : Card gx false := ⟨Group081.side04991,Group081.side04991_sound⟩
def t04992 : Card gx false := ⟨Group081.side04992,Group081.side04992_sound⟩
def t04993 : Card gx false := ⟨Group081.side04993,Group081.side04993_sound⟩
def t04994 : Card gx false := ⟨Group081.side04994,Group081.side04994_sound⟩
def t04995 : Card gx false := ⟨Group081.side04995,Group081.side04995_sound⟩
def t04996 : Card gx false := ⟨Group081.side04996,Group081.side04996_sound⟩
def t04997 : Card gx false := ⟨Group081.side04997,Group081.side04997_sound⟩
def t04998 : Card gx false := ⟨Group081.side04998,Group081.side04998_sound⟩
def t04999 : Card gx false := ⟨Group081.side04999,Group081.side04999_sound⟩
def t05000 : Card gx false := ⟨Group081.side05000,Group081.side05000_sound⟩
def t05001 : Card gx false := ⟨Group081.side05001,Group081.side05001_sound⟩
def t05002 : Card gx false := ⟨Group081.side05002,Group081.side05002_sound⟩
def t05003 : Card gx false := ⟨Group081.side05003,Group081.side05003_sound⟩
def t05004 : Card gx false := ⟨Group082.side05004,Group082.side05004_sound⟩
def t05005 : Card gx false := ⟨Group082.side05005,Group082.side05005_sound⟩
def t05006 : Card gx false := ⟨Group082.side05006,Group082.side05006_sound⟩
def t05007 : Card gx false := ⟨Group082.side05007,Group082.side05007_sound⟩
def t05008 : Card gx false := ⟨Group082.side05008,Group082.side05008_sound⟩
def t05009 : Card gx false := ⟨Group082.side05009,Group082.side05009_sound⟩
def t05010 : Card gx false := ⟨Group082.side05010,Group082.side05010_sound⟩
def t05011 : Card gx false := ⟨Group082.side05011,Group082.side05011_sound⟩
def t05012 : Card gx false := ⟨Group082.side05012,Group082.side05012_sound⟩
def t05013 : Card gx false := ⟨Group082.side05013,Group082.side05013_sound⟩
def t05014 : Card gx false := ⟨Group082.side05014,Group082.side05014_sound⟩
def t05015 : Card gx false := ⟨Group082.side05015,Group082.side05015_sound⟩
def t05016 : Card gx false := ⟨Group082.side05016,Group082.side05016_sound⟩
def t05017 : Card gx false := ⟨Group082.side05017,Group082.side05017_sound⟩
def t05018 : Card gx false := ⟨Group082.side05018,Group082.side05018_sound⟩
def t05019 : Card gx false := ⟨Group082.side05019,Group082.side05019_sound⟩
def t05020 : Card gx false := ⟨Group082.side05020,Group082.side05020_sound⟩
def t05021 : Card gx false := ⟨Group082.side05021,Group082.side05021_sound⟩
def t05022 : Card gx false := ⟨Group082.side05022,Group082.side05022_sound⟩
def t05023 : Card gx false := ⟨Group082.side05023,Group082.side05023_sound⟩
def t05024 : Card gx false := ⟨Group082.side05024,Group082.side05024_sound⟩
def t05025 : Card gx false := ⟨Group082.side05025,Group082.side05025_sound⟩
def t05026 : Card gx false := ⟨Group082.side05026,Group082.side05026_sound⟩
def t05027 : Card gx false := ⟨Group082.side05027,Group082.side05027_sound⟩
def t05028 : Card gx false := ⟨Group082.side05028,Group082.side05028_sound⟩
def t05029 : Card gx false := ⟨Group082.side05029,Group082.side05029_sound⟩
def t05030 : Card gx false := ⟨Group082.side05030,Group082.side05030_sound⟩
def t05031 : Card gx false := ⟨Group082.side05031,Group082.side05031_sound⟩
def t05032 : Card gx false := ⟨Group082.side05032,Group082.side05032_sound⟩
def t05033 : Card gx false := ⟨Group082.side05033,Group082.side05033_sound⟩
def t05034 : Card gx false := ⟨Group082.side05034,Group082.side05034_sound⟩
def t05035 : Card gx false := ⟨Group082.side05035,Group082.side05035_sound⟩
def t05036 : Card gx false := ⟨Group082.side05036,Group082.side05036_sound⟩
def t05037 : Card gx false := ⟨Group082.side05037,Group082.side05037_sound⟩
def t05038 : Card gx false := ⟨Group082.side05038,Group082.side05038_sound⟩
def t05039 : Card gx false := ⟨Group082.side05039,Group082.side05039_sound⟩
def t05040 : Card gx false := ⟨Group082.side05040,Group082.side05040_sound⟩
def t05041 : Card gx false := ⟨Group082.side05041,Group082.side05041_sound⟩
def t05042 : Card gx false := ⟨Group082.side05042,Group082.side05042_sound⟩
def t05043 : Card gx false := ⟨Group082.side05043,Group082.side05043_sound⟩
def t05044 : Card gx false := ⟨Group082.side05044,Group082.side05044_sound⟩
def t05045 : Card gx false := ⟨Group082.side05045,Group082.side05045_sound⟩
def t05046 : Card gx false := ⟨Group082.side05046,Group082.side05046_sound⟩
def t05047 : Card gx false := ⟨Group082.side05047,Group082.side05047_sound⟩
def t05048 : Card gx false := ⟨Group082.side05048,Group082.side05048_sound⟩
def t05049 : Card gx false := ⟨Group082.side05049,Group082.side05049_sound⟩
def t05050 : Card gx false := ⟨Group082.side05050,Group082.side05050_sound⟩
def t05051 : Card gx false := ⟨Group082.side05051,Group082.side05051_sound⟩
def t05052 : Card gx false := ⟨Group082.side05052,Group082.side05052_sound⟩
def t05053 : Card gx false := ⟨Group082.side05053,Group082.side05053_sound⟩
def t05054 : Card gx false := ⟨Group082.side05054,Group082.side05054_sound⟩
def t05055 : Card gx false := ⟨Group082.side05055,Group082.side05055_sound⟩
def t05056 : Card gx false := ⟨Group082.side05056,Group082.side05056_sound⟩
def t05057 : Card gx false := ⟨Group082.side05057,Group082.side05057_sound⟩
def t05058 : Card gx false := ⟨Group082.side05058,Group082.side05058_sound⟩
def t05059 : Card gx false := ⟨Group082.side05059,Group082.side05059_sound⟩
def t05060 : Card gx false := ⟨Group082.side05060,Group082.side05060_sound⟩
def t05061 : Card gx false := ⟨Group082.side05061,Group082.side05061_sound⟩
def t05062 : Card gx false := ⟨Group082.side05062,Group082.side05062_sound⟩
def t05063 : Card gx false := ⟨Group082.side05063,Group082.side05063_sound⟩
def t05064 : Card gx false := ⟨Group082.side05064,Group082.side05064_sound⟩
def t05065 : Card gx false := ⟨Group082.side05065,Group082.side05065_sound⟩
def t05066 : Card gx false := ⟨Group082.side05066,Group082.side05066_sound⟩
def t05067 : Card gx false := ⟨Group082.side05067,Group082.side05067_sound⟩
def t05068 : Card gx false := ⟨Group082.side05068,Group082.side05068_sound⟩
def t05069 : Card gx false := ⟨Group082.side05069,Group082.side05069_sound⟩
def t05070 : Card gx false := ⟨Group082.side05070,Group082.side05070_sound⟩
def t05071 : Card gx false := ⟨Group082.side05071,Group082.side05071_sound⟩
def t05072 : Card gx false := ⟨Group082.side05072,Group082.side05072_sound⟩
def t05073 : Card gx false := ⟨Group082.side05073,Group082.side05073_sound⟩
def t05074 : Card gx false := ⟨Group082.side05074,Group082.side05074_sound⟩
def t05075 : Card gx false := ⟨Group082.side05075,Group082.side05075_sound⟩
def t05076 : Card gx false := ⟨Group082.side05076,Group082.side05076_sound⟩
def t05077 : Card gx false := ⟨Group082.side05077,Group082.side05077_sound⟩
def t05078 : Card gx false := ⟨Group082.side05078,Group082.side05078_sound⟩
def t05079 : Card gx false := ⟨Group082.side05079,Group082.side05079_sound⟩
def t05080 : Card gx false := ⟨Group082.side05080,Group082.side05080_sound⟩
def t05081 : Card gx false := ⟨Group082.side05081,Group082.side05081_sound⟩
def t05082 : Card gx false := ⟨Group082.side05082,Group082.side05082_sound⟩
def t05083 : Card gx false := ⟨Group082.side05083,Group082.side05083_sound⟩
def t05084 : Card gx false := ⟨Group082.side05084,Group082.side05084_sound⟩
def t05085 : Card gx false := ⟨Group082.side05085,Group082.side05085_sound⟩
def t05086 : Card gx false := ⟨Group082.side05086,Group082.side05086_sound⟩
def t05087 : Card gx false := ⟨Group082.side05087,Group082.side05087_sound⟩
def t05088 : Card gx false := ⟨Group082.side05088,Group082.side05088_sound⟩
def t05089 : Card gx false := ⟨Group082.side05089,Group082.side05089_sound⟩
def t05090 : Card gx false := ⟨Group082.side05090,Group082.side05090_sound⟩
def t05091 : Card gx false := ⟨Group082.side05091,Group082.side05091_sound⟩
def t05092 : Card gx false := ⟨Group082.side05092,Group082.side05092_sound⟩
def t05093 : Card gx false := ⟨Group082.side05093,Group082.side05093_sound⟩
def t05094 : Card gx false := ⟨Group082.side05094,Group082.side05094_sound⟩
def t05095 : Card gx false := ⟨Group082.side05095,Group082.side05095_sound⟩
def t05096 : Card gx false := ⟨Group082.side05096,Group082.side05096_sound⟩
def t05097 : Card gx false := ⟨Group082.side05097,Group082.side05097_sound⟩
def t05098 : Card gx false := ⟨Group082.side05098,Group082.side05098_sound⟩
def t05099 : Card gx false := ⟨Group082.side05099,Group082.side05099_sound⟩
def t05100 : Card gx false := ⟨Group082.side05100,Group082.side05100_sound⟩
def t05101 : Card gx false := ⟨Group082.side05101,Group082.side05101_sound⟩
def t05102 : Card gx false := ⟨Group082.side05102,Group082.side05102_sound⟩
def t05103 : Card gx false := ⟨Group082.side05103,Group082.side05103_sound⟩
def t05104 : Card gx false := ⟨Group082.side05104,Group082.side05104_sound⟩
def t05105 : Card gx false := ⟨Group082.side05105,Group082.side05105_sound⟩
def t05106 : Card gx false := ⟨Group082.side05106,Group082.side05106_sound⟩
def t05107 : Card gx false := ⟨Group082.side05107,Group082.side05107_sound⟩
def t05108 : Card gx false := ⟨Group082.side05108,Group082.side05108_sound⟩
def t05109 : Card gx false := ⟨Group082.side05109,Group082.side05109_sound⟩
def t05110 : Card gx false := ⟨Group082.side05110,Group082.side05110_sound⟩
def t05111 : Card gx false := ⟨Group083.side05111,Group083.side05111_sound⟩
def t05112 : Card gx false := ⟨Group083.side05112,Group083.side05112_sound⟩
def t05113 : Card gx false := ⟨Group083.side05113,Group083.side05113_sound⟩
def t05114 : Card gx false := ⟨Group083.side05114,Group083.side05114_sound⟩
def t05115 : Card gx false := ⟨Group083.side05115,Group083.side05115_sound⟩
def t05116 : Card gx false := ⟨Group083.side05116,Group083.side05116_sound⟩
def t05117 : Card gx false := ⟨Group083.side05117,Group083.side05117_sound⟩
def t05118 : Card gx false := ⟨Group083.side05118,Group083.side05118_sound⟩
def t05119 : Card gx false := ⟨Group083.side05119,Group083.side05119_sound⟩
def t05120 : Card gx false := ⟨Group083.side05120,Group083.side05120_sound⟩
def t05121 : Card gx false := ⟨Group083.side05121,Group083.side05121_sound⟩
def t05122 : Card gx false := ⟨Group083.side05122,Group083.side05122_sound⟩
def t05123 : Card gx false := ⟨Group083.side05123,Group083.side05123_sound⟩
def t05124 : Card gx false := ⟨Group083.side05124,Group083.side05124_sound⟩
def t05125 : Card gx false := ⟨Group083.side05125,Group083.side05125_sound⟩
def t05126 : Card gx false := ⟨Group083.side05126,Group083.side05126_sound⟩
def t05127 : Card gx false := ⟨Group083.side05127,Group083.side05127_sound⟩
def t05128 : Card gx false := ⟨Group083.side05128,Group083.side05128_sound⟩
def t05129 : Card gx false := ⟨Group083.side05129,Group083.side05129_sound⟩
def t05130 : Card gx false := ⟨Group083.side05130,Group083.side05130_sound⟩
def t05131 : Card gx false := ⟨Group083.side05131,Group083.side05131_sound⟩
def t05132 : Card gx false := ⟨Group083.side05132,Group083.side05132_sound⟩
def t05133 : Card gx false := ⟨Group083.side05133,Group083.side05133_sound⟩
def t05134 : Card gx false := ⟨Group083.side05134,Group083.side05134_sound⟩
def t05135 : Card gx false := ⟨Group083.side05135,Group083.side05135_sound⟩
def t05136 : Card gx false := ⟨Group083.side05136,Group083.side05136_sound⟩
def t05137 : Card gx false := ⟨Group083.side05137,Group083.side05137_sound⟩
def t05138 : Card gx false := ⟨Group083.side05138,Group083.side05138_sound⟩
def t05139 : Card gx false := ⟨Group083.side05139,Group083.side05139_sound⟩
def t05140 : Card gx false := ⟨Group083.side05140,Group083.side05140_sound⟩
def t05141 : Card gx false := ⟨Group083.side05141,Group083.side05141_sound⟩
def t05142 : Card gx false := ⟨Group083.side05142,Group083.side05142_sound⟩
def t05143 : Card gx false := ⟨Group083.side05143,Group083.side05143_sound⟩
def t05144 : Card gx false := ⟨Group083.side05144,Group083.side05144_sound⟩
def t05145 : Card gx false := ⟨Group083.side05145,Group083.side05145_sound⟩
def t05146 : Card gx false := ⟨Group083.side05146,Group083.side05146_sound⟩
def t05147 : Card gx false := ⟨Group083.side05147,Group083.side05147_sound⟩
def t05148 : Card gx false := ⟨Group083.side05148,Group083.side05148_sound⟩
def t05149 : Card gx false := ⟨Group083.side05149,Group083.side05149_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 625000000000000000000000000
(.left false 250000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.left false 125000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04705 t04044)
(.left false 62500000000000000000000000
(.stop 95 t04706 t04044)
(.stop 95 t04707 t04044)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04705 t04046)
(.stop 95 t04708 t04046))
(.stop 95 t04709 t04048)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04705 t04049)
(.left false 62500000000000000000000000
(.stop 95 t04706 t04049)
(.stop 95 t04707 t04049)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04705 t04050)
(.left false 62500000000000000000000000
(.stop 95 t04706 t04050)
(.left true 32958984375000000000000000
(.stop 63 t04710 t04050)
(.stop 63 t04711 t04050))))
(.left true 9765625000000000000000000
(.stop 95 t04705 t04053)
(.left false 62500000000000000000000000
(.stop 95 t04706 t04053)
(.stop 95 t04707 t04053))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04712 t04044)
(.left false 187500000000000000000000000
(.stop 95 t04713 t04044)
(.stop 95 t04714 t04044)))
(.left true 9765625000000000000000000
(.stop 95 t04712 t04057)
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04713 t04046)
(.stop 95 t04713 t04048))
(.right true 23203125000000000000000000
(.stop 95 t04714 t04046)
(.stop 95 t04714 t04048)))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04712 t04049)
(.left false 187500000000000000000000000
(.stop 95 t04713 t04049)
(.stop 95 t04714 t04049)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t04712 t04050)
(.stop 95 t04712 t04053))
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t04715 t04050)
(.stop 63 t04716 t04050))
(.stop 95 t04713 t04053))
(.right true 23203125000000000000000000
(.stop 95 t04714 t04050)
(.stop 95 t04714 t04053)))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04705 t04060)
(.right true 23203125000000000000000000
(.stop 63 t04705 t04061)
(.stop 95 t04705 t04062)))
(.left false 62500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04706 t04060)
(.left true 32958984375000000000000000
(.stop 95 t04717 t04064)
(.stop 95 t04718 t04064)))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04710 t04060)
(.right true 23203125000000000000000000
(.stop 63 t04710 t04061)
(.stop 95 t04710 t04062)))
(.stop 95 t04711 t04068))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04705 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04705 t04104)
(.stop 95 t04705 t04105)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 127 t04717 t04071)
(.stop 95 t04718 t04071))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04710 t04069)
(.stop 95 t04710 t04070))
(.stop 95 t04711 t04071)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04712 t04060)
(.right true 23203125000000000000000000
(.stop 63 t04712 t04061)
(.stop 95 t04712 t04062)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04713 t04060)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 63 t04715 t04061)
(.stop 95 t04715 t04062))
(.stop 95 t04716 t04064)))
(.right true 6875000000000000000000000
(.stop 95 t04714 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04714 t04061)
(.left true 32958984375000000000000000
(.stop 95 t04719 t04062)
(.stop 95 t04720 t04062))))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04712 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04712 t04104)
(.stop 95 t04712 t04105)))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04715 t04069)
(.stop 95 t04715 t04070))
(.stop 95 t04716 t04071))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04719 t04069)
(.stop 95 t04719 t04070))
(.stop 95 t04720 t04071)))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04721 t04077)
(.stop 95 t04722 t04077))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 95 t04721 t04068)
(.stop 95 t04721 t04071))
(.stop 95 t04722 t04079)))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t04723 t04081)
(.stop 95 t04724 t04081))
(.left false 187500000000000000000000000
(.stop 95 t04723 t04083)
(.stop 95 t04724 t04083)))
(.left false 187500000000000000000000000
(.stop 95 t04725 t04077)
(.stop 95 t04726 t04077)))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t04723 t04068)
(.stop 95 t04724 t04068))
(.left false 187500000000000000000000000
(.stop 95 t04723 t04071)
(.stop 95 t04724 t04071)))
(.left false 187500000000000000000000000
(.stop 95 t04725 t04079)
(.stop 95 t04726 t04079)))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 95 t04727 t04077)
(.stop 95 t04727 t04079))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t04728 t04077)
(.stop 63 t04729 t04077))
(.left true 514984130859375000000000000
(.stop 63 t04728 t04079)
(.stop 63 t04729 t04079))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t04730 t04077)
(.stop 95 t04731 t04077))
(.left false 187500000000000000000000000
(.stop 95 t04730 t04079)
(.stop 95 t04731 t04079)))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t04732 t04077)
(.stop 127 t04732 t04079))
(.right false 166000000000000000000000000
(.stop 95 t04733 t04077)
(.left true 514984130859375000000000000
(.stop 63 t04734 t04079)
(.stop 63 t04735 t04079))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04736 t04044)
(.stop 95 t04737 t04044))
(.right true 23203125000000000000000000
(.stop 95 t04738 t04046)
(.stop 95 t04738 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04739 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04739 t04046)
(.stop 95 t04739 t04048))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04736 t04049)
(.stop 95 t04737 t04049))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04736 t04050)
(.right false 124500000000000000000000000
(.stop 95 t04737 t04098)
(.stop 95 t04737 t04099)))
(.right false 124500000000000000000000000
(.stop 95 t04738 t04058)
(.stop 95 t04738 t04059))))
(.right true 6875000000000000000000000
(.stop 95 t04739 t04049)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t04739 t04098)
(.stop 95 t04739 t04099))
(.stop 95 t04739 t04053)))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04738 t04060)
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04736 t04061)
(.stop 95 t04737 t04061))
(.left true 9765625000000000000000000
(.stop 95 t04736 t04062)
(.left true 32958984375000000000000000
(.stop 95 t04740 t04062)
(.stop 95 t04741 t04062)))))
(.right true 6875000000000000000000000
(.stop 95 t04739 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04739 t04061)
(.right false 207500000000000000000000000
(.stop 95 t04739 t04102)
(.stop 95 t04739 t04103)))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04736 t04069)
(.stop 95 t04736 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04737 t04069)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04740 t04104)
(.stop 95 t04740 t04105))
(.right true 23203125000000000000000000
(.stop 95 t04741 t04104)
(.stop 95 t04741 t04105)))))
(.right true 6875000000000000000000000
(.stop 95 t04739 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04739 t04104)
(.stop 95 t04739 t04105))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04742 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04742 t04046)
(.stop 63 t04742 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04742 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04742 t04050)
(.stop 95 t04742 t04053))))
(.left false 312500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t04743 t04081)
(.stop 95 t04743 t04083))
(.right false 83000000000000000000000000
(.stop 95 t04744 t04081)
(.right true 6875000000000000000000000
(.stop 63 t04744 t04049)
(.stop 95 t04744 t04084)))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t04745 t04068)
(.right true 6875000000000000000000000
(.stop 63 t04746 t04060)
(.stop 95 t04746 t04064)))
(.left false 312500000000000000000000000
(.stop 95 t04745 t04071)
(.stop 95 t04746 t04071)))
(.left false 312500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t04743 t04068)
(.stop 95 t04743 t04071))
(.right false 249000000000000000000000000
(.stop 95 t04744 t04068)
(.stop 95 t04744 t04071)))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04747 t04044)
(.stop 95 t04747 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04748 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04748 t04046)
(.stop 95 t04748 t04048))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04747 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04747 t04050)
(.stop 95 t04747 t04053)))
(.right true 6875000000000000000000000
(.stop 95 t04748 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04748 t04050)
(.stop 95 t04748 t04053)))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04747 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04747 t04061)
(.stop 95 t04747 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04748 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04748 t04061)
(.stop 95 t04748 t04062))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04747 t04069)
(.stop 95 t04747 t04070))
(.left true 203094482421875000000000000
(.stop 95 t04749 t04071)
(.stop 95 t04750 t04071))))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t04751 t04077)
(.right false 83000000000000000000000000
(.stop 95 t04752 t04081)
(.stop 95 t04752 t04083)))
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04753 t04079)
(.stop 63 t04754 t04079))
(.right false 249000000000000000000000000
(.stop 95 t04752 t04068)
(.stop 95 t04752 t04071))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.stop 127 t04755 t04077)
(.left true 514984130859375000000000000
(.stop 63 t04756 t04079)
(.stop 63 t04757 t04079)))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t04758 t04077)
(.stop 63 t04759 t04077))
(.left true 514984130859375000000000000
(.stop 95 t04758 t04079)
(.stop 95 t04759 t04079)))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t04760 t04081)
(.right true 6875000000000000000000000
(.stop 95 t04761 t04044)
(.stop 95 t04761 t04057)))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04762 t04083)
(.stop 95 t04763 t04083))
(.right true 6875000000000000000000000
(.stop 95 t04761 t04049)
(.stop 95 t04761 t04084))))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t04760 t04068)
(.left true 335235595703125000000000000
(.stop 95 t04764 t04068)
(.stop 95 t04765 t04068)))
(.left false 437500000000000000000000000
(.stop 95 t04760 t04071)
(.stop 127 t04761 t04071))))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04766 t04077)
(.stop 95 t04767 t04077))
(.left true 514984130859375000000000000
(.stop 95 t04768 t04077)
(.stop 95 t04769 t04077)))
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04766 t04079)
(.stop 95 t04767 t04079))
(.left true 514984130859375000000000000
(.stop 95 t04768 t04079)
(.stop 127 t04769 t04079)))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.left false 62500000000000000000000000
(.stop 63 t04770 t04089)
(.stop 63 t04771 t04089))
(.left false 62500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t04772 t04077)
(.stop 63 t04772 t04079))
(.right false 166000000000000000000000000
(.stop 63 t04773 t04077)
(.stop 63 t04773 t04079))))
(.left true 1046600341796875000000000000
(.left false 62500000000000000000000000
(.stop 63 t04774 t04089)
(.right false 166000000000000000000000000
(.stop 63 t04775 t04077)
(.stop 63 t04775 t04079)))
(.left false 62500000000000000000000000
(.stop 63 t04776 t04089)
(.right false 166000000000000000000000000
(.stop 47 t04777 t04077)
(.stop 47 t04777 t04079)))))
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t04778 t04077)
(.stop 63 t04778 t04079))
(.right false 166000000000000000000000000
(.stop 63 t04779 t04077)
(.stop 63 t04779 t04079)))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t04780 t04077)
(.left true 817775726318359375000000000
(.stop 63 t04781 t04079)
(.stop 63 t04782 t04079)))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.stop 63 t04783 t04077)
(.stop 63 t04784 t04077))
(.left true 817775726318359375000000000
(.stop 63 t04783 t04079)
(.stop 95 t04784 t04079)))))
(.left true 1046600341796875000000000000
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t04785 t04077)
(.left true 966129302978515625000000000
(.stop 63 t04786 t04079)
(.stop 63 t04787 t04079)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 218750000000000000000000000
(.stop 63 t04788 t04077)
(.stop 63 t04789 t04077))
(.left false 218750000000000000000000000
(.stop 63 t04790 t04077)
(.stop 63 t04791 t04077)))
(.left true 966129302978515625000000000
(.left false 218750000000000000000000000
(.stop 63 t04788 t04079)
(.stop 63 t04789 t04079))
(.left false 218750000000000000000000000
(.stop 63 t04790 t04079)
(.stop 63 t04791 t04079)))))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 47 t04792 t04077)
(.stop 47 t04793 t04077))
(.left true 1131420135498046875000000000
(.stop 47 t04792 t04079)
(.stop 47 t04793 t04079)))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 63 t04794 t04077)
(.stop 47 t04795 t04077))
(.left true 1131420135498046875000000000
(.stop 95 t04794 t04079)
(.stop 47 t04795 t04079)))))))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.left true 1413116455078125000000000000
(.left false 62500000000000000000000000
(.stop 47 t04796 t04089)
(.stop 47 t04797 t04089))
(.stop 47 t04798 t04089))
(.left true 1413116455078125000000000000
(.left false 187500000000000000000000000
(.stop 47 t04799 t04089)
(.stop 63 t04800 t04089))
(.stop 47 t04801 t04089)))
(.left false 125000000000000000000000000
(.stop 47 t04802 t04089)
(.stop 47 t04803 t04089))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.stop 95 t04804 t04077)
(.stop 95 t04804 t04079))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.stop 63 t04805 t04077)
(.left false 281250000000000000000000000
(.stop 63 t04806 t04077)
(.stop 95 t04807 t04077)))
(.left true 817775726318359375000000000
(.stop 63 t04805 t04079)
(.left false 281250000000000000000000000
(.stop 63 t04806 t04079)
(.stop 95 t04807 t04079)))))
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.stop 95 t04808 t04077)
(.stop 95 t04808 t04079))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t04809 t04077)
(.left false 343750000000000000000000000
(.stop 95 t04810 t04077)
(.stop 95 t04811 t04077)))
(.left true 817775726318359375000000000
(.stop 95 t04809 t04079)
(.left false 343750000000000000000000000
(.stop 127 t04810 t04079)
(.right false 249000000000000000000000000
(.stop 95 t04811 t04068)
(.stop 95 t04811 t04071)))))))
(.left true 1046600341796875000000000000
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 281250000000000000000000000
(.stop 95 t04812 t04077)
(.right false 83000000000000000000000000
(.stop 95 t04813 t04081)
(.stop 95 t04813 t04083)))
(.left false 281250000000000000000000000
(.stop 63 t04814 t04077)
(.left true 1005828380584716796875000000
(.stop 95 t04815 t04077)
(.stop 95 t04816 t04077))))
(.left true 966129302978515625000000000
(.left false 281250000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t04812 t04068)
(.stop 63 t04812 t04071))
(.right false 249000000000000000000000000
(.stop 95 t04813 t04068)
(.stop 95 t04813 t04071)))
(.left false 281250000000000000000000000
(.stop 95 t04814 t04079)
(.right false 249000000000000000000000000
(.stop 95 t04817 t04068)
(.stop 95 t04817 t04071)))))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 343750000000000000000000000
(.right false 83000000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04818 t04081)
(.stop 95 t04819 t04081))
(.left true 927488803863525390625000000
(.stop 95 t04818 t04083)
(.stop 95 t04819 t04083)))
(.right false 83000000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04820 t04081)
(.right true 6875000000000000000000000
(.stop 95 t04821 t04044)
(.stop 63 t04821 t04057)))
(.right true 6875000000000000000000000
(.stop 95 t04822 t04049)
(.stop 63 t04822 t04084))))
(.left false 343750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1005828380584716796875000000
(.stop 95 t04823 t04081)
(.stop 95 t04824 t04081))
(.left true 1005828380584716796875000000
(.stop 95 t04823 t04083)
(.stop 95 t04824 t04083)))
(.right false 83000000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 95 t04825 t04044)
(.stop 63 t04825 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04826 t04044)
(.stop 63 t04826 t04057)))
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 95 t04825 t04049)
(.stop 63 t04825 t04084))
(.right true 6875000000000000000000000
(.stop 95 t04826 t04049)
(.stop 63 t04826 t04084))))))
(.left true 966129302978515625000000000
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04818 t04068)
(.stop 95 t04819 t04068))
(.left true 927488803863525390625000000
(.stop 95 t04818 t04071)
(.stop 95 t04819 t04071)))
(.right false 249000000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04820 t04068)
(.right true 6875000000000000000000000
(.stop 95 t04821 t04060)
(.stop 63 t04821 t04064)))
(.left true 927488803863525390625000000
(.stop 95 t04820 t04071)
(.right true 6875000000000000000000000
(.stop 95 t04821 t04069)
(.stop 63 t04821 t04070)))))
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1005828380584716796875000000
(.stop 95 t04823 t04068)
(.stop 95 t04824 t04068))
(.left true 1005828380584716796875000000
(.stop 95 t04823 t04071)
(.stop 95 t04824 t04071)))
(.right false 249000000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 95 t04825 t04060)
(.stop 63 t04825 t04064))
(.right true 6875000000000000000000000
(.stop 95 t04826 t04060)
(.stop 63 t04826 t04064)))
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 95 t04825 t04069)
(.stop 63 t04825 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04826 t04069)
(.stop 63 t04826 t04070))))))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 281250000000000000000000000
(.stop 63 t04827 t04077)
(.left true 1088459491729736328125000000
(.stop 63 t04828 t04077)
(.stop 63 t04829 t04077)))
(.stop 63 t04830 t04077))
(.left true 1131420135498046875000000000
(.left false 281250000000000000000000000
(.stop 63 t04827 t04079)
(.right false 249000000000000000000000000
(.stop 63 t04831 t04068)
(.stop 63 t04831 t04071)))
(.left false 281250000000000000000000000
(.stop 47 t04832 t04079)
(.stop 63 t04833 t04079))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 343750000000000000000000000
(.left true 1088459491729736328125000000
(.right false 83000000000000000000000000
(.stop 95 t04834 t04081)
(.stop 95 t04834 t04083))
(.stop 63 t04835 t04077))
(.left true 1088459491729736328125000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04836 t04044)
(.stop 63 t04836 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04836 t04049)
(.stop 63 t04836 t04084)))
(.right false 83000000000000000000000000
(.stop 95 t04837 t04081)
(.stop 95 t04837 t04083))))
(.left false 343750000000000000000000000
(.stop 63 t04838 t04077)
(.stop 95 t04839 t04077)))
(.left true 1131420135498046875000000000
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1088459491729736328125000000
(.stop 95 t04834 t04068)
(.stop 63 t04835 t04068))
(.left true 1088459491729736328125000000
(.stop 95 t04834 t04071)
(.stop 63 t04835 t04071)))
(.right false 249000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.stop 95 t04836 t04060)
(.stop 63 t04836 t04064))
(.stop 95 t04837 t04068))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.stop 95 t04836 t04069)
(.stop 63 t04836 t04070))
(.stop 95 t04837 t04071))))
(.left false 343750000000000000000000000
(.stop 63 t04838 t04079)
(.left true 1175496578216552734375000000
(.stop 63 t04840 t04079)
(.stop 63 t04841 t04079))))))))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.stop 95 t04842 t04077)
(.stop 191 t04842 t04079))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t04843 t04077)
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t04844 t04081)
(.stop 95 t04844 t04083))
(.right false 83000000000000000000000000
(.stop 95 t04845 t04081)
(.stop 95 t04845 t04083))))
(.left true 817775726318359375000000000
(.stop 127 t04843 t04079)
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t04844 t04068)
(.stop 95 t04844 t04071))
(.right false 249000000000000000000000000
(.stop 95 t04845 t04068)
(.stop 95 t04845 t04071))))))
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.stop 95 t04846 t04081)
(.stop 95 t04846 t04083))
(.left true 817775726318359375000000000
(.stop 127 t04847 t04077)
(.right false 83000000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t04848 t04081)
(.stop 95 t04849 t04081))
(.left false 468750000000000000000000000
(.stop 95 t04848 t04083)
(.stop 127 t04849 t04083)))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.stop 95 t04846 t04068)
(.stop 95 t04846 t04071))
(.left true 817775726318359375000000000
(.right false 249000000000000000000000000
(.stop 95 t04847 t04068)
(.stop 95 t04847 t04071))
(.right false 249000000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t04848 t04068)
(.stop 95 t04849 t04068))
(.left false 468750000000000000000000000
(.stop 95 t04848 t04071)
(.stop 95 t04849 t04071)))))))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04850 t04044)
(.stop 95 t04851 t04044))
(.stop 63 t04852 t04057))
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04850 t04049)
(.stop 95 t04851 t04049))
(.stop 95 t04852 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04853 t04044)
(.stop 95 t04854 t04044))
(.stop 95 t04855 t04057))
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04853 t04049)
(.stop 95 t04854 t04049))
(.stop 95 t04855 t04084))))
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 127 t04856 t04044)
(.stop 63 t04856 t04057))
(.right true 6875000000000000000000000
(.stop 127 t04857 t04044)
(.stop 63 t04857 t04057)))
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 127 t04856 t04049)
(.stop 63 t04856 t04084))
(.right true 6875000000000000000000000
(.stop 127 t04857 t04049)
(.stop 63 t04857 t04084))))
(.right false 83000000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04858 t04044)
(.stop 95 t04859 t04044))
(.stop 63 t04860 t04057))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04861 t04044)
(.stop 95 t04862 t04044))
(.stop 63 t04863 t04057)))
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04858 t04049)
(.stop 95 t04859 t04049))
(.stop 95 t04860 t04084))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04861 t04049)
(.stop 95 t04862 t04049))
(.stop 63 t04863 t04084))))))
(.left true 966129302978515625000000000
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04850 t04060)
(.stop 95 t04851 t04060))
(.stop 95 t04852 t04064))
(.left true 927488803863525390625000000
(.stop 95 t04850 t04071)
(.right true 6875000000000000000000000
(.stop 95 t04851 t04069)
(.stop 95 t04851 t04070))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04853 t04060)
(.stop 95 t04854 t04060))
(.stop 95 t04855 t04064))
(.left true 927488803863525390625000000
(.stop 95 t04853 t04071)
(.right true 6875000000000000000000000
(.stop 95 t04854 t04069)
(.stop 95 t04854 t04070)))))
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 127 t04856 t04060)
(.stop 63 t04856 t04064))
(.right true 6875000000000000000000000
(.stop 127 t04857 t04060)
(.stop 63 t04857 t04064)))
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 127 t04856 t04069)
(.stop 63 t04856 t04070))
(.right true 6875000000000000000000000
(.stop 127 t04857 t04069)
(.stop 63 t04857 t04070))))
(.right false 249000000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04858 t04060)
(.stop 95 t04859 t04060))
(.stop 95 t04860 t04064))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04861 t04060)
(.stop 95 t04862 t04060))
(.stop 63 t04863 t04064)))
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04858 t04069)
(.stop 95 t04859 t04069))
(.stop 95 t04860 t04070))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04861 t04069)
(.stop 95 t04862 t04069))
(.stop 95 t04863 t04070)))))))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 468750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04864 t04044)
(.stop 95 t04865 t04044))
(.stop 95 t04866 t04057))
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04864 t04049)
(.stop 95 t04865 t04049))
(.stop 95 t04866 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04867 t04044)
(.stop 95 t04867 t04057))
(.right true 6875000000000000000000000
(.stop 159 t04867 t04049)
(.stop 95 t04867 t04084))))
(.left false 468750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t04868 t04044)
(.stop 127 t04869 t04044))
(.stop 95 t04870 t04057))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 127 t04871 t04044)
(.stop 127 t04872 t04044))
(.stop 63 t04873 t04057)))
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.left false 453125000000000000000000000
(.stop 95 t04868 t04049)
(.stop 127 t04869 t04049))
(.left false 453125000000000000000000000
(.stop 127 t04871 t04049)
(.stop 127 t04872 t04049)))
(.stop 95 t04874 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t04875 t04044)
(.left false 484375000000000000000000000
(.stop 127 t04876 t04044)
(.stop 127 t04877 t04044)))
(.stop 95 t04878 t04057))
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t04875 t04049)
(.left false 484375000000000000000000000
(.stop 127 t04876 t04049)
(.stop 127 t04877 t04049)))
(.stop 95 t04878 t04084)))))
(.left true 966129302978515625000000000
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04864 t04060)
(.stop 95 t04865 t04060))
(.stop 95 t04866 t04064))
(.right true 6875000000000000000000000
(.left true 927488803863525390625000000
(.stop 95 t04864 t04069)
(.stop 95 t04865 t04069))
(.stop 95 t04866 t04070)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04867 t04060)
(.stop 95 t04867 t04064))
(.right true 6875000000000000000000000
(.stop 159 t04867 t04069)
(.stop 95 t04867 t04070))))
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t04868 t04060)
(.stop 127 t04869 t04060))
(.stop 95 t04870 t04064))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 127 t04871 t04060)
(.stop 127 t04872 t04060))
(.stop 95 t04873 t04064)))
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t04868 t04069)
(.stop 127 t04869 t04069))
(.stop 95 t04870 t04070))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 127 t04871 t04069)
(.stop 127 t04872 t04069))
(.stop 95 t04873 t04070))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t04875 t04060)
(.left false 484375000000000000000000000
(.stop 127 t04876 t04060)
(.stop 127 t04877 t04060)))
(.stop 95 t04878 t04064))
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 191 t04875 t04069)
(.stop 95 t04875 t04070))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 127 t04876 t04069)
(.stop 127 t04877 t04069))
(.stop 95 t04879 t04070))))))))
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 406250000000000000000000000
(.left true 1088459491729736328125000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04880 t04044)
(.stop 63 t04880 t04057))
(.right true 6875000000000000000000000
(.stop 127 t04880 t04049)
(.stop 63 t04880 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04881 t04044)
(.stop 63 t04881 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04881 t04049)
(.stop 63 t04881 t04084))))
(.left true 1088459491729736328125000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04882 t04044)
(.stop 95 t04883 t04044))
(.stop 63 t04884 t04057))
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04882 t04049)
(.stop 95 t04883 t04049))
(.stop 63 t04884 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04885 t04044)
(.stop 63 t04885 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04885 t04049)
(.stop 63 t04885 t04084)))))
(.left false 406250000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t04886 t04077)
(.stop 63 t04887 t04077))
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.stop 95 t04888 t04081)
(.stop 95 t04888 t04083))
(.stop 63 t04889 t04077))))
(.left true 1131420135498046875000000000
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.stop 127 t04880 t04060)
(.stop 63 t04880 t04064))
(.right true 6875000000000000000000000
(.stop 95 t04881 t04060)
(.stop 63 t04881 t04064)))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.stop 127 t04880 t04069)
(.stop 63 t04880 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04881 t04069)
(.stop 63 t04881 t04070))))
(.right false 249000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04882 t04060)
(.stop 95 t04883 t04060))
(.stop 63 t04884 t04064))
(.right true 6875000000000000000000000
(.stop 95 t04885 t04060)
(.stop 63 t04885 t04064)))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 421875000000000000000000000
(.stop 95 t04882 t04069)
(.stop 95 t04883 t04069))
(.stop 63 t04884 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04885 t04069)
(.stop 63 t04885 t04070)))))
(.left false 406250000000000000000000000
(.left true 1175496578216552734375000000
(.right false 249000000000000000000000000
(.stop 63 t04886 t04068)
(.stop 63 t04886 t04071))
(.stop 63 t04887 t04079))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 95 t04888 t04068)
(.stop 63 t04889 t04068))
(.left true 1175496578216552734375000000
(.stop 95 t04888 t04071)
(.stop 63 t04889 t04071))))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 468750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 127 t04890 t04044)
(.stop 127 t04891 t04044))
(.stop 63 t04892 t04057))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t04893 t04044)
(.stop 95 t04894 t04044))
(.stop 63 t04895 t04057)))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 127 t04890 t04049)
(.stop 127 t04891 t04049))
(.stop 63 t04892 t04084))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t04893 t04049)
(.stop 95 t04894 t04049))
(.stop 63 t04895 t04084))))
(.right false 83000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 127 t04896 t04044)
(.stop 127 t04897 t04044))
(.stop 95 t04898 t04057))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t04899 t04044)
(.stop 95 t04900 t04044))
(.stop 63 t04901 t04057)))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 127 t04896 t04049)
(.stop 127 t04897 t04049))
(.stop 95 t04898 t04084))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t04899 t04049)
(.stop 95 t04900 t04049))
(.stop 63 t04901 t04084)))))
(.left false 468750000000000000000000000
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04902 t04044)
(.stop 63 t04902 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04902 t04049)
(.stop 63 t04902 t04084)))
(.stop 95 t04903 t04077))
(.left true 1175496578216552734375000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04904 t04044)
(.stop 63 t04904 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04904 t04049)
(.stop 63 t04904 t04084)))
(.stop 95 t04905 t04077))))
(.left true 1131420135498046875000000000
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 127 t04890 t04060)
(.stop 127 t04891 t04060))
(.stop 95 t04892 t04064))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t04893 t04060)
(.stop 95 t04894 t04060))
(.stop 63 t04895 t04064)))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 127 t04890 t04069)
(.stop 127 t04891 t04069))
(.stop 95 t04892 t04070))
(.right true 6875000000000000000000000
(.left false 453125000000000000000000000
(.stop 95 t04893 t04069)
(.stop 95 t04894 t04069))
(.stop 63 t04895 t04070))))
(.right false 249000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 127 t04896 t04060)
(.stop 127 t04897 t04060))
(.stop 95 t04898 t04064))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t04899 t04060)
(.stop 95 t04900 t04060))
(.stop 63 t04901 t04064)))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 127 t04896 t04069)
(.stop 127 t04897 t04069))
(.stop 95 t04898 t04070))
(.right true 6875000000000000000000000
(.left false 484375000000000000000000000
(.stop 95 t04899 t04069)
(.stop 95 t04900 t04069))
(.stop 95 t04901 t04070)))))
(.left false 468750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t04902 t04060)
(.stop 63 t04902 t04064))
(.stop 63 t04903 t04068))
(.left true 1175496578216552734375000000
(.stop 159 t04902 t04071)
(.stop 63 t04903 t04071)))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t04904 t04060)
(.stop 63 t04904 t04064))
(.stop 95 t04905 t04068))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t04904 t04069)
(.stop 63 t04904 t04070))
(.stop 95 t04905 t04071))))))))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 312500000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t04906 t04089)
(.stop 47 t04907 t04089))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 63 t04908 t04077)
(.stop 63 t04908 t04079))
(.stop 47 t04909 t04089)))
(.left false 312500000000000000000000000
(.stop 47 t04910 t04089)
(.stop 47 t04911 t04089)))
(.left true 1856536865234375000000000000
(.stop 31 t04912 t04089)
(.stop 31 t04913 t04089)))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 437500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.stop 95 t04914 t04077)
(.stop 95 t04914 t04079))
(.stop 47 t04915 t04089))
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 468750000000000000000000000
(.stop 63 t04916 t04077)
(.stop 63 t04917 t04077))
(.left false 468750000000000000000000000
(.stop 63 t04916 t04079)
(.stop 95 t04917 t04079)))
(.stop 63 t04918 t04089)))
(.left false 437500000000000000000000000
(.stop 47 t04919 t04089)
(.stop 47 t04920 t04089)))
(.left true 1856536865234375000000000000
(.stop 47 t04921 t04089)
(.stop 31 t04922 t04089))))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.left false 125000000000000000000000000
(.stop 31 t04923 t04089)
(.stop 31 t04924 t04089))
(.stop 23 t04925 t04089))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.stop 31 t04926 t04089)
(.stop 31 t04927 t04089))
(.left false 375000000000000000000000000
(.stop 23 t04928 t04089)
(.stop 23 t04929 t04089))))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t04930 t04089)
(.stop 23 t04931 t04089))
(.left true 4119873046875000000000000000
(.stop 23 t04932 t04089)
(.stop 23 t04933 t04089))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04934 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04934 t04046)
(.stop 95 t04934 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04934 t04049)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t04934 t04098)
(.stop 95 t04934 t04099))
(.stop 95 t04934 t04053))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04934 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04934 t04061)
(.right false 207500000000000000000000000
(.stop 95 t04934 t04102)
(.stop 95 t04934 t04103))))
(.right true 6875000000000000000000000
(.stop 95 t04934 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04934 t04104)
(.left true 9765625000000000000000000
(.stop 95 t04935 t04105)
(.stop 95 t04936 t04105))))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04937 t04044)
(.stop 95 t04938 t04044))
(.left true 152587890625000000000000000
(.stop 95 t04937 t04057)
(.stop 95 t04938 t04057)))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t04939 t04044)
(.stop 95 t04940 t04044))
(.right true 23203125000000000000000000
(.stop 95 t04941 t04046)
(.stop 95 t04941 t04048))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04937 t04049)
(.stop 95 t04938 t04049))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04937 t04050)
(.stop 95 t04938 t04050))
(.left true 152587890625000000000000000
(.stop 95 t04937 t04053)
(.stop 95 t04938 t04053))))
(.right true 6875000000000000000000000
(.stop 95 t04941 t04049)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04939 t04050)
(.stop 95 t04940 t04050))
(.right false 124500000000000000000000000
(.stop 95 t04941 t04058)
(.stop 95 t04941 t04059))))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04937 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04937 t04061)
(.stop 95 t04937 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04938 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04938 t04061)
(.stop 95 t04938 t04062))))
(.right true 6875000000000000000000000
(.stop 95 t04941 t04060)
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04939 t04061)
(.stop 95 t04939 t04062))
(.right true 23203125000000000000000000
(.stop 95 t04940 t04061)
(.stop 95 t04940 t04062)))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04937 t04069)
(.stop 95 t04937 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04938 t04069)
(.stop 95 t04938 t04070)))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04939 t04069)
(.stop 95 t04939 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04940 t04069)
(.stop 95 t04940 t04070))))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04942 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04942 t04046)
(.stop 95 t04942 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04942 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04942 t04050)
(.stop 95 t04942 t04053))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t04943 t04044)
(.stop 95 t04943 t04057))
(.left false 562500000000000000000000000
(.stop 95 t04944 t04081)
(.stop 95 t04945 t04081)))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t04943 t04049)
(.stop 95 t04943 t04084))
(.left false 562500000000000000000000000
(.stop 95 t04944 t04083)
(.stop 95 t04945 t04083)))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04942 t04060)
(.left true 335235595703125000000000000
(.stop 95 t04946 t04064)
(.stop 95 t04947 t04064)))
(.left true 335235595703125000000000000
(.stop 95 t04946 t04071)
(.stop 95 t04947 t04071)))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.left false 562500000000000000000000000
(.stop 95 t04948 t04068)
(.stop 95 t04949 t04068))
(.left false 562500000000000000000000000
(.stop 95 t04944 t04068)
(.stop 95 t04945 t04068)))
(.left true 514984130859375000000000000
(.stop 127 t04943 t04071)
(.left false 562500000000000000000000000
(.stop 95 t04944 t04071)
(.stop 95 t04945 t04071))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04950 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04950 t04046)
(.stop 95 t04950 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04950 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04950 t04050)
(.stop 95 t04950 t04053))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04951 t04044)
(.stop 95 t04952 t04044))
(.left true 514984130859375000000000000
(.stop 95 t04951 t04057)
(.stop 127 t04952 t04057)))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04951 t04049)
(.stop 95 t04952 t04049))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.stop 95 t04951 t04050)
(.stop 95 t04951 t04053))
(.right true 23203125000000000000000000
(.stop 95 t04952 t04050)
(.stop 95 t04952 t04053))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04950 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04950 t04061)
(.stop 95 t04950 t04062)))
(.left true 335235595703125000000000000
(.stop 95 t04953 t04071)
(.stop 95 t04954 t04071)))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 95 t04951 t04060)
(.stop 95 t04951 t04064))
(.right true 6875000000000000000000000
(.stop 95 t04952 t04060)
(.left false 687500000000000000000000000
(.stop 95 t04955 t04064)
(.stop 95 t04956 t04064))))
(.left true 514984130859375000000000000
(.stop 127 t04951 t04071)
(.left false 687500000000000000000000000
(.stop 95 t04955 t04071)
(.stop 95 t04956 t04071)))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04957 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04957 t04046)
(.stop 95 t04957 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04957 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04957 t04050)
(.stop 95 t04957 t04053))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04957 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04957 t04061)
(.stop 95 t04957 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04957 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04957 t04104)
(.stop 95 t04957 t04105)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04958 t04044)
(.stop 95 t04959 t04044))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04958 t04046)
(.stop 95 t04959 t04046))
(.stop 127 t04960 t04048)))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04958 t04049)
(.stop 95 t04959 t04049))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04958 t04050)
(.stop 95 t04959 t04050))
(.right false 124500000000000000000000000
(.stop 127 t04960 t04058)
(.left true 152587890625000000000000000
(.stop 95 t04958 t04059)
(.stop 95 t04959 t04059))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04960 t04060)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04958 t04061)
(.stop 95 t04959 t04061))
(.left true 152587890625000000000000000
(.stop 95 t04958 t04062)
(.left false 875000000000000000000000000
(.stop 95 t04961 t04062)
(.stop 95 t04962 t04062)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04958 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04958 t04104)
(.stop 95 t04958 t04105)))
(.right true 6875000000000000000000000
(.stop 95 t04959 t04069)
(.left false 875000000000000000000000000
(.stop 95 t04961 t04070)
(.stop 95 t04962 t04070))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t04963 t04044)
(.stop 95 t04964 t04044))
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04963 t04046)
(.stop 95 t04963 t04048))
(.right true 23203125000000000000000000
(.stop 95 t04964 t04046)
(.stop 95 t04964 t04048))))
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t04963 t04049)
(.stop 95 t04964 t04049))
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04963 t04050)
(.stop 95 t04963 t04053))
(.right true 23203125000000000000000000
(.stop 95 t04964 t04050)
(.stop 95 t04964 t04053)))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04965 t04044)
(.stop 95 t04966 t04044))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04965 t04046)
(.stop 95 t04966 t04046))
(.stop 127 t04967 t04048)))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04965 t04049)
(.stop 95 t04966 t04049))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04965 t04050)
(.stop 95 t04966 t04050))
(.left true 514984130859375000000000000
(.stop 95 t04965 t04053)
(.stop 95 t04966 t04053)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04968 t04044)
(.stop 95 t04969 t04044))
(.right true 23203125000000000000000000
(.stop 95 t04970 t04046)
(.stop 95 t04970 t04048)))
(.right true 6875000000000000000000000
(.stop 127 t04970 t04049)
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04968 t04050)
(.stop 95 t04969 t04050))
(.right false 124500000000000000000000000
(.stop 95 t04970 t04058)
(.stop 95 t04970 t04059)))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04963 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04963 t04061)
(.stop 95 t04963 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04964 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04964 t04061)
(.stop 95 t04964 t04062))))
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04963 t04069)
(.left true 335235595703125000000000000
(.stop 95 t04971 t04070)
(.stop 95 t04972 t04070)))
(.right true 6875000000000000000000000
(.stop 95 t04964 t04069)
(.stop 95 t04964 t04070))))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04965 t04060)
(.stop 95 t04966 t04060))
(.left true 514984130859375000000000000
(.stop 95 t04965 t04064)
(.right true 23203125000000000000000000
(.stop 95 t04966 t04061)
(.stop 95 t04966 t04062))))
(.left true 514984130859375000000000000
(.stop 95 t04965 t04071)
(.stop 127 t04966 t04071)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04970 t04060)
(.right true 23203125000000000000000000
(.stop 127 t04970 t04061)
(.left true 514984130859375000000000000
(.stop 95 t04968 t04062)
(.stop 95 t04969 t04062))))
(.left true 514984130859375000000000000
(.stop 95 t04968 t04071)
(.stop 127 t04969 t04071)))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t04973 t04081)
(.stop 95 t04973 t04083))
(.right false 83000000000000000000000000
(.stop 95 t04974 t04081)
(.stop 127 t04974 t04083)))
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t04975 t04081)
(.left false 531250000000000000000000000
(.stop 95 t04976 t04081)
(.stop 95 t04977 t04081)))
(.left true 817775726318359375000000000
(.stop 95 t04975 t04083)
(.right true 6875000000000000000000000
(.stop 127 t04978 t04049)
(.stop 127 t04978 t04084))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t04979 t04044)
(.stop 127 t04980 t04044))
(.left true 817775726318359375000000000
(.stop 95 t04979 t04057)
(.stop 95 t04980 t04057)))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t04979 t04049)
(.stop 127 t04980 t04049))
(.left true 817775726318359375000000000
(.stop 95 t04979 t04084)
(.stop 127 t04980 t04084))))))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t04973 t04068)
(.stop 95 t04973 t04071))
(.right false 249000000000000000000000000
(.stop 95 t04974 t04068)
(.stop 95 t04974 t04071)))
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t04975 t04068)
(.left false 531250000000000000000000000
(.stop 95 t04976 t04068)
(.stop 95 t04977 t04068)))
(.left true 817775726318359375000000000
(.stop 95 t04975 t04071)
(.left false 531250000000000000000000000
(.stop 95 t04976 t04071)
(.stop 95 t04977 t04071))))
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t04979 t04068)
(.right true 6875000000000000000000000
(.stop 127 t04980 t04060)
(.stop 127 t04980 t04064)))
(.left true 817775726318359375000000000
(.stop 95 t04979 t04071)
(.stop 127 t04980 t04071))))))
(.left true 1046600341796875000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.right false 83000000000000000000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04981 t04044)
(.stop 95 t04981 t04057))
(.right true 6875000000000000000000000
(.stop 127 t04982 t04044)
(.stop 95 t04982 t04057)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04981 t04049)
(.stop 95 t04981 t04084))
(.right true 6875000000000000000000000
(.stop 127 t04982 t04049)
(.stop 95 t04982 t04084))))
(.left false 531250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04983 t04044)
(.left false 515625000000000000000000000
(.stop 127 t04984 t04044)
(.stop 127 t04985 t04044)))
(.stop 95 t04986 t04057))
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04983 t04049)
(.left false 515625000000000000000000000
(.stop 127 t04984 t04049)
(.stop 127 t04985 t04049)))
(.stop 95 t04986 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04987 t04044)
(.stop 159 t04988 t04044))
(.stop 95 t04989 t04057))
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04987 t04049)
(.stop 159 t04988 t04049))
(.stop 127 t04989 t04084)))))
(.left true 966129302978515625000000000
(.right false 249000000000000000000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04981 t04060)
(.stop 95 t04981 t04064))
(.right true 6875000000000000000000000
(.stop 127 t04982 t04060)
(.stop 127 t04982 t04064)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04981 t04069)
(.stop 127 t04981 t04070))
(.right true 6875000000000000000000000
(.stop 127 t04982 t04069)
(.stop 127 t04982 t04070))))
(.right false 249000000000000000000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04983 t04060)
(.left false 515625000000000000000000000
(.stop 127 t04984 t04060)
(.stop 127 t04985 t04060)))
(.stop 127 t04986 t04064))
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04987 t04060)
(.stop 159 t04988 t04060))
(.stop 127 t04989 t04064)))
(.left false 531250000000000000000000000
(.left true 1005828380584716796875000000
(.right true 6875000000000000000000000
(.stop 127 t04983 t04069)
(.stop 95 t04983 t04070))
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 127 t04984 t04069)
(.stop 127 t04985 t04069))
(.stop 95 t04990 t04070)))
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04987 t04069)
(.stop 159 t04988 t04069))
(.stop 127 t04989 t04070))))))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t04991 t04044)
(.stop 127 t04992 t04044))
(.left false 593750000000000000000000000
(.stop 95 t04991 t04057)
(.stop 95 t04992 t04057)))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t04991 t04049)
(.stop 127 t04992 t04049))
(.left false 593750000000000000000000000
(.stop 95 t04991 t04084)
(.stop 95 t04992 t04084))))
(.right false 83000000000000000000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04993 t04044)
(.stop 127 t04994 t04044))
(.stop 95 t04995 t04057))
(.right true 6875000000000000000000000
(.stop 159 t04996 t04044)
(.stop 95 t04996 t04057)))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04993 t04049)
(.stop 127 t04994 t04049))
(.stop 127 t04995 t04084))
(.right true 6875000000000000000000000
(.stop 159 t04996 t04049)
(.stop 127 t04996 t04084)))))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04991 t04060)
(.stop 95 t04991 t04064))
(.right true 6875000000000000000000000
(.stop 127 t04992 t04060)
(.stop 95 t04992 t04064)))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04993 t04060)
(.stop 127 t04994 t04060))
(.stop 127 t04995 t04064))
(.right true 6875000000000000000000000
(.stop 159 t04996 t04060)
(.stop 127 t04996 t04064))))
(.left true 966129302978515625000000000
(.left false 593750000000000000000000000
(.stop 255 t04991 t04071)
(.stop 127 t04992 t04071))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1005828380584716796875000000
(.stop 127 t04993 t04069)
(.stop 127 t04994 t04069))
(.stop 127 t04995 t04070))
(.right true 6875000000000000000000000
(.stop 159 t04996 t04069)
(.stop 127 t04996 t04070)))))))
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 531250000000000000000000000
(.right false 83000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 127 t04997 t04044)
(.stop 127 t04998 t04044))
(.stop 95 t04999 t04057))
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t05000 t04044)
(.stop 95 t05001 t04044))
(.stop 63 t05002 t04057)))
(.right true 6875000000000000000000000
(.left true 1088459491729736328125000000
(.left false 515625000000000000000000000
(.stop 127 t04997 t04049)
(.stop 127 t04998 t04049))
(.left false 515625000000000000000000000
(.stop 95 t05000 t04049)
(.stop 95 t05001 t04049)))
(.stop 95 t05003 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1088459491729736328125000000
(.stop 159 t05004 t04044)
(.stop 127 t05005 t04044))
(.stop 95 t05006 t04057))
(.right true 6875000000000000000000000
(.left true 1088459491729736328125000000
(.stop 159 t05004 t04049)
(.stop 127 t05005 t04049))
(.stop 95 t05006 t04084))))
(.left false 531250000000000000000000000
(.right false 83000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05007 t04044)
(.stop 63 t05007 t04057))
(.stop 95 t05008 t04081))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05007 t04049)
(.stop 63 t05007 t04084))
(.stop 95 t05008 t04083)))
(.right false 83000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05009 t04044)
(.stop 63 t05009 t04057))
(.stop 95 t05010 t04081))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05009 t04049)
(.stop 63 t05009 t04084))
(.stop 95 t05010 t04083)))))
(.left true 1131420135498046875000000000
(.left false 531250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 127 t04997 t04060)
(.stop 127 t04998 t04060))
(.stop 95 t04999 t04064))
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 95 t05000 t04060)
(.stop 95 t05001 t04060))
(.stop 95 t05002 t04064)))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.left false 515625000000000000000000000
(.stop 127 t04997 t04069)
(.stop 127 t04998 t04069))
(.stop 95 t04999 t04070))
(.right true 6875000000000000000000000
(.stop 359 t05002 t04069)
(.stop 95 t05002 t04070))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1088459491729736328125000000
(.stop 159 t05004 t04060)
(.stop 127 t05005 t04060))
(.stop 95 t05006 t04064))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.stop 159 t05004 t04069)
(.stop 95 t05004 t04070))
(.right true 6875000000000000000000000
(.stop 127 t05005 t04069)
(.stop 95 t05005 t04070)))))
(.left false 531250000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05007 t04060)
(.stop 63 t05007 t04064))
(.stop 95 t05008 t04068))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05007 t04069)
(.stop 63 t05007 t04070))
(.stop 95 t05008 t04071)))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05009 t04060)
(.stop 63 t05009 t04064))
(.stop 95 t05010 t04068))
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05009 t04069)
(.stop 95 t05009 t04070))
(.stop 95 t05010 t04071))))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 593750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1088459491729736328125000000
(.stop 127 t05011 t04044)
(.stop 127 t05012 t04044))
(.stop 95 t05013 t04057))
(.right true 6875000000000000000000000
(.left true 1088459491729736328125000000
(.stop 127 t05011 t04049)
(.stop 127 t05012 t04049))
(.stop 95 t05013 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05014 t04044)
(.stop 95 t05014 t04057))
(.right true 6875000000000000000000000
(.stop 127 t05014 t04049)
(.stop 95 t05014 t04084))))
(.left false 593750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05015 t04044)
(.stop 63 t05015 t04057))
(.stop 95 t05016 t04081))
(.right true 6875000000000000000000000
(.stop 159 t05017 t04049)
(.stop 95 t05017 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05018 t04044)
(.stop 95 t05018 t04057))
(.right true 6875000000000000000000000
(.stop 127 t05018 t04049)
(.stop 95 t05018 t04084)))))
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1088459491729736328125000000
(.stop 127 t05011 t04060)
(.stop 127 t05012 t04060))
(.stop 95 t05013 t04064))
(.right true 6875000000000000000000000
(.stop 127 t05014 t04060)
(.stop 95 t05014 t04064)))
(.left false 593750000000000000000000000
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.stop 127 t05011 t04069)
(.stop 95 t05011 t04070))
(.right true 6875000000000000000000000
(.stop 127 t05012 t04069)
(.stop 95 t05012 t04070)))
(.left true 1088459491729736328125000000
(.right true 6875000000000000000000000
(.stop 127 t05019 t04069)
(.stop 95 t05019 t04070))
(.stop 255 t05020 t04071))))
(.left false 593750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.right true 6875000000000000000000000
(.stop 95 t05015 t04060)
(.stop 95 t05015 t04064))
(.stop 95 t05016 t04068))
(.left true 1175496578216552734375000000
(.stop 255 t05015 t04071)
(.stop 95 t05016 t04071)))
(.right false 249000000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t05021 t04068)
(.stop 95 t05022 t04068))
(.left true 1175496578216552734375000000
(.stop 127 t05021 t04071)
(.stop 95 t05022 t04071)))))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t05023 t04081)
(.stop 95 t05024 t04081))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t05023 t04049)
(.stop 95 t05024 t04049))
(.left false 687500000000000000000000000
(.stop 95 t05023 t04084)
(.stop 95 t05024 t04084))))
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05025 t04044)
(.left true 817775726318359375000000000
(.stop 95 t05026 t04057)
(.stop 95 t05027 t04057)))
(.right true 6875000000000000000000000
(.stop 159 t05025 t04049)
(.right true 23203125000000000000000000
(.stop 127 t05025 t04050)
(.stop 95 t05025 t04053))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05028 t04044)
(.right true 23203125000000000000000000
(.stop 127 t05028 t04046)
(.stop 95 t05028 t04048)))
(.right true 6875000000000000000000000
(.stop 127 t05028 t04049)
(.right true 23203125000000000000000000
(.stop 127 t05028 t04050)
(.stop 95 t05028 t04053))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t05023 t04068)
(.stop 95 t05024 t04068))
(.left false 687500000000000000000000000
(.stop 95 t05023 t04071)
(.stop 95 t05024 t04071)))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05025 t04060)
(.left true 817775726318359375000000000
(.stop 95 t05026 t04064)
(.stop 127 t05027 t04064)))
(.left true 817775726318359375000000000
(.stop 95 t05026 t04071)
(.stop 127 t05027 t04071)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05028 t04060)
(.left true 817775726318359375000000000
(.stop 95 t05029 t04064)
(.stop 95 t05030 t04064)))
(.left true 817775726318359375000000000
(.stop 95 t05029 t04071)
(.stop 127 t05030 t04071))))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 159 t05031 t04044)
(.stop 159 t05031 t04057))
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t05032 t04044)
(.stop 127 t05033 t04044))
(.left false 656250000000000000000000000
(.stop 95 t05032 t04057)
(.stop 95 t05033 t04057))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 159 t05031 t04049)
(.right true 23203125000000000000000000
(.stop 127 t05031 t04050)
(.stop 95 t05031 t04053)))
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t05032 t04049)
(.stop 127 t05033 t04049))
(.left false 656250000000000000000000000
(.stop 127 t05032 t04084)
(.stop 95 t05033 t04084)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t05034 t04044)
(.stop 159 t05035 t04044))
(.left true 966129302978515625000000000
(.stop 127 t05034 t04057)
(.stop 191 t05035 t04057)))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t05034 t04049)
(.stop 159 t05035 t04049))
(.left true 966129302978515625000000000
(.stop 159 t05034 t04084)
(.right true 23203125000000000000000000
(.stop 127 t05035 t04050)
(.stop 95 t05035 t04053))))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 159 t05031 t04060)
(.stop 191 t05031 t04064))
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05032 t04060)
(.stop 127 t05032 t04064))
(.right true 6875000000000000000000000
(.stop 127 t05033 t04060)
(.stop 127 t05033 t04064))))
(.left true 966129302978515625000000000
(.left false 656250000000000000000000000
(.stop 127 t05036 t04071)
(.stop 127 t05037 t04071))
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05032 t04069)
(.stop 127 t05032 t04070))
(.stop 159 t05033 t04071))))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t05034 t04060)
(.stop 127 t05034 t04064))
(.right true 6875000000000000000000000
(.stop 159 t05035 t04060)
(.left false 718750000000000000000000000
(.stop 95 t05038 t04064)
(.stop 95 t05039 t04064))))
(.left true 966129302978515625000000000
(.stop 159 t05034 t04071)
(.left false 718750000000000000000000000
(.stop 127 t05038 t04071)
(.stop 127 t05039 t04071))))))
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.right false 83000000000000000000000000
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05040 t04044)
(.stop 95 t05040 t04057))
(.right true 6875000000000000000000000
(.stop 127 t05041 t04044)
(.stop 95 t05041 t04057)))
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05040 t04049)
(.stop 95 t05040 t04084))
(.right true 6875000000000000000000000
(.stop 127 t05041 t04049)
(.stop 95 t05041 t04084))))
(.left false 656250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05042 t04044)
(.stop 95 t05042 t04057))
(.right true 6875000000000000000000000
(.stop 127 t05042 t04049)
(.stop 95 t05042 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05043 t04044)
(.stop 95 t05043 t04057))
(.right true 6875000000000000000000000
(.stop 95 t05043 t04049)
(.stop 95 t05043 t04084)))))
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05040 t04060)
(.stop 95 t05040 t04064))
(.right true 6875000000000000000000000
(.stop 127 t05041 t04060)
(.stop 95 t05041 t04064)))
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05040 t04069)
(.stop 95 t05040 t04070))
(.stop 159 t05041 t04071)))
(.right false 249000000000000000000000000
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05042 t04060)
(.stop 95 t05042 t04064))
(.stop 191 t05043 t04068))
(.left false 656250000000000000000000000
(.left true 1175496578216552734375000000
(.stop 127 t05044 t04071)
(.stop 95 t05045 t04071))
(.stop 127 t05043 t04071)))))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t05046 t04044)
(.stop 127 t05046 t04057))
(.right true 6875000000000000000000000
(.stop 191 t05046 t04049)
(.left false 718750000000000000000000000
(.stop 95 t05047 t04084)
(.stop 95 t05048 t04084))))
(.right false 83000000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t05049 t04081)
(.stop 127 t05050 t04081))
(.left false 718750000000000000000000000
(.stop 191 t05049 t04083)
(.stop 127 t05050 t04083))))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.left false 718750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05047 t04060)
(.stop 95 t05047 t04064))
(.stop 127 t05048 t04068))
(.left false 718750000000000000000000000
(.stop 127 t05049 t04068)
(.stop 127 t05050 t04068)))
(.left true 1131420135498046875000000000
(.left false 718750000000000000000000000
(.stop 127 t05047 t04071)
(.stop 127 t05048 t04071))
(.left false 718750000000000000000000000
(.stop 127 t05049 t04071)
(.stop 127 t05050 t04071)))))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.left true 1314563751220703125000000000
(.right false 166000000000000000000000000
(.left false 531250000000000000000000000
(.stop 95 t05051 t04077)
(.stop 95 t05052 t04077))
(.left false 531250000000000000000000000
(.stop 95 t05051 t04079)
(.stop 95 t05052 t04079)))
(.stop 95 t05053 t04089))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 593750000000000000000000000
(.stop 95 t05054 t04077)
(.stop 95 t05055 t04077))
(.stop 63 t05056 t04077))
(.left true 1314563751220703125000000000
(.left false 593750000000000000000000000
(.stop 127 t05054 t04079)
(.stop 159 t05055 t04079))
(.stop 63 t05056 t04079))))
(.left false 562500000000000000000000000
(.stop 63 t05057 t04089)
(.stop 63 t05058 t04089)))
(.left true 1856536865234375000000000000
(.stop 47 t05059 t04089)
(.stop 31 t05060 t04089)))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 656250000000000000000000000
(.stop 95 t05061 t04077)
(.stop 95 t05062 t04077))
(.stop 95 t05063 t04077))
(.left true 1314563751220703125000000000
(.left false 656250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t05061 t04068)
(.stop 95 t05061 t04071))
(.stop 255 t05062 t04079))
(.stop 95 t05063 t04079)))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.left false 718750000000000000000000000
(.stop 95 t05064 t04077)
(.stop 95 t05065 t04077))
(.stop 95 t05066 t04077))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t05064 t04068)
(.stop 95 t05065 t04068))
(.stop 159 t05067 t04071))
(.stop 95 t05066 t04079))))
(.left false 687500000000000000000000000
(.stop 95 t05068 t04089)
(.right false 166000000000000000000000000
(.stop 63 t05069 t04077)
(.stop 95 t05069 t04079))))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.stop 47 t05070 t04089)
(.stop 47 t05071 t04089))
(.stop 31 t05072 t04089)))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 31 t05073 t04089)
(.stop 23 t05074 t04089))
(.left true 2681884765625000000000000000
(.stop 31 t05075 t04089)
(.stop 23 t05076 t04089)))
(.left false 625000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t05077 t04089)
(.stop 15 t05078 t04089))
(.left true 4119873046875000000000000000
(.stop 15 t05079 t04089)
(.stop 15 t05080 t04089)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 127 t05081 t04044)
(.right true 23203125000000000000000000
(.stop 127 t05081 t04046)
(.stop 95 t05081 t04048)))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05082 t04044)
(.stop 159 t05082 t04057))
(.right true 6875000000000000000000000
(.stop 127 t05083 t04044)
(.stop 127 t05083 t04057))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 127 t05081 t04049)
(.right true 23203125000000000000000000
(.stop 127 t05081 t04050)
(.stop 95 t05081 t04053)))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t05082 t04049)
(.stop 127 t05083 t04049))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t05082 t04050)
(.stop 95 t05082 t04053))
(.right true 23203125000000000000000000
(.stop 95 t05083 t04050)
(.stop 95 t05083 t04053))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 127 t05081 t04060)
(.left false 812500000000000000000000000
(.stop 95 t05084 t04064)
(.stop 95 t05085 t04064)))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05082 t04060)
(.right true 23203125000000000000000000
(.stop 127 t05082 t04061)
(.stop 95 t05082 t04062)))
(.right true 6875000000000000000000000
(.stop 127 t05083 t04060)
(.stop 127 t05083 t04064))))
(.left true 749664306640625000000000000
(.left false 812500000000000000000000000
(.stop 95 t05084 t04071)
(.stop 95 t05085 t04071))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05082 t04069)
(.stop 127 t05082 t04070))
(.stop 127 t05083 t04071)))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t05086 t04044)
(.stop 127 t05087 t04044))
(.left true 966129302978515625000000000
(.stop 95 t05086 t04057)
(.stop 127 t05087 t04057)))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t05086 t04049)
(.stop 127 t05087 t04049))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t05086 t04050)
(.stop 127 t05087 t04050))
(.stop 95 t05088 t04053))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05089 t04044)
(.right true 23203125000000000000000000
(.stop 127 t05089 t04046)
(.stop 95 t05089 t04048)))
(.right true 6875000000000000000000000
(.stop 191 t05089 t04049)
(.right true 23203125000000000000000000
(.stop 127 t05089 t04050)
(.stop 95 t05089 t04053)))))
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t05090 t04044)
(.stop 127 t05090 t04057))
(.right true 6875000000000000000000000
(.stop 127 t05091 t04044)
(.stop 95 t05091 t04057)))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t05090 t04049)
(.stop 127 t05090 t04084))
(.right true 6875000000000000000000000
(.stop 127 t05091 t04049)
(.stop 127 t05091 t04084))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t05092 t04044)
(.stop 127 t05093 t04044))
(.left true 1131420135498046875000000000
(.stop 95 t05092 t04057)
(.stop 95 t05093 t04057)))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t05092 t04049)
(.stop 127 t05093 t04049))
(.left true 1131420135498046875000000000
(.stop 127 t05092 t04084)
(.stop 95 t05093 t04084))))))
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t05086 t04060)
(.stop 127 t05087 t04060))
(.left true 966129302978515625000000000
(.stop 127 t05086 t04064)
(.stop 127 t05087 t04064)))
(.left true 966129302978515625000000000
(.stop 127 t05086 t04071)
(.stop 191 t05087 t04071)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05089 t04060)
(.left true 966129302978515625000000000
(.stop 95 t05094 t04064)
(.stop 127 t05095 t04064)))
(.left true 966129302978515625000000000
(.stop 127 t05094 t04071)
(.stop 127 t05095 t04071))))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t05090 t04060)
(.stop 127 t05090 t04064))
(.left false 781250000000000000000000000
(.stop 127 t05096 t04068)
(.stop 95 t05097 t04068)))
(.left true 1131420135498046875000000000
(.left false 781250000000000000000000000
(.stop 127 t05098 t04071)
(.stop 127 t05099 t04071))
(.stop 191 t05091 t04071)))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t05092 t04060)
(.stop 127 t05092 t04064))
(.stop 159 t05093 t04068))
(.left true 1131420135498046875000000000
(.stop 127 t05092 t04071)
(.stop 127 t05093 t04071)))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t05100 t04044)
(.right true 23203125000000000000000000
(.stop 95 t05100 t04046)
(.stop 95 t05100 t04048)))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t05101 t04044)
(.stop 95 t05102 t04044))
(.left false 937500000000000000000000000
(.stop 95 t05101 t04057)
(.stop 95 t05102 t04057))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t05100 t04049)
(.right true 23203125000000000000000000
(.stop 95 t05100 t04050)
(.stop 95 t05100 t04053)))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t05101 t04049)
(.stop 95 t05102 t04049))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t05101 t04050)
(.stop 95 t05102 t04050))
(.left false 937500000000000000000000000
(.stop 95 t05101 t04053)
(.stop 95 t05102 t04053))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t05100 t04060)
(.right true 23203125000000000000000000
(.stop 95 t05100 t04061)
(.stop 95 t05100 t04062)))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05101 t04060)
(.stop 95 t05101 t04064))
(.right true 6875000000000000000000000
(.stop 95 t05102 t04060)
(.stop 95 t05102 t04064))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t05100 t04069)
(.stop 127 t05100 t04070))
(.left false 937500000000000000000000000
(.stop 127 t05101 t04071)
(.stop 95 t05102 t04071)))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05103 t04044)
(.right true 23203125000000000000000000
(.stop 127 t05103 t04046)
(.stop 95 t05103 t04048)))
(.right true 6875000000000000000000000
(.stop 127 t05104 t04044)
(.stop 159 t05104 t04057)))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05103 t04049)
(.right true 23203125000000000000000000
(.stop 127 t05103 t04050)
(.stop 95 t05103 t04053)))
(.right true 6875000000000000000000000
(.stop 127 t05104 t04049)
(.right true 23203125000000000000000000
(.stop 127 t05104 t04050)
(.stop 95 t05104 t04053)))))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05105 t04044)
(.left true 1131420135498046875000000000
(.stop 95 t05106 t04057)
(.stop 95 t05107 t04057)))
(.right true 6875000000000000000000000
(.stop 159 t05105 t04049)
(.left true 1131420135498046875000000000
(.stop 95 t05106 t04084)
(.stop 95 t05107 t04084))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05108 t04044)
(.stop 127 t05108 t04057))
(.right true 6875000000000000000000000
(.stop 127 t05108 t04049)
(.right true 23203125000000000000000000
(.stop 127 t05108 t04050)
(.stop 95 t05108 t04053))))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05103 t04060)
(.right true 23203125000000000000000000
(.stop 127 t05103 t04061)
(.stop 95 t05103 t04062)))
(.right true 6875000000000000000000000
(.stop 127 t05104 t04060)
(.right true 23203125000000000000000000
(.stop 127 t05104 t04061)
(.stop 95 t05104 t04062))))
(.left false 937500000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t05109 t04071)
(.stop 127 t05110 t04071))
(.right true 6875000000000000000000000
(.stop 127 t05104 t04069)
(.stop 127 t05104 t04070))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 159 t05106 t04068)
(.stop 127 t05107 t04068))
(.left true 1131420135498046875000000000
(.stop 127 t05106 t04071)
(.stop 127 t05107 t04071)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05108 t04060)
(.left true 1131420135498046875000000000
(.stop 95 t05111 t04064)
(.stop 95 t05112 t04064)))
(.left true 1131420135498046875000000000
(.stop 127 t05111 t04071)
(.stop 95 t05112 t04071))))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t05113 t04081)
(.stop 95 t05114 t04081))
(.left false 781250000000000000000000000
(.stop 95 t05113 t04083)
(.stop 95 t05114 t04083)))
(.stop 95 t05115 t04077))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.stop 127 t05116 t04068)
(.stop 127 t05116 t04071))
(.stop 95 t05115 t04079)))
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.stop 127 t05117 t04081)
(.stop 127 t05117 t04083))
(.stop 95 t05118 t04077))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.stop 127 t05117 t04068)
(.stop 127 t05117 t04071))
(.stop 95 t05118 t04079))))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t05119 t04077)
(.stop 95 t05119 t04079))
(.right false 166000000000000000000000000
(.stop 95 t05120 t04077)
(.stop 95 t05120 t04079))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.stop 47 t05121 t04089)
(.stop 47 t05122 t04089))
(.stop 47 t05123 t04089)))
(.left true 1624755859375000000000000000
(.left false 937500000000000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 127 t05124 t04081)
(.stop 95 t05125 t04081))
(.left true 1314563751220703125000000000
(.stop 127 t05124 t04083)
(.stop 95 t05125 t04083)))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 127 t05124 t04068)
(.stop 95 t05125 t04068))
(.left true 1314563751220703125000000000
(.stop 95 t05124 t04071)
(.stop 95 t05125 t04071))))
(.right false 166000000000000000000000000
(.stop 95 t05126 t04077)
(.stop 95 t05126 t04079)))
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t05127 t04081)
(.stop 95 t05128 t04081))
(.left true 1314563751220703125000000000
(.stop 95 t05127 t04083)
(.stop 95 t05128 t04083)))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t05127 t04068)
(.stop 95 t05128 t04068))
(.stop 127 t05129 t04071)))
(.right false 166000000000000000000000000
(.stop 95 t05130 t04077)
(.left true 1516475677490234375000000000
(.stop 63 t05131 t04079)
(.stop 47 t05132 t04079)))))
(.left false 937500000000000000000000000
(.left true 1856536865234375000000000000
(.stop 47 t05133 t04089)
(.stop 31 t05134 t04089))
(.left true 1856536865234375000000000000
(.stop 47 t05135 t04089)
(.stop 31 t05136 t04089))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t05137 t04089)
(.stop 23 t05138 t04089))
(.stop 23 t05139 t04089))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.stop 31 t05140 t04089)
(.stop 47 t05141 t04089))
(.left false 937500000000000000000000000
(.stop 23 t05142 t04089)
(.stop 23 t05143 t04089))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t05144 t04089)
(.stop 15 t05145 t04089))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.stop 15 t05146 t04089)
(.stop 15 t05147 t04089))
(.left false 937500000000000000000000000
(.stop 15 t05148 t04089)
(.stop 15 t05149 t04089)))))))))

theorem tree00_ok : Route.test 92 359 59973962731976 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R013
