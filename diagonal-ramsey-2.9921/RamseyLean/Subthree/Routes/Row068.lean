import Subthree.CheckedTree
import Subthree.Sides.Part406
import Subthree.Sides.Part407
import Subthree.Sides.Part408
import Subthree.Sides.Part409
import Subthree.Sides.Part410
import Subthree.Sides.Part411
import Subthree.Sides.Part413
import Subthree.Sides.Part414
import Subthree.Sides.Part415
import Subthree.Sides.Part417
import Subthree.Sides.Part418
import Subthree.Sides.Part419
import Subthree.Sides.Part420

/-! All 4331 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R068
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b5,12,11,3,87443867,61533157171732⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,30,0⟩
def gy : Grid := ⟨220,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,340000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨340000000000000000000000000,0,0,340000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,340000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨340000000000000000000000000,0,0,340000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t36041 : Card gx false := ⟨Group417.side36041,Group417.side36041_sound⟩
def t34683 : Card gy true := ⟨Group406.side34683,Group406.side34683_sound⟩
def t36042 : Card gx false := ⟨Group417.side36042,Group417.side36042_sound⟩
def t36043 : Card gx false := ⟨Group417.side36043,Group417.side36043_sound⟩
def t34692 : Card gy true := ⟨Group406.side34692,Group406.side34692_sound⟩
def t34694 : Card gy true := ⟨Group406.side34694,Group406.side34694_sound⟩
def t34684 : Card gy true := ⟨Group406.side34684,Group406.side34684_sound⟩
def t36044 : Card gx false := ⟨Group417.side36044,Group417.side36044_sound⟩
def t34686 : Card gy true := ⟨Group406.side34686,Group406.side34686_sound⟩
def t36045 : Card gx false := ⟨Group417.side36045,Group417.side36045_sound⟩
def t36046 : Card gx false := ⟨Group417.side36046,Group417.side36046_sound⟩
def t34698 : Card gy true := ⟨Group406.side34698,Group406.side34698_sound⟩
def t34699 : Card gy true := ⟨Group406.side34699,Group406.side34699_sound⟩
def t36047 : Card gx false := ⟨Group417.side36047,Group417.side36047_sound⟩
def t34688 : Card gy true := ⟨Group406.side34688,Group406.side34688_sound⟩
def t34689 : Card gy true := ⟨Group406.side34689,Group406.side34689_sound⟩
def t34700 : Card gy true := ⟨Group406.side34700,Group406.side34700_sound⟩
def t34701 : Card gy true := ⟨Group406.side34701,Group406.side34701_sound⟩
def t34702 : Card gy true := ⟨Group406.side34702,Group406.side34702_sound⟩
def t35191 : Card gy true := ⟨Group411.side35191,Group411.side35191_sound⟩
def t34703 : Card gy true := ⟨Group406.side34703,Group406.side34703_sound⟩
def t34704 : Card gy true := ⟨Group406.side34704,Group406.side34704_sound⟩
def t36048 : Card gx false := ⟨Group417.side36048,Group417.side36048_sound⟩
def t36049 : Card gx false := ⟨Group417.side36049,Group417.side36049_sound⟩
def t36050 : Card gx false := ⟨Group417.side36050,Group417.side36050_sound⟩
def t36051 : Card gx false := ⟨Group417.side36051,Group417.side36051_sound⟩
def t34717 : Card gy true := ⟨Group407.side34717,Group407.side34717_sound⟩
def t34718 : Card gy true := ⟨Group407.side34718,Group407.side34718_sound⟩
def t34722 : Card gy true := ⟨Group407.side34722,Group407.side34722_sound⟩
def t34724 : Card gy true := ⟨Group407.side34724,Group407.side34724_sound⟩
def t36052 : Card gx false := ⟨Group417.side36052,Group417.side36052_sound⟩
def t36053 : Card gx false := ⟨Group417.side36053,Group417.side36053_sound⟩
def t36054 : Card gx false := ⟨Group417.side36054,Group417.side36054_sound⟩
def t36055 : Card gx false := ⟨Group417.side36055,Group417.side36055_sound⟩
def t34729 : Card gy true := ⟨Group407.side34729,Group407.side34729_sound⟩
def t34730 : Card gy true := ⟨Group407.side34730,Group407.side34730_sound⟩
def t34731 : Card gy true := ⟨Group407.side34731,Group407.side34731_sound⟩
def t34732 : Card gy true := ⟨Group407.side34732,Group407.side34732_sound⟩
def t36056 : Card gx false := ⟨Group417.side36056,Group417.side36056_sound⟩
def t36057 : Card gx false := ⟨Group417.side36057,Group417.side36057_sound⟩
def t36058 : Card gx false := ⟨Group417.side36058,Group417.side36058_sound⟩
def t36059 : Card gx false := ⟨Group417.side36059,Group417.side36059_sound⟩
def t36060 : Card gx false := ⟨Group417.side36060,Group417.side36060_sound⟩
def t34742 : Card gy true := ⟨Group407.side34742,Group407.side34742_sound⟩
def t34743 : Card gy true := ⟨Group407.side34743,Group407.side34743_sound⟩
def t34744 : Card gy true := ⟨Group407.side34744,Group407.side34744_sound⟩
def t34745 : Card gy true := ⟨Group407.side34745,Group407.side34745_sound⟩
def t34748 : Card gy true := ⟨Group407.side34748,Group407.side34748_sound⟩
def t34749 : Card gy true := ⟨Group407.side34749,Group407.side34749_sound⟩
def t34752 : Card gy true := ⟨Group407.side34752,Group407.side34752_sound⟩
def t34753 : Card gy true := ⟨Group407.side34753,Group407.side34753_sound⟩
def t36061 : Card gx false := ⟨Group417.side36061,Group417.side36061_sound⟩
def t36062 : Card gx false := ⟨Group417.side36062,Group417.side36062_sound⟩
def t34756 : Card gy true := ⟨Group407.side34756,Group407.side34756_sound⟩
def t34757 : Card gy true := ⟨Group407.side34757,Group407.side34757_sound⟩
def t36063 : Card gx false := ⟨Group417.side36063,Group417.side36063_sound⟩
def t34759 : Card gy true := ⟨Group407.side34759,Group407.side34759_sound⟩
def t34760 : Card gy true := ⟨Group407.side34760,Group407.side34760_sound⟩
def t36064 : Card gx false := ⟨Group417.side36064,Group417.side36064_sound⟩
def t36065 : Card gx false := ⟨Group417.side36065,Group417.side36065_sound⟩
def t36066 : Card gx false := ⟨Group417.side36066,Group417.side36066_sound⟩
def t34746 : Card gy true := ⟨Group407.side34746,Group407.side34746_sound⟩
def t34747 : Card gy true := ⟨Group407.side34747,Group407.side34747_sound⟩
def t34764 : Card gy true := ⟨Group407.side34764,Group407.side34764_sound⟩
def t34765 : Card gy true := ⟨Group407.side34765,Group407.side34765_sound⟩
def t36067 : Card gx false := ⟨Group417.side36067,Group417.side36067_sound⟩
def t36068 : Card gx false := ⟨Group417.side36068,Group417.side36068_sound⟩
def t36069 : Card gx false := ⟨Group418.side36069,Group418.side36069_sound⟩
def t36070 : Card gx false := ⟨Group418.side36070,Group418.side36070_sound⟩
def t34775 : Card gy true := ⟨Group407.side34775,Group407.side34775_sound⟩
def t34776 : Card gy true := ⟨Group407.side34776,Group407.side34776_sound⟩
def t36071 : Card gx false := ⟨Group418.side36071,Group418.side36071_sound⟩
def t36072 : Card gx false := ⟨Group418.side36072,Group418.side36072_sound⟩
def t34713 : Card gy true := ⟨Group407.side34713,Group407.side34713_sound⟩
def t34714 : Card gy true := ⟨Group407.side34714,Group407.side34714_sound⟩
def t34780 : Card gy true := ⟨Group407.side34780,Group407.side34780_sound⟩
def t34781 : Card gy true := ⟨Group407.side34781,Group407.side34781_sound⟩
def t34778 : Card gy true := ⟨Group407.side34778,Group407.side34778_sound⟩
def t34779 : Card gy true := ⟨Group407.side34779,Group407.side34779_sound⟩
def t36073 : Card gx false := ⟨Group418.side36073,Group418.side36073_sound⟩
def t34733 : Card gy true := ⟨Group407.side34733,Group407.side34733_sound⟩
def t36074 : Card gx false := ⟨Group418.side36074,Group418.side36074_sound⟩
def t34734 : Card gy true := ⟨Group407.side34734,Group407.side34734_sound⟩
def t34735 : Card gy true := ⟨Group407.side34735,Group407.side34735_sound⟩
def t34736 : Card gy true := ⟨Group407.side34736,Group407.side34736_sound⟩
def t36075 : Card gx false := ⟨Group418.side36075,Group418.side36075_sound⟩
def t36076 : Card gx false := ⟨Group418.side36076,Group418.side36076_sound⟩
def t36077 : Card gx false := ⟨Group418.side36077,Group418.side36077_sound⟩
def t36078 : Card gx false := ⟨Group418.side36078,Group418.side36078_sound⟩
def t34786 : Card gy true := ⟨Group407.side34786,Group407.side34786_sound⟩
def t36079 : Card gx false := ⟨Group418.side36079,Group418.side36079_sound⟩
def t36080 : Card gx false := ⟨Group418.side36080,Group418.side36080_sound⟩
def t36081 : Card gx false := ⟨Group418.side36081,Group418.side36081_sound⟩
def t36082 : Card gx false := ⟨Group418.side36082,Group418.side36082_sound⟩
def t36083 : Card gx false := ⟨Group418.side36083,Group418.side36083_sound⟩
def t35453 : Card gy true := ⟨Group413.side35453,Group413.side35453_sound⟩
def t35454 : Card gy true := ⟨Group413.side35454,Group413.side35454_sound⟩
def t34788 : Card gy true := ⟨Group407.side34788,Group407.side34788_sound⟩
def t34789 : Card gy true := ⟨Group407.side34789,Group407.side34789_sound⟩
def t34790 : Card gy true := ⟨Group407.side34790,Group407.side34790_sound⟩
def t34791 : Card gy true := ⟨Group407.side34791,Group407.side34791_sound⟩
def t34792 : Card gy true := ⟨Group407.side34792,Group407.side34792_sound⟩
def t34793 : Card gy true := ⟨Group407.side34793,Group407.side34793_sound⟩
def t34794 : Card gy true := ⟨Group407.side34794,Group407.side34794_sound⟩
def t34795 : Card gy true := ⟨Group407.side34795,Group407.side34795_sound⟩
def t34796 : Card gy true := ⟨Group407.side34796,Group407.side34796_sound⟩
def t36084 : Card gx false := ⟨Group418.side36084,Group418.side36084_sound⟩
def t34798 : Card gy true := ⟨Group407.side34798,Group407.side34798_sound⟩
def t34831 : Card gy true := ⟨Group408.side34831,Group408.side34831_sound⟩
def t34832 : Card gy true := ⟨Group408.side34832,Group408.side34832_sound⟩
def t34800 : Card gy true := ⟨Group408.side34800,Group408.side34800_sound⟩
def t34801 : Card gy true := ⟨Group408.side34801,Group408.side34801_sound⟩
def t34802 : Card gy true := ⟨Group408.side34802,Group408.side34802_sound⟩
def t34804 : Card gy true := ⟨Group408.side34804,Group408.side34804_sound⟩
def t34865 : Card gy true := ⟨Group408.side34865,Group408.side34865_sound⟩
def t34849 : Card gy true := ⟨Group408.side34849,Group408.side34849_sound⟩
def t34811 : Card gy true := ⟨Group408.side34811,Group408.side34811_sound⟩
def t34850 : Card gy true := ⟨Group408.side34850,Group408.side34850_sound⟩
def t34851 : Card gy true := ⟨Group408.side34851,Group408.side34851_sound⟩
def t34805 : Card gy true := ⟨Group408.side34805,Group408.side34805_sound⟩
def t34806 : Card gy true := ⟨Group408.side34806,Group408.side34806_sound⟩
def t34816 : Card gy true := ⟨Group408.side34816,Group408.side34816_sound⟩
def t34819 : Card gy true := ⟨Group408.side34819,Group408.side34819_sound⟩
def t34820 : Card gy true := ⟨Group408.side34820,Group408.side34820_sound⟩
def t34817 : Card gy true := ⟨Group408.side34817,Group408.side34817_sound⟩
def t34818 : Card gy true := ⟨Group408.side34818,Group408.side34818_sound⟩
def t34822 : Card gy true := ⟨Group408.side34822,Group408.side34822_sound⟩
def t34823 : Card gy true := ⟨Group408.side34823,Group408.side34823_sound⟩
def t34824 : Card gy true := ⟨Group408.side34824,Group408.side34824_sound⟩
def t34825 : Card gy true := ⟨Group408.side34825,Group408.side34825_sound⟩
def t34826 : Card gy true := ⟨Group408.side34826,Group408.side34826_sound⟩
def t34827 : Card gy true := ⟨Group408.side34827,Group408.side34827_sound⟩
def t34828 : Card gy true := ⟨Group408.side34828,Group408.side34828_sound⟩
def t34829 : Card gy true := ⟨Group408.side34829,Group408.side34829_sound⟩
def t36085 : Card gx false := ⟨Group418.side36085,Group418.side36085_sound⟩
def t34799 : Card gy true := ⟨Group407.side34799,Group407.side34799_sound⟩
def t36086 : Card gx false := ⟨Group418.side36086,Group418.side36086_sound⟩
def t34834 : Card gy true := ⟨Group408.side34834,Group408.side34834_sound⟩
def t34835 : Card gy true := ⟨Group408.side34835,Group408.side34835_sound⟩
def t34836 : Card gy true := ⟨Group408.side34836,Group408.side34836_sound⟩
def t34837 : Card gy true := ⟨Group408.side34837,Group408.side34837_sound⟩
def t34838 : Card gy true := ⟨Group408.side34838,Group408.side34838_sound⟩
def t34839 : Card gy true := ⟨Group408.side34839,Group408.side34839_sound⟩
def t34840 : Card gy true := ⟨Group408.side34840,Group408.side34840_sound⟩
def t34841 : Card gy true := ⟨Group408.side34841,Group408.side34841_sound⟩
def t36087 : Card gx false := ⟨Group418.side36087,Group418.side36087_sound⟩
def t34843 : Card gy true := ⟨Group408.side34843,Group408.side34843_sound⟩
def t34844 : Card gy true := ⟨Group408.side34844,Group408.side34844_sound⟩
def t36088 : Card gx false := ⟨Group418.side36088,Group418.side36088_sound⟩
def t36089 : Card gx false := ⟨Group418.side36089,Group418.side36089_sound⟩
def t34847 : Card gy true := ⟨Group408.side34847,Group408.side34847_sound⟩
def t34848 : Card gy true := ⟨Group408.side34848,Group408.side34848_sound⟩
def t34809 : Card gy true := ⟨Group408.side34809,Group408.side34809_sound⟩
def t34810 : Card gy true := ⟨Group408.side34810,Group408.side34810_sound⟩
def t34812 : Card gy true := ⟨Group408.side34812,Group408.side34812_sound⟩
def t34813 : Card gy true := ⟨Group408.side34813,Group408.side34813_sound⟩
def t34814 : Card gy true := ⟨Group408.side34814,Group408.side34814_sound⟩
def t34815 : Card gy true := ⟨Group408.side34815,Group408.side34815_sound⟩
def t34852 : Card gy true := ⟨Group408.side34852,Group408.side34852_sound⟩
def t34853 : Card gy true := ⟨Group408.side34853,Group408.side34853_sound⟩
def t36090 : Card gx false := ⟨Group418.side36090,Group418.side36090_sound⟩
def t36091 : Card gx false := ⟨Group418.side36091,Group418.side36091_sound⟩
def t36092 : Card gx false := ⟨Group418.side36092,Group418.side36092_sound⟩
def t36093 : Card gx false := ⟨Group418.side36093,Group418.side36093_sound⟩
def t36094 : Card gx false := ⟨Group418.side36094,Group418.side36094_sound⟩
def t34861 : Card gy true := ⟨Group408.side34861,Group408.side34861_sound⟩
def t34862 : Card gy true := ⟨Group408.side34862,Group408.side34862_sound⟩
def t34866 : Card gy true := ⟨Group408.side34866,Group408.side34866_sound⟩
def t34867 : Card gy true := ⟨Group408.side34867,Group408.side34867_sound⟩
def t34868 : Card gy true := ⟨Group408.side34868,Group408.side34868_sound⟩
def t34869 : Card gy true := ⟨Group408.side34869,Group408.side34869_sound⟩
def t34872 : Card gy true := ⟨Group408.side34872,Group408.side34872_sound⟩
def t34873 : Card gy true := ⟨Group408.side34873,Group408.side34873_sound⟩
def t36095 : Card gy true := ⟨Group418.side36095,Group418.side36095_sound⟩
def t36096 : Card gy true := ⟨Group418.side36096,Group418.side36096_sound⟩
def t36097 : Card gx false := ⟨Group418.side36097,Group418.side36097_sound⟩
def t34874 : Card gy true := ⟨Group408.side34874,Group408.side34874_sound⟩
def t34875 : Card gy true := ⟨Group408.side34875,Group408.side34875_sound⟩
def t35692 : Card gy true := ⟨Group415.side35692,Group415.side35692_sound⟩
def t35693 : Card gy true := ⟨Group415.side35693,Group415.side35693_sound⟩
def t34877 : Card gy true := ⟨Group408.side34877,Group408.side34877_sound⟩
def t34878 : Card gy true := ⟨Group408.side34878,Group408.side34878_sound⟩
def t34879 : Card gy true := ⟨Group408.side34879,Group408.side34879_sound⟩
def t36098 : Card gx false := ⟨Group418.side36098,Group418.side36098_sound⟩
def t34881 : Card gy true := ⟨Group408.side34881,Group408.side34881_sound⟩
def t34882 : Card gy true := ⟨Group408.side34882,Group408.side34882_sound⟩
def t34883 : Card gy true := ⟨Group408.side34883,Group408.side34883_sound⟩
def t34884 : Card gy true := ⟨Group408.side34884,Group408.side34884_sound⟩
def t34894 : Card gy true := ⟨Group408.side34894,Group408.side34894_sound⟩
def t34887 : Card gy true := ⟨Group408.side34887,Group408.side34887_sound⟩
def t34888 : Card gy true := ⟨Group408.side34888,Group408.side34888_sound⟩
def t34889 : Card gy true := ⟨Group408.side34889,Group408.side34889_sound⟩
def t34899 : Card gy true := ⟨Group408.side34899,Group408.side34899_sound⟩
def t34890 : Card gy true := ⟨Group408.side34890,Group408.side34890_sound⟩
def t34891 : Card gy true := ⟨Group408.side34891,Group408.side34891_sound⟩
def t34885 : Card gy true := ⟨Group408.side34885,Group408.side34885_sound⟩
def t34886 : Card gy true := ⟨Group408.side34886,Group408.side34886_sound⟩
def t34895 : Card gy true := ⟨Group408.side34895,Group408.side34895_sound⟩
def t34896 : Card gy true := ⟨Group408.side34896,Group408.side34896_sound⟩
def t36099 : Card gx false := ⟨Group418.side36099,Group418.side36099_sound⟩
def t36100 : Card gx false := ⟨Group418.side36100,Group418.side36100_sound⟩
def t36101 : Card gx false := ⟨Group418.side36101,Group418.side36101_sound⟩
def t36102 : Card gx false := ⟨Group418.side36102,Group418.side36102_sound⟩
def t34900 : Card gy true := ⟨Group408.side34900,Group408.side34900_sound⟩
def t34901 : Card gy true := ⟨Group408.side34901,Group408.side34901_sound⟩
def t34906 : Card gy true := ⟨Group408.side34906,Group408.side34906_sound⟩
def t34907 : Card gy true := ⟨Group408.side34907,Group408.side34907_sound⟩
def t34903 : Card gy true := ⟨Group408.side34903,Group408.side34903_sound⟩
def t34904 : Card gy true := ⟨Group408.side34904,Group408.side34904_sound⟩
def t34905 : Card gy true := ⟨Group408.side34905,Group408.side34905_sound⟩
def t34908 : Card gy true := ⟨Group408.side34908,Group408.side34908_sound⟩
def t34909 : Card gy true := ⟨Group408.side34909,Group408.side34909_sound⟩
def t34910 : Card gy true := ⟨Group408.side34910,Group408.side34910_sound⟩
def t34911 : Card gy true := ⟨Group408.side34911,Group408.side34911_sound⟩
def t34912 : Card gy true := ⟨Group408.side34912,Group408.side34912_sound⟩
def t34913 : Card gy true := ⟨Group409.side34913,Group409.side34913_sound⟩
def t34914 : Card gy true := ⟨Group409.side34914,Group409.side34914_sound⟩
def t34916 : Card gy true := ⟨Group409.side34916,Group409.side34916_sound⟩
def t34918 : Card gy true := ⟨Group409.side34918,Group409.side34918_sound⟩
def t36103 : Card gx false := ⟨Group418.side36103,Group418.side36103_sound⟩
def t34892 : Card gy true := ⟨Group408.side34892,Group408.side34892_sound⟩
def t34893 : Card gy true := ⟨Group408.side34893,Group408.side34893_sound⟩
def t34919 : Card gy true := ⟨Group409.side34919,Group409.side34919_sound⟩
def t34920 : Card gy true := ⟨Group409.side34920,Group409.side34920_sound⟩
def t36104 : Card gy true := ⟨Group418.side36104,Group418.side36104_sound⟩
def t36105 : Card gy true := ⟨Group418.side36105,Group418.side36105_sound⟩
def t34925 : Card gy true := ⟨Group409.side34925,Group409.side34925_sound⟩
def t34926 : Card gy true := ⟨Group409.side34926,Group409.side34926_sound⟩
def t34929 : Card gy true := ⟨Group409.side34929,Group409.side34929_sound⟩
def t34930 : Card gy true := ⟨Group409.side34930,Group409.side34930_sound⟩
def t34927 : Card gy true := ⟨Group409.side34927,Group409.side34927_sound⟩
def t34928 : Card gy true := ⟨Group409.side34928,Group409.side34928_sound⟩
def t34902 : Card gy true := ⟨Group408.side34902,Group408.side34902_sound⟩
def t36106 : Card gy true := ⟨Group418.side36106,Group418.side36106_sound⟩
def t36107 : Card gy true := ⟨Group418.side36107,Group418.side36107_sound⟩
def t34999 : Card gy true := ⟨Group409.side34999,Group409.side34999_sound⟩
def t34933 : Card gy true := ⟨Group409.side34933,Group409.side34933_sound⟩
def t34934 : Card gy true := ⟨Group409.side34934,Group409.side34934_sound⟩
def t34935 : Card gy true := ⟨Group409.side34935,Group409.side34935_sound⟩
def t36108 : Card gx false := ⟨Group418.side36108,Group418.side36108_sound⟩
def t34936 : Card gy true := ⟨Group409.side34936,Group409.side34936_sound⟩
def t36109 : Card gx false := ⟨Group418.side36109,Group418.side36109_sound⟩
def t36110 : Card gx false := ⟨Group418.side36110,Group418.side36110_sound⟩
def t36111 : Card gx false := ⟨Group418.side36111,Group418.side36111_sound⟩
def t35006 : Card gy true := ⟨Group409.side35006,Group409.side35006_sound⟩
def t34943 : Card gy true := ⟨Group409.side34943,Group409.side34943_sound⟩
def t35002 : Card gy true := ⟨Group409.side35002,Group409.side35002_sound⟩
def t34952 : Card gy true := ⟨Group409.side34952,Group409.side34952_sound⟩
def t34953 : Card gy true := ⟨Group409.side34953,Group409.side34953_sound⟩
def t35005 : Card gy true := ⟨Group409.side35005,Group409.side35005_sound⟩
def t34964 : Card gy true := ⟨Group409.side34964,Group409.side34964_sound⟩
def t36112 : Card gx false := ⟨Group418.side36112,Group418.side36112_sound⟩
def t34994 : Card gy true := ⟨Group409.side34994,Group409.side34994_sound⟩
def t36113 : Card gx false := ⟨Group418.side36113,Group418.side36113_sound⟩
def t36114 : Card gx false := ⟨Group418.side36114,Group418.side36114_sound⟩
def t36115 : Card gx false := ⟨Group418.side36115,Group418.side36115_sound⟩
def t34965 : Card gy true := ⟨Group409.side34965,Group409.side34965_sound⟩
def t34966 : Card gy true := ⟨Group409.side34966,Group409.side34966_sound⟩
def t36116 : Card gx false := ⟨Group418.side36116,Group418.side36116_sound⟩
def t36117 : Card gx false := ⟨Group418.side36117,Group418.side36117_sound⟩
def t36118 : Card gx false := ⟨Group418.side36118,Group418.side36118_sound⟩
def t36119 : Card gx false := ⟨Group418.side36119,Group418.side36119_sound⟩
def t36120 : Card gx false := ⟨Group418.side36120,Group418.side36120_sound⟩
def t36121 : Card gx false := ⟨Group418.side36121,Group418.side36121_sound⟩
def t35555 : Card gy true := ⟨Group414.side35555,Group414.side35555_sound⟩
def t36122 : Card gx false := ⟨Group418.side36122,Group418.side36122_sound⟩
def t36123 : Card gx false := ⟨Group418.side36123,Group418.side36123_sound⟩
def t35019 : Card gy true := ⟨Group410.side35019,Group410.side35019_sound⟩
def t35020 : Card gy true := ⟨Group410.side35020,Group410.side35020_sound⟩
def t36124 : Card gx false := ⟨Group418.side36124,Group418.side36124_sound⟩
def t36125 : Card gx false := ⟨Group418.side36125,Group418.side36125_sound⟩
def t36126 : Card gx false := ⟨Group418.side36126,Group418.side36126_sound⟩
def t36127 : Card gx false := ⟨Group418.side36127,Group418.side36127_sound⟩
def t36128 : Card gx false := ⟨Group418.side36128,Group418.side36128_sound⟩
def t36129 : Card gx false := ⟨Group418.side36129,Group418.side36129_sound⟩
def t35021 : Card gy true := ⟨Group410.side35021,Group410.side35021_sound⟩
def t36130 : Card gx false := ⟨Group418.side36130,Group418.side36130_sound⟩
def t36131 : Card gx false := ⟨Group418.side36131,Group418.side36131_sound⟩
def t36132 : Card gx false := ⟨Group418.side36132,Group418.side36132_sound⟩
def t36133 : Card gx false := ⟨Group418.side36133,Group418.side36133_sound⟩
def t36134 : Card gx false := ⟨Group418.side36134,Group418.side36134_sound⟩
def t36135 : Card gx false := ⟨Group418.side36135,Group418.side36135_sound⟩
def t36136 : Card gx false := ⟨Group418.side36136,Group418.side36136_sound⟩
def t36137 : Card gx false := ⟨Group418.side36137,Group418.side36137_sound⟩
def t35030 : Card gy true := ⟨Group410.side35030,Group410.side35030_sound⟩
def t35031 : Card gy true := ⟨Group410.side35031,Group410.side35031_sound⟩
def t35032 : Card gy true := ⟨Group410.side35032,Group410.side35032_sound⟩
def t35033 : Card gy true := ⟨Group410.side35033,Group410.side35033_sound⟩
def t35034 : Card gy true := ⟨Group410.side35034,Group410.side35034_sound⟩
def t36138 : Card gy true := ⟨Group418.side36138,Group418.side36138_sound⟩
def t36139 : Card gy true := ⟨Group418.side36139,Group418.side36139_sound⟩
def t35035 : Card gy true := ⟨Group410.side35035,Group410.side35035_sound⟩
def t35038 : Card gy true := ⟨Group410.side35038,Group410.side35038_sound⟩
def t36140 : Card gy true := ⟨Group418.side36140,Group418.side36140_sound⟩
def t36141 : Card gy true := ⟨Group418.side36141,Group418.side36141_sound⟩
def t35039 : Card gy true := ⟨Group410.side35039,Group410.side35039_sound⟩
def t35040 : Card gy true := ⟨Group410.side35040,Group410.side35040_sound⟩
def t36142 : Card gy true := ⟨Group418.side36142,Group418.side36142_sound⟩
def t36143 : Card gy true := ⟨Group418.side36143,Group418.side36143_sound⟩
def t35044 : Card gy true := ⟨Group410.side35044,Group410.side35044_sound⟩
def t35045 : Card gy true := ⟨Group410.side35045,Group410.side35045_sound⟩
def t36144 : Card gx false := ⟨Group418.side36144,Group418.side36144_sound⟩
def t36145 : Card gx false := ⟨Group418.side36145,Group418.side36145_sound⟩
def t36146 : Card gx false := ⟨Group418.side36146,Group418.side36146_sound⟩
def t36147 : Card gx false := ⟨Group418.side36147,Group418.side36147_sound⟩
def t35043 : Card gy true := ⟨Group410.side35043,Group410.side35043_sound⟩
def t36148 : Card gx false := ⟨Group418.side36148,Group418.side36148_sound⟩
def t36149 : Card gx false := ⟨Group418.side36149,Group418.side36149_sound⟩
def t35047 : Card gy true := ⟨Group410.side35047,Group410.side35047_sound⟩
def t36150 : Card gy true := ⟨Group418.side36150,Group418.side36150_sound⟩
def t36151 : Card gy true := ⟨Group418.side36151,Group418.side36151_sound⟩
def t36152 : Card gy true := ⟨Group418.side36152,Group418.side36152_sound⟩
def t36153 : Card gy true := ⟨Group418.side36153,Group418.side36153_sound⟩
def t36154 : Card gy true := ⟨Group418.side36154,Group418.side36154_sound⟩
def t36155 : Card gy true := ⟨Group418.side36155,Group418.side36155_sound⟩
def t35048 : Card gy true := ⟨Group410.side35048,Group410.side35048_sound⟩
def t36156 : Card gx false := ⟨Group418.side36156,Group418.side36156_sound⟩
def t35049 : Card gy true := ⟨Group410.side35049,Group410.side35049_sound⟩
def t36157 : Card gx false := ⟨Group418.side36157,Group418.side36157_sound⟩
def t35051 : Card gy true := ⟨Group410.side35051,Group410.side35051_sound⟩
def t36158 : Card gx false := ⟨Group418.side36158,Group418.side36158_sound⟩
def t36159 : Card gx false := ⟨Group418.side36159,Group418.side36159_sound⟩
def t36160 : Card gx false := ⟨Group418.side36160,Group418.side36160_sound⟩
def t36161 : Card gx false := ⟨Group418.side36161,Group418.side36161_sound⟩
def t36162 : Card gx false := ⟨Group418.side36162,Group418.side36162_sound⟩
def t36163 : Card gx false := ⟨Group418.side36163,Group418.side36163_sound⟩
def t36164 : Card gx false := ⟨Group418.side36164,Group418.side36164_sound⟩
def t35050 : Card gy true := ⟨Group410.side35050,Group410.side35050_sound⟩
def t35052 : Card gy true := ⟨Group410.side35052,Group410.side35052_sound⟩
def t35053 : Card gy true := ⟨Group410.side35053,Group410.side35053_sound⟩
def t35056 : Card gy true := ⟨Group410.side35056,Group410.side35056_sound⟩
def t36165 : Card gy true := ⟨Group418.side36165,Group418.side36165_sound⟩
def t36166 : Card gy true := ⟨Group418.side36166,Group418.side36166_sound⟩
def t36167 : Card gy true := ⟨Group418.side36167,Group418.side36167_sound⟩
def t36168 : Card gy true := ⟨Group418.side36168,Group418.side36168_sound⟩
def t35057 : Card gy true := ⟨Group410.side35057,Group410.side35057_sound⟩
def t36169 : Card gy true := ⟨Group418.side36169,Group418.side36169_sound⟩
def t36170 : Card gy true := ⟨Group418.side36170,Group418.side36170_sound⟩
def t35058 : Card gy true := ⟨Group410.side35058,Group410.side35058_sound⟩
def t35108 : Card gy true := ⟨Group410.side35108,Group410.side35108_sound⟩
def t35109 : Card gy true := ⟨Group410.side35109,Group410.side35109_sound⟩
def t35060 : Card gy true := ⟨Group410.side35060,Group410.side35060_sound⟩
def t35059 : Card gy true := ⟨Group410.side35059,Group410.side35059_sound⟩
def t36171 : Card gx false := ⟨Group418.side36171,Group418.side36171_sound⟩
def t36172 : Card gx false := ⟨Group418.side36172,Group418.side36172_sound⟩
def t36173 : Card gy true := ⟨Group418.side36173,Group418.side36173_sound⟩
def t36174 : Card gy true := ⟨Group418.side36174,Group418.side36174_sound⟩
def t36175 : Card gy true := ⟨Group418.side36175,Group418.side36175_sound⟩
def t36176 : Card gy true := ⟨Group418.side36176,Group418.side36176_sound⟩
def t35054 : Card gy true := ⟨Group410.side35054,Group410.side35054_sound⟩
def t35055 : Card gy true := ⟨Group410.side35055,Group410.side35055_sound⟩
def t35110 : Card gy true := ⟨Group410.side35110,Group410.side35110_sound⟩
def t36177 : Card gx false := ⟨Group418.side36177,Group418.side36177_sound⟩
def t36178 : Card gx false := ⟨Group418.side36178,Group418.side36178_sound⟩
def t36179 : Card gx false := ⟨Group418.side36179,Group418.side36179_sound⟩
def t36180 : Card gx false := ⟨Group418.side36180,Group418.side36180_sound⟩
def t36181 : Card gy true := ⟨Group418.side36181,Group418.side36181_sound⟩
def t36182 : Card gy true := ⟨Group418.side36182,Group418.side36182_sound⟩
def t35118 : Card gy true := ⟨Group410.side35118,Group410.side35118_sound⟩
def t35119 : Card gy true := ⟨Group410.side35119,Group410.side35119_sound⟩
def t35063 : Card gy true := ⟨Group410.side35063,Group410.side35063_sound⟩
def t36183 : Card gy true := ⟨Group418.side36183,Group418.side36183_sound⟩
def t36184 : Card gy true := ⟨Group418.side36184,Group418.side36184_sound⟩
def t35064 : Card gy true := ⟨Group410.side35064,Group410.side35064_sound⟩
def t35067 : Card gy true := ⟨Group410.side35067,Group410.side35067_sound⟩
def t35068 : Card gy true := ⟨Group410.side35068,Group410.side35068_sound⟩
def t35069 : Card gy true := ⟨Group410.side35069,Group410.side35069_sound⟩
def t35070 : Card gy true := ⟨Group410.side35070,Group410.side35070_sound⟩
def t36185 : Card gy true := ⟨Group418.side36185,Group418.side36185_sound⟩
def t36186 : Card gy true := ⟨Group418.side36186,Group418.side36186_sound⟩
def t35065 : Card gy true := ⟨Group410.side35065,Group410.side35065_sound⟩
def t35073 : Card gy true := ⟨Group410.side35073,Group410.side35073_sound⟩
def t36187 : Card gx false := ⟨Group418.side36187,Group418.side36187_sound⟩
def t36188 : Card gx false := ⟨Group419.side36188,Group419.side36188_sound⟩
def t36189 : Card gx false := ⟨Group419.side36189,Group419.side36189_sound⟩
def t36190 : Card gx false := ⟨Group419.side36190,Group419.side36190_sound⟩
def t36191 : Card gx false := ⟨Group419.side36191,Group419.side36191_sound⟩
def t36192 : Card gx false := ⟨Group419.side36192,Group419.side36192_sound⟩
def t36193 : Card gx false := ⟨Group419.side36193,Group419.side36193_sound⟩
def t36194 : Card gx false := ⟨Group419.side36194,Group419.side36194_sound⟩
def t36195 : Card gx false := ⟨Group419.side36195,Group419.side36195_sound⟩
def t36196 : Card gx false := ⟨Group419.side36196,Group419.side36196_sound⟩
def t36197 : Card gx false := ⟨Group419.side36197,Group419.side36197_sound⟩
def t36198 : Card gx false := ⟨Group419.side36198,Group419.side36198_sound⟩
def t36199 : Card gx false := ⟨Group419.side36199,Group419.side36199_sound⟩
def t36200 : Card gx false := ⟨Group419.side36200,Group419.side36200_sound⟩
def t36201 : Card gx false := ⟨Group419.side36201,Group419.side36201_sound⟩
def t36202 : Card gx false := ⟨Group419.side36202,Group419.side36202_sound⟩
def t36203 : Card gx false := ⟨Group419.side36203,Group419.side36203_sound⟩
def t36204 : Card gx false := ⟨Group419.side36204,Group419.side36204_sound⟩
def t36205 : Card gx false := ⟨Group419.side36205,Group419.side36205_sound⟩
def t36206 : Card gx false := ⟨Group419.side36206,Group419.side36206_sound⟩
def t36207 : Card gx false := ⟨Group419.side36207,Group419.side36207_sound⟩
def t35111 : Card gy true := ⟨Group410.side35111,Group410.side35111_sound⟩
def t35061 : Card gy true := ⟨Group410.side35061,Group410.side35061_sound⟩
def t36208 : Card gx false := ⟨Group419.side36208,Group419.side36208_sound⟩
def t36209 : Card gx false := ⟨Group419.side36209,Group419.side36209_sound⟩
def t36210 : Card gx false := ⟨Group419.side36210,Group419.side36210_sound⟩
def t36211 : Card gx false := ⟨Group419.side36211,Group419.side36211_sound⟩
def t36212 : Card gx false := ⟨Group419.side36212,Group419.side36212_sound⟩
def t36213 : Card gx false := ⟨Group419.side36213,Group419.side36213_sound⟩
def t36214 : Card gx false := ⟨Group419.side36214,Group419.side36214_sound⟩
def t36215 : Card gx false := ⟨Group419.side36215,Group419.side36215_sound⟩
def t35117 : Card gy true := ⟨Group410.side35117,Group410.side35117_sound⟩
def t35036 : Card gy true := ⟨Group410.side35036,Group410.side35036_sound⟩
def t35037 : Card gy true := ⟨Group410.side35037,Group410.side35037_sound⟩
def t36216 : Card gx false := ⟨Group419.side36216,Group419.side36216_sound⟩
def t36217 : Card gx false := ⟨Group419.side36217,Group419.side36217_sound⟩
def t36218 : Card gx false := ⟨Group419.side36218,Group419.side36218_sound⟩
def t36219 : Card gx false := ⟨Group419.side36219,Group419.side36219_sound⟩
def t36220 : Card gx false := ⟨Group419.side36220,Group419.side36220_sound⟩
def t36221 : Card gx false := ⟨Group419.side36221,Group419.side36221_sound⟩
def t36222 : Card gx false := ⟨Group419.side36222,Group419.side36222_sound⟩
def t36223 : Card gy true := ⟨Group419.side36223,Group419.side36223_sound⟩
def t36224 : Card gy true := ⟨Group419.side36224,Group419.side36224_sound⟩
def t35062 : Card gy true := ⟨Group410.side35062,Group410.side35062_sound⟩
def t35120 : Card gy true := ⟨Group410.side35120,Group410.side35120_sound⟩
def t35127 : Card gy true := ⟨Group410.side35127,Group410.side35127_sound⟩
def t36225 : Card gy true := ⟨Group419.side36225,Group419.side36225_sound⟩
def t36226 : Card gy true := ⟨Group419.side36226,Group419.side36226_sound⟩
def t35129 : Card gy true := ⟨Group410.side35129,Group410.side35129_sound⟩
def t35130 : Card gy true := ⟨Group410.side35130,Group410.side35130_sound⟩
def t35128 : Card gy true := ⟨Group410.side35128,Group410.side35128_sound⟩
def t35133 : Card gy true := ⟨Group411.side35133,Group411.side35133_sound⟩
def t35134 : Card gy true := ⟨Group411.side35134,Group411.side35134_sound⟩
def t35135 : Card gy true := ⟨Group411.side35135,Group411.side35135_sound⟩
def t35136 : Card gy true := ⟨Group411.side35136,Group411.side35136_sound⟩
def t35137 : Card gy true := ⟨Group411.side35137,Group411.side35137_sound⟩
def t35138 : Card gy true := ⟨Group411.side35138,Group411.side35138_sound⟩
def t35139 : Card gy true := ⟨Group411.side35139,Group411.side35139_sound⟩
def t35140 : Card gy true := ⟨Group411.side35140,Group411.side35140_sound⟩
def t35141 : Card gy true := ⟨Group411.side35141,Group411.side35141_sound⟩
def t36227 : Card gy true := ⟨Group419.side36227,Group419.side36227_sound⟩
def t36228 : Card gy true := ⟨Group419.side36228,Group419.side36228_sound⟩
def t36229 : Card gy true := ⟨Group419.side36229,Group419.side36229_sound⟩
def t36230 : Card gy true := ⟨Group419.side36230,Group419.side36230_sound⟩
def t35143 : Card gy true := ⟨Group411.side35143,Group411.side35143_sound⟩
def t35144 : Card gy true := ⟨Group411.side35144,Group411.side35144_sound⟩
def t35145 : Card gy true := ⟨Group411.side35145,Group411.side35145_sound⟩
def t35146 : Card gy true := ⟨Group411.side35146,Group411.side35146_sound⟩
def t35147 : Card gy true := ⟨Group411.side35147,Group411.side35147_sound⟩
def t35148 : Card gy true := ⟨Group411.side35148,Group411.side35148_sound⟩
def t36231 : Card gx false := ⟨Group419.side36231,Group419.side36231_sound⟩
def t36232 : Card gx false := ⟨Group419.side36232,Group419.side36232_sound⟩
def t36233 : Card gx false := ⟨Group419.side36233,Group419.side36233_sound⟩
def t36234 : Card gx false := ⟨Group419.side36234,Group419.side36234_sound⟩
def t36235 : Card gx false := ⟨Group419.side36235,Group419.side36235_sound⟩
def t36236 : Card gx false := ⟨Group419.side36236,Group419.side36236_sound⟩
def t36237 : Card gx false := ⟨Group419.side36237,Group419.side36237_sound⟩
def t36238 : Card gx false := ⟨Group419.side36238,Group419.side36238_sound⟩
def t35159 : Card gy true := ⟨Group411.side35159,Group411.side35159_sound⟩
def t36239 : Card gx false := ⟨Group419.side36239,Group419.side36239_sound⟩
def t36240 : Card gx false := ⟨Group419.side36240,Group419.side36240_sound⟩
def t35183 : Card gy true := ⟨Group411.side35183,Group411.side35183_sound⟩
def t36241 : Card gx false := ⟨Group419.side36241,Group419.side36241_sound⟩
def t36242 : Card gx false := ⟨Group419.side36242,Group419.side36242_sound⟩
def t36243 : Card gx false := ⟨Group419.side36243,Group419.side36243_sound⟩
def t36244 : Card gx false := ⟨Group419.side36244,Group419.side36244_sound⟩
def t36245 : Card gx false := ⟨Group419.side36245,Group419.side36245_sound⟩
def t36246 : Card gx false := ⟨Group419.side36246,Group419.side36246_sound⟩
def t36247 : Card gx false := ⟨Group419.side36247,Group419.side36247_sound⟩
def t36248 : Card gx false := ⟨Group419.side36248,Group419.side36248_sound⟩
def t36249 : Card gx false := ⟨Group419.side36249,Group419.side36249_sound⟩
def t36250 : Card gx false := ⟨Group419.side36250,Group419.side36250_sound⟩
def t36251 : Card gx false := ⟨Group419.side36251,Group419.side36251_sound⟩
def t36252 : Card gx false := ⟨Group419.side36252,Group419.side36252_sound⟩
def t36253 : Card gx false := ⟨Group419.side36253,Group419.side36253_sound⟩
def t36254 : Card gx false := ⟨Group419.side36254,Group419.side36254_sound⟩
def t36255 : Card gx false := ⟨Group419.side36255,Group419.side36255_sound⟩
def t35195 : Card gy true := ⟨Group411.side35195,Group411.side35195_sound⟩
def t36256 : Card gx false := ⟨Group419.side36256,Group419.side36256_sound⟩
def t36257 : Card gx false := ⟨Group419.side36257,Group419.side36257_sound⟩
def t35204 : Card gy true := ⟨Group411.side35204,Group411.side35204_sound⟩
def t35206 : Card gy true := ⟨Group411.side35206,Group411.side35206_sound⟩
def t35207 : Card gy true := ⟨Group411.side35207,Group411.side35207_sound⟩
def t36258 : Card gx false := ⟨Group419.side36258,Group419.side36258_sound⟩
def t36259 : Card gx false := ⟨Group419.side36259,Group419.side36259_sound⟩
def t36260 : Card gx false := ⟨Group419.side36260,Group419.side36260_sound⟩
def t36261 : Card gx false := ⟨Group419.side36261,Group419.side36261_sound⟩
def t36262 : Card gx false := ⟨Group419.side36262,Group419.side36262_sound⟩
def t36263 : Card gx false := ⟨Group419.side36263,Group419.side36263_sound⟩
def t36264 : Card gx false := ⟨Group419.side36264,Group419.side36264_sound⟩
def t36265 : Card gx false := ⟨Group419.side36265,Group419.side36265_sound⟩
def t36266 : Card gx false := ⟨Group419.side36266,Group419.side36266_sound⟩
def t36267 : Card gx false := ⟨Group419.side36267,Group419.side36267_sound⟩
def t36268 : Card gx false := ⟨Group419.side36268,Group419.side36268_sound⟩
def t36269 : Card gx false := ⟨Group419.side36269,Group419.side36269_sound⟩
def t36270 : Card gx false := ⟨Group419.side36270,Group419.side36270_sound⟩
def t36271 : Card gx false := ⟨Group419.side36271,Group419.side36271_sound⟩
def t35241 : Card gy true := ⟨Group411.side35241,Group411.side35241_sound⟩
def t36272 : Card gx false := ⟨Group419.side36272,Group419.side36272_sound⟩
def t36273 : Card gx false := ⟨Group419.side36273,Group419.side36273_sound⟩
def t36274 : Card gx false := ⟨Group419.side36274,Group419.side36274_sound⟩
def t36275 : Card gx false := ⟨Group419.side36275,Group419.side36275_sound⟩
def t36276 : Card gx false := ⟨Group419.side36276,Group419.side36276_sound⟩
def t36277 : Card gx false := ⟨Group419.side36277,Group419.side36277_sound⟩
def t36278 : Card gx false := ⟨Group419.side36278,Group419.side36278_sound⟩
def t36279 : Card gx false := ⟨Group419.side36279,Group419.side36279_sound⟩
def t36280 : Card gx false := ⟨Group419.side36280,Group419.side36280_sound⟩
def t36281 : Card gx false := ⟨Group419.side36281,Group419.side36281_sound⟩
def t36282 : Card gx false := ⟨Group419.side36282,Group419.side36282_sound⟩
def t36283 : Card gx false := ⟨Group419.side36283,Group419.side36283_sound⟩
def t36284 : Card gx false := ⟨Group419.side36284,Group419.side36284_sound⟩
def t36285 : Card gx false := ⟨Group419.side36285,Group419.side36285_sound⟩
def t36286 : Card gx false := ⟨Group419.side36286,Group419.side36286_sound⟩
def t36287 : Card gx false := ⟨Group419.side36287,Group419.side36287_sound⟩
def t36288 : Card gx false := ⟨Group419.side36288,Group419.side36288_sound⟩
def t36289 : Card gx false := ⟨Group419.side36289,Group419.side36289_sound⟩
def t36290 : Card gx false := ⟨Group419.side36290,Group419.side36290_sound⟩
def t36291 : Card gx false := ⟨Group419.side36291,Group419.side36291_sound⟩
def t36292 : Card gx false := ⟨Group419.side36292,Group419.side36292_sound⟩
def t36293 : Card gx false := ⟨Group419.side36293,Group419.side36293_sound⟩
def t36294 : Card gx false := ⟨Group419.side36294,Group419.side36294_sound⟩
def t36295 : Card gx false := ⟨Group419.side36295,Group419.side36295_sound⟩
def t36296 : Card gx false := ⟨Group419.side36296,Group419.side36296_sound⟩
def t36297 : Card gx false := ⟨Group419.side36297,Group419.side36297_sound⟩
def t36298 : Card gy true := ⟨Group419.side36298,Group419.side36298_sound⟩
def t36299 : Card gy true := ⟨Group419.side36299,Group419.side36299_sound⟩
def t36300 : Card gy true := ⟨Group419.side36300,Group419.side36300_sound⟩
def t36301 : Card gx false := ⟨Group419.side36301,Group419.side36301_sound⟩
def t36302 : Card gx false := ⟨Group419.side36302,Group419.side36302_sound⟩
def t36303 : Card gx false := ⟨Group419.side36303,Group419.side36303_sound⟩
def t36304 : Card gx false := ⟨Group419.side36304,Group419.side36304_sound⟩
def t36305 : Card gx false := ⟨Group419.side36305,Group419.side36305_sound⟩
def t36306 : Card gx false := ⟨Group419.side36306,Group419.side36306_sound⟩
def t36307 : Card gx false := ⟨Group419.side36307,Group419.side36307_sound⟩
def t36308 : Card gx false := ⟨Group419.side36308,Group419.side36308_sound⟩
def t36309 : Card gx false := ⟨Group419.side36309,Group419.side36309_sound⟩
def t36310 : Card gx false := ⟨Group419.side36310,Group419.side36310_sound⟩
def t36311 : Card gx false := ⟨Group419.side36311,Group419.side36311_sound⟩
def t36312 : Card gx false := ⟨Group419.side36312,Group419.side36312_sound⟩
def t36313 : Card gx false := ⟨Group419.side36313,Group419.side36313_sound⟩
def t36314 : Card gx false := ⟨Group419.side36314,Group419.side36314_sound⟩
def t36315 : Card gx false := ⟨Group419.side36315,Group419.side36315_sound⟩
def t36316 : Card gx false := ⟨Group419.side36316,Group419.side36316_sound⟩
def t36317 : Card gx false := ⟨Group419.side36317,Group419.side36317_sound⟩
def t36318 : Card gx false := ⟨Group419.side36318,Group419.side36318_sound⟩
def t36319 : Card gx false := ⟨Group419.side36319,Group419.side36319_sound⟩
def t36320 : Card gx false := ⟨Group419.side36320,Group419.side36320_sound⟩
def t36321 : Card gx false := ⟨Group419.side36321,Group419.side36321_sound⟩
def t36322 : Card gx false := ⟨Group419.side36322,Group419.side36322_sound⟩
def t36323 : Card gx false := ⟨Group420.side36323,Group420.side36323_sound⟩
def t36324 : Card gx false := ⟨Group420.side36324,Group420.side36324_sound⟩
def t36325 : Card gx false := ⟨Group420.side36325,Group420.side36325_sound⟩
def t36326 : Card gx false := ⟨Group420.side36326,Group420.side36326_sound⟩
def t36327 : Card gx false := ⟨Group420.side36327,Group420.side36327_sound⟩
def t36328 : Card gx false := ⟨Group420.side36328,Group420.side36328_sound⟩
def t36329 : Card gx false := ⟨Group420.side36329,Group420.side36329_sound⟩
def t36330 : Card gx false := ⟨Group420.side36330,Group420.side36330_sound⟩
def t36331 : Card gx false := ⟨Group420.side36331,Group420.side36331_sound⟩
def t36332 : Card gx false := ⟨Group420.side36332,Group420.side36332_sound⟩
def t36333 : Card gx false := ⟨Group420.side36333,Group420.side36333_sound⟩
def t36334 : Card gx false := ⟨Group420.side36334,Group420.side36334_sound⟩
def t36335 : Card gx false := ⟨Group420.side36335,Group420.side36335_sound⟩
def t36336 : Card gx false := ⟨Group420.side36336,Group420.side36336_sound⟩
def t36337 : Card gx false := ⟨Group420.side36337,Group420.side36337_sound⟩
def t36338 : Card gx false := ⟨Group420.side36338,Group420.side36338_sound⟩
def t36339 : Card gx false := ⟨Group420.side36339,Group420.side36339_sound⟩
def t36340 : Card gx false := ⟨Group420.side36340,Group420.side36340_sound⟩
def t36341 : Card gx false := ⟨Group420.side36341,Group420.side36341_sound⟩
def t36342 : Card gx false := ⟨Group420.side36342,Group420.side36342_sound⟩
def t36343 : Card gx false := ⟨Group420.side36343,Group420.side36343_sound⟩
def t36344 : Card gx false := ⟨Group420.side36344,Group420.side36344_sound⟩
def t36345 : Card gx false := ⟨Group420.side36345,Group420.side36345_sound⟩
def t36346 : Card gx false := ⟨Group420.side36346,Group420.side36346_sound⟩
def t36347 : Card gx false := ⟨Group420.side36347,Group420.side36347_sound⟩
def t36348 : Card gx false := ⟨Group420.side36348,Group420.side36348_sound⟩
def t35511 : Card gy true := ⟨Group414.side35511,Group414.side35511_sound⟩
def t36349 : Card gx false := ⟨Group420.side36349,Group420.side36349_sound⟩
def t36350 : Card gx false := ⟨Group420.side36350,Group420.side36350_sound⟩
def t36351 : Card gx false := ⟨Group420.side36351,Group420.side36351_sound⟩
def t36352 : Card gx false := ⟨Group420.side36352,Group420.side36352_sound⟩
def t36353 : Card gx false := ⟨Group420.side36353,Group420.side36353_sound⟩
def t36354 : Card gx false := ⟨Group420.side36354,Group420.side36354_sound⟩
def t35512 : Card gy true := ⟨Group414.side35512,Group414.side35512_sound⟩
def t35513 : Card gy true := ⟨Group414.side35513,Group414.side35513_sound⟩
def t34803 : Card gy true := ⟨Group408.side34803,Group408.side34803_sound⟩
def t35514 : Card gy true := ⟨Group414.side35514,Group414.side35514_sound⟩
def t35515 : Card gy true := ⟨Group414.side35515,Group414.side35515_sound⟩
def t35517 : Card gy true := ⟨Group414.side35517,Group414.side35517_sound⟩
def t36355 : Card gx false := ⟨Group420.side36355,Group420.side36355_sound⟩
def t36356 : Card gx false := ⟨Group420.side36356,Group420.side36356_sound⟩
def t34876 : Card gy true := ⟨Group408.side34876,Group408.side34876_sound⟩
def t36357 : Card gx false := ⟨Group420.side36357,Group420.side36357_sound⟩
def t36358 : Card gy true := ⟨Group420.side36358,Group420.side36358_sound⟩
def t36359 : Card gy true := ⟨Group420.side36359,Group420.side36359_sound⟩
def t35530 : Card gy true := ⟨Group414.side35530,Group414.side35530_sound⟩
def t35523 : Card gy true := ⟨Group414.side35523,Group414.side35523_sound⟩
def t35531 : Card gy true := ⟨Group414.side35531,Group414.side35531_sound⟩
def t35533 : Card gy true := ⟨Group414.side35533,Group414.side35533_sound⟩
def t36360 : Card gx false := ⟨Group420.side36360,Group420.side36360_sound⟩
def t36361 : Card gx false := ⟨Group420.side36361,Group420.side36361_sound⟩
def t36362 : Card gx false := ⟨Group420.side36362,Group420.side36362_sound⟩
def t35536 : Card gy true := ⟨Group414.side35536,Group414.side35536_sound⟩
def t35537 : Card gy true := ⟨Group414.side35537,Group414.side35537_sound⟩
def t36363 : Card gx false := ⟨Group420.side36363,Group420.side36363_sound⟩
def t36364 : Card gx false := ⟨Group420.side36364,Group420.side36364_sound⟩
def t35540 : Card gy true := ⟨Group414.side35540,Group414.side35540_sound⟩
def t35545 : Card gy true := ⟨Group414.side35545,Group414.side35545_sound⟩
def t35542 : Card gy true := ⟨Group414.side35542,Group414.side35542_sound⟩
def t36365 : Card gx false := ⟨Group420.side36365,Group420.side36365_sound⟩
def t35547 : Card gy true := ⟨Group414.side35547,Group414.side35547_sound⟩
def t35546 : Card gy true := ⟨Group414.side35546,Group414.side35546_sound⟩
def t36366 : Card gx false := ⟨Group420.side36366,Group420.side36366_sound⟩
def t36367 : Card gx false := ⟨Group420.side36367,Group420.side36367_sound⟩
def t35548 : Card gy true := ⟨Group414.side35548,Group414.side35548_sound⟩
def t35549 : Card gy true := ⟨Group414.side35549,Group414.side35549_sound⟩
def t35550 : Card gy true := ⟨Group414.side35550,Group414.side35550_sound⟩
def t35551 : Card gy true := ⟨Group414.side35551,Group414.side35551_sound⟩
def t35552 : Card gy true := ⟨Group414.side35552,Group414.side35552_sound⟩
def t35553 : Card gy true := ⟨Group414.side35553,Group414.side35553_sound⟩
def t36368 : Card gx false := ⟨Group420.side36368,Group420.side36368_sound⟩
def t36369 : Card gx false := ⟨Group420.side36369,Group420.side36369_sound⟩
def t35554 : Card gy true := ⟨Group414.side35554,Group414.side35554_sound⟩
def t36370 : Card gx false := ⟨Group420.side36370,Group420.side36370_sound⟩
def t36371 : Card gx false := ⟨Group420.side36371,Group420.side36371_sound⟩
def t36372 : Card gx false := ⟨Group420.side36372,Group420.side36372_sound⟩
def t35557 : Card gy true := ⟨Group414.side35557,Group414.side35557_sound⟩
def t36373 : Card gx false := ⟨Group420.side36373,Group420.side36373_sound⟩
def t36374 : Card gx false := ⟨Group420.side36374,Group420.side36374_sound⟩
def t36375 : Card gx false := ⟨Group420.side36375,Group420.side36375_sound⟩
def t36376 : Card gx false := ⟨Group420.side36376,Group420.side36376_sound⟩
def t36377 : Card gx false := ⟨Group420.side36377,Group420.side36377_sound⟩
def t36378 : Card gx false := ⟨Group420.side36378,Group420.side36378_sound⟩
def t36379 : Card gx false := ⟨Group420.side36379,Group420.side36379_sound⟩
def t35574 : Card gy true := ⟨Group414.side35574,Group414.side35574_sound⟩
def t34958 : Card gy true := ⟨Group409.side34958,Group409.side34958_sound⟩
def t34960 : Card gy true := ⟨Group409.side34960,Group409.side34960_sound⟩
def t36380 : Card gx false := ⟨Group420.side36380,Group420.side36380_sound⟩
def t36381 : Card gx false := ⟨Group420.side36381,Group420.side36381_sound⟩
def t36382 : Card gx false := ⟨Group420.side36382,Group420.side36382_sound⟩
def t36383 : Card gx false := ⟨Group420.side36383,Group420.side36383_sound⟩
def t36384 : Card gx false := ⟨Group420.side36384,Group420.side36384_sound⟩
def t36385 : Card gx false := ⟨Group420.side36385,Group420.side36385_sound⟩
def t35586 : Card gy true := ⟨Group414.side35586,Group414.side35586_sound⟩
def t35587 : Card gy true := ⟨Group414.side35587,Group414.side35587_sound⟩
def t36386 : Card gx false := ⟨Group420.side36386,Group420.side36386_sound⟩
def t36387 : Card gx false := ⟨Group420.side36387,Group420.side36387_sound⟩
def t35588 : Card gy true := ⟨Group414.side35588,Group414.side35588_sound⟩
def t35589 : Card gy true := ⟨Group414.side35589,Group414.side35589_sound⟩
def t36388 : Card gx false := ⟨Group420.side36388,Group420.side36388_sound⟩
def t36389 : Card gx false := ⟨Group420.side36389,Group420.side36389_sound⟩
def t36390 : Card gx false := ⟨Group420.side36390,Group420.side36390_sound⟩
def t36391 : Card gx false := ⟨Group420.side36391,Group420.side36391_sound⟩
def t35605 : Card gy true := ⟨Group414.side35605,Group414.side35605_sound⟩
def t36392 : Card gx false := ⟨Group420.side36392,Group420.side36392_sound⟩
def t36393 : Card gx false := ⟨Group420.side36393,Group420.side36393_sound⟩
def t35590 : Card gy true := ⟨Group414.side35590,Group414.side35590_sound⟩
def t35591 : Card gy true := ⟨Group414.side35591,Group414.side35591_sound⟩
def t35592 : Card gy true := ⟨Group414.side35592,Group414.side35592_sound⟩
def t35593 : Card gy true := ⟨Group414.side35593,Group414.side35593_sound⟩
def t35594 : Card gy true := ⟨Group414.side35594,Group414.side35594_sound⟩
def t36394 : Card gx false := ⟨Group420.side36394,Group420.side36394_sound⟩
def t36395 : Card gx false := ⟨Group420.side36395,Group420.side36395_sound⟩
def t35066 : Card gy true := ⟨Group410.side35066,Group410.side35066_sound⟩
def t35608 : Card gy true := ⟨Group414.side35608,Group414.side35608_sound⟩
def t35606 : Card gy true := ⟨Group414.side35606,Group414.side35606_sound⟩
def t35709 : Card gy true := ⟨Group415.side35709,Group415.side35709_sound⟩
def t35607 : Card gy true := ⟨Group414.side35607,Group414.side35607_sound⟩
def t35612 : Card gy true := ⟨Group414.side35612,Group414.side35612_sound⟩
def t35609 : Card gy true := ⟨Group414.side35609,Group414.side35609_sound⟩
def t36396 : Card gy true := ⟨Group420.side36396,Group420.side36396_sound⟩
def t35613 : Card gy true := ⟨Group414.side35613,Group414.side35613_sound⟩
def t35614 : Card gy true := ⟨Group414.side35614,Group414.side35614_sound⟩
def t35131 : Card gy true := ⟨Group411.side35131,Group411.side35131_sound⟩
def t35132 : Card gy true := ⟨Group411.side35132,Group411.side35132_sound⟩
def t35615 : Card gy true := ⟨Group414.side35615,Group414.side35615_sound⟩
def t35616 : Card gy true := ⟨Group414.side35616,Group414.side35616_sound⟩
def t35617 : Card gy true := ⟨Group414.side35617,Group414.side35617_sound⟩
def t35142 : Card gy true := ⟨Group411.side35142,Group411.side35142_sound⟩
def t36397 : Card gy true := ⟨Group420.side36397,Group420.side36397_sound⟩
def t36398 : Card gy true := ⟨Group420.side36398,Group420.side36398_sound⟩
def t35618 : Card gy true := ⟨Group414.side35618,Group414.side35618_sound⟩
def t35619 : Card gy true := ⟨Group414.side35619,Group414.side35619_sound⟩
def t35620 : Card gy true := ⟨Group414.side35620,Group414.side35620_sound⟩
def t35621 : Card gy true := ⟨Group414.side35621,Group414.side35621_sound⟩
def t35622 : Card gy true := ⟨Group414.side35622,Group414.side35622_sound⟩
def t35623 : Card gy true := ⟨Group414.side35623,Group414.side35623_sound⟩
def t35624 : Card gy true := ⟨Group414.side35624,Group414.side35624_sound⟩
def t35625 : Card gy true := ⟨Group414.side35625,Group414.side35625_sound⟩
def t35626 : Card gy true := ⟨Group414.side35626,Group414.side35626_sound⟩
def t36399 : Card gx false := ⟨Group420.side36399,Group420.side36399_sound⟩
def t36400 : Card gx false := ⟨Group420.side36400,Group420.side36400_sound⟩
def t36401 : Card gx false := ⟨Group420.side36401,Group420.side36401_sound⟩
def t36402 : Card gx false := ⟨Group420.side36402,Group420.side36402_sound⟩
def t36403 : Card gx false := ⟨Group420.side36403,Group420.side36403_sound⟩
def t36404 : Card gx false := ⟨Group420.side36404,Group420.side36404_sound⟩
def t36405 : Card gx false := ⟨Group420.side36405,Group420.side36405_sound⟩
def t36406 : Card gy true := ⟨Group420.side36406,Group420.side36406_sound⟩
def t36407 : Card gy true := ⟨Group420.side36407,Group420.side36407_sound⟩
def t36408 : Card gx false := ⟨Group420.side36408,Group420.side36408_sound⟩
def t36409 : Card gx false := ⟨Group420.side36409,Group420.side36409_sound⟩
def t36410 : Card gx false := ⟨Group420.side36410,Group420.side36410_sound⟩
def t36411 : Card gx false := ⟨Group420.side36411,Group420.side36411_sound⟩
def t36412 : Card gx false := ⟨Group420.side36412,Group420.side36412_sound⟩
def t36413 : Card gx false := ⟨Group420.side36413,Group420.side36413_sound⟩
def t36414 : Card gx false := ⟨Group420.side36414,Group420.side36414_sound⟩
def t36415 : Card gx false := ⟨Group420.side36415,Group420.side36415_sound⟩
def t36416 : Card gx false := ⟨Group420.side36416,Group420.side36416_sound⟩
def t35687 : Card gy true := ⟨Group415.side35687,Group415.side35687_sound⟩
def t36417 : Card gx false := ⟨Group420.side36417,Group420.side36417_sound⟩
def t36418 : Card gx false := ⟨Group420.side36418,Group420.side36418_sound⟩
def t36419 : Card gx false := ⟨Group420.side36419,Group420.side36419_sound⟩
def t36420 : Card gx false := ⟨Group420.side36420,Group420.side36420_sound⟩
def t36421 : Card gx false := ⟨Group420.side36421,Group420.side36421_sound⟩
def t36422 : Card gx false := ⟨Group420.side36422,Group420.side36422_sound⟩
def t36423 : Card gx false := ⟨Group420.side36423,Group420.side36423_sound⟩
def t36424 : Card gx false := ⟨Group420.side36424,Group420.side36424_sound⟩
def t36425 : Card gx false := ⟨Group420.side36425,Group420.side36425_sound⟩
def t36426 : Card gx false := ⟨Group420.side36426,Group420.side36426_sound⟩
def t36427 : Card gx false := ⟨Group420.side36427,Group420.side36427_sound⟩
def t36428 : Card gx false := ⟨Group420.side36428,Group420.side36428_sound⟩
def t36429 : Card gx false := ⟨Group420.side36429,Group420.side36429_sound⟩
def t36430 : Card gx false := ⟨Group420.side36430,Group420.side36430_sound⟩
def t36431 : Card gx false := ⟨Group420.side36431,Group420.side36431_sound⟩
def t36432 : Card gx false := ⟨Group420.side36432,Group420.side36432_sound⟩
def t36433 : Card gx false := ⟨Group420.side36433,Group420.side36433_sound⟩
def t35543 : Card gy true := ⟨Group414.side35543,Group414.side35543_sound⟩
def t34897 : Card gy true := ⟨Group408.side34897,Group408.side34897_sound⟩
def t34898 : Card gy true := ⟨Group408.side34898,Group408.side34898_sound⟩
def t35556 : Card gy true := ⟨Group414.side35556,Group414.side35556_sound⟩
def t35604 : Card gy true := ⟨Group414.side35604,Group414.side35604_sound⟩
def t35711 : Card gy true := ⟨Group415.side35711,Group415.side35711_sound⟩
def t36434 : Card gx false := ⟨Group420.side36434,Group420.side36434_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t36041 t34683)
(.left false 375000000000000000000000000
(.stop 63 t36042 t34683)
(.right false 125000000000000000000000000
(.stop 47 t36043 t34692)
(.stop 63 t36043 t34694))))
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t36041 t34684)
(.left false 125000000000000000000000000
(.stop 47 t36044 t34686)
(.stop 63 t36045 t34686)))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t36042 t34684)
(.left true 255000000000000000000000000
(.stop 63 t36047 t34684)
(.right true 255000000000000000000000000
(.stop 63 t36046 t34699)
(.stop 63 t36046 t34698))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36042 t34689)
(.stop 95 t36042 t34688))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36047 t34689)
(.stop 63 t36046 t34689))
(.left true 255000000000000000000000000
(.stop 63 t36047 t34688)
(.stop 95 t36046 t34688)))))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t36044 t34700)
(.right true 255000000000000000000000000
(.stop 47 t36045 t34702)
(.stop 63 t36045 t34701)))
(.left false 125000000000000000000000000
(.stop 95 t36044 t35191)
(.right true 255000000000000000000000000
(.stop 63 t36045 t34704)
(.stop 95 t36045 t34703))))
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36042 t34702)
(.left true 255000000000000000000000000
(.stop 63 t36049 t34701)
(.stop 95 t36048 t34701)))
(.right true 255000000000000000000000000
(.stop 95 t36042 t34704)
(.left true 255000000000000000000000000
(.stop 95 t36049 t34703)
(.stop 95 t36048 t34703))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36047 t34702)
(.stop 95 t36046 t34702))
(.left true 255000000000000000000000000
(.stop 63 t36047 t34704)
(.stop 95 t36046 t34704)))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36047 t34701)
(.stop 95 t36046 t34701))
(.left true 255000000000000000000000000
(.stop 95 t36047 t34703)
(.left false 437500000000000000000000000
(.stop 95 t36050 t34703)
(.stop 95 t36051 t34703)))))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t36044 t34718)
(.stop 63 t36044 t34717))
(.right true 255000000000000000000000000
(.stop 63 t36045 t34718)
(.stop 95 t36045 t34717)))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t36044 t34724)
(.stop 63 t36044 t34722))
(.right true 255000000000000000000000000
(.stop 63 t36045 t34724)
(.left false 187500000000000000000000000
(.stop 63 t36052 t34722)
(.stop 95 t36053 t34722)))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t36042 t34730)
(.stop 63 t36042 t34729))
(.right true 148750000000000000000000000
(.stop 47 t36042 t34732)
(.stop 63 t36042 t34731)))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36049 t34717)
(.left false 312500000000000000000000000
(.stop 95 t36054 t34717)
(.stop 95 t36055 t34717)))
(.left true 255000000000000000000000000
(.stop 95 t36049 t34722)
(.left false 312500000000000000000000000
(.stop 95 t36054 t34722)
(.stop 95 t36055 t34722)))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36047 t34718)
(.stop 95 t36046 t34718))
(.left true 255000000000000000000000000
(.stop 63 t36047 t34724)
(.stop 127 t36046 t34724)))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36047 t34717)
(.stop 127 t36047 t34722))
(.right false 875000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36050 t34717)
(.stop 95 t36051 t34717))
(.left false 437500000000000000000000000
(.stop 95 t36050 t34722)
(.stop 95 t36051 t34722)))))))))
(.right false 500000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t36056 t34692)
(.left true 255000000000000000000000000
(.stop 63 t36058 t34694)
(.stop 95 t36057 t34694)))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t36060 t34692)
(.stop 63 t36059 t34692))
(.left true 255000000000000000000000000
(.stop 63 t36060 t34694)
(.right false 187500000000000000000000000
(.stop 63 t36059 t34742)
(.stop 95 t36059 t34743)))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36058 t34684)
(.right true 255000000000000000000000000
(.stop 63 t36057 t34699)
(.stop 95 t36057 t34698)))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36060 t34699)
(.stop 63 t36060 t34698))
(.right true 255000000000000000000000000
(.stop 127 t36059 t34699)
(.right false 312500000000000000000000000
(.stop 95 t36059 t34744)
(.stop 95 t36059 t34745)))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36058 t34689)
(.stop 95 t36058 t34688))
(.right true 255000000000000000000000000
(.stop 63 t36060 t34689)
(.stop 95 t36060 t34688)))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t36057 t34689)
(.right false 437500000000000000000000000
(.stop 95 t36057 t34748)
(.stop 95 t36057 t34749)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36059 t34753)
(.stop 95 t36059 t34752))
(.right false 437500000000000000000000000
(.stop 95 t36059 t34748)
(.stop 95 t36059 t34749)))))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t36062 t34692)
(.stop 95 t36061 t34692))
(.left true 255000000000000000000000000
(.stop 63 t36062 t34694)
(.right false 187500000000000000000000000
(.stop 95 t36061 t34742)
(.right true 255000000000000000000000000
(.stop 95 t36061 t34757)
(.stop 95 t36061 t34756)))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36064 t34692)
(.right false 62500000000000000000000000
(.stop 63 t36063 t34759)
(.stop 95 t36063 t34760)))
(.left true 255000000000000000000000000
(.stop 63 t36064 t34694)
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36065 t34742)
(.stop 95 t36066 t34742))
(.right true 255000000000000000000000000
(.stop 95 t36063 t34757)
(.stop 95 t36063 t34756))))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36062 t34699)
(.stop 95 t36062 t34698))
(.left true 148750000000000000000000000
(.stop 47 t36068 t34684)
(.stop 95 t36067 t34684)))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36061 t34747)
(.stop 95 t36061 t34746))
(.right false 312500000000000000000000000
(.stop 95 t36061 t34744)
(.stop 95 t36061 t34745)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36063 t34747)
(.right false 312500000000000000000000000
(.stop 95 t36063 t34764)
(.stop 95 t36063 t34765)))
(.right false 312500000000000000000000000
(.stop 127 t36063 t34744)
(.stop 127 t36063 t34745)))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36062 t34689)
(.stop 95 t36062 t34688))
(.right true 255000000000000000000000000
(.stop 95 t36064 t34689)
(.stop 127 t36064 t34688)))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36061 t34753)
(.stop 95 t36061 t34752))
(.right true 148750000000000000000000000
(.stop 95 t36063 t34753)
(.stop 95 t36063 t34752)))
(.left false 875000000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36061 t34748)
(.stop 127 t36061 t34749))
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t36070 t34748)
(.stop 95 t36069 t34748))
(.left true 318750000000000000000000000
(.stop 95 t36070 t34749)
(.stop 95 t36069 t34749)))))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36058 t34702)
(.stop 95 t36057 t34702))
(.left true 255000000000000000000000000
(.stop 63 t36058 t34704)
(.right true 148750000000000000000000000
(.stop 63 t36057 t34781)
(.stop 95 t36057 t34780))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t36060 t34702)
(.stop 95 t36060 t34704))
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36059 t34779)
(.stop 95 t36059 t34778))
(.right true 148750000000000000000000000
(.stop 63 t36059 t34781)
(.stop 95 t36059 t34780)))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t36058 t34701)
(.stop 95 t36060 t34701))
(.left false 625000000000000000000000000
(.stop 95 t36058 t34703)
(.stop 127 t36060 t34703)))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36057 t34776)
(.stop 127 t36057 t34775))
(.right true 318750000000000000000000000
(.stop 95 t36059 t34776)
(.left true 318750000000000000000000000
(.stop 95 t36072 t34775)
(.stop 127 t36071 t34775))))
(.left false 625000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36057 t34714)
(.stop 127 t36057 t34713))
(.right true 318750000000000000000000000
(.stop 95 t36059 t34714)
(.left true 318750000000000000000000000
(.stop 95 t36072 t34713)
(.stop 127 t36071 t34713)))))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t36058 t34718)
(.stop 95 t36058 t34724))
(.right false 875000000000000000000000000
(.stop 95 t36060 t34718)
(.stop 95 t36060 t34724)))
(.left false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36057 t34786)
(.right false 875000000000000000000000000
(.stop 95 t36057 t34729)
(.stop 95 t36057 t34731)))
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t36059 t34730)
(.stop 63 t36059 t34732))
(.right false 875000000000000000000000000
(.stop 95 t36059 t34729)
(.stop 95 t36059 t34731)))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t36058 t34717)
(.left true 148750000000000000000000000
(.stop 63 t36076 t34717)
(.stop 95 t36075 t34717)))
(.left true 148750000000000000000000000
(.stop 95 t36078 t34722)
(.left false 625000000000000000000000000
(.stop 95 t36077 t34722)
(.stop 95 t36075 t34722))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36057 t34734)
(.left true 318750000000000000000000000
(.stop 95 t36074 t34733)
(.stop 127 t36073 t34733)))
(.right true 318750000000000000000000000
(.stop 95 t36057 t34736)
(.left true 318750000000000000000000000
(.stop 95 t36074 t34735)
(.stop 127 t36073 t34735))))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36059 t34734)
(.left true 318750000000000000000000000
(.stop 95 t36072 t34733)
(.stop 127 t36071 t34733)))
(.right true 318750000000000000000000000
(.stop 127 t36059 t34736)
(.left true 318750000000000000000000000
(.stop 95 t36072 t34735)
(.stop 127 t36071 t34735))))))))
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t36062 t34702)
(.stop 95 t36064 t34702))
(.left false 875000000000000000000000000
(.stop 95 t36062 t34704)
(.stop 95 t36064 t34704)))
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t36061 t34779)
(.stop 95 t36061 t34781))
(.right false 625000000000000000000000000
(.stop 95 t36061 t34778)
(.stop 95 t36061 t34780)))
(.right true 148750000000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t36063 t34779)
(.stop 95 t36063 t34781))
(.right false 625000000000000000000000000
(.stop 95 t36063 t34778)
(.stop 95 t36063 t34780)))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36082 t34701)
(.stop 95 t36081 t34701))
(.left true 148750000000000000000000000
(.stop 63 t36068 t34701)
(.stop 95 t36067 t34701)))
(.left true 148750000000000000000000000
(.stop 95 t36083 t34703)
(.left false 875000000000000000000000000
(.stop 95 t36081 t34703)
(.stop 95 t36067 t34703))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36061 t34776)
(.left true 318750000000000000000000000
(.stop 95 t36080 t34775)
(.stop 127 t36079 t34775)))
(.right true 318750000000000000000000000
(.stop 127 t36063 t34776)
(.left true 318750000000000000000000000
(.stop 95 t36070 t34775)
(.stop 127 t36069 t34775))))
(.left false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36061 t34714)
(.left true 318750000000000000000000000
(.stop 95 t36080 t34713)
(.stop 127 t36079 t34713)))
(.right true 318750000000000000000000000
(.stop 127 t36063 t34714)
(.left true 318750000000000000000000000
(.stop 95 t36070 t34713)
(.stop 127 t36069 t34713)))))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36062 t34718)
(.stop 95 t36062 t34724))
(.right false 875000000000000000000000000
(.stop 95 t36064 t34718)
(.stop 95 t36064 t34724)))
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36061 t34730)
(.stop 95 t36061 t34732))
(.right false 875000000000000000000000000
(.stop 95 t36061 t34729)
(.stop 95 t36061 t34731)))
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36063 t34730)
(.right true 79687500000000000000000000
(.stop 95 t36063 t35454)
(.stop 95 t36063 t35453)))
(.right false 875000000000000000000000000
(.stop 95 t36063 t34729)
(.stop 95 t36063 t34731)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36083 t34717)
(.stop 95 t36083 t34722))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t36081 t34717)
(.stop 95 t36067 t34717))
(.left false 875000000000000000000000000
(.stop 95 t36081 t34722)
(.stop 95 t36067 t34722))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36061 t34734)
(.left true 318750000000000000000000000
(.stop 95 t36080 t34733)
(.stop 95 t36079 t34733)))
(.right true 318750000000000000000000000
(.stop 127 t36061 t34736)
(.left true 318750000000000000000000000
(.stop 95 t36080 t34735)
(.stop 95 t36079 t34735))))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36063 t34734)
(.left true 318750000000000000000000000
(.stop 95 t36070 t34733)
(.stop 95 t36069 t34733)))
(.right true 318750000000000000000000000
(.stop 127 t36063 t34736)
(.left true 318750000000000000000000000
(.stop 95 t36070 t34735)
(.stop 95 t36069 t34735)))))))))))

theorem tree11_ok : Route.test 92 359 61533157171732 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.right false 500000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t36041 t34788)
(.stop 63 t36041 t34789))
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t36042 t34788)
(.right true 412812500000000000000000000
(.stop 63 t36043 t34790)
(.stop 47 t36043 t34791)))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t36042 t34792)
(.stop 47 t36042 t34793))
(.right true 412812500000000000000000000
(.stop 63 t36043 t34792)
(.right true 503828125000000000000000000
(.stop 63 t36043 t34794)
(.stop 47 t36043 t34795))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t36041 t34796)
(.right false 125000000000000000000000000
(.stop 47 t36084 t34798)
(.right true 795078125000000000000000000
(.stop 47 t36084 t34831)
(.stop 31 t36084 t34832))))
(.left false 250000000000000000000000000
(.stop 31 t36041 t34800)
(.stop 47 t36084 t34800))))
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36041 t34801)
(.stop 63 t36041 t34802))
(.right true 412812500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36044 t34804)
(.stop 63 t36045 t34804))
(.left false 125000000000000000000000000
(.stop 47 t36044 t34865)
(.stop 95 t36045 t34865))))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36042 t34801)
(.right false 312500000000000000000000000
(.stop 47 t36042 t34849)
(.stop 63 t36042 t34811)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36047 t34801)
(.stop 95 t36046 t34801))
(.right false 312500000000000000000000000
(.stop 95 t36043 t34849)
(.right true 503828125000000000000000000
(.stop 63 t36043 t34850)
(.stop 63 t36043 t34851)))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36049 t34804)
(.stop 95 t36048 t34804))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36049 t34805)
(.stop 63 t36048 t34805))
(.stop 95 t36042 t34806)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36047 t34804)
(.stop 95 t36046 t34804))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t36047 t34805)
(.stop 63 t36047 t34806))
(.right true 503828125000000000000000000
(.stop 95 t36046 t34805)
(.stop 95 t36046 t34806)))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t36041 t34816)
(.right true 795078125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t36042 t34819)
(.stop 47 t36043 t34819))
(.stop 47 t36084 t34820)))
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36041 t34817)
(.stop 47 t36041 t34818))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36042 t34817)
(.stop 47 t36042 t34818))
(.right true 795078125000000000000000000
(.stop 63 t36043 t34817)
(.stop 47 t36043 t34818)))))
(.right false 375000000000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t36041 t34822)
(.stop 31 t36084 t34822))
(.left false 250000000000000000000000000
(.stop 47 t36041 t34823)
(.stop 47 t36084 t34823))))))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36056 t34790)
(.right true 503828125000000000000000000
(.stop 63 t36056 t34824)
(.stop 47 t36056 t34825)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t36060 t34790)
(.stop 63 t36059 t34790))
(.left true 255000000000000000000000000
(.stop 47 t36060 t34791)
(.right true 503828125000000000000000000
(.stop 63 t36059 t34824)
(.stop 47 t36059 t34825)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t36058 t34792)
(.stop 63 t36057 t34792))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t36058 t34794)
(.stop 63 t36057 t34794))
(.stop 63 t36056 t34795)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36060 t34792)
(.right false 187500000000000000000000000
(.stop 63 t36059 t34826)
(.stop 95 t36059 t34827)))
(.left true 255000000000000000000000000
(.stop 63 t36060 t34793)
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t36059 t34828)
(.stop 63 t36059 t34829))
(.stop 63 t36059 t34795))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t36056 t34798)
(.stop 47 t36085 t34798))
(.left false 625000000000000000000000000
(.stop 63 t36056 t34799)
(.right true 795078125000000000000000000
(.stop 47 t36085 t34831)
(.stop 47 t36085 t34832))))
(.right false 125000000000000000000000000
(.stop 31 t36086 t34834)
(.stop 31 t36086 t34835))))
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36062 t34790)
(.stop 95 t36061 t34790))
(.left true 255000000000000000000000000
(.stop 63 t36062 t34791)
(.right true 503828125000000000000000000
(.stop 63 t36061 t34824)
(.stop 63 t36061 t34825))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36064 t34790)
(.right false 62500000000000000000000000
(.stop 95 t36063 t34836)
(.stop 95 t36063 t34837)))
(.left true 255000000000000000000000000
(.stop 63 t36064 t34791)
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t36063 t34838)
(.stop 95 t36063 t34839))
(.stop 95 t36063 t34825)))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36062 t34792)
(.right false 187500000000000000000000000
(.stop 95 t36061 t34826)
(.stop 95 t36061 t34827)))
(.left true 255000000000000000000000000
(.stop 95 t36062 t34793)
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t36061 t34828)
(.stop 95 t36061 t34829))
(.right false 187500000000000000000000000
(.stop 63 t36061 t34840)
(.stop 63 t36061 t34841)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36064 t34792)
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36065 t34826)
(.stop 95 t36066 t34826))
(.left false 937500000000000000000000000
(.stop 95 t36065 t34827)
(.stop 95 t36066 t34827))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t36064 t34794)
(.stop 63 t36064 t34795))
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t36065 t34828)
(.stop 63 t36066 t34828))
(.stop 63 t36063 t34840))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36065 t34829)
(.stop 95 t36066 t34829))
(.stop 95 t36063 t34841)))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36087 t34843)
(.stop 47 t36087 t34844))
(.right true 795078125000000000000000000
(.stop 63 t36088 t34843)
(.stop 47 t36088 t34844)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t36087 t34831)
(.stop 47 t36087 t34832))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t36064 t34831)
(.stop 63 t36063 t34831))
(.stop 47 t36088 t34832))))
(.right false 125000000000000000000000000
(.stop 47 t36089 t34834)
(.stop 63 t36089 t34835)))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36058 t34801)
(.right false 312500000000000000000000000
(.stop 63 t36057 t34847)
(.stop 95 t36057 t34848)))
(.right false 312500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36058 t34849)
(.stop 95 t36057 t34849))
(.left true 255000000000000000000000000
(.stop 63 t36058 t34811)
(.right true 503828125000000000000000000
(.stop 63 t36057 t34850)
(.stop 63 t36057 t34851)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36060 t34801)
(.right false 312500000000000000000000000
(.stop 95 t36059 t34847)
(.stop 95 t36059 t34848)))
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t36060 t34849)
(.stop 63 t36060 t34811))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36059 t34809)
(.stop 63 t36059 t34810))
(.right true 503828125000000000000000000
(.stop 95 t36059 t34850)
(.stop 63 t36059 t34851))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t36058 t34804)
(.left true 148750000000000000000000000
(.stop 63 t36076 t34804)
(.stop 95 t36075 t34804)))
(.left false 625000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36058 t34805)
(.stop 95 t36058 t34806))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36076 t34805)
(.stop 95 t36075 t34805))
(.right false 437500000000000000000000000
(.stop 63 t36060 t34852)
(.stop 63 t36060 t34853)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36057 t34812)
(.stop 95 t36057 t34813))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36057 t34814)
(.stop 95 t36057 t34815))
(.right false 437500000000000000000000000
(.stop 63 t36057 t34852)
(.stop 95 t36057 t34853))))
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t36059 t34812)
(.stop 127 t36059 t34813))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36059 t34814)
(.stop 95 t36059 t34815))
(.right false 437500000000000000000000000
(.stop 95 t36059 t34852)
(.stop 95 t36059 t34853)))))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t36082 t34801)
(.stop 63 t36081 t34801))
(.left true 148750000000000000000000000
(.stop 47 t36068 t34801)
(.stop 95 t36067 t34801)))
(.left false 875000000000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t36062 t34849)
(.stop 95 t36062 t34811))
(.right false 312500000000000000000000000
(.stop 95 t36064 t34849)
(.right true 503828125000000000000000000
(.stop 63 t36064 t34850)
(.stop 63 t36064 t34851)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 312500000000000000000000000
(.stop 127 t36061 t34847)
(.left false 812500000000000000000000000
(.stop 95 t36090 t34848)
(.stop 95 t36091 t34848)))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36065 t34847)
(.stop 127 t36066 t34847))
(.left false 937500000000000000000000000
(.stop 127 t36065 t34848)
(.left true 318750000000000000000000000
(.stop 95 t36093 t34848)
(.stop 127 t36092 t34848)))))
(.left false 875000000000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36061 t34809)
(.stop 95 t36061 t34810))
(.right true 503828125000000000000000000
(.stop 127 t36061 t34850)
(.stop 95 t36061 t34851)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36065 t34809)
(.stop 95 t36066 t34809))
(.left false 937500000000000000000000000
(.stop 63 t36065 t34810)
(.stop 95 t36066 t34810)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36065 t34850)
(.stop 127 t36066 t34850))
(.left false 937500000000000000000000000
(.stop 95 t36065 t34851)
(.stop 95 t36066 t34851)))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36082 t34804)
(.stop 95 t36081 t34804))
(.left true 148750000000000000000000000
(.stop 63 t36068 t34804)
(.stop 95 t36067 t34804)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36082 t34805)
(.stop 95 t36081 t34805))
(.right false 437500000000000000000000000
(.stop 63 t36062 t34852)
(.stop 95 t36062 t34853)))
(.left true 148750000000000000000000000
(.stop 63 t36068 t34865)
(.right true 503828125000000000000000000
(.stop 95 t36067 t34805)
(.stop 95 t36067 t34806)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t36080 t34812)
(.stop 127 t36079 t34812))
(.left true 318750000000000000000000000
(.stop 95 t36080 t34813)
(.stop 127 t36079 t34813)))
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t36070 t34812)
(.left false 937500000000000000000000000
(.stop 127 t36094 t34812)
(.stop 127 t36092 t34812)))
(.left true 318750000000000000000000000
(.stop 127 t36070 t34813)
(.stop 159 t36069 t34813))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t36090 t34814)
(.stop 95 t36091 t34814))
(.left false 812500000000000000000000000
(.stop 95 t36090 t34815)
(.stop 127 t36091 t34815)))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t36090 t34852)
(.stop 95 t36091 t34852))
(.right true 562988281250000000000000000
(.stop 95 t36061 t34861)
(.stop 95 t36061 t34862))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t36065 t34814)
(.left true 318750000000000000000000000
(.stop 95 t36093 t34814)
(.stop 127 t36092 t34814)))
(.left true 318750000000000000000000000
(.stop 127 t36070 t34815)
(.left false 937500000000000000000000000
(.stop 127 t36094 t34815)
(.stop 127 t36092 t34815))))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36065 t34852)
(.stop 127 t36066 t34852))
(.left false 937500000000000000000000000
(.stop 127 t36065 t34853)
(.right true 562988281250000000000000000
(.stop 95 t36066 t34861)
(.stop 95 t36066 t34862))))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t36056 t34819)
(.stop 47 t36056 t34820))
(.right true 795078125000000000000000000
(.right false 312500000000000000000000000
(.stop 47 t36085 t34866)
(.stop 63 t36085 t34867))
(.stop 47 t36085 t34820)))
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t36056 t34868)
(.stop 63 t36056 t34869))
(.left true 255000000000000000000000000
(.stop 63 t36060 t34817)
(.right false 437500000000000000000000000
(.stop 63 t36059 t34868)
(.stop 63 t36059 t34869))))
(.left false 625000000000000000000000000
(.stop 47 t36056 t34818)
(.stop 47 t36085 t34818))))
(.right false 375000000000000000000000000
(.stop 47 t36086 t34822)
(.right true 1231953125000000000000000000
(.stop 47 t36086 t34872)
(.stop 31 t36086 t34873))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t36087 t34866)
(.left true 255000000000000000000000000
(.stop 47 t36062 t34867)
(.stop 63 t36061 t34867)))
(.stop 47 t36087 t34820))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36064 t34819)
(.right false 312500000000000000000000000
(.stop 63 t36063 t34866)
(.stop 63 t36063 t34867)))
(.stop 47 t36088 t34820)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36062 t34817)
(.right false 437500000000000000000000000
(.stop 63 t36061 t34868)
(.stop 63 t36061 t34869)))
(.stop 63 t36087 t34818))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t36064 t34868)
(.stop 63 t36064 t34869))
(.right false 437500000000000000000000000
(.stop 95 t36063 t34868)
(.stop 95 t36063 t34869)))
(.right false 437500000000000000000000000
(.stop 47 t36088 t36095)
(.stop 47 t36088 t36096)))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t36087 t34822)
(.stop 47 t36088 t34822))
(.right true 1231953125000000000000000000
(.stop 47 t36089 t34872)
(.stop 31 t36089 t34873))))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t36097 t34874)
(.stop 23 t36097 t34875))
(.right true 2160312500000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t36097 t35692)
(.stop 31 t36097 t35693))
(.stop 23 t36097 t34877)))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t36086 t34874)
(.stop 23 t36086 t34875))
(.right true 2160312500000000000000000000
(.stop 31 t36089 t34874)
(.stop 23 t36089 t34875)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t36086 t35692)
(.stop 23 t36086 t35693))
(.right false 375000000000000000000000000
(.stop 23 t36089 t35692)
(.stop 31 t36089 t35693)))
(.left false 750000000000000000000000000
(.stop 23 t36086 t34877)
(.stop 23 t36089 t34877)))))
(.right false 250000000000000000000000000
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t36097 t34878)
(.stop 15 t36097 t34879))
(.right true 3907812500000000000000000000
(.stop 23 t36098 t34878)
(.stop 23 t36098 t34879)))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t36097 t34881)
(.stop 15 t36097 t34882))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t36086 t34881)
(.stop 23 t36089 t34881))
(.left false 750000000000000000000000000
(.stop 15 t36086 t34882)
(.stop 15 t36089 t34882)))))))
(.right true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36044 t34883)
(.stop 63 t36044 t34884))
(.right true 412812500000000000000000000
(.stop 95 t36045 t34883)
(.right true 503828125000000000000000000
(.stop 95 t36045 t34894)
(.stop 95 t36045 t34887))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36044 t34888)
(.right true 503828125000000000000000000
(.stop 63 t36044 t34889)
(.stop 95 t36044 t34899)))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t36052 t34888)
(.stop 95 t36053 t34888))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t36052 t34889)
(.stop 127 t36053 t34889))
(.right false 687500000000000000000000000
(.stop 63 t36045 t34890)
(.stop 95 t36045 t34891))))))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36049 t34883)
(.stop 95 t36048 t34883))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36049 t34894)
(.stop 95 t36048 t34894))
(.left true 255000000000000000000000000
(.stop 95 t36049 t34887)
(.stop 127 t36048 t34887))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36047 t34883)
(.left false 437500000000000000000000000
(.stop 95 t36050 t34883)
(.stop 95 t36051 t34883)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t36047 t34894)
(.right false 562500000000000000000000000
(.stop 63 t36047 t34895)
(.stop 63 t36047 t34896)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t36046 t34885)
(.stop 95 t36046 t34886))
(.right false 562500000000000000000000000
(.stop 95 t36046 t34895)
(.stop 95 t36046 t34896))))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36049 t34888)
(.left false 312500000000000000000000000
(.stop 95 t36054 t34888)
(.stop 95 t36055 t34888)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36100 t34889)
(.stop 95 t36099 t34889))
(.right false 687500000000000000000000000
(.stop 63 t36049 t34890)
(.stop 95 t36049 t34891)))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36054 t34889)
(.stop 95 t36055 t34889))
(.right false 687500000000000000000000000
(.stop 95 t36048 t34890)
(.stop 95 t36048 t34891)))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36102 t34888)
(.stop 95 t36101 t34888))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36102 t34889)
(.stop 95 t36101 t34889))
(.right false 687500000000000000000000000
(.stop 95 t36047 t34890)
(.stop 127 t36047 t34891))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36050 t34888)
(.stop 95 t36051 t34888))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36050 t34889)
(.stop 127 t36051 t34889))
(.right false 687500000000000000000000000
(.stop 95 t36046 t34890)
(.stop 127 t36046 t34891))))))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36044 t34900)
(.stop 63 t36045 t34900))
(.stop 47 t36041 t34901))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 562500000000000000000000000
(.stop 47 t36042 t34906)
(.stop 63 t36042 t34907))
(.stop 47 t36042 t34901))
(.right true 795078125000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t36043 t34906)
(.stop 127 t36043 t34907))
(.stop 63 t36043 t34901))))
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 687500000000000000000000000
(.stop 47 t36044 t34903)
(.stop 63 t36044 t34904))
(.right false 687500000000000000000000000
(.stop 63 t36045 t34903)
(.stop 95 t36045 t34904)))
(.left false 125000000000000000000000000
(.stop 63 t36044 t34905)
(.stop 63 t36045 t34905)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t36042 t34903)
(.left true 255000000000000000000000000
(.stop 95 t36049 t34904)
(.stop 95 t36048 t34904)))
(.right false 687500000000000000000000000
(.stop 47 t36042 t34908)
(.stop 63 t36042 t34909)))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t36047 t34903)
(.stop 95 t36047 t34904))
(.right false 687500000000000000000000000
(.stop 95 t36046 t34903)
(.stop 95 t36046 t34904)))
(.right false 687500000000000000000000000
(.stop 47 t36043 t34908)
(.stop 63 t36043 t34909))))))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t36041 t34910)
(.right true 1231953125000000000000000000
(.stop 47 t36084 t34911)
(.stop 31 t36084 t34912)))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36041 t34913)
(.stop 31 t36041 t34914))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t36042 t34913)
(.stop 47 t36043 t34913))
(.stop 31 t36084 t34914))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36103 t34883)
(.stop 95 t36077 t34883))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36103 t34894)
(.stop 95 t36077 t34894))
(.right false 562500000000000000000000000
(.stop 63 t36058 t34895)
(.stop 95 t36058 t34896))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36076 t34883)
(.stop 95 t36075 t34883))
(.left true 148750000000000000000000000
(.stop 95 t36076 t34884)
(.right true 503828125000000000000000000
(.stop 95 t36075 t34894)
(.stop 95 t36075 t34887)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t36057 t34916)
(.stop 127 t36057 t34918))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t36057 t34885)
(.stop 95 t36057 t34886))
(.right false 562500000000000000000000000
(.stop 95 t36057 t34895)
(.stop 95 t36057 t34896))))
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t36059 t34916)
(.stop 127 t36059 t34918))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t36059 t34885)
(.left true 318750000000000000000000000
(.stop 95 t36072 t34886)
(.stop 127 t36071 t34886)))
(.right false 562500000000000000000000000
(.stop 127 t36059 t34895)
(.stop 127 t36059 t34896))))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36103 t34888)
(.stop 95 t36077 t34888))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36103 t34889)
(.stop 95 t36103 t34899))
(.right true 503828125000000000000000000
(.stop 95 t36077 t34889)
(.stop 127 t36077 t34899))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36076 t34888)
(.stop 95 t36075 t34888))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36076 t34889)
(.stop 95 t36076 t34899))
(.right true 503828125000000000000000000
(.stop 95 t36075 t34889)
(.stop 127 t36075 t34899)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36074 t34888)
(.stop 159 t36073 t34888))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t36057 t34892)
(.stop 159 t36057 t34893))
(.right false 687500000000000000000000000
(.stop 95 t36057 t34890)
(.stop 127 t36057 t34891))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36072 t34888)
(.stop 159 t36071 t34888))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 255 t36072 t34889)
(.right false 687500000000000000000000000
(.stop 127 t36071 t34892)
(.stop 127 t36071 t34893)))
(.right false 687500000000000000000000000
(.stop 127 t36059 t34890)
(.left true 318750000000000000000000000
(.stop 95 t36072 t34891)
(.stop 127 t36071 t34891))))))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36082 t34883)
(.stop 95 t36081 t34883))
(.left true 148750000000000000000000000
(.stop 95 t36082 t34884)
(.right true 503828125000000000000000000
(.stop 95 t36081 t34894)
(.stop 95 t36081 t34887))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36068 t34883)
(.stop 95 t36067 t34883))
(.left true 148750000000000000000000000
(.stop 95 t36068 t34884)
(.right true 503828125000000000000000000
(.stop 95 t36067 t34894)
(.stop 95 t36067 t34887)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 319 t36080 t34883)
(.right false 562500000000000000000000000
(.stop 127 t36079 t34916)
(.stop 127 t36079 t34918)))
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t36070 t34916)
(.stop 95 t36070 t34918))
(.right false 562500000000000000000000000
(.stop 127 t36069 t34916)
(.stop 127 t36069 t34918))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t36080 t34885)
(.stop 127 t36079 t34885))
(.left true 318750000000000000000000000
(.stop 95 t36080 t34886)
(.stop 127 t36079 t34886)))
(.right false 562500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t36061 t34919)
(.stop 95 t36061 t34920))
(.left true 318750000000000000000000000
(.stop 95 t36080 t34896)
(.stop 127 t36079 t34896))))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36070 t34885)
(.stop 255 t36069 t34885))
(.left true 318750000000000000000000000
(.stop 127 t36070 t34886)
(.stop 159 t36069 t34886)))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t36065 t34895)
(.right true 562988281250000000000000000
(.stop 95 t36066 t34919)
(.stop 95 t36066 t34920)))
(.left true 318750000000000000000000000
(.stop 127 t36070 t34896)
(.stop 159 t36069 t34896)))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t36082 t34888)
(.stop 63 t36068 t34888))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36082 t34889)
(.stop 95 t36082 t34899))
(.right true 503828125000000000000000000
(.stop 95 t36068 t34889)
(.stop 95 t36068 t34899))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36081 t34888)
(.right true 503828125000000000000000000
(.stop 95 t36081 t34889)
(.stop 127 t36081 t34899)))
(.right true 412812500000000000000000000
(.stop 95 t36067 t34888)
(.right true 503828125000000000000000000
(.stop 95 t36067 t34889)
(.stop 127 t36067 t34899)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36080 t34888)
(.stop 159 t36079 t34888))
(.left true 318750000000000000000000000
(.stop 127 t36070 t34888)
(.stop 159 t36069 t34888)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t36080 t34892)
(.stop 95 t36080 t34893))
(.right false 687500000000000000000000000
(.stop 127 t36079 t34892)
(.stop 127 t36079 t34893)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t36080 t34890)
(.stop 127 t36079 t34890))
(.left true 318750000000000000000000000
(.stop 95 t36080 t34891)
(.stop 127 t36079 t34891))))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t36070 t34892)
(.stop 127 t36070 t34893))
(.right false 687500000000000000000000000
(.stop 127 t36069 t34892)
(.stop 127 t36069 t34893)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t36070 t34890)
(.stop 127 t36069 t34890))
(.left true 318750000000000000000000000
(.stop 95 t36070 t34891)
(.stop 127 t36069 t34891)))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t36058 t34906)
(.stop 63 t36058 t34907))
(.right false 562500000000000000000000000
(.stop 63 t36057 t34906)
(.stop 95 t36057 t34907)))
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t36060 t34906)
(.stop 63 t36060 t34907))
(.right false 562500000000000000000000000
(.stop 63 t36059 t34906)
(.stop 95 t36059 t34907))))
(.left false 625000000000000000000000000
(.stop 63 t36056 t34901)
(.right false 562500000000000000000000000
(.stop 47 t36085 t36104)
(.stop 63 t36085 t36105))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t36058 t34903)
(.stop 127 t36058 t34904))
(.right false 687500000000000000000000000
(.stop 95 t36057 t34903)
(.stop 95 t36057 t34904)))
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 47 t36058 t34908)
(.stop 63 t36058 t34909))
(.stop 95 t36057 t34905)))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t36060 t34903)
(.left true 148750000000000000000000000
(.stop 63 t36076 t34904)
(.stop 95 t36075 t34904)))
(.right false 687500000000000000000000000
(.stop 95 t36059 t34903)
(.stop 127 t36059 t34904)))
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 47 t36060 t34908)
(.stop 63 t36060 t34909))
(.stop 95 t36059 t34905)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36086 t34911)
(.stop 31 t36086 t34912))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t36056 t34913)
(.stop 63 t36085 t34913))
(.stop 47 t36086 t34914))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t36062 t34906)
(.stop 95 t36062 t34907))
(.right false 562500000000000000000000000
(.stop 95 t36061 t34906)
(.stop 95 t36061 t34907)))
(.left true 255000000000000000000000000
(.stop 63 t36062 t34901)
(.stop 63 t36061 t34901)))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36068 t34900)
(.stop 95 t36067 t34900))
(.right false 562500000000000000000000000
(.stop 127 t36063 t34906)
(.right true 708613281250000000000000000
(.stop 95 t36063 t34925)
(.stop 63 t36063 t34926))))
(.left true 255000000000000000000000000
(.stop 63 t36064 t34901)
(.stop 63 t36063 t34901))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36082 t34902)
(.right false 687500000000000000000000000
(.stop 63 t36081 t34903)
(.stop 95 t36081 t34904)))
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t36068 t34903)
(.stop 63 t36068 t34904))
(.right false 687500000000000000000000000
(.stop 63 t36067 t34903)
(.stop 95 t36067 t34904))))
(.left false 875000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t36062 t34908)
(.stop 63 t36062 t34909))
(.right false 687500000000000000000000000
(.stop 63 t36064 t34908)
(.stop 95 t36064 t34909))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t36061 t34903)
(.stop 127 t36061 t34904))
(.right false 687500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36063 t34929)
(.stop 63 t36063 t34930))
(.right true 708613281250000000000000000
(.stop 95 t36063 t34927)
(.stop 95 t36063 t34928))))
(.left false 875000000000000000000000000
(.stop 95 t36061 t34905)
(.right false 687500000000000000000000000
(.stop 63 t36063 t34908)
(.stop 63 t36063 t34909))))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t36087 t34911)
(.stop 47 t36088 t34911))
(.stop 31 t36089 t34912))
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.right false 687500000000000000000000000
(.stop 47 t36087 t36106)
(.stop 47 t36087 t36107))
(.left true 255000000000000000000000000
(.stop 63 t36064 t34913)
(.stop 47 t36063 t34913)))
(.left false 875000000000000000000000000
(.stop 47 t36087 t34914)
(.stop 47 t36088 t34914))))))))
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36044 t34999)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36044 t34933)
(.stop 95 t36044 t34934))
(.right false 812500000000000000000000000
(.stop 63 t36044 t34935)
(.left false 62500000000000000000000000
(.stop 95 t36108 t34936)
(.stop 95 t36109 t34936)))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t36052 t34999)
(.stop 95 t36053 t34999))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36052 t34933)
(.stop 95 t36052 t34934))
(.right false 812500000000000000000000000
(.stop 95 t36053 t34933)
(.stop 95 t36053 t34934)))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t36052 t34935)
(.stop 95 t36053 t34935))
(.left false 187500000000000000000000000
(.stop 127 t36052 t34936)
(.left true 255000000000000000000000000
(.stop 95 t36111 t34936)
(.stop 95 t36110 t34936)))))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36044 t35006)
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36044 t34943)
(.left false 62500000000000000000000000
(.stop 95 t36108 t35002)
(.stop 95 t36109 t35002)))
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.stop 63 t36108 t34952)
(.stop 95 t36108 t34953))
(.right true 562988281250000000000000000
(.stop 95 t36109 t34952)
(.stop 95 t36109 t34953)))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36108 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36108 t34964)
(.left false 31250000000000000000000000
(.stop 95 t36112 t34994)
(.stop 95 t36113 t34994))))
(.right true 562988281250000000000000000
(.stop 95 t36109 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36109 t34964)
(.left true 255000000000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t36115 t34965)
(.stop 95 t36115 t34966))
(.stop 127 t36114 t34994))))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t36052 t35006)
(.left true 255000000000000000000000000
(.stop 95 t36111 t35006)
(.stop 95 t36110 t35006)))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36052 t34943)
(.stop 95 t36052 t35002))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36111 t34943)
(.stop 95 t36110 t34943))
(.left true 255000000000000000000000000
(.stop 95 t36111 t35002)
(.stop 95 t36110 t35002))))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36052 t34952)
(.left true 255000000000000000000000000
(.stop 95 t36117 t34953)
(.stop 95 t36116 t34953)))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36111 t34952)
(.stop 127 t36111 t34953))
(.right true 562988281250000000000000000
(.stop 95 t36110 t34952)
(.stop 95 t36110 t34953))))
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36117 t35005)
(.stop 95 t36116 t35005))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36117 t34964)
(.left true 148750000000000000000000000
(.stop 95 t36119 t34994)
(.stop 95 t36118 t34994)))
(.right false 968750000000000000000000000
(.stop 95 t36116 t34964)
(.stop 127 t36116 t34994))))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t36111 t35005)
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36121 t34964)
(.stop 95 t36121 t34994))
(.right false 968750000000000000000000000
(.stop 95 t36120 t34964)
(.stop 95 t36120 t34994))))
(.right true 562988281250000000000000000
(.stop 95 t36110 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36110 t34964)
(.stop 95 t36110 t34994))))))))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36100 t34999)
(.stop 95 t36099 t34999))
(.left false 312500000000000000000000000
(.stop 95 t36054 t34999)
(.stop 95 t36055 t34999)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36100 t35555)
(.right false 812500000000000000000000000
(.stop 95 t36099 t34933)
(.stop 95 t36099 t34934)))
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36100 t34935)
(.stop 95 t36099 t34935))
(.left true 148750000000000000000000000
(.stop 95 t36100 t34936)
(.left false 312500000000000000000000000
(.stop 95 t36122 t34936)
(.stop 95 t36123 t34936)))))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.stop 159 t36054 t35555)
(.stop 191 t36055 t35555))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36054 t34935)
(.stop 95 t36054 t34936))
(.right false 812500000000000000000000000
(.stop 95 t36055 t34935)
(.stop 95 t36055 t34936))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36100 t35006)
(.stop 95 t36099 t35006))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36100 t34943)
(.stop 95 t36100 t35002))
(.right false 937500000000000000000000000
(.stop 95 t36099 t34943)
(.stop 159 t36099 t35002)))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36100 t34952)
(.left false 312500000000000000000000000
(.stop 95 t36124 t34953)
(.stop 95 t36125 t34953)))
(.left false 312500000000000000000000000
(.stop 127 t36122 t35019)
(.stop 127 t36123 t35019)))
(.left true 148750000000000000000000000
(.right true 562988281250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36124 t35005)
(.stop 95 t36125 t35005))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36124 t34964)
(.left true 79687500000000000000000000
(.stop 95 t36127 t34994)
(.stop 95 t36126 t34994)))
(.right false 968750000000000000000000000
(.stop 95 t36125 t34964)
(.left true 79687500000000000000000000
(.stop 95 t36129 t34994)
(.stop 95 t36128 t34994)))))
(.left false 312500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36122 t35005)
(.stop 127 t36122 t35020))
(.right true 562988281250000000000000000
(.stop 95 t36123 t35005)
(.stop 127 t36123 t35020)))))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36054 t35006)
(.stop 95 t36055 t35006))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36054 t34943)
(.stop 95 t36054 t35002))
(.right false 937500000000000000000000000
(.stop 159 t36054 t35019)
(.right true 562988281250000000000000000
(.stop 95 t36054 t35005)
(.stop 127 t36054 t35020))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36055 t34943)
(.stop 95 t36055 t35002))
(.right false 937500000000000000000000000
(.stop 127 t36055 t35019)
(.right true 562988281250000000000000000
(.stop 95 t36055 t35005)
(.stop 127 t36055 t35020))))))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36102 t34999)
(.stop 95 t36101 t34999))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36102 t35555)
(.right false 812500000000000000000000000
(.stop 95 t36102 t34935)
(.stop 95 t36102 t34936)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36101 t34933)
(.stop 95 t36101 t34934))
(.right false 812500000000000000000000000
(.stop 95 t36101 t34935)
(.stop 159 t36101 t34936)))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36050 t34999)
(.stop 127 t36051 t34999))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t36050 t35555)
(.stop 159 t36051 t35555))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36050 t34935)
(.stop 95 t36051 t34935))
(.left false 437500000000000000000000000
(.stop 95 t36050 t34936)
(.stop 127 t36051 t34936))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36102 t35006)
(.stop 95 t36101 t35006))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36102 t34943)
(.stop 95 t36102 t35002))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36102 t34952)
(.left true 79687500000000000000000000
(.stop 95 t36133 t34953)
(.stop 95 t36132 t34953)))
(.right true 562988281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36133 t35005)
(.stop 95 t36132 t35005))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36133 t34964)
(.left false 437500000000000000000000000
(.stop 95 t36136 t34994)
(.stop 95 t36137 t34994)))
(.left false 437500000000000000000000000
(.stop 95 t36134 t35020)
(.stop 95 t36135 t35020))))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36101 t34943)
(.stop 95 t36101 t35002))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36130 t35019)
(.stop 95 t36131 t35019))
(.left false 437500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36130 t35005)
(.stop 95 t36130 t35020))
(.right true 562988281250000000000000000
(.stop 95 t36131 t35005)
(.stop 95 t36131 t35020)))))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36050 t35006)
(.stop 127 t36051 t35006))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36050 t34943)
(.stop 95 t36050 t35002))
(.right false 937500000000000000000000000
(.stop 95 t36051 t34943)
(.stop 95 t36051 t35002)))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36050 t35019)
(.stop 127 t36051 t35019))
(.left false 437500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36050 t35005)
(.stop 127 t36050 t35020))
(.stop 255 t36051 t35021)))))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36044 t35030)
(.right true 708613281250000000000000000
(.stop 95 t36044 t35031)
(.stop 63 t36044 t35032)))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t36052 t35030)
(.stop 95 t36053 t35030))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36052 t35031)
(.stop 63 t36052 t35032))
(.right true 708613281250000000000000000
(.stop 95 t36053 t35031)
(.stop 95 t36053 t35032)))))
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36044 t35033)
(.stop 95 t36044 t35034))
(.right false 812500000000000000000000000
(.stop 63 t36045 t35033)
(.right true 890644531250000000000000000
(.stop 95 t36045 t36138)
(.stop 63 t36045 t36139)))))
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t36108 t35035)
(.stop 95 t36109 t35035))
(.left false 62500000000000000000000000
(.stop 95 t36108 t35038)
(.right false 906250000000000000000000000
(.stop 63 t36109 t36140)
(.stop 95 t36109 t36141))))
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36108 t35039)
(.right true 668793945312500000000000000
(.left false 31250000000000000000000000
(.stop 95 t36112 t35040)
(.stop 95 t36113 t35040))
(.left false 31250000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36112 t36142)
(.stop 95 t36112 t36143))
(.right false 984375000000000000000000000
(.stop 95 t36113 t36142)
(.stop 95 t36113 t36143)))))
(.right false 968750000000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36109 t35044)
(.stop 95 t36109 t35045))
(.right true 668793945312500000000000000
(.left true 255000000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t36146 t35040)
(.stop 95 t36147 t35040))
(.left false 93750000000000000000000000
(.stop 95 t36144 t35040)
(.stop 95 t36145 t35040)))
(.left true 255000000000000000000000000
(.left false 93750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36146 t36142)
(.stop 95 t36146 t36143))
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36149 t36142)
(.stop 95 t36149 t36143))
(.stop 95 t36148 t35043)))
(.left false 93750000000000000000000000
(.stop 95 t36144 t35043)
(.stop 95 t36145 t35043))))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36108 t35047)
(.right true 750708007812500000000000000
(.left false 31250000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36112 t36150)
(.stop 95 t36112 t36151))
(.right false 984375000000000000000000000
(.stop 95 t36113 t36150)
(.stop 95 t36113 t36151)))
(.left false 31250000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36112 t36152)
(.stop 95 t36112 t36153))
(.right false 984375000000000000000000000
(.stop 95 t36113 t36152)
(.stop 95 t36113 t36153)))))
(.right false 968750000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36109 t36154)
(.stop 95 t36109 t36155))
(.right true 750708007812500000000000000
(.left true 255000000000000000000000000
(.left false 93750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36146 t36150)
(.stop 95 t36146 t36151))
(.right false 984375000000000000000000000
(.stop 95 t36147 t36150)
(.left true 148750000000000000000000000
(.stop 95 t36149 t36151)
(.stop 95 t36148 t36151))))
(.left false 93750000000000000000000000
(.stop 95 t36144 t35048)
(.stop 95 t36145 t35048)))
(.left false 93750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36156 t36152)
(.left true 255000000000000000000000000
(.stop 95 t36146 t36153)
(.stop 95 t36144 t36153)))
(.left true 255000000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36147 t36152)
(.left true 148750000000000000000000000
(.stop 95 t36149 t36153)
(.stop 95 t36148 t36153)))
(.stop 95 t36145 t35049))))))))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.stop 127 t36117 t35035)
(.stop 95 t36116 t35035))
(.right false 906250000000000000000000000
(.stop 63 t36052 t36140)
(.stop 95 t36052 t36141)))
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36121 t35035)
(.stop 95 t36120 t35035))
(.stop 95 t36110 t35035))
(.left true 255000000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t36111 t36140)
(.stop 95 t36111 t36141))
(.stop 95 t36110 t35038))))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36119 t35039)
(.stop 95 t36118 t35039))
(.left true 148750000000000000000000000
(.right true 668793945312500000000000000
(.stop 127 t36119 t35040)
(.right false 984375000000000000000000000
(.stop 95 t36119 t36142)
(.left true 79687500000000000000000000
(.stop 95 t36162 t36143)
(.stop 95 t36161 t36143))))
(.right true 668793945312500000000000000
(.stop 95 t36118 t35040)
(.left false 156250000000000000000000000
(.stop 95 t36159 t35043)
(.stop 95 t36160 t35043)))))
(.right false 968750000000000000000000000
(.stop 95 t36116 t35039)
(.left false 156250000000000000000000000
(.stop 95 t36157 t35051)
(.stop 95 t36158 t35051))))
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36117 t36154)
(.stop 95 t36117 t36155))
(.stop 95 t36116 t35047))
(.left true 255000000000000000000000000
(.right true 750708007812500000000000000
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36119 t36150)
(.left true 79687500000000000000000000
(.stop 95 t36162 t36151)
(.stop 95 t36161 t36151)))
(.left false 156250000000000000000000000
(.stop 95 t36159 t35048)
(.stop 95 t36160 t35048)))
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36119 t36152)
(.left true 79687500000000000000000000
(.stop 95 t36162 t36153)
(.stop 95 t36161 t36153)))
(.stop 95 t36118 t35049)))
(.right true 750708007812500000000000000
(.stop 127 t36116 t35048)
(.stop 95 t36116 t35049)))))
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36121 t35039)
(.right true 668793945312500000000000000
(.left true 79687500000000000000000000
(.stop 95 t36164 t35040)
(.stop 95 t36163 t35040))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36164 t36142)
(.stop 95 t36164 t36143))
(.stop 95 t36163 t35043))))
(.right false 968750000000000000000000000
(.stop 95 t36120 t35039)
(.right true 668793945312500000000000000
(.stop 95 t36120 t35040)
(.stop 95 t36120 t35043))))
(.right false 968750000000000000000000000
(.stop 95 t36110 t35039)
(.stop 127 t36110 t35051)))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36121 t35047)
(.stop 95 t36120 t35047))
(.left true 148750000000000000000000000
(.right true 750708007812500000000000000
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36164 t36150)
(.stop 95 t36164 t36151))
(.stop 95 t36163 t35048))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36164 t36152)
(.stop 95 t36164 t36153))
(.stop 95 t36163 t35049)))
(.right true 750708007812500000000000000
(.stop 95 t36120 t35048)
(.stop 95 t36120 t35049))))
(.right false 968750000000000000000000000
(.stop 95 t36110 t35047)
(.stop 127 t36110 t35050)))))))
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t36108 t35052)
(.stop 95 t36109 t35052))
(.stop 63 t36044 t35053))
(.right true 890644531250000000000000000
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36108 t35056)
(.right true 841723632812500000000000000
(.left false 31250000000000000000000000
(.stop 95 t36112 t36165)
(.stop 95 t36113 t36165))
(.stop 95 t36108 t36166)))
(.right false 968750000000000000000000000
(.stop 95 t36109 t35056)
(.right true 841723632812500000000000000
(.left false 93750000000000000000000000
(.stop 95 t36156 t36165)
(.left true 255000000000000000000000000
(.stop 95 t36147 t36165)
(.stop 95 t36145 t36165)))
(.stop 95 t36109 t36166))))
(.right false 968750000000000000000000000
(.stop 63 t36044 t36167)
(.left false 62500000000000000000000000
(.stop 63 t36108 t36168)
(.stop 95 t36109 t36168)))))
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t36052 t35052)
(.left true 255000000000000000000000000
(.stop 95 t36111 t35052)
(.stop 63 t36110 t35052)))
(.stop 127 t36045 t35053))
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36117 t35056)
(.stop 95 t36116 t35056))
(.left true 255000000000000000000000000
(.right true 841723632812500000000000000
(.left true 148750000000000000000000000
(.stop 95 t36119 t36165)
(.stop 95 t36118 t36165))
(.stop 95 t36117 t36166))
(.stop 95 t36116 t35057)))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36121 t35056)
(.stop 95 t36120 t35056))
(.left true 148750000000000000000000000
(.right true 841723632812500000000000000
(.right false 984375000000000000000000000
(.stop 95 t36121 t36169)
(.stop 95 t36121 t36170))
(.stop 95 t36121 t36166))
(.stop 95 t36120 t35057)))
(.right false 968750000000000000000000000
(.stop 63 t36110 t35056)
(.stop 95 t36110 t35057))))
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t36052 t36167)
(.stop 95 t36052 t36168))
(.right false 968750000000000000000000000
(.stop 95 t36053 t36167)
(.left true 255000000000000000000000000
(.stop 95 t36111 t36168)
(.stop 63 t36110 t36168)))))))))
(.right false 875000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36049 t35108)
(.stop 63 t36049 t35109))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36100 t35031)
(.stop 63 t36100 t35032))
(.right true 708613281250000000000000000
(.stop 95 t36099 t35031)
(.stop 95 t36099 t35032))))
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36054 t35030)
(.stop 95 t36055 t35030))
(.left false 312500000000000000000000000
(.stop 95 t36054 t35058)
(.stop 95 t36055 t35058))))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t36049 t35033)
(.stop 63 t36048 t35033))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t36049 t36138)
(.stop 63 t36049 t36139))
(.right true 890644531250000000000000000
(.stop 63 t36048 t36138)
(.stop 63 t36048 t36139)))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36102 t35030)
(.stop 95 t36101 t35030))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36102 t35031)
(.stop 95 t36102 t35032))
(.right true 708613281250000000000000000
(.stop 95 t36101 t35031)
(.stop 95 t36101 t35032))))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36050 t35030)
(.stop 95 t36051 t35030))
(.left false 437500000000000000000000000
(.stop 95 t36050 t35058)
(.stop 95 t36051 t35058))))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36047 t35033)
(.stop 63 t36046 t35033))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.stop 127 t36047 t36138)
(.stop 63 t36047 t36139))
(.stop 95 t36046 t35034)))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36124 t35035)
(.stop 95 t36125 t35035))
(.right false 906250000000000000000000000
(.stop 95 t36100 t36140)
(.stop 127 t36100 t36141)))
(.right true 708613281250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36122 t35035)
(.stop 95 t36123 t35035))
(.left false 312500000000000000000000000
(.stop 95 t36122 t35038)
(.stop 95 t36123 t35038))))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.left false 312500000000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36124 t35044)
(.stop 95 t36124 t35045))
(.left true 79687500000000000000000000
(.stop 95 t36129 t35039)
(.stop 95 t36128 t35039)))
(.left false 312500000000000000000000000
(.right true 668793945312500000000000000
(.left true 79687500000000000000000000
(.stop 95 t36127 t35040)
(.stop 95 t36126 t35040))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36127 t36142)
(.stop 127 t36127 t36143))
(.stop 95 t36126 t35043)))
(.left true 79687500000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36129 t35040)
(.right false 984375000000000000000000000
(.stop 95 t36129 t36142)
(.left true 41171875000000000000000000
(.stop 95 t36172 t36143)
(.stop 95 t36171 t36143))))
(.stop 95 t36128 t35051))))
(.right false 968750000000000000000000000
(.left false 312500000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36124 t36154)
(.stop 95 t36124 t36155))
(.right true 750708007812500000000000000
(.stop 95 t36125 t36154)
(.stop 95 t36125 t36155)))
(.left false 312500000000000000000000000
(.right true 750708007812500000000000000
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36127 t36150)
(.stop 127 t36127 t36151))
(.stop 95 t36126 t35048))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36127 t36152)
(.stop 127 t36127 t36153))
(.stop 95 t36126 t35049)))
(.right true 750708007812500000000000000
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36129 t36150)
(.left true 41171875000000000000000000
(.stop 95 t36172 t36151)
(.stop 95 t36171 t36151)))
(.stop 95 t36128 t35048))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36129 t36152)
(.right true 772608642578125000000000000
(.stop 95 t36129 t36173)
(.stop 95 t36129 t36174)))
(.stop 95 t36128 t35049))))))
(.right true 708613281250000000000000000
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36122 t35039)
(.stop 127 t36122 t35051))
(.right false 968750000000000000000000000
(.stop 95 t36123 t35039)
(.stop 95 t36123 t35051)))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36122 t35047)
(.stop 127 t36122 t35050))
(.right false 968750000000000000000000000
(.stop 95 t36123 t35047)
(.stop 95 t36123 t35050))))))
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36054 t35035)
(.stop 95 t36054 t35038))
(.right true 708613281250000000000000000
(.stop 95 t36055 t35035)
(.stop 95 t36055 t35038)))
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36054 t35039)
(.stop 95 t36054 t35051))
(.right false 968750000000000000000000000
(.stop 95 t36054 t35047)
(.stop 95 t36054 t35050)))
(.right true 708613281250000000000000000
(.stop 127 t36055 t35060)
(.stop 127 t36055 t35059)))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.right false 906250000000000000000000000
(.stop 63 t36100 t36175)
(.stop 95 t36100 t36176))
(.stop 95 t36099 t35052))
(.stop 95 t36049 t35053))
(.right true 890644531250000000000000000
(.stop 359 t36048 t35052)
(.stop 63 t36048 t35053)))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36124 t35056)
(.stop 95 t36125 t35056))
(.left false 312500000000000000000000000
(.right true 841723632812500000000000000
(.left true 79687500000000000000000000
(.stop 95 t36127 t36165)
(.stop 95 t36126 t36165))
(.stop 95 t36124 t36166))
(.right true 841723632812500000000000000
(.left true 79687500000000000000000000
(.stop 95 t36129 t36165)
(.stop 95 t36128 t36165))
(.stop 95 t36125 t36166))))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36122 t35056)
(.stop 95 t36122 t35057))
(.stop 95 t36123 t35054)))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t36100 t36167)
(.stop 95 t36100 t36168))
(.stop 95 t36099 t35055)))
(.right true 890644531250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36054 t35054)
(.stop 95 t36055 t35054))
(.stop 95 t36048 t35055)))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36133 t35035)
(.stop 95 t36132 t35035))
(.right false 906250000000000000000000000
(.stop 95 t36102 t36140)
(.left true 79687500000000000000000000
(.stop 95 t36133 t36141)
(.stop 95 t36132 t36141))))
(.right true 708613281250000000000000000
(.stop 159 t36101 t35035)
(.stop 127 t36101 t35038)))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36133 t35044)
(.stop 95 t36133 t35045))
(.right true 668793945312500000000000000
(.left false 437500000000000000000000000
(.stop 95 t36136 t35040)
(.stop 95 t36137 t35040))
(.left false 437500000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36136 t36142)
(.left true 41171875000000000000000000
(.stop 95 t36178 t36143)
(.stop 95 t36177 t36143)))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36180 t36142)
(.stop 95 t36180 t36143))
(.stop 95 t36179 t35043)))))
(.right false 968750000000000000000000000
(.stop 95 t36132 t35039)
(.left false 437500000000000000000000000
(.stop 95 t36134 t35051)
(.stop 95 t36135 t35051))))
(.right false 968750000000000000000000000
(.left true 79687500000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36133 t36154)
(.stop 95 t36133 t36155))
(.stop 95 t36132 t35047))
(.left true 79687500000000000000000000
(.right true 750708007812500000000000000
(.left false 437500000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36136 t36150)
(.left true 41171875000000000000000000
(.stop 95 t36178 t36151)
(.stop 95 t36177 t36151)))
(.right false 984375000000000000000000000
(.stop 95 t36137 t36150)
(.left true 41171875000000000000000000
(.stop 95 t36180 t36151)
(.stop 95 t36179 t36151))))
(.left false 437500000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36136 t36152)
(.left true 41171875000000000000000000
(.stop 95 t36178 t36153)
(.stop 95 t36177 t36153)))
(.right false 984375000000000000000000000
(.stop 95 t36137 t36152)
(.left true 41171875000000000000000000
(.stop 95 t36180 t36153)
(.stop 95 t36179 t36153)))))
(.left false 437500000000000000000000000
(.stop 95 t36134 t35050)
(.stop 95 t36135 t35050)))))
(.right true 708613281250000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36130 t35060)
(.stop 95 t36131 t35060))
(.left false 437500000000000000000000000
(.stop 127 t36130 t35059)
(.stop 95 t36131 t35059)))))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36050 t35035)
(.stop 95 t36050 t35038))
(.stop 127 t36051 t35110))
(.left false 437500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36050 t35060)
(.stop 95 t36050 t35059))
(.right true 708613281250000000000000000
(.stop 95 t36051 t35060)
(.stop 95 t36051 t35059)))))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.right false 906250000000000000000000000
(.stop 63 t36102 t36175)
(.stop 95 t36102 t36176))
(.stop 95 t36101 t35052))
(.left true 148750000000000000000000000
(.stop 63 t36102 t35053)
(.stop 63 t36101 t35053)))
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36133 t35056)
(.stop 95 t36132 t35056))
(.left true 79687500000000000000000000
(.right true 841723632812500000000000000
(.left false 437500000000000000000000000
(.stop 95 t36136 t36165)
(.stop 95 t36137 t36165))
(.stop 95 t36133 t36166))
(.stop 95 t36132 t35057)))
(.left false 437500000000000000000000000
(.stop 95 t36130 t35054)
(.stop 95 t36131 t35054)))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36102 t36167)
(.right true 941840820312500000000000000
(.stop 95 t36102 t36181)
(.stop 63 t36102 t36182)))
(.stop 95 t36101 t35055))))
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t36046 t35052)
(.stop 63 t36046 t35053))
(.right true 890644531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36050 t35054)
(.stop 95 t36051 t35054))
(.stop 95 t36046 t35055))))))))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t36041 t35118)
(.stop 63 t36041 t35119))
(.stop 47 t36041 t35063))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t36042 t35118)
(.stop 63 t36042 t35119))
(.right false 812500000000000000000000000
(.stop 47 t36043 t35118)
(.stop 95 t36043 t35119)))
(.right false 812500000000000000000000000
(.stop 31 t36084 t36183)
(.stop 47 t36084 t36184))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t36044 t35064)
(.stop 95 t36045 t35064))
(.left false 125000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t36044 t35067)
(.stop 47 t36044 t35068))
(.right true 1109082031250000000000000000
(.stop 95 t36045 t35067)
(.stop 47 t36045 t35068))))
(.right false 937500000000000000000000000
(.stop 47 t36041 t35069)
(.stop 47 t36041 t35070)))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 937500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t36042 t36185)
(.stop 47 t36042 t36186))
(.right true 1109082031250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t36049 t35067)
(.stop 63 t36048 t35067))
(.stop 63 t36042 t35068)))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t36047 t36185)
(.stop 47 t36047 t36186))
(.stop 63 t36046 t35064))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36102 t35067)
(.stop 63 t36101 t35067))
(.stop 63 t36047 t35068))
(.stop 63 t36046 t35065))))
(.right false 937500000000000000000000000
(.stop 63 t36084 t35069)
(.left false 375000000000000000000000000
(.stop 47 t36042 t35070)
(.stop 47 t36043 t35070))))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36103 t34999)
(.stop 95 t36077 t34999))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36103 t35555)
(.right false 812500000000000000000000000
(.stop 95 t36103 t34935)
(.stop 127 t36103 t34936)))
(.right true 503828125000000000000000000
(.stop 127 t36077 t35555)
(.right false 812500000000000000000000000
(.stop 95 t36077 t34935)
(.stop 127 t36077 t34936)))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36076 t34999)
(.stop 95 t36075 t34999))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t36076 t35555)
(.right false 812500000000000000000000000
(.stop 95 t36076 t34935)
(.left true 79687500000000000000000000
(.stop 95 t36188 t34936)
(.stop 95 t36187 t34936))))
(.right true 503828125000000000000000000
(.stop 127 t36075 t35555)
(.right false 812500000000000000000000000
(.stop 95 t36075 t34935)
(.stop 127 t36075 t34936))))))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t36103 t35006)
(.stop 95 t36076 t35006))
(.left false 625000000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36103 t34943)
(.stop 95 t36103 t35002))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36194 t34952)
(.stop 95 t36194 t34953))
(.stop 95 t36193 t35019))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36194 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36194 t34964)
(.left false 562500000000000000000000000
(.stop 95 t36195 t34994)
(.stop 95 t36196 t34994))))
(.right true 562988281250000000000000000
(.stop 95 t36193 t35005)
(.stop 95 t36193 t35020)))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36076 t34943)
(.stop 95 t36076 t35002))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36188 t34952)
(.stop 95 t36188 t34953))
(.stop 95 t36187 t35019))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36188 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36188 t34964)
(.left true 41171875000000000000000000
(.stop 95 t36198 t34994)
(.stop 95 t36197 t34994))))
(.right true 562988281250000000000000000
(.stop 95 t36187 t35005)
(.stop 95 t36187 t35020)))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36077 t35006)
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36077 t34943)
(.stop 95 t36077 t35002))
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t36189 t35019)
(.stop 95 t36190 t35019))
(.left false 562500000000000000000000000
(.stop 127 t36189 t35021)
(.stop 127 t36190 t35021)))))
(.right true 412812500000000000000000000
(.stop 95 t36075 t35006)
(.right true 503828125000000000000000000
(.stop 159 t36075 t35073)
(.right false 937500000000000000000000000
(.stop 127 t36075 t35019)
(.left true 207187500000000000000000000
(.stop 95 t36192 t35021)
(.stop 95 t36191 t35021))))))))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36074 t34999)
(.stop 159 t36073 t34999))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 255 t36074 t35555)
(.right false 812500000000000000000000000
(.stop 127 t36073 t34933)
(.stop 127 t36073 t34934)))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36074 t34935)
(.stop 127 t36073 t34935))
(.left true 318750000000000000000000000
(.stop 127 t36074 t34936)
(.stop 127 t36073 t34936)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36072 t34999)
(.stop 127 t36071 t34999))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 191 t36072 t35555)
(.right false 812500000000000000000000000
(.stop 127 t36071 t34933)
(.stop 127 t36071 t34934)))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t36072 t34935)
(.stop 127 t36072 t34936))
(.right false 812500000000000000000000000
(.stop 127 t36071 t34935)
(.stop 127 t36071 t34936))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36074 t35006)
(.stop 159 t36073 t35006))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t36074 t34943)
(.stop 127 t36074 t35002))
(.right false 937500000000000000000000000
(.stop 127 t36073 t34943)
(.stop 127 t36073 t35002)))
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t36074 t35019)
(.stop 127 t36073 t35019))
(.left true 318750000000000000000000000
(.stop 191 t36074 t35021)
(.stop 159 t36073 t35021)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36072 t35006)
(.stop 127 t36071 t35006))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t36072 t35073)
(.stop 159 t36071 t35073))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t36072 t35019)
(.stop 127 t36072 t35021))
(.right false 937500000000000000000000000
(.stop 127 t36071 t35019)
(.stop 127 t36071 t35021))))))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t36082 t34999)
(.stop 95 t36068 t34999))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36082 t34933)
(.stop 95 t36082 t34934))
(.right false 812500000000000000000000000
(.stop 95 t36082 t34935)
(.left true 79687500000000000000000000
(.stop 95 t36200 t34936)
(.stop 95 t36199 t34936))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36068 t34933)
(.stop 95 t36068 t34934))
(.right false 812500000000000000000000000
(.stop 95 t36068 t34935)
(.left true 79687500000000000000000000
(.stop 95 t36202 t34936)
(.stop 95 t36201 t34936))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36081 t34999)
(.right true 503828125000000000000000000
(.stop 127 t36081 t35555)
(.right false 812500000000000000000000000
(.stop 95 t36081 t34935)
(.stop 95 t36081 t34936))))
(.right true 412812500000000000000000000
(.stop 95 t36067 t34999)
(.right true 503828125000000000000000000
(.stop 127 t36067 t35555)
(.right false 812500000000000000000000000
(.stop 95 t36067 t34935)
(.stop 95 t36067 t34936))))))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t36082 t35006)
(.stop 95 t36068 t35006))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36082 t34943)
(.stop 127 t36082 t35002))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36200 t34952)
(.stop 95 t36200 t34953))
(.stop 95 t36199 t35019))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36200 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36200 t34964)
(.left true 41171875000000000000000000
(.stop 95 t36204 t34994)
(.stop 95 t36203 t34994))))
(.stop 95 t36199 t35021))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36068 t34943)
(.left true 79687500000000000000000000
(.stop 95 t36202 t35002)
(.stop 95 t36201 t35002)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36202 t34952)
(.stop 95 t36202 t34953))
(.stop 95 t36201 t35019))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36202 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36202 t34964)
(.left false 937500000000000000000000000
(.stop 127 t36205 t34994)
(.left true 41171875000000000000000000
(.stop 95 t36207 t34994)
(.stop 95 t36206 t34994)))))
(.stop 95 t36201 t35021))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36081 t35006)
(.right true 503828125000000000000000000
(.stop 127 t36081 t35073)
(.right false 937500000000000000000000000
(.stop 127 t36081 t35019)
(.stop 127 t36081 t35021))))
(.right true 412812500000000000000000000
(.stop 95 t36067 t35006)
(.right true 503828125000000000000000000
(.stop 127 t36067 t35073)
(.right false 937500000000000000000000000
(.stop 127 t36067 t35019)
(.stop 127 t36067 t35021)))))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36080 t34999)
(.stop 127 t36079 t34999))
(.left true 318750000000000000000000000
(.stop 127 t36070 t34999)
(.stop 127 t36069 t34999)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t36080 t35555)
(.right false 812500000000000000000000000
(.stop 127 t36079 t34933)
(.stop 127 t36079 t34934)))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t36080 t34935)
(.stop 127 t36080 t34936))
(.right false 812500000000000000000000000
(.stop 127 t36079 t34935)
(.stop 127 t36079 t34936))))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t36070 t35555)
(.right false 812500000000000000000000000
(.stop 127 t36069 t34933)
(.stop 127 t36069 t34934)))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t36070 t34935)
(.stop 127 t36070 t34936))
(.right false 812500000000000000000000000
(.stop 127 t36069 t34935)
(.stop 127 t36069 t34936))))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36080 t35006)
(.stop 127 t36079 t35006))
(.left true 318750000000000000000000000
(.stop 127 t36070 t35006)
(.stop 127 t36069 t35006)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t36080 t35073)
(.stop 127 t36079 t35073))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t36080 t35019)
(.stop 127 t36080 t35021))
(.right false 937500000000000000000000000
(.stop 127 t36079 t35019)
(.stop 127 t36079 t35021))))
(.left true 318750000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t36070 t35073)
(.right false 937500000000000000000000000
(.stop 127 t36070 t35019)
(.stop 127 t36070 t35021)))
(.right true 503828125000000000000000000
(.stop 127 t36069 t35073)
(.right false 937500000000000000000000000
(.stop 127 t36069 t35019)
(.stop 95 t36069 t35021)))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36103 t35030)
(.stop 95 t36077 t35030))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36103 t35031)
(.stop 95 t36103 t35032))
(.stop 127 t36077 t35058)))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36076 t35030)
(.right true 708613281250000000000000000
(.stop 95 t36076 t35031)
(.stop 95 t36076 t35032)))
(.right false 812500000000000000000000000
(.stop 95 t36075 t35030)
(.stop 127 t36075 t35058))))
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36058 t35033)
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t36103 t36138)
(.stop 63 t36103 t36139))
(.stop 95 t36077 t35034)))
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36076 t35033)
(.stop 63 t36075 t35033))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t36076 t36138)
(.stop 63 t36076 t36139))
(.stop 95 t36075 t35034)))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36057 t35108)
(.stop 95 t36057 t35109))
(.right true 708613281250000000000000000
(.stop 127 t36057 t35031)
(.stop 95 t36057 t35032)))
(.right false 812500000000000000000000000
(.stop 63 t36057 t35033)
(.stop 95 t36057 t35034)))
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36059 t35108)
(.stop 95 t36059 t35109))
(.right true 708613281250000000000000000
(.stop 127 t36059 t35031)
(.stop 95 t36059 t35032)))
(.right false 812500000000000000000000000
(.stop 95 t36059 t35033)
(.stop 95 t36059 t35034)))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36194 t35035)
(.stop 95 t36193 t35035))
(.left true 79687500000000000000000000
(.stop 127 t36194 t35038)
(.stop 95 t36193 t35038)))
(.right true 708613281250000000000000000
(.stop 95 t36077 t35035)
(.stop 95 t36077 t35038)))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36194 t35044)
(.stop 95 t36194 t35045))
(.right true 668793945312500000000000000
(.left false 562500000000000000000000000
(.stop 127 t36195 t35040)
(.left true 41171875000000000000000000
(.stop 95 t36209 t35040)
(.stop 95 t36208 t35040)))
(.left false 562500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36211 t36142)
(.stop 95 t36211 t36143))
(.stop 95 t36210 t35043))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36209 t36142)
(.stop 95 t36209 t36143))
(.stop 95 t36208 t35043)))))
(.right false 968750000000000000000000000
(.stop 95 t36193 t35039)
(.stop 95 t36193 t35051)))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36194 t36154)
(.stop 95 t36194 t36155))
(.right true 750708007812500000000000000
(.left false 562500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36211 t36150)
(.stop 95 t36211 t36151))
(.stop 95 t36210 t35048))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36209 t36150)
(.stop 95 t36209 t36151))
(.stop 95 t36208 t35048)))
(.left false 562500000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36195 t36152)
(.left true 41171875000000000000000000
(.stop 95 t36211 t36153)
(.stop 95 t36210 t36153)))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36209 t36152)
(.stop 95 t36209 t36153))
(.stop 95 t36208 t35049)))))
(.right false 968750000000000000000000000
(.stop 95 t36193 t35047)
(.stop 95 t36193 t35050))))
(.right true 708613281250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t36189 t35060)
(.stop 95 t36190 t35060))
(.left false 562500000000000000000000000
(.stop 95 t36189 t35059)
(.stop 95 t36190 t35059)))))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36188 t35035)
(.stop 95 t36187 t35035))
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.stop 63 t36188 t36140)
(.stop 95 t36188 t36141))
(.stop 95 t36187 t35038)))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36188 t35044)
(.stop 95 t36188 t35045))
(.right true 668793945312500000000000000
(.left false 687500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t36213 t35040)
(.stop 95 t36212 t35040))
(.left true 41171875000000000000000000
(.stop 95 t36215 t35040)
(.stop 95 t36214 t35040)))
(.left false 687500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36213 t36142)
(.stop 95 t36213 t36143))
(.stop 95 t36212 t35043))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36215 t36142)
(.stop 95 t36215 t36143))
(.stop 95 t36214 t35043)))))
(.stop 95 t36187 t35060))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36188 t36154)
(.stop 95 t36188 t36155))
(.right true 750708007812500000000000000
(.left false 687500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36213 t36150)
(.stop 95 t36213 t36151))
(.stop 95 t36212 t35048))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36215 t36150)
(.stop 95 t36215 t36151))
(.stop 95 t36214 t35048)))
(.left false 687500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36213 t36152)
(.stop 95 t36213 t36153))
(.stop 95 t36212 t35049))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36215 t36152)
(.stop 95 t36215 t36153))
(.stop 95 t36214 t35049)))))
(.stop 127 t36187 t35059))))
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36075 t35035)
(.stop 95 t36075 t35038))
(.right true 708613281250000000000000000
(.stop 127 t36075 t35060)
(.stop 127 t36075 t35059)))))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t36103 t36175)
(.stop 95 t36103 t36176))
(.stop 95 t36103 t35053))
(.right true 890644531250000000000000000
(.stop 95 t36077 t35052)
(.stop 63 t36077 t35053)))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.right false 968750000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36194 t35056)
(.stop 95 t36193 t35056))
(.left true 79687500000000000000000000
(.right true 841723632812500000000000000
(.left false 562500000000000000000000000
(.stop 95 t36195 t36165)
(.stop 127 t36196 t36165))
(.stop 95 t36194 t36166))
(.stop 95 t36193 t35057)))
(.right false 968750000000000000000000000
(.stop 95 t36103 t36167)
(.left true 79687500000000000000000000
(.stop 95 t36194 t36168)
(.stop 63 t36193 t36168))))
(.right true 890644531250000000000000000
(.stop 127 t36077 t35054)
(.stop 95 t36077 t35055))))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36188 t35052)
(.stop 95 t36187 t35052))
(.stop 95 t36076 t35053))
(.stop 127 t36075 t35061))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36188 t35056)
(.right true 841723632812500000000000000
(.left false 687500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t36213 t36165)
(.stop 95 t36212 t36165))
(.left true 41171875000000000000000000
(.stop 95 t36215 t36165)
(.stop 95 t36214 t36165)))
(.stop 95 t36188 t36166)))
(.stop 95 t36187 t35054))
(.right false 968750000000000000000000000
(.stop 95 t36076 t36167)
(.left true 79687500000000000000000000
(.stop 95 t36188 t36168)
(.stop 63 t36187 t36168))))
(.right true 890644531250000000000000000
(.stop 95 t36075 t35054)
(.stop 95 t36075 t35055))))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t36074 t35035)
(.stop 95 t36073 t35035))
(.stop 127 t36057 t35038))
(.right true 708613281250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36074 t35060)
(.stop 95 t36073 t35060))
(.left true 318750000000000000000000000
(.stop 95 t36074 t35059)
(.stop 95 t36073 t35059))))
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t36057 t35052)
(.stop 63 t36057 t35053))
(.right true 890644531250000000000000000
(.stop 95 t36057 t35054)
(.stop 95 t36057 t35055))))
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36072 t35110)
(.stop 127 t36071 t35110))
(.left true 318750000000000000000000000
(.stop 127 t36072 t35111)
(.stop 127 t36071 t35111)))
(.right false 937500000000000000000000000
(.stop 127 t36059 t35061)
(.right true 890644531250000000000000000
(.stop 95 t36059 t35054)
(.stop 63 t36059 t35055)))))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36056 t35118)
(.left true 255000000000000000000000000
(.stop 63 t36058 t35119)
(.stop 47 t36057 t35119)))
(.right false 812500000000000000000000000
(.stop 63 t36085 t35118)
(.left true 255000000000000000000000000
(.stop 63 t36060 t35119)
(.stop 47 t36059 t35119))))
(.left false 625000000000000000000000000
(.stop 47 t36056 t35063)
(.stop 47 t36085 t35063)))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t36058 t36185)
(.stop 47 t36058 t36186))
(.stop 63 t36057 t35064))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36103 t35067)
(.stop 63 t36077 t35067))
(.stop 63 t36058 t35068))
(.stop 63 t36057 t35065)))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t36060 t36185)
(.stop 47 t36060 t36186))
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36076 t35067)
(.stop 63 t36075 t35067))
(.stop 63 t36060 t35068)))
(.right false 937500000000000000000000000
(.stop 63 t36059 t35064)
(.stop 63 t36059 t35065))))
(.right false 937500000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t36056 t35069)
(.stop 47 t36085 t35069))
(.left false 625000000000000000000000000
(.stop 63 t36056 t35070)
(.stop 95 t36085 t35070))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36082 t35030)
(.right true 708613281250000000000000000
(.stop 95 t36082 t35031)
(.stop 95 t36082 t35032)))
(.right false 812500000000000000000000000
(.stop 95 t36081 t35030)
(.stop 95 t36081 t35058)))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36068 t35030)
(.right true 708613281250000000000000000
(.stop 95 t36068 t35031)
(.stop 95 t36068 t35032)))
(.right false 812500000000000000000000000
(.stop 95 t36067 t35030)
(.stop 95 t36067 t35058))))
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36082 t35033)
(.stop 63 t36081 t35033))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t36082 t36138)
(.stop 63 t36082 t36139))
(.stop 95 t36081 t35034)))
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t36068 t35033)
(.stop 63 t36067 t35033))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t36068 t36138)
(.stop 63 t36068 t36139))
(.stop 95 t36067 t35034)))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36061 t35108)
(.stop 95 t36061 t35109))
(.left true 318750000000000000000000000
(.stop 127 t36080 t35058)
(.stop 95 t36079 t35058)))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t36070 t35030)
(.stop 95 t36069 t35030))
(.left true 318750000000000000000000000
(.stop 95 t36070 t35058)
(.stop 95 t36069 t35058))))
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36061 t35033)
(.stop 95 t36061 t35034))
(.right false 812500000000000000000000000
(.stop 95 t36063 t35033)
(.stop 95 t36063 t35034)))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t36200 t35036)
(.stop 95 t36200 t35037))
(.stop 95 t36199 t35035))
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t36200 t36140)
(.stop 95 t36200 t36141))
(.stop 95 t36199 t35038)))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36200 t35044)
(.stop 95 t36200 t35045))
(.right true 668793945312500000000000000
(.left false 812500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t36217 t35040)
(.stop 95 t36216 t35040))
(.left true 41171875000000000000000000
(.stop 95 t36219 t35040)
(.stop 95 t36218 t35040)))
(.left false 812500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36217 t36142)
(.stop 95 t36217 t36143))
(.stop 95 t36216 t35043))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36219 t36142)
(.stop 95 t36219 t36143))
(.stop 95 t36218 t35043)))))
(.stop 95 t36199 t35060))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36200 t36154)
(.stop 95 t36200 t36155))
(.right true 750708007812500000000000000
(.left false 812500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36217 t36150)
(.stop 95 t36217 t36151))
(.stop 95 t36216 t35048))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36219 t36150)
(.stop 95 t36219 t36151))
(.stop 95 t36218 t35048)))
(.left false 812500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36217 t36152)
(.stop 95 t36217 t36153))
(.stop 95 t36216 t35049))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36219 t36152)
(.stop 95 t36219 t36153))
(.stop 95 t36218 t35049)))))
(.stop 95 t36199 t35059))))
(.right false 937500000000000000000000000
(.stop 127 t36081 t35110)
(.right true 708613281250000000000000000
(.stop 95 t36081 t35060)
(.stop 95 t36081 t35059))))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t36202 t35036)
(.stop 95 t36202 t35037))
(.stop 95 t36201 t35035))
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t36202 t36140)
(.stop 95 t36202 t36141))
(.stop 95 t36201 t35038)))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t36205 t35039)
(.right true 668793945312500000000000000
(.stop 95 t36220 t35044)
(.stop 95 t36220 t35045)))
(.left false 937500000000000000000000000
(.right true 668793945312500000000000000
(.left true 41171875000000000000000000
(.stop 95 t36222 t35040)
(.stop 95 t36221 t35040))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36222 t36142)
(.stop 95 t36222 t36143))
(.stop 95 t36221 t35043)))
(.right true 668793945312500000000000000
(.left true 41171875000000000000000000
(.stop 95 t36207 t35040)
(.stop 95 t36206 t35040))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36207 t36142)
(.stop 95 t36207 t36143))
(.stop 95 t36206 t35043)))))
(.stop 95 t36201 t35060))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 750708007812500000000000000
(.left false 937500000000000000000000000
(.stop 95 t36205 t36154)
(.stop 95 t36220 t36154))
(.stop 127 t36202 t36155))
(.right true 750708007812500000000000000
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36222 t36150)
(.stop 95 t36222 t36151))
(.stop 95 t36221 t35048))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36207 t36150)
(.stop 95 t36207 t36151))
(.stop 95 t36206 t35048)))
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36222 t36152)
(.stop 95 t36222 t36153))
(.stop 95 t36221 t35049))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36207 t36152)
(.stop 95 t36207 t36153))
(.stop 63 t36206 t35049)))))
(.stop 95 t36201 t35059))))
(.right false 937500000000000000000000000
(.stop 127 t36067 t35110)
(.stop 127 t36067 t35111))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36200 t35052)
(.stop 63 t36199 t35052))
(.stop 95 t36082 t35053))
(.stop 95 t36081 t35061))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36200 t35056)
(.right true 841723632812500000000000000
(.left false 812500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t36217 t36165)
(.stop 63 t36216 t36165))
(.left true 41171875000000000000000000
(.stop 95 t36219 t36165)
(.stop 63 t36218 t36165)))
(.stop 95 t36200 t36166)))
(.stop 95 t36199 t35054))
(.right false 968750000000000000000000000
(.stop 95 t36082 t36167)
(.left true 79687500000000000000000000
(.stop 95 t36200 t36168)
(.stop 63 t36199 t36168))))
(.right true 890644531250000000000000000
(.stop 95 t36081 t35054)
(.stop 63 t36081 t35055))))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t36202 t35052)
(.stop 63 t36201 t35052))
(.stop 95 t36068 t35053))
(.stop 95 t36067 t35061))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 841723632812500000000000000
(.stop 95 t36202 t36223)
(.stop 95 t36202 t36224))
(.right true 841723632812500000000000000
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t36222 t36165)
(.stop 63 t36221 t36165))
(.left true 41171875000000000000000000
(.stop 95 t36207 t36165)
(.stop 63 t36206 t36165)))
(.stop 127 t36202 t36166)))
(.stop 95 t36201 t35054))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t36202 t36167)
(.stop 95 t36202 t36168))
(.stop 63 t36201 t35055)))
(.stop 127 t36067 t35117)))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t36080 t35110)
(.stop 95 t36079 t35110))
(.left true 318750000000000000000000000
(.stop 127 t36080 t35111)
(.stop 95 t36079 t35111)))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t36070 t35110)
(.stop 95 t36070 t35111))
(.right false 937500000000000000000000000
(.stop 95 t36069 t35110)
(.stop 95 t36069 t35111))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36061 t35061)
(.right true 890644531250000000000000000
(.stop 95 t36061 t35054)
(.stop 63 t36061 t35055)))
(.right false 937500000000000000000000000
(.stop 95 t36063 t35061)
(.stop 127 t36063 t35117))))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36062 t35118)
(.stop 95 t36062 t35119))
(.stop 63 t36061 t35062))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36064 t35118)
(.stop 127 t36064 t35119))
(.stop 63 t36063 t35062)))
(.left false 875000000000000000000000000
(.stop 63 t36087 t35063)
(.right false 812500000000000000000000000
(.stop 47 t36088 t36183)
(.stop 47 t36088 t36184))))
(.right true 1231953125000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t36062 t36185)
(.stop 63 t36062 t36186))
(.left true 148750000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t36082 t35067)
(.stop 63 t36082 t35068))
(.stop 63 t36081 t35065)))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t36068 t35064)
(.stop 63 t36067 t35064))
(.left true 148750000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t36068 t35067)
(.stop 63 t36068 t35068))
(.stop 63 t36067 t35065))))
(.left false 875000000000000000000000000
(.stop 95 t36061 t35120)
(.stop 95 t36063 t35120)))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t36087 t35069)
(.left true 255000000000000000000000000
(.stop 63 t36062 t35070)
(.stop 47 t36061 t35070)))
(.right false 937500000000000000000000000
(.stop 63 t36088 t35069)
(.left true 255000000000000000000000000
(.stop 63 t36064 t35070)
(.stop 47 t36063 t35070)))))))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36097 t35127)
(.right true 1814453125000000000000000000
(.stop 31 t36097 t36225)
(.stop 23 t36097 t36226)))
(.right false 625000000000000000000000000
(.stop 23 t36097 t35129)
(.stop 23 t36097 t35130)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36086 t35127)
(.stop 47 t36086 t35128))
(.right false 625000000000000000000000000
(.stop 31 t36089 t35127)
(.right true 1814453125000000000000000000
(.stop 31 t36089 t36225)
(.stop 23 t36089 t36226))))
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t36086 t35129)
(.stop 23 t36086 t35130))
(.right false 625000000000000000000000000
(.stop 23 t36089 t35129)
(.stop 23 t36089 t35130)))))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 15 t36097 t35133)
(.stop 15 t36097 t35134))
(.right false 625000000000000000000000000
(.stop 15 t36097 t35135)
(.stop 15 t36097 t35136)))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t36098 t35133)
(.left false 750000000000000000000000000
(.stop 15 t36086 t35134)
(.stop 15 t36089 t35134)))
(.right false 625000000000000000000000000
(.stop 15 t36098 t35135)
(.stop 23 t36098 t35136)))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t36097 t35137)
(.stop 23 t36097 t35138))
(.stop 23 t36097 t35139))
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t36041 t35140)
(.stop 47 t36084 t35140))
(.stop 31 t36097 t35141))
(.right true 2542578125000000000000000000
(.stop 23 t36097 t36227)
(.stop 23 t36097 t36228))))
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t36086 t35137)
(.stop 23 t36086 t35138))
(.right true 1814453125000000000000000000
(.stop 47 t36089 t35137)
(.stop 23 t36089 t35138)))
(.left false 750000000000000000000000000
(.stop 23 t36086 t35139)
(.stop 31 t36089 t35139)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right true 1814453125000000000000000000
(.right false 937500000000000000000000000
(.stop 31 t36086 t36229)
(.stop 47 t36086 t36230))
(.stop 31 t36086 t35141))
(.right true 1814453125000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t36087 t35140)
(.stop 47 t36088 t35140))
(.stop 31 t36089 t35141)))
(.left false 750000000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t36086 t36227)
(.stop 23 t36086 t36228))
(.right true 2542578125000000000000000000
(.stop 23 t36089 t36227)
(.stop 23 t36089 t36228))))))
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t36097 t35143)
(.stop 15 t36097 t35144))
(.right true 3907812500000000000000000000
(.stop 23 t36097 t35145)
(.stop 23 t36097 t35146)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 15 t36086 t35143)
(.stop 23 t36089 t35143))
(.left false 750000000000000000000000000
(.stop 15 t36086 t35144)
(.stop 15 t36089 t35144)))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t36086 t35145)
(.stop 31 t36089 t35145))
(.left false 750000000000000000000000000
(.stop 23 t36086 t35146)
(.right true 4435703125000000000000000000
(.stop 15 t36089 t35147)
(.stop 11 t36089 t35148))))))))))

theorem tree10_ok : Route.test 92 359 61533157171732 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36231 t34683)
(.stop 63 t36232 t34683))
(.left false 125000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t36231 t34684)
(.left true 412812500000000000000000000
(.stop 47 t36233 t34686)
(.stop 47 t36234 t34686)))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t36235 t34684)
(.stop 47 t36236 t34684))
(.left true 412812500000000000000000000
(.stop 63 t36235 t34686)
(.stop 63 t36236 t34686)))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t36237 t34683)
(.left false 125000000000000000000000000
(.stop 47 t36238 t35159)
(.stop 47 t36239 t35159)))
(.stop 31 t36240 t35183)))
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36241 t34683)
(.stop 47 t36242 t34683))
(.right false 125000000000000000000000000
(.stop 63 t36243 t34692)
(.left true 412812500000000000000000000
(.stop 63 t36244 t34694)
(.stop 63 t36245 t34694))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36241 t34684)
(.stop 63 t36242 t34684))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36241 t34689)
(.stop 63 t36241 t34688))
(.left false 312500000000000000000000000
(.stop 63 t36246 t34686)
(.stop 63 t36247 t34686))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36244 t34699)
(.stop 95 t36244 t34698))
(.left true 503828125000000000000000000
(.stop 63 t36248 t34684)
(.stop 47 t36249 t34684)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36244 t34689)
(.stop 95 t36244 t34688))
(.right true 255000000000000000000000000
(.stop 63 t36245 t34689)
(.left true 503828125000000000000000000
(.stop 63 t36248 t34688)
(.stop 63 t36249 t34688)))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t36250 t34683)
(.stop 47 t36251 t34683))
(.left false 375000000000000000000000000
(.stop 47 t36250 t35159)
(.right false 375000000000000000000000000
(.stop 47 t36251 t34684)
(.stop 47 t36251 t34686))))
(.left false 375000000000000000000000000
(.stop 31 t36252 t35183)
(.stop 31 t36253 t35183)))))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36233 t34700)
(.stop 63 t36234 t34700))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t36233 t34704)
(.stop 63 t36233 t34703))
(.stop 95 t36234 t35191)))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t36235 t34702)
(.stop 63 t36235 t34701))
(.left true 503828125000000000000000000
(.stop 63 t36254 t34700)
(.stop 47 t36255 t34700)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36235 t34704)
(.stop 95 t36235 t34703))
(.right true 255000000000000000000000000
(.stop 47 t36236 t34704)
(.stop 95 t36236 t34703)))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36238 t35195)
(.right false 625000000000000000000000000
(.stop 47 t36239 t34700)
(.stop 47 t36239 t35191)))
(.stop 31 t36240 t35195)))
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t36233 t34718)
(.stop 63 t36233 t34717))
(.right true 255000000000000000000000000
(.stop 47 t36234 t34718)
(.stop 63 t36234 t34717)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t36233 t34724)
(.stop 63 t36233 t34722))
(.right true 255000000000000000000000000
(.stop 47 t36234 t34724)
(.stop 63 t36234 t34722))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36235 t34718)
(.stop 95 t36235 t34717))
(.right true 255000000000000000000000000
(.stop 63 t36236 t34718)
(.left true 503828125000000000000000000
(.stop 63 t36254 t34717)
(.stop 47 t36255 t34717))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36235 t34724)
(.stop 95 t36235 t34722))
(.right true 255000000000000000000000000
(.stop 63 t36236 t34724)
(.left false 187500000000000000000000000
(.stop 63 t36256 t34722)
(.stop 95 t36257 t34722))))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t36238 t35204)
(.stop 47 t36238 t35206))
(.right false 875000000000000000000000000
(.stop 47 t36239 t35204)
(.stop 63 t36239 t35206)))
(.stop 47 t36240 t35207))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36241 t34702)
(.stop 95 t36241 t34701))
(.right true 255000000000000000000000000
(.stop 63 t36242 t34702)
(.left false 312500000000000000000000000
(.stop 63 t36246 t34701)
(.stop 63 t36247 t34701))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36241 t34704)
(.left false 312500000000000000000000000
(.stop 63 t36258 t34703)
(.stop 95 t36259 t34703)))
(.right true 255000000000000000000000000
(.stop 63 t36242 t34704)
(.left false 312500000000000000000000000
(.stop 63 t36246 t34703)
(.stop 95 t36247 t34703)))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36244 t34702)
(.left true 503828125000000000000000000
(.stop 63 t36248 t34702)
(.stop 47 t36249 t34702)))
(.left true 412812500000000000000000000
(.stop 95 t36244 t34704)
(.left true 503828125000000000000000000
(.stop 63 t36248 t34704)
(.stop 63 t36249 t34704))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t36244 t34701)
(.left true 503828125000000000000000000
(.stop 95 t36248 t34701)
(.stop 63 t36249 t34701)))
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36260 t34703)
(.stop 95 t36261 t34703))
(.left true 503828125000000000000000000
(.stop 95 t36248 t34703)
(.stop 63 t36249 t34703))))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36241 t34718)
(.stop 95 t36241 t34724))
(.right false 875000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t36246 t34718)
(.stop 63 t36247 t34718))
(.left false 312500000000000000000000000
(.stop 63 t36246 t34724)
(.stop 63 t36247 t34724))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36258 t34717)
(.stop 95 t36259 t34717))
(.left false 312500000000000000000000000
(.stop 95 t36258 t34722)
(.stop 95 t36259 t34722)))
(.right false 875000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36246 t34717)
(.stop 95 t36247 t34717))
(.left false 312500000000000000000000000
(.stop 95 t36246 t34722)
(.stop 127 t36247 t34722)))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 127 t36244 t34718)
(.right true 148750000000000000000000000
(.stop 63 t36244 t34732)
(.stop 95 t36244 t34731)))
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36245 t34730)
(.stop 95 t36245 t34729))
(.right true 148750000000000000000000000
(.stop 63 t36245 t34732)
(.stop 95 t36245 t34731))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36260 t34717)
(.stop 95 t36261 t34717))
(.left false 437500000000000000000000000
(.stop 95 t36260 t34722)
(.stop 95 t36261 t34722)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36262 t34717)
(.stop 95 t36263 t34717))
(.stop 63 t36249 t34717))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36262 t34722)
(.stop 95 t36263 t34722))
(.stop 95 t36249 t34722)))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t36250 t34700)
(.stop 47 t36250 t35191))
(.right false 625000000000000000000000000
(.stop 63 t36251 t34700)
(.left true 795078125000000000000000000
(.stop 47 t36264 t35191)
(.stop 47 t36265 t35191))))
(.left false 375000000000000000000000000
(.stop 31 t36252 t35195)
(.stop 31 t36253 t35195)))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t36266 t35204)
(.stop 31 t36267 t35204))
(.left true 795078125000000000000000000
(.stop 47 t36266 t35206)
(.stop 47 t36267 t35206)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t36264 t35204)
(.stop 47 t36265 t35204))
(.left true 795078125000000000000000000
(.stop 63 t36264 t35206)
(.stop 47 t36265 t35206))))
(.left false 375000000000000000000000000
(.stop 31 t36252 t35207)
(.stop 31 t36253 t35207)))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t36268 t35183)
(.stop 23 t36269 t35183))
(.left true 2160312500000000000000000000
(.stop 23 t36270 t35183)
(.stop 23 t36271 t35183)))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t36268 t35195)
(.stop 23 t36269 t35195))
(.left true 2160312500000000000000000000
(.stop 23 t36268 t35207)
(.stop 23 t36269 t35207)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t36270 t35195)
(.stop 23 t36270 t35207))
(.stop 23 t36271 t35241))))
(.left false 250000000000000000000000000
(.right false 500000000000000000000000000
(.stop 31 t36272 t35183)
(.left true 3907812500000000000000000000
(.stop 23 t36273 t35241)
(.stop 15 t36274 t35241)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t36275 t35183)
(.stop 15 t36276 t35183))
(.left true 3907812500000000000000000000
(.stop 23 t36275 t35241)
(.stop 15 t36276 t35241))))))
(.left true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36277 t34692)
(.stop 63 t36278 t34692))
(.left true 412812500000000000000000000
(.stop 95 t36277 t34694)
(.left true 503828125000000000000000000
(.stop 63 t36279 t34694)
(.stop 47 t36280 t34694))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36281 t34692)
(.stop 95 t36282 t34692))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t36281 t34742)
(.stop 95 t36281 t34743))
(.left true 503828125000000000000000000
(.stop 95 t36283 t34694)
(.stop 63 t36284 t34694)))))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t36277 t34699)
(.stop 95 t36277 t34698))
(.right true 255000000000000000000000000
(.stop 95 t36278 t34699)
(.left true 503828125000000000000000000
(.stop 95 t36279 t34698)
(.stop 63 t36280 t34698))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36277 t34689)
(.left true 503828125000000000000000000
(.stop 63 t36279 t34689)
(.stop 63 t36280 t34689)))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36277 t34748)
(.stop 95 t36277 t34749))
(.left true 503828125000000000000000000
(.stop 95 t36279 t34688)
(.stop 63 t36280 t34688)))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36281 t34747)
(.stop 95 t36281 t34746))
(.right false 312500000000000000000000000
(.stop 95 t36281 t34744)
(.stop 95 t36281 t34745)))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36283 t34699)
(.stop 63 t36284 t34699))
(.left true 503828125000000000000000000
(.stop 95 t36283 t34698)
(.stop 63 t36284 t34698))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36281 t34753)
(.stop 95 t36281 t34752))
(.left true 503828125000000000000000000
(.stop 95 t36283 t34689)
(.stop 63 t36284 t34689)))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36281 t34748)
(.stop 95 t36281 t34749))
(.left true 503828125000000000000000000
(.stop 127 t36283 t34688)
(.stop 95 t36284 t34688)))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t36285 t34683)
(.left true 795078125000000000000000000
(.stop 47 t36286 t34683)
(.stop 47 t36287 t34683)))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t36285 t34684)
(.left true 795078125000000000000000000
(.stop 47 t36288 t34686)
(.stop 47 t36289 t34686)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t36286 t34684)
(.stop 47 t36287 t34684))
(.left true 795078125000000000000000000
(.stop 63 t36286 t34686)
(.stop 47 t36287 t34686)))))
(.left false 625000000000000000000000000
(.stop 47 t36290 t35183)
(.right false 250000000000000000000000000
(.stop 31 t36291 t34683)
(.stop 47 t36291 t35159)))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t36277 t34702)
(.left true 503828125000000000000000000
(.stop 95 t36279 t34702)
(.stop 63 t36280 t34702)))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36277 t34781)
(.stop 95 t36277 t34780))
(.right true 148750000000000000000000000
(.stop 63 t36278 t34781)
(.stop 95 t36278 t34780))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t36292 t34701)
(.stop 95 t36293 t34701))
(.left true 503828125000000000000000000
(.stop 95 t36279 t34701)
(.stop 63 t36280 t34701)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36277 t34714)
(.stop 127 t36277 t34713))
(.left true 503828125000000000000000000
(.stop 127 t36279 t34703)
(.stop 95 t36280 t34703)))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36281 t34779)
(.stop 95 t36281 t34778))
(.right true 148750000000000000000000000
(.stop 95 t36282 t34779)
(.stop 127 t36282 t34778)))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36281 t34781)
(.stop 95 t36281 t34780))
(.right true 148750000000000000000000000
(.stop 95 t36282 t34781)
(.stop 127 t36282 t34780))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36281 t34776)
(.stop 127 t36281 t34775))
(.left true 503828125000000000000000000
(.stop 127 t36283 t34701)
(.stop 95 t36284 t34701)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36281 t34714)
(.stop 127 t36281 t34713))
(.left true 503828125000000000000000000
(.stop 127 t36283 t34703)
(.stop 95 t36284 t34703))))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36277 t34786)
(.right false 875000000000000000000000000
(.stop 63 t36278 t34730)
(.stop 63 t36278 t34732)))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36277 t34729)
(.stop 95 t36277 t34731))
(.right false 875000000000000000000000000
(.stop 95 t36278 t34729)
(.stop 95 t36278 t34731))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36277 t34734)
(.stop 127 t36277 t34733))
(.right true 318750000000000000000000000
(.stop 95 t36277 t34736)
(.stop 127 t36277 t34735)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t36294 t34717)
(.stop 95 t36295 t34717))
(.stop 95 t36280 t34717))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t36294 t34722)
(.stop 95 t36295 t34722))
(.stop 95 t36280 t34722)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t36281 t34730)
(.stop 63 t36281 t34732))
(.right false 875000000000000000000000000
(.stop 95 t36282 t34730)
(.stop 95 t36282 t34732)))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36281 t34729)
(.stop 127 t36282 t34729))
(.left true 412812500000000000000000000
(.stop 95 t36281 t34731)
(.stop 127 t36282 t34731))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36281 t34734)
(.stop 127 t36281 t34733))
(.right true 318750000000000000000000000
(.stop 95 t36281 t34736)
(.stop 127 t36281 t34735)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36283 t34734)
(.stop 127 t36283 t34733))
(.stop 95 t36284 t34717))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36283 t34736)
(.stop 127 t36283 t34735))
(.left false 687500000000000000000000000
(.stop 95 t36296 t34722)
(.stop 95 t36297 t34722))))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t36288 t34700)
(.stop 47 t36289 t34700))
(.left true 795078125000000000000000000
(.stop 63 t36288 t35191)
(.stop 47 t36289 t35191)))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t36286 t34702)
(.stop 63 t36286 t34704))
(.stop 47 t36287 t36298))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t36286 t34701)
(.stop 47 t36287 t34701))
(.left true 795078125000000000000000000
(.stop 63 t36286 t34703)
(.stop 47 t36287 t34703)))))
(.left false 625000000000000000000000000
(.stop 31 t36290 t35195)
(.stop 47 t36291 t35195)))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t36288 t36299)
(.right false 875000000000000000000000000
(.stop 63 t36288 t34717)
(.stop 63 t36288 t34722)))
(.stop 63 t36289 t35207))
(.stop 47 t36290 t35207))
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t36286 t34718)
(.stop 63 t36286 t34724))
(.stop 47 t36287 t36299))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t36286 t34717)
(.stop 63 t36286 t34722))
(.stop 63 t36287 t36300)))
(.left true 1231953125000000000000000000
(.stop 47 t36301 t35207)
(.stop 31 t36302 t35207)))))))
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36303 t34692)
(.left true 503828125000000000000000000
(.stop 95 t36304 t34692)
(.stop 63 t36305 t34692)))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t36303 t34742)
(.right true 255000000000000000000000000
(.stop 95 t36303 t34757)
(.stop 95 t36303 t34756)))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t36304 t34742)
(.stop 95 t36304 t34743))
(.stop 95 t36305 t34694))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34692)
(.stop 95 t36307 t34692))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t36308 t34692)
(.stop 63 t36309 t34692))
(.left true 503828125000000000000000000
(.stop 95 t36310 t34692)
(.stop 63 t36311 t34692))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34742)
(.stop 95 t36307 t34742))
(.right true 255000000000000000000000000
(.stop 95 t36312 t34757)
(.stop 95 t36312 t34756)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t36308 t34742)
(.stop 95 t36308 t34743))
(.stop 95 t36309 t34694))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t36310 t34742)
(.stop 95 t36310 t34743))
(.stop 95 t36311 t34694))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36303 t34747)
(.stop 95 t36303 t34746))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36304 t34747)
(.stop 95 t36304 t34746))
(.stop 95 t36305 t34699)))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t36303 t34744)
(.stop 95 t36303 t34745))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t34744)
(.stop 63 t36305 t34744))
(.left true 503828125000000000000000000
(.stop 95 t36304 t34745)
(.stop 95 t36305 t34745)))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36312 t34747)
(.right false 312500000000000000000000000
(.stop 95 t36312 t34764)
(.stop 95 t36312 t34765)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t36308 t34699)
(.stop 95 t36309 t34699))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t36310 t34747)
(.stop 95 t36310 t34746))
(.stop 95 t36311 t34699))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 127 t36312 t34744)
(.stop 127 t36312 t34745))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36313 t34744)
(.stop 127 t36314 t34744))
(.left true 503828125000000000000000000
(.stop 95 t36315 t34745)
(.stop 95 t36316 t34745))))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36303 t34753)
(.stop 95 t36303 t34752))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t36304 t34753)
(.stop 63 t36305 t34753))
(.left true 503828125000000000000000000
(.stop 95 t36304 t34752)
(.stop 95 t36305 t34752))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36303 t34748)
(.stop 127 t36303 t34749))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36304 t34748)
(.stop 95 t36304 t34749))
(.stop 95 t36305 t34688))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36312 t34753)
(.stop 95 t36312 t34752))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36313 t34753)
(.left true 503828125000000000000000000
(.stop 95 t36310 t34753)
(.stop 63 t36311 t34753)))
(.left true 503828125000000000000000000
(.stop 95 t36315 t34752)
(.stop 95 t36316 t34752))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t36312 t34748)
(.stop 127 t36312 t34749))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36315 t34748)
(.stop 95 t36315 t34749))
(.left false 937500000000000000000000000
(.stop 95 t36309 t34688)
(.stop 95 t36311 t34688))))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t36317 t34683)
(.stop 47 t36318 t34683))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t36317 t34684)
(.stop 47 t36318 t34684))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36317 t34689)
(.stop 63 t36317 t34688))
(.stop 47 t36318 t34686))))
(.right false 250000000000000000000000000
(.stop 47 t36319 t34683)
(.left true 1231953125000000000000000000
(.stop 31 t36320 t35159)
(.stop 31 t36321 t35159))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t36322 t34692)
(.stop 95 t36322 t34694))
(.stop 63 t36323 t34683))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t36322 t34699)
(.stop 95 t36322 t34698))
(.stop 63 t36323 t34684))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t36324 t34689)
(.stop 63 t36325 t34689))
(.stop 95 t36322 t34688))
(.stop 63 t36323 t34686))))
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t36326 t34683)
(.stop 31 t36327 t34683))
(.left true 1231953125000000000000000000
(.stop 47 t36326 t35159)
(.stop 31 t36327 t35159))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t36303 t34779)
(.stop 95 t36303 t34781))
(.right false 625000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t34779)
(.stop 63 t36305 t34779))
(.left true 503828125000000000000000000
(.stop 95 t36304 t34781)
(.stop 63 t36305 t34781))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36303 t34778)
(.left true 503828125000000000000000000
(.stop 95 t36304 t34778)
(.stop 95 t36305 t34778)))
(.left true 412812500000000000000000000
(.stop 95 t36303 t34780)
(.left true 503828125000000000000000000
(.stop 95 t36304 t34780)
(.stop 95 t36305 t34780)))))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t36312 t34779)
(.stop 95 t36312 t34781))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36313 t34779)
(.left true 503828125000000000000000000
(.stop 95 t36310 t34779)
(.stop 63 t36311 t34779)))
(.left false 937500000000000000000000000
(.stop 95 t36313 t34781)
(.left true 503828125000000000000000000
(.stop 95 t36310 t34781)
(.stop 95 t36311 t34781)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36312 t34778)
(.left true 503828125000000000000000000
(.stop 95 t36315 t34778)
(.stop 95 t36316 t34778)))
(.left true 412812500000000000000000000
(.stop 95 t36312 t34780)
(.left true 503828125000000000000000000
(.stop 95 t36315 t34780)
(.stop 95 t36316 t34780))))))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36303 t34776)
(.stop 127 t36303 t34775))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36304 t34776)
(.stop 127 t36304 t34775))
(.stop 95 t36305 t34701)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36303 t34714)
(.stop 127 t36303 t34713))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36304 t34714)
(.stop 127 t36304 t34713))
(.stop 127 t36305 t34703))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36312 t34776)
(.stop 127 t36312 t34775))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36315 t34776)
(.stop 127 t36315 t34775))
(.left false 937500000000000000000000000
(.stop 95 t36309 t34701)
(.stop 95 t36311 t34701))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36312 t34714)
(.stop 127 t36312 t34713))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36315 t34714)
(.stop 127 t36315 t34713))
(.right true 318750000000000000000000000
(.stop 95 t36316 t34714)
(.stop 95 t36316 t34713)))))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36303 t34730)
(.stop 95 t36303 t34732))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t34730)
(.stop 63 t36305 t34730))
(.left true 503828125000000000000000000
(.stop 95 t36304 t34732)
(.stop 95 t36305 t34732))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36303 t34729)
(.left true 503828125000000000000000000
(.stop 95 t36304 t34729)
(.stop 95 t36305 t34729)))
(.left true 412812500000000000000000000
(.stop 95 t36303 t34731)
(.left true 503828125000000000000000000
(.stop 95 t36304 t34731)
(.stop 95 t36305 t34731)))))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 127 t36312 t34730)
(.right true 79687500000000000000000000
(.stop 95 t36312 t35454)
(.stop 95 t36312 t35453)))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t36313 t34730)
(.left true 503828125000000000000000000
(.stop 95 t36310 t34730)
(.stop 95 t36311 t34730)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36308 t34732)
(.stop 63 t36309 t34732))
(.left true 503828125000000000000000000
(.stop 95 t36310 t34732)
(.stop 95 t36311 t34732)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36312 t34729)
(.left true 503828125000000000000000000
(.stop 95 t36315 t34729)
(.stop 95 t36316 t34729)))
(.left true 412812500000000000000000000
(.stop 95 t36312 t34731)
(.left true 503828125000000000000000000
(.stop 95 t36315 t34731)
(.stop 95 t36316 t34731))))))
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36303 t34734)
(.stop 127 t36303 t34733))
(.right true 318750000000000000000000000
(.stop 127 t36303 t34736)
(.stop 127 t36303 t34735)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36304 t34734)
(.stop 127 t36304 t34733))
(.right true 318750000000000000000000000
(.stop 95 t36305 t34734)
(.stop 95 t36305 t34733)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t36304 t34736)
(.stop 95 t36304 t34735))
(.right true 318750000000000000000000000
(.stop 95 t36305 t34736)
(.stop 95 t36305 t34735)))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t36312 t34734)
(.stop 127 t36312 t34733))
(.right true 318750000000000000000000000
(.stop 127 t36312 t34736)
(.stop 127 t36312 t34735)))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36315 t34734)
(.stop 95 t36316 t34734))
(.left true 503828125000000000000000000
(.stop 95 t36315 t34733)
(.stop 95 t36316 t34733)))
(.right true 318750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36315 t34736)
(.stop 95 t36316 t34736))
(.left true 503828125000000000000000000
(.stop 95 t36315 t34735)
(.stop 95 t36316 t34735))))))))
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t36317 t34702)
(.stop 95 t36317 t34704))
(.stop 63 t36318 t36298))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t36317 t34701)
(.stop 47 t36318 t34701))
(.left true 795078125000000000000000000
(.stop 63 t36317 t34703)
(.stop 47 t36318 t34703))))
(.left true 1231953125000000000000000000
(.stop 47 t36320 t35195)
(.stop 31 t36321 t35195)))
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t36324 t34702)
(.stop 95 t36325 t34702))
(.right true 148750000000000000000000000
(.stop 95 t36322 t34781)
(.stop 95 t36322 t34780)))
(.right false 625000000000000000000000000
(.stop 63 t36323 t34702)
(.stop 63 t36323 t34704)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t36322 t34701)
(.stop 63 t36323 t34701))
(.left true 795078125000000000000000000
(.stop 95 t36322 t34703)
(.stop 63 t36323 t34703))))
(.left true 1231953125000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t36326 t34700)
(.stop 47 t36326 t35191))
(.stop 31 t36327 t35195))))
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36317 t34718)
(.stop 127 t36317 t34724))
(.stop 95 t36318 t36299))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36317 t34717)
(.stop 95 t36317 t34722))
(.stop 95 t36318 t36300)))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t36322 t34730)
(.stop 95 t36322 t34729))
(.right true 148750000000000000000000000
(.stop 95 t36322 t34732)
(.stop 95 t36322 t34731)))
(.right false 875000000000000000000000000
(.stop 95 t36323 t34718)
(.stop 95 t36323 t34724)))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t36322 t34717)
(.stop 95 t36322 t34722))
(.right false 875000000000000000000000000
(.stop 63 t36323 t34717)
(.stop 63 t36323 t34722)))))
(.left false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t36320 t35207)
(.stop 31 t36321 t35207))
(.left true 1231953125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t36326 t36299)
(.stop 47 t36326 t36300))
(.stop 47 t36327 t35207))))))))
(.left false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t36328 t35183)
(.stop 23 t36329 t35183))
(.stop 23 t36330 t35183))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t36328 t35195)
(.stop 23 t36329 t35195))
(.left false 625000000000000000000000000
(.stop 23 t36328 t35207)
(.stop 23 t36329 t35207)))
(.left false 625000000000000000000000000
(.stop 23 t36331 t35241)
(.stop 23 t36332 t35241))))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t36333 t35183)
(.stop 15 t36334 t35183))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t36335 t35241)
(.stop 15 t36336 t35241))
(.left false 625000000000000000000000000
(.stop 15 t36337 t35241)
(.stop 15 t36338 t35241)))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t36339 t35183)
(.stop 23 t36340 t35183))
(.left true 2160312500000000000000000000
(.stop 47 t36341 t35183)
(.stop 23 t36342 t35183)))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t36339 t35195)
(.stop 31 t36339 t35207))
(.stop 47 t36340 t35241))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 31 t36341 t35195)
(.stop 47 t36341 t35207))
(.right false 750000000000000000000000000
(.stop 23 t36342 t35195)
(.stop 23 t36342 t35207)))))
(.left false 875000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t36343 t35183)
(.stop 11 t36344 t35183))
(.left true 3907812500000000000000000000
(.stop 23 t36343 t35241)
(.stop 15 t36344 t35241)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t36345 t35183)
(.stop 15 t36346 t35183))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 15 t36345 t35195)
(.stop 15 t36345 t35207))
(.left true 4435703125000000000000000000
(.stop 15 t36347 t35241)
(.stop 11 t36348 t35241)))))))))

theorem tree01_ok : Route.test 92 359 61533157171732 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36231 t34788)
(.stop 47 t36232 t34788))
(.left false 125000000000000000000000000
(.stop 47 t36231 t34789)
(.right true 412812500000000000000000000
(.stop 47 t36232 t34792)
(.stop 47 t36232 t34793))))
(.left true 995312500000000000000000000
(.stop 47 t36237 t35511)
(.stop 31 t36240 t35511)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t36349 t34798)
(.stop 47 t36349 t34799))
(.stop 47 t36349 t34800))
(.right true 995312500000000000000000000
(.stop 47 t36350 t34796)
(.stop 23 t36350 t34800))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t36241 t34788)
(.stop 47 t36242 t34788))
(.right true 412812500000000000000000000
(.stop 63 t36351 t34792)
(.left true 412812500000000000000000000
(.stop 47 t36241 t34793)
(.stop 47 t36242 t34793))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36243 t34790)
(.stop 95 t36243 t34791))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36244 t34792)
(.stop 63 t36245 t34792))
(.left true 412812500000000000000000000
(.stop 63 t36244 t34793)
(.stop 47 t36245 t34793)))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t36351 t34798)
(.stop 47 t36243 t34798))
(.left false 375000000000000000000000000
(.stop 47 t36351 t34799)
(.stop 63 t36243 t34799)))
(.right false 125000000000000000000000000
(.stop 31 t36352 t34834)
(.stop 31 t36352 t34835))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t36250 t35511)
(.right false 125000000000000000000000000
(.stop 47 t36251 t34788)
(.stop 47 t36251 t34789)))
(.stop 47 t36353 t35511))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t36354 t34796)
(.stop 23 t36354 t34800))
(.stop 23 t36353 t35512)))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t36231 t34801)
(.stop 47 t36231 t34802))
(.right true 412812500000000000000000000
(.stop 63 t36232 t34801)
(.left true 412812500000000000000000000
(.stop 47 t36235 t34802)
(.stop 47 t36236 t34802))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36231 t34804)
(.left true 412812500000000000000000000
(.stop 63 t36233 t34865)
(.stop 47 t36234 t34865)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36235 t34804)
(.stop 63 t36235 t34865))
(.right true 412812500000000000000000000
(.stop 47 t36236 t34804)
(.stop 47 t36236 t34865)))))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t36237 t35513)
(.stop 63 t36237 t34803))
(.stop 31 t36240 t35514)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36349 t34819)
(.stop 47 t36349 t34820))
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36231 t34817)
(.stop 47 t36231 t34818))
(.right true 795078125000000000000000000
(.stop 47 t36232 t34817)
(.stop 47 t36232 t34818))))
(.right false 375000000000000000000000000
(.stop 31 t36349 t34822)
(.stop 47 t36349 t34823)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t36237 t35515)
(.stop 23 t36240 t35515))
(.stop 31 t36350 t35517))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36241 t34801)
(.stop 63 t36242 t34801))
(.left true 412812500000000000000000000
(.stop 63 t36241 t34802)
(.stop 47 t36242 t34802)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36244 t34801)
(.stop 95 t36245 t34801))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t36244 t34849)
(.stop 95 t36244 t34811))
(.stop 95 t36245 t34802))))
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36241 t34804)
(.right true 503828125000000000000000000
(.stop 95 t36241 t34805)
(.stop 63 t36241 t34806)))
(.right true 412812500000000000000000000
(.stop 95 t36242 t34804)
(.stop 95 t36242 t34865)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t36244 t34804)
(.left true 503828125000000000000000000
(.stop 63 t36248 t34804)
(.stop 63 t36249 t34804)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t36244 t34805)
(.stop 95 t36244 t34806))
(.right true 503828125000000000000000000
(.stop 95 t36245 t34805)
(.stop 63 t36245 t34806))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t36250 t35513)
(.stop 47 t36250 t34803))
(.right false 375000000000000000000000000
(.stop 47 t36251 t35513)
(.stop 63 t36251 t34803)))
(.left false 375000000000000000000000000
(.stop 31 t36252 t35514)
(.stop 31 t36253 t35514))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36351 t34819)
(.stop 47 t36351 t34820))
(.right true 795078125000000000000000000
(.stop 63 t36243 t34819)
(.stop 47 t36243 t34820)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t36241 t34817)
(.stop 47 t36242 t34817))
(.stop 47 t36351 t34818))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36244 t34817)
(.stop 47 t36245 t34817))
(.stop 47 t36243 t34818))))
(.right false 375000000000000000000000000
(.stop 47 t36352 t34822)
(.right true 1231953125000000000000000000
(.stop 47 t36352 t34872)
(.stop 31 t36352 t34873))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t36354 t35515)
(.stop 23 t36353 t35515))
(.stop 31 t36355 t35517))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t36349 t34874)
(.stop 23 t36350 t34874))
(.stop 47 t36356 t34875))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36352 t34874)
(.stop 23 t36355 t34874))
(.left true 631250000000000000000000000
(.stop 23 t36352 t34875)
(.stop 15 t36355 t34875))))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t36349 t35692)
(.stop 23 t36349 t35693))
(.stop 23 t36350 t34876))
(.left true 631250000000000000000000000
(.stop 47 t36352 t34876)
(.stop 23 t36355 t34876)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36349 t34877)
(.stop 15 t36350 t34877))
(.left true 631250000000000000000000000
(.stop 23 t36352 t34877)
(.stop 15 t36355 t34877)))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t36356 t34878)
(.stop 23 t36357 t34878))
(.left false 250000000000000000000000000
(.stop 23 t36356 t34879)
(.stop 23 t36357 t34879)))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t36356 t36358)
(.stop 23 t36356 t36359))
(.left true 631250000000000000000000000
(.stop 15 t36352 t34881)
(.stop 15 t36355 t34881)))
(.left false 250000000000000000000000000
(.stop 23 t36356 t34882)
(.stop 23 t36357 t34882))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t36268 t35530)
(.stop 23 t36269 t35530))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t36268 t35514)
(.stop 23 t36268 t35523))
(.stop 23 t36269 t35531)))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t36270 t35511)
(.stop 23 t36270 t35512))
(.right true 631250000000000000000000000
(.stop 23 t36270 t35514)
(.stop 23 t36270 t35523)))
(.right false 250000000000000000000000000
(.stop 23 t36271 t35530)
(.stop 23 t36271 t35531))))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t36273 t35530)
(.stop 23 t36273 t35531))
(.stop 23 t36274 t35533))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t36275 t35530)
(.stop 23 t36275 t35531))
(.left false 375000000000000000000000000
(.stop 15 t36360 t35533)
(.stop 15 t36361 t35533)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t36362 t35536)
(.stop 15 t36362 t35537))
(.right false 250000000000000000000000000
(.stop 15 t36363 t35536)
(.stop 15 t36363 t35537)))
(.right false 250000000000000000000000000
(.stop 23 t36364 t35540)
(.left false 250000000000000000000000000
(.stop 15 t36362 t35545)
(.stop 11 t36363 t35545))))
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t36272 t35542)
(.left true 3907812500000000000000000000
(.stop 11 t36275 t35542)
(.stop 11 t36276 t35542)))
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t36272 t35540)
(.stop 11 t36272 t35545))
(.right false 250000000000000000000000000
(.stop 11 t36365 t35540)
(.stop 11 t36365 t35545)))))))
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36233 t34883)
(.stop 63 t36233 t34884))
(.stop 63 t36234 t35547))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36235 t34883)
(.right true 503828125000000000000000000
(.stop 63 t36235 t34894)
(.stop 63 t36235 t34887)))
(.right true 412812500000000000000000000
(.stop 63 t36236 t34883)
(.stop 63 t36236 t34884))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36233 t34888)
(.right true 503828125000000000000000000
(.stop 95 t36233 t34889)
(.stop 95 t36233 t34899)))
(.right true 412812500000000000000000000
(.stop 63 t36234 t34888)
(.stop 63 t36234 t35546)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t36235 t34888)
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t36366 t34889)
(.stop 95 t36367 t34889))
(.right false 687500000000000000000000000
(.stop 63 t36235 t34890)
(.stop 95 t36235 t34891))))
(.right true 412812500000000000000000000
(.stop 95 t36236 t34888)
(.left true 503828125000000000000000000
(.stop 63 t36254 t35546)
(.stop 47 t36255 t35546))))))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36238 t35547)
(.stop 47 t36239 t35547))
(.left false 125000000000000000000000000
(.stop 47 t36238 t35548)
(.stop 47 t36239 t35548)))
(.stop 47 t36240 t35549)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t36233 t34900)
(.stop 47 t36234 t34900))
(.stop 47 t36231 t34901))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36235 t34900)
(.stop 47 t36236 t34900))
(.stop 63 t36232 t34901)))
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t36233 t34903)
(.stop 63 t36233 t34904))
(.stop 47 t36234 t34902))
(.left true 412812500000000000000000000
(.stop 63 t36233 t34905)
(.stop 47 t36234 t34905)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t36235 t34903)
(.stop 63 t36235 t34904))
(.stop 47 t36236 t34902))
(.left true 412812500000000000000000000
(.stop 63 t36235 t34905)
(.stop 47 t36236 t34905)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36349 t34911)
(.stop 31 t36349 t34912))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36231 t34913)
(.stop 47 t36232 t34913))
(.stop 47 t36349 t34914))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36237 t35550)
(.stop 31 t36237 t35551))
(.stop 23 t36240 t35552))
(.right false 625000000000000000000000000
(.stop 23 t36350 t34910)
(.stop 31 t36350 t35553)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t36258 t34883)
(.stop 95 t36259 t34883))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t36258 t34894)
(.stop 95 t36259 t34894))
(.right false 562500000000000000000000000
(.stop 63 t36241 t34895)
(.stop 95 t36241 t34896))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t36246 t34883)
(.stop 63 t36247 t34883))
(.left false 312500000000000000000000000
(.stop 63 t36246 t34884)
(.stop 95 t36247 t34884))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36258 t34888)
(.stop 95 t36259 t34888))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36258 t34889)
(.stop 127 t36258 t34899))
(.right true 503828125000000000000000000
(.stop 95 t36259 t34889)
(.stop 159 t36259 t34899))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t36246 t34888)
(.stop 95 t36247 t34888))
(.left false 312500000000000000000000000
(.stop 95 t36246 t35546)
(.left true 503828125000000000000000000
(.stop 63 t36368 t35546)
(.stop 47 t36369 t35546))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36260 t34883)
(.stop 95 t36261 t34883))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36260 t34894)
(.stop 95 t36261 t34894))
(.right false 562500000000000000000000000
(.stop 95 t36244 t34895)
(.stop 95 t36244 t34896))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36248 t34883)
(.stop 63 t36249 t34883))
(.left true 503828125000000000000000000
(.stop 127 t36248 t34884)
(.stop 63 t36249 t34884))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36260 t34888)
(.stop 95 t36261 t34888))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36260 t34889)
(.stop 127 t36261 t34889))
(.right false 687500000000000000000000000
(.stop 95 t36244 t34890)
(.left false 437500000000000000000000000
(.stop 95 t36260 t34891)
(.stop 95 t36261 t34891)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36248 t34888)
(.stop 63 t36249 t34888))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36248 t34889)
(.stop 63 t36248 t34899))
(.stop 63 t36249 t35546))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t36250 t35547)
(.stop 63 t36250 t35548))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t36264 t35547)
(.stop 47 t36265 t35547))
(.left true 795078125000000000000000000
(.stop 63 t36264 t35548)
(.stop 47 t36265 t35548))))
(.left false 375000000000000000000000000
(.stop 31 t36252 t35549)
(.stop 31 t36253 t35549))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36241 t34900)
(.stop 47 t36242 t34900))
(.stop 127 t36351 t34901))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t36244 t34906)
(.stop 63 t36244 t34907))
(.stop 47 t36245 t34900))
(.left true 412812500000000000000000000
(.stop 47 t36244 t34901)
(.stop 47 t36245 t34901))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t36241 t34903)
(.stop 95 t36241 t34904))
(.stop 47 t36242 t34902))
(.left true 412812500000000000000000000
(.stop 95 t36241 t34905)
(.stop 47 t36242 t34905)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t36244 t34903)
(.stop 127 t36244 t34904))
(.stop 63 t36245 t34902))
(.left true 412812500000000000000000000
(.stop 95 t36244 t34905)
(.stop 47 t36245 t34905)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t36351 t34911)
(.stop 47 t36243 t34911))
(.stop 31 t36352 t34912))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t36351 t34913)
(.stop 47 t36243 t34913))
(.stop 47 t36352 t34914))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36354 t35550)
(.stop 47 t36354 t35551))
(.stop 23 t36353 t35552))
(.left true 995312500000000000000000000
(.stop 31 t36354 t35554)
(.stop 23 t36353 t35554))))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36233 t34999)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36233 t34933)
(.stop 95 t36233 t34934))
(.right false 812500000000000000000000000
(.stop 95 t36233 t34935)
(.left false 62500000000000000000000000
(.stop 95 t36370 t34936)
(.stop 95 t36371 t34936)))))
(.right true 412812500000000000000000000
(.stop 63 t36234 t34999)
(.left true 503828125000000000000000000
(.stop 63 t36372 t35557)
(.stop 47 t36373 t35557))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t36366 t34999)
(.stop 95 t36367 t34999))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36366 t34933)
(.stop 95 t36366 t34934))
(.right false 812500000000000000000000000
(.stop 95 t36367 t34933)
(.stop 95 t36367 t34934)))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t36366 t34935)
(.stop 95 t36367 t34935))
(.left false 187500000000000000000000000
(.stop 95 t36366 t34936)
(.stop 95 t36367 t34936)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t36254 t34999)
(.stop 47 t36255 t34999))
(.left true 503828125000000000000000000
(.stop 95 t36254 t35557)
(.stop 47 t36255 t35557)))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36233 t35006)
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t36370 t34943)
(.stop 95 t36371 t34943))
(.left false 62500000000000000000000000
(.stop 95 t36370 t35002)
(.stop 95 t36371 t35002)))
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36370 t34952)
(.stop 95 t36370 t34953))
(.right true 562988281250000000000000000
(.stop 95 t36371 t34952)
(.stop 95 t36371 t34953)))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36370 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36370 t34964)
(.left true 358203125000000000000000000
(.stop 95 t36374 t34994)
(.stop 63 t36375 t34994))))
(.right true 562988281250000000000000000
(.stop 95 t36371 t35005)
(.right false 968750000000000000000000000
(.stop 127 t36371 t34964)
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t36376 t34994)
(.stop 63 t36377 t34994))
(.left true 358203125000000000000000000
(.stop 95 t36378 t34994)
(.stop 63 t36379 t34994)))))))))
(.right true 412812500000000000000000000
(.stop 95 t36234 t35006)
(.left true 503828125000000000000000000
(.stop 95 t36372 t35574)
(.stop 47 t36373 t35574))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t36366 t35006)
(.stop 95 t36367 t35006))
(.left false 187500000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36366 t34943)
(.stop 95 t36366 t35002))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36366 t34952)
(.stop 127 t36366 t34953))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36366 t34958)
(.stop 95 t36366 t34960))
(.right false 968750000000000000000000000
(.stop 159 t36366 t34964)
(.left false 156250000000000000000000000
(.stop 127 t36380 t34994)
(.stop 95 t36381 t34994))))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36367 t34943)
(.stop 95 t36367 t35002))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36367 t34952)
(.stop 127 t36367 t34953))
(.right true 562988281250000000000000000
(.stop 127 t36367 t35005)
(.right false 968750000000000000000000000
(.stop 95 t36367 t34964)
(.left false 218750000000000000000000000
(.stop 95 t36382 t34994)
(.stop 95 t36383 t34994))))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t36256 t35006)
(.stop 95 t36257 t35006))
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t36384 t35574)
(.stop 95 t36385 t35574))
(.stop 63 t36255 t35574))))))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36238 t35586)
(.stop 47 t36239 t35586))
(.left false 125000000000000000000000000
(.stop 47 t36238 t35587)
(.left true 795078125000000000000000000
(.stop 47 t36386 t35587)
(.stop 47 t36387 t35587))))
(.right false 875000000000000000000000000
(.stop 31 t36240 t35586)
(.stop 47 t36240 t35587))))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36233 t35030)
(.right true 708613281250000000000000000
(.stop 95 t36233 t35031)
(.stop 95 t36233 t35032)))
(.stop 47 t36234 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36233 t35033)
(.right true 890644531250000000000000000
(.stop 63 t36233 t36138)
(.stop 63 t36233 t36139)))
(.stop 47 t36234 t35589)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t36366 t35030)
(.stop 95 t36367 t35030))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36366 t35031)
(.stop 63 t36366 t35032))
(.right true 708613281250000000000000000
(.stop 95 t36367 t35031)
(.stop 63 t36367 t35032))))
(.stop 63 t36236 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36235 t35033)
(.right true 890644531250000000000000000
(.stop 63 t36235 t36138)
(.stop 47 t36235 t36139)))
(.stop 47 t36236 t35589))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t36231 t35118)
(.left true 412812500000000000000000000
(.stop 47 t36233 t35119)
(.stop 31 t36234 t35119)))
(.right false 812500000000000000000000000
(.stop 47 t36232 t35118)
(.left true 412812500000000000000000000
(.stop 47 t36235 t35119)
(.stop 31 t36236 t35119))))
(.right false 812500000000000000000000000
(.stop 47 t36349 t36183)
(.stop 47 t36349 t36184))))
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.right false 906250000000000000000000000
(.stop 63 t36370 t35036)
(.stop 95 t36370 t35037))
(.right false 906250000000000000000000000
(.stop 63 t36371 t35036)
(.stop 95 t36371 t35037)))
(.left false 62500000000000000000000000
(.right false 906250000000000000000000000
(.stop 63 t36370 t36140)
(.stop 95 t36370 t36141))
(.right false 906250000000000000000000000
(.stop 63 t36371 t36140)
(.stop 95 t36371 t36141))))
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t36374 t35039)
(.stop 63 t36375 t35039))
(.left true 358203125000000000000000000
(.right true 668793945312500000000000000
(.left false 31250000000000000000000000
(.stop 95 t36388 t35040)
(.stop 95 t36389 t35040))
(.left false 31250000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36388 t36142)
(.stop 95 t36388 t36143))
(.stop 127 t36389 t35043)))
(.stop 63 t36375 t35051)))
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t36390 t35039)
(.stop 95 t36391 t35039))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36376 t35040)
(.stop 95 t36376 t35043))
(.stop 63 t36377 t35051))
(.left true 358203125000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t36378 t35040)
(.stop 95 t36378 t35043))
(.stop 63 t36379 t35051)))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36370 t36154)
(.stop 95 t36370 t36155))
(.right true 750708007812500000000000000
(.left true 358203125000000000000000000
(.left false 31250000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36388 t36150)
(.stop 95 t36388 t36151))
(.right false 984375000000000000000000000
(.stop 95 t36389 t36150)
(.stop 95 t36389 t36151)))
(.stop 63 t36375 t35048))
(.left true 358203125000000000000000000
(.left false 31250000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t36388 t36152)
(.stop 95 t36388 t36153))
(.stop 95 t36389 t35049))
(.stop 63 t36375 t35049))))
(.right false 968750000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36371 t36154)
(.stop 95 t36371 t36155))
(.right true 750708007812500000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t36376 t35048)
(.stop 63 t36377 t35048))
(.left true 358203125000000000000000000
(.stop 95 t36378 t35048)
(.stop 63 t36379 t35048)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t36376 t35049)
(.stop 63 t36377 t35049))
(.stop 95 t36391 t35049)))))))
(.stop 95 t36234 t35605))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t36370 t35052)
(.stop 95 t36371 t35052))
(.stop 63 t36233 t35053))
(.stop 47 t36234 t35061))
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36370 t35056)
(.right true 841723632812500000000000000
(.left true 358203125000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t36388 t36165)
(.stop 95 t36389 t36165))
(.stop 63 t36375 t36165))
(.stop 95 t36370 t36166)))
(.right false 968750000000000000000000000
(.stop 95 t36371 t35056)
(.right true 841723632812500000000000000
(.left false 93750000000000000000000000
(.stop 95 t36390 t36165)
(.stop 95 t36391 t36165))
(.stop 95 t36371 t36166))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t36370 t36167)
(.stop 95 t36370 t36168))
(.stop 95 t36371 t35055)))
(.stop 47 t36234 t35117))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t36366 t35036)
(.stop 95 t36366 t35037))
(.right false 906250000000000000000000000
(.stop 63 t36366 t36140)
(.stop 95 t36366 t36141)))
(.right true 708613281250000000000000000
(.stop 127 t36367 t35035)
(.stop 95 t36367 t35038)))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t36380 t35039)
(.stop 95 t36381 t35039))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t36392 t35051)
(.stop 63 t36393 t35051))
(.stop 127 t36381 t35051)))
(.right false 968750000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t36366 t36154)
(.stop 95 t36366 t36155))
(.right true 750708007812500000000000000
(.left false 156250000000000000000000000
(.stop 95 t36380 t35048)
(.stop 95 t36381 t35048))
(.left false 156250000000000000000000000
(.stop 95 t36380 t35049)
(.stop 95 t36381 t35049)))))
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36367 t35039)
(.left false 218750000000000000000000000
(.stop 95 t36382 t35051)
(.stop 95 t36383 t35051)))
(.right false 968750000000000000000000000
(.stop 95 t36367 t35047)
(.left false 218750000000000000000000000
(.stop 95 t36382 t35050)
(.stop 95 t36383 t35050))))))
(.right false 937500000000000000000000000
(.stop 63 t36236 t35110)
(.stop 63 t36236 t35111)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t36366 t35052)
(.stop 63 t36367 t35052))
(.stop 63 t36235 t35053))
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36366 t35056)
(.stop 95 t36366 t35057))
(.stop 159 t36367 t35054))
(.left false 187500000000000000000000000
(.stop 63 t36366 t35055)
(.stop 63 t36367 t35055))))
(.stop 63 t36236 t35590))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36233 t35064)
(.stop 47 t36234 t35064))
(.left true 412812500000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t36233 t35067)
(.stop 47 t36233 t35068))
(.stop 47 t36234 t35065)))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36235 t35064)
(.stop 31 t36236 t35064))
(.left true 412812500000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t36235 t35067)
(.stop 47 t36235 t35068))
(.stop 47 t36236 t35065))))
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t36231 t35069)
(.stop 47 t36232 t35069))
(.left false 125000000000000000000000000
(.stop 47 t36231 t35070)
(.stop 47 t36232 t35070))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t36237 t35591)
(.stop 23 t36240 t35591))
(.stop 31 t36350 t35592))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t36237 t35593)
(.stop 23 t36240 t35593))
(.stop 47 t36350 t35594)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36258 t34999)
(.stop 95 t36259 t34999))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36258 t34933)
(.stop 95 t36258 t34934))
(.right false 812500000000000000000000000
(.stop 95 t36258 t34935)
(.stop 95 t36258 t34936)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36259 t34933)
(.stop 95 t36259 t34934))
(.right false 812500000000000000000000000
(.stop 95 t36259 t34935)
(.stop 95 t36259 t34936)))))
(.left false 312500000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36246 t34999)
(.left true 503828125000000000000000000
(.stop 95 t36394 t35557)
(.stop 47 t36395 t35557)))
(.right true 412812500000000000000000000
(.stop 95 t36247 t34999)
(.left true 503828125000000000000000000
(.stop 95 t36368 t35557)
(.stop 47 t36369 t35557)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36258 t35006)
(.stop 95 t36259 t35006))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36258 t34943)
(.stop 95 t36258 t35002))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t36258 t34952)
(.stop 95 t36258 t34953))
(.right true 562988281250000000000000000
(.stop 127 t36258 t35005)
(.stop 159 t36258 t35020))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36259 t34943)
(.stop 95 t36259 t35002))
(.right false 937500000000000000000000000
(.stop 127 t36259 t35019)
(.stop 255 t36259 t35021)))))
(.left false 312500000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36246 t35006)
(.left true 503828125000000000000000000
(.stop 95 t36394 t35574)
(.stop 63 t36395 t35574)))
(.right true 412812500000000000000000000
(.stop 127 t36247 t35006)
(.left true 503828125000000000000000000
(.stop 95 t36368 t35574)
(.stop 63 t36369 t35574))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36260 t34999)
(.stop 127 t36261 t34999))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t36260 t35555)
(.stop 127 t36261 t35555))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t36260 t34935)
(.stop 95 t36260 t34936))
(.right false 812500000000000000000000000
(.stop 95 t36261 t34935)
(.stop 95 t36261 t34936)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t36248 t34999)
(.stop 95 t36249 t34999))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36262 t35557)
(.stop 95 t36263 t35557))
(.stop 63 t36249 t35557))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36260 t35006)
(.stop 127 t36261 t35006))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36260 t34943)
(.stop 95 t36260 t35002))
(.stop 159 t36261 t35073))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t36260 t35019)
(.stop 127 t36260 t35021))
(.right false 937500000000000000000000000
(.stop 95 t36261 t35019)
(.stop 127 t36261 t35021)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36262 t35006)
(.stop 95 t36263 t35006))
(.stop 95 t36249 t35006))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36262 t35574)
(.stop 127 t36263 t35574))
(.stop 95 t36249 t35574))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t36258 t35030)
(.stop 95 t36259 t35030))
(.left false 312500000000000000000000000
(.stop 159 t36258 t35058)
(.stop 127 t36259 t35058)))
(.stop 63 t36242 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36241 t35033)
(.left false 312500000000000000000000000
(.stop 63 t36258 t35034)
(.stop 63 t36259 t35034)))
(.stop 47 t36242 t35589)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t36260 t35030)
(.stop 95 t36261 t35030))
(.left false 437500000000000000000000000
(.stop 95 t36260 t35058)
(.stop 95 t36261 t35058)))
(.stop 95 t36245 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36244 t35033)
(.stop 95 t36244 t35034))
(.stop 47 t36245 t35589))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t36351 t35118)
(.stop 95 t36351 t35119))
(.stop 47 t36351 t35063))
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t36243 t35118)
(.stop 63 t36243 t35119))
(.stop 47 t36243 t35063))))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t36258 t35035)
(.stop 95 t36258 t35038))
(.right true 708613281250000000000000000
(.stop 95 t36259 t35035)
(.stop 95 t36259 t35038)))
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t36258 t35039)
(.stop 95 t36258 t35051))
(.stop 159 t36258 t35059))
(.right true 708613281250000000000000000
(.stop 95 t36259 t35060)
(.stop 95 t36259 t35059))))
(.left false 312500000000000000000000000
(.stop 63 t36246 t35605)
(.stop 63 t36247 t35605)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t36258 t35061)
(.stop 95 t36259 t35061))
(.left false 312500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t36258 t35054)
(.stop 63 t36258 t35055))
(.right true 890644531250000000000000000
(.stop 95 t36259 t35054)
(.stop 63 t36259 t35055))))
(.stop 63 t36242 t35590)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t36260 t35110)
(.stop 95 t36261 t35110))
(.left false 437500000000000000000000000
(.stop 127 t36260 t35111)
(.stop 127 t36261 t35111)))
(.left true 503828125000000000000000000
(.stop 95 t36248 t35605)
(.stop 47 t36249 t35605)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t36244 t35052)
(.stop 63 t36244 t35053))
(.right true 890644531250000000000000000
(.stop 95 t36244 t35054)
(.stop 63 t36244 t35055)))
(.stop 63 t36245 t35590))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36241 t35064)
(.stop 31 t36242 t35064))
(.left true 412812500000000000000000000
(.stop 63 t36241 t35065)
(.stop 47 t36242 t35065)))
(.right false 937500000000000000000000000
(.stop 47 t36351 t35069)
(.stop 47 t36351 t35070)))
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36244 t35064)
(.stop 31 t36245 t35064))
(.left true 412812500000000000000000000
(.stop 63 t36244 t35065)
(.stop 47 t36245 t35065)))
(.stop 63 t36243 t35066))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t36266 t35586)
(.stop 47 t36267 t35586))
(.left true 795078125000000000000000000
(.stop 63 t36266 t35587)
(.stop 47 t36267 t35587)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t36264 t35586)
(.stop 47 t36265 t35586))
(.left true 795078125000000000000000000
(.stop 63 t36264 t35587)
(.stop 47 t36265 t35587))))
(.left false 375000000000000000000000000
(.stop 47 t36252 t35608)
(.stop 47 t36253 t35608)))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36354 t35591)
(.stop 23 t36354 t35592))
(.stop 31 t36353 t35606))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t36250 t35593)
(.stop 47 t36251 t35593))
(.stop 31 t36354 t35594))
(.stop 31 t36353 t35709)))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t36268 t35549)
(.stop 23 t36268 t35607))
(.stop 31 t36269 t35612))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t36270 t35549)
(.stop 23 t36270 t35607))
(.right true 631250000000000000000000000
(.stop 23 t36271 t35549)
(.stop 15 t36271 t35607))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t36268 t35608)
(.stop 23 t36269 t35608))
(.left true 2160312500000000000000000000
(.stop 23 t36268 t35609)
(.stop 15 t36269 t35609)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t36270 t35608)
(.stop 23 t36270 t35609))
(.right true 631250000000000000000000000
(.stop 23 t36271 t35608)
(.stop 15 t36271 t35609)))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t36273 t35612)
(.stop 15 t36274 t35612))
(.left true 3907812500000000000000000000
(.stop 23 t36275 t35612)
(.stop 15 t36276 t35612)))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 31 t36273 t36396)
(.stop 23 t36274 t36396))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t36275 t35608)
(.stop 15 t36275 t35609))
(.right true 631250000000000000000000000
(.stop 15 t36276 t35608)
(.stop 11 t36276 t35609)))))))
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t36349 t35127)
(.stop 23 t36350 t35127))
(.left true 631250000000000000000000000
(.stop 47 t36349 t35128)
(.stop 23 t36350 t35128)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36352 t35127)
(.stop 31 t36352 t35128))
(.stop 23 t36355 t35613)))
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36349 t35129)
(.stop 15 t36350 t35129))
(.left true 631250000000000000000000000
(.stop 23 t36349 t35130)
(.stop 15 t36350 t35130)))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36352 t35129)
(.stop 15 t36355 t35129))
(.left true 631250000000000000000000000
(.stop 23 t36352 t35130)
(.stop 15 t36355 t35130)))))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t36356 t35133)
(.stop 23 t36357 t35133))
(.left false 250000000000000000000000000
(.stop 23 t36356 t35134)
(.stop 23 t36357 t35134)))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t36356 t35135)
(.stop 15 t36357 t35135))
(.left false 250000000000000000000000000
(.stop 15 t36356 t35136)
(.stop 15 t36357 t35136)))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t36362 t35614)
(.stop 23 t36363 t35614))
(.left false 250000000000000000000000000
(.stop 11 t36272 t35614)
(.stop 15 t36365 t35614)))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t36364 t35131)
(.stop 15 t36364 t35132))
(.left false 250000000000000000000000000
(.stop 11 t36272 t35615)
(.stop 15 t36365 t35615)))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t36349 t35137)
(.stop 23 t36349 t35138))
(.stop 23 t36350 t35616))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t36352 t35137)
(.stop 23 t36352 t35138))
(.stop 23 t36355 t35616)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36349 t35139)
(.stop 15 t36350 t35139))
(.left true 631250000000000000000000000
(.stop 23 t36352 t35139)
(.stop 15 t36355 t35139))))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 63 t36349 t35140)
(.stop 31 t36349 t35141))
(.stop 23 t36350 t35617))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t36352 t35140)
(.stop 23 t36352 t35141))
(.stop 23 t36355 t35617)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t36349 t36227)
(.stop 23 t36349 t36228))
(.stop 15 t36350 t35142))
(.left true 631250000000000000000000000
(.stop 31 t36352 t35142)
(.stop 15 t36355 t35142)))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t36356 t36397)
(.stop 15 t36356 t36398))
(.left true 631250000000000000000000000
(.stop 15 t36352 t35143)
(.stop 11 t36355 t35143)))
(.left false 250000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 15 t36356 t35618)
(.stop 11 t36356 t35619))
(.right true 4435703125000000000000000000
(.stop 15 t36357 t35618)
(.stop 11 t36357 t35619))))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t36356 t35620)
(.stop 23 t36356 t35621))
(.right true 3416328125000000000000000000
(.stop 23 t36357 t35620)
(.stop 23 t36357 t35621)))
(.right true 4435703125000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t36356 t35147)
(.stop 15 t36357 t35147))
(.left false 250000000000000000000000000
(.stop 15 t36356 t35148)
(.stop 15 t36357 t35148))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.stop 15 t36362 t35622)
(.stop 23 t36362 t35623))
(.right false 875000000000000000000000000
(.stop 15 t36363 t35622)
(.stop 23 t36363 t35623)))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t36272 t35622)
(.stop 11 t36272 t35623))
(.left true 3907812500000000000000000000
(.stop 11 t36275 t35624)
(.stop 11 t36276 t35624))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t36364 t35143)
(.stop 11 t36364 t35144))
(.right true 3907812500000000000000000000
(.stop 11 t36364 t35145)
(.stop 15 t36364 t35146)))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t36272 t35625)
(.stop 11 t36365 t35625))
(.left false 250000000000000000000000000
(.stop 15 t36272 t35626)
(.right true 3907812500000000000000000000
(.stop 7 t36365 t35145)
(.stop 7 t36365 t35146))))))))))
(.right false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36277 t34790)
(.stop 63 t36278 t34790))
(.left true 412812500000000000000000000
(.stop 63 t36277 t34791)
(.stop 63 t36278 t34791)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36277 t34792)
(.stop 95 t36278 t34792))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t36277 t34794)
(.stop 47 t36277 t34795))
(.stop 95 t36278 t34793))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36281 t34790)
(.left true 503828125000000000000000000
(.stop 63 t36283 t34790)
(.stop 63 t36284 t34790)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t36281 t34824)
(.stop 47 t36281 t34825))
(.right true 503828125000000000000000000
(.stop 63 t36282 t34824)
(.stop 47 t36282 t34825))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t36281 t34826)
(.stop 95 t36281 t34827))
(.left true 503828125000000000000000000
(.stop 95 t36283 t34792)
(.stop 63 t36284 t34792)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t36281 t34828)
(.stop 63 t36281 t34829))
(.stop 63 t36281 t34795))
(.right true 503828125000000000000000000
(.stop 95 t36282 t34794)
(.stop 47 t36282 t34795))))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t36399 t34798)
(.right true 795078125000000000000000000
(.stop 47 t36399 t34831)
(.stop 47 t36399 t34832)))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36400 t34843)
(.stop 47 t36400 t34844))
(.right true 795078125000000000000000000
(.stop 63 t36400 t34831)
(.stop 47 t36400 t34832))))
(.right false 125000000000000000000000000
(.stop 47 t36401 t34834)
(.stop 47 t36401 t34835))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t36285 t34788)
(.stop 63 t36285 t34789))
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t36286 t34788)
(.stop 47 t36287 t34788))
(.left true 795078125000000000000000000
(.stop 63 t36286 t34789)
(.stop 47 t36287 t34789))))
(.left false 625000000000000000000000000
(.stop 31 t36290 t35511)
(.stop 47 t36291 t35511)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t36285 t34796)
(.stop 31 t36402 t34796))
(.stop 23 t36403 t34800))
(.stop 31 t36404 t35512))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t36277 t34847)
(.stop 95 t36277 t34848))
(.left true 503828125000000000000000000
(.stop 95 t36279 t34801)
(.stop 63 t36280 t34801)))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t36277 t34849)
(.right true 503828125000000000000000000
(.stop 95 t36277 t34850)
(.stop 63 t36277 t34851)))
(.right false 312500000000000000000000000
(.stop 63 t36278 t34849)
(.stop 95 t36278 t34811))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t36281 t34847)
(.stop 95 t36281 t34848))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36283 t34847)
(.stop 63 t36284 t34847))
(.left true 503828125000000000000000000
(.stop 95 t36283 t34848)
(.stop 63 t36284 t34848))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36281 t34809)
(.stop 63 t36281 t34810))
(.right true 503828125000000000000000000
(.stop 95 t36281 t34850)
(.stop 95 t36281 t34851)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t36282 t34809)
(.stop 47 t36282 t34810))
(.right true 503828125000000000000000000
(.stop 95 t36282 t34850)
(.stop 63 t36282 t34851))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36277 t34812)
(.stop 95 t36277 t34813))
(.left true 503828125000000000000000000
(.stop 95 t36279 t34804)
(.stop 63 t36280 t34804)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36277 t34814)
(.stop 95 t36277 t34815))
(.right false 437500000000000000000000000
(.stop 63 t36277 t34852)
(.stop 95 t36277 t34853)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t36279 t34805)
(.stop 47 t36280 t34805))
(.stop 63 t36278 t34806))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t36281 t34812)
(.stop 127 t36281 t34813))
(.left true 503828125000000000000000000
(.stop 127 t36283 t34804)
(.stop 95 t36284 t34804)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36281 t34814)
(.stop 127 t36281 t34815))
(.right false 437500000000000000000000000
(.stop 95 t36281 t34852)
(.stop 95 t36281 t34853)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36283 t34805)
(.stop 63 t36284 t34805))
(.stop 95 t36282 t34806))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t36277 t34819)
(.stop 47 t36278 t34819))
(.stop 47 t36399 t34820))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36281 t34819)
(.stop 47 t36282 t34819))
(.stop 47 t36400 t34820)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t36277 t34817)
(.stop 47 t36278 t34817))
(.stop 47 t36399 t34818))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t36281 t34868)
(.stop 63 t36281 t34869))
(.stop 47 t36282 t34817))
(.stop 63 t36400 t34818))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t36399 t34822)
(.stop 47 t36400 t34822))
(.left false 625000000000000000000000000
(.stop 47 t36399 t34823)
(.stop 47 t36400 t34823)))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t36288 t35513)
(.stop 47 t36289 t35513))
(.left true 795078125000000000000000000
(.stop 63 t36288 t34803)
(.stop 47 t36289 t34803)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t36286 t35513)
(.stop 47 t36287 t35513))
(.left true 795078125000000000000000000
(.stop 95 t36286 t34803)
(.stop 47 t36287 t34803))))
(.left false 625000000000000000000000000
(.stop 31 t36290 t35514)
(.stop 47 t36291 t35514)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t36285 t35515)
(.stop 47 t36402 t35515))
(.stop 23 t36403 t35517))
(.left false 625000000000000000000000000
(.stop 23 t36290 t35523)
(.stop 23 t36291 t35523))))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t36303 t34836)
(.stop 63 t36303 t34837))
(.left true 503828125000000000000000000
(.stop 95 t36304 t34790)
(.stop 63 t36305 t34790)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36303 t34824)
(.stop 63 t36303 t34825))
(.right true 503828125000000000000000000
(.stop 95 t36405 t34824)
(.stop 47 t36405 t34825))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t36303 t34826)
(.stop 95 t36303 t34827))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t36304 t34826)
(.stop 95 t36304 t34827))
(.stop 95 t36305 t34792)))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36303 t34828)
(.stop 63 t36303 t34840))
(.right true 503828125000000000000000000
(.stop 95 t36303 t34829)
(.stop 63 t36303 t34841)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t34794)
(.stop 47 t36305 t34794))
(.stop 63 t36405 t34795)))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t36312 t34836)
(.stop 95 t36312 t34837))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t36308 t34790)
(.stop 63 t36309 t34790))
(.left true 503828125000000000000000000
(.stop 95 t36310 t34790)
(.stop 63 t36311 t34790))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t36312 t34838)
(.stop 95 t36312 t34839))
(.right false 62500000000000000000000000
(.stop 63 t36312 t36406)
(.stop 63 t36312 t36407)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t36313 t34824)
(.stop 95 t36314 t34824))
(.stop 63 t36408 t34825))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34826)
(.stop 95 t36307 t34826))
(.left false 937500000000000000000000000
(.stop 95 t36306 t34827)
(.stop 95 t36307 t34827)))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36313 t34826)
(.left true 503828125000000000000000000
(.stop 63 t36310 t34826)
(.stop 63 t36311 t34826)))
(.left false 937500000000000000000000000
(.stop 127 t36313 t34827)
(.left true 503828125000000000000000000
(.stop 95 t36310 t34827)
(.stop 63 t36311 t34827)))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t36306 t34828)
(.stop 95 t36307 t34828))
(.stop 63 t36312 t34840))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34829)
(.stop 95 t36307 t34829))
(.left false 937500000000000000000000000
(.stop 63 t36306 t34841)
(.stop 63 t36307 t34841))))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t36313 t34828)
(.stop 63 t36313 t34829))
(.right false 187500000000000000000000000
(.stop 63 t36314 t34828)
(.stop 95 t36314 t34829)))
(.left false 937500000000000000000000000
(.stop 63 t36313 t34795)
(.stop 63 t36314 t34795)))))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t36409 t34843)
(.stop 47 t36409 t34844))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t36303 t34831)
(.stop 47 t36405 t34831))
(.stop 47 t36409 t34832)))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t36312 t34843)
(.stop 47 t36408 t34843))
(.stop 47 t36410 t34844))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t36312 t34831)
(.stop 47 t36408 t34831))
(.stop 47 t36410 t34832))))
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.stop 31 t36409 t34834)
(.stop 31 t36409 t34835))
(.right false 125000000000000000000000000
(.stop 47 t36410 t34834)
(.stop 47 t36410 t34835)))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t36317 t34790)
(.stop 47 t36317 t34791))
(.stop 47 t36318 t34788))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36317 t34792)
(.stop 47 t36317 t34793))
(.stop 47 t36318 t34789)))
(.left true 1231953125000000000000000000
(.stop 47 t36320 t35511)
(.stop 31 t36321 t35511)))
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36322 t34790)
(.stop 47 t36322 t34791))
(.stop 63 t36323 t34788))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36322 t34792)
(.stop 47 t36322 t34793))
(.stop 95 t36323 t34789)))
(.left true 1231953125000000000000000000
(.stop 47 t36326 t35511)
(.stop 31 t36327 t35511))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t36411 t34796)
(.stop 23 t36411 t34800))
(.stop 31 t36319 t35512))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36412 t34796)
(.stop 23 t36412 t34800))
(.stop 31 t36413 t35512)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 159 t36303 t34847)
(.left false 812500000000000000000000000
(.stop 95 t36414 t34848)
(.stop 95 t36415 t34848)))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t34847)
(.stop 63 t36305 t34847))
(.left true 503828125000000000000000000
(.stop 95 t36304 t34848)
(.stop 95 t36305 t34848))))
(.right false 312500000000000000000000000
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t36303 t34809)
(.stop 95 t36303 t34810))
(.right true 503828125000000000000000000
(.stop 95 t36405 t34809)
(.stop 63 t36405 t34810)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 255 t36303 t34850)
(.stop 127 t36303 t34851))
(.right true 503828125000000000000000000
(.stop 127 t36405 t34850)
(.stop 63 t36405 t34851)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34847)
(.stop 95 t36307 t34847))
(.left false 937500000000000000000000000
(.stop 127 t36306 t34848)
(.stop 127 t36307 t34848)))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t36313 t34847)
(.left true 503828125000000000000000000
(.stop 95 t36310 t34847)
(.stop 63 t36311 t34847)))
(.left true 503828125000000000000000000
(.stop 95 t36315 t34848)
(.stop 95 t36316 t34848))))
(.right false 312500000000000000000000000
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34809)
(.stop 95 t36307 t34809))
(.left false 937500000000000000000000000
(.stop 95 t36306 t34810)
(.stop 95 t36307 t34810)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36313 t34809)
(.stop 95 t36314 t34809))
(.stop 63 t36408 t34810)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34850)
(.stop 95 t36307 t34850))
(.left false 937500000000000000000000000
(.stop 95 t36306 t34851)
(.stop 95 t36307 t34851)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36313 t34850)
(.stop 95 t36314 t34850))
(.stop 95 t36408 t34851))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t36414 t34812)
(.stop 127 t36415 t34812))
(.stop 159 t36303 t34813))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36304 t34812)
(.stop 95 t36304 t34813))
(.stop 95 t36305 t34804)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 191 t36303 t34814)
(.left false 812500000000000000000000000
(.stop 95 t36414 t34815)
(.stop 95 t36415 t34815)))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t36414 t34852)
(.stop 95 t36415 t34852))
(.left false 812500000000000000000000000
(.stop 95 t36414 t34853)
(.stop 95 t36415 t34853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 159 t36405 t34814)
(.stop 127 t36405 t34815))
(.right false 437500000000000000000000000
(.stop 63 t36405 t34852)
(.stop 95 t36405 t34853)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t36306 t34812)
(.stop 127 t36307 t34812))
(.left false 937500000000000000000000000
(.stop 127 t36306 t34813)
(.stop 127 t36307 t34813)))
(.right false 437500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36315 t34812)
(.stop 95 t36316 t34812))
(.left true 503828125000000000000000000
(.stop 95 t36315 t34813)
(.stop 95 t36316 t34813))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34814)
(.stop 127 t36307 t34814))
(.left false 937500000000000000000000000
(.stop 127 t36306 t34815)
(.stop 127 t36307 t34815)))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36306 t34852)
(.stop 127 t36307 t34852))
(.left false 937500000000000000000000000
(.stop 127 t36306 t34853)
(.stop 127 t36307 t34853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36313 t34814)
(.stop 95 t36314 t34814))
(.left true 503828125000000000000000000
(.stop 95 t36315 t34815)
(.stop 63 t36316 t34815)))
(.right false 437500000000000000000000000
(.stop 95 t36408 t34852)
(.stop 95 t36408 t34853)))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36317 t34801)
(.stop 47 t36317 t34802))
(.stop 47 t36318 t35513))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36317 t34804)
(.stop 47 t36317 t34865))
(.stop 47 t36318 t34803)))
(.right false 375000000000000000000000000
(.stop 47 t36319 t35513)
(.stop 47 t36319 t34803)))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36322 t34801)
(.stop 63 t36322 t34802))
(.stop 127 t36323 t35513))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36322 t34804)
(.stop 63 t36322 t34865))
(.stop 95 t36323 t34803)))
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t36326 t35513)
(.stop 31 t36327 t35513))
(.left true 1231953125000000000000000000
(.stop 47 t36326 t34803)
(.stop 31 t36327 t34803))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 47 t36303 t34866)
(.stop 63 t36303 t34867))
(.stop 47 t36405 t34819))
(.stop 47 t36409 t34820))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t36312 t34866)
(.stop 63 t36312 t34867))
(.stop 47 t36408 t34819))
(.left true 412812500000000000000000000
(.stop 47 t36312 t34820)
(.stop 47 t36408 t34820))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t36303 t34868)
(.stop 95 t36303 t34869))
(.stop 63 t36405 t34817))
(.left true 412812500000000000000000000
(.stop 47 t36303 t34818)
(.stop 47 t36405 t34818)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t36312 t34868)
(.stop 95 t36312 t34869))
(.stop 63 t36408 t34817))
(.left true 412812500000000000000000000
(.stop 63 t36312 t34818)
(.stop 47 t36408 t34818)))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t36409 t34822)
(.stop 47 t36410 t34822))
(.left false 875000000000000000000000000
(.stop 63 t36409 t34823)
(.right true 1231953125000000000000000000
(.stop 47 t36410 t34872)
(.stop 31 t36410 t34873)))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t36411 t35515)
(.stop 23 t36319 t35515))
(.stop 31 t36416 t35517))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t36412 t34816)
(.stop 47 t36412 t35687))
(.stop 23 t36413 t35515))
(.left true 995312500000000000000000000
(.stop 23 t36412 t35517)
(.stop 23 t36413 t35517))))))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t36401 t34874)
(.stop 23 t36401 t34875))
(.right true 2160312500000000000000000000
(.stop 23 t36417 t34874)
(.stop 15 t36417 t34875)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t36401 t35692)
(.stop 23 t36401 t35693))
(.stop 23 t36417 t34876))
(.left true 631250000000000000000000000
(.stop 23 t36401 t34877)
(.stop 15 t36417 t34877))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t36418 t34874)
(.stop 23 t36418 t34875))
(.right true 2160312500000000000000000000
(.stop 31 t36419 t34874)
(.stop 23 t36419 t34875)))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t36418 t35692)
(.stop 31 t36418 t35693))
(.stop 23 t36418 t34877))
(.right true 2160312500000000000000000000
(.left false 875000000000000000000000000
(.stop 23 t36416 t34876)
(.stop 23 t36420 t34876))
(.stop 23 t36419 t34877)))))
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 31 t36421 t34878)
(.stop 23 t36421 t34879))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36401 t34881)
(.stop 15 t36417 t34881))
(.left true 631250000000000000000000000
(.stop 15 t36401 t34882)
(.stop 11 t36417 t34882))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36418 t34878)
(.stop 15 t36419 t34878))
(.left true 631250000000000000000000000
(.stop 15 t36418 t34879)
(.stop 15 t36419 t34879)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36418 t34881)
(.stop 15 t36419 t34881))
(.left true 631250000000000000000000000
(.stop 15 t36418 t34882)
(.stop 15 t36419 t34882)))))))
(.left false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t36328 t35530)
(.right true 631250000000000000000000000
(.stop 23 t36329 t35511)
(.stop 23 t36329 t35512)))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t36328 t35514)
(.stop 23 t36329 t35514))
(.stop 23 t36422 t35523)))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t36331 t35530)
(.stop 23 t36331 t35531))
(.right false 250000000000000000000000000
(.stop 23 t36332 t35530)
(.stop 23 t36332 t35531))))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t36335 t35533)
(.right false 250000000000000000000000000
(.stop 15 t36336 t35530)
(.stop 15 t36336 t35531)))
(.left false 625000000000000000000000000
(.stop 15 t36337 t35533)
(.right false 250000000000000000000000000
(.stop 15 t36338 t35530)
(.stop 15 t36338 t35531)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t36423 t35536)
(.stop 23 t36423 t35537))
(.right false 250000000000000000000000000
(.stop 11 t36423 t35540)
(.stop 15 t36423 t35545)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t36333 t35542)
(.stop 11 t36334 t35542))
(.right false 250000000000000000000000000
(.stop 11 t36424 t35540)
(.left true 3907812500000000000000000000
(.stop 11 t36333 t35545)
(.stop 11 t36334 t35545))))))
(.left true 2961250000000000000000000000
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t36339 t35511)
(.stop 23 t36339 t35512))
(.right true 631250000000000000000000000
(.stop 23 t36339 t35514)
(.stop 23 t36339 t35523)))
(.right false 250000000000000000000000000
(.stop 23 t36340 t35530)
(.right true 631250000000000000000000000
(.stop 23 t36340 t35514)
(.stop 15 t36340 t35523))))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t36341 t35511)
(.stop 23 t36341 t35512))
(.right true 631250000000000000000000000
(.stop 31 t36341 t35514)
(.stop 23 t36341 t35523)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t36342 t35511)
(.stop 15 t36342 t35512))
(.right true 631250000000000000000000000
(.stop 23 t36342 t35514)
(.stop 15 t36342 t35523)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t36425 t35536)
(.stop 15 t36425 t35537))
(.right false 250000000000000000000000000
(.stop 23 t36426 t35536)
(.stop 23 t36426 t35537)))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t36425 t35540)
(.stop 11 t36426 t35540))
(.left false 875000000000000000000000000
(.stop 11 t36425 t35545)
(.stop 15 t36426 t35545)))))
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t36343 t35530)
(.stop 23 t36343 t35531))
(.left true 4435703125000000000000000000
(.stop 15 t36427 t35533)
(.stop 15 t36428 t35533)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.left true 3416328125000000000000000000
(.stop 15 t36429 t35530)
(.stop 15 t36430 t35530))
(.left true 3416328125000000000000000000
(.stop 15 t36429 t35531)
(.stop 15 t36430 t35531)))
(.left true 4435703125000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t36347 t35530)
(.stop 15 t36347 t35531))
(.left false 937500000000000000000000000
(.stop 11 t36431 t35533)
(.stop 15 t36432 t35533)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t36343 t35542)
(.stop 11 t36344 t35542))
(.left true 3907812500000000000000000000
(.stop 11 t36345 t35542)
(.stop 15 t36346 t35542)))
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t36433 t35540)
(.stop 15 t36433 t35545))
(.left true 3907812500000000000000000000
(.stop 15 t36345 t35543)
(.right false 250000000000000000000000000
(.stop 7 t36346 t35540)
(.stop 7 t36346 t35545)))))))))
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t36277 t34916)
(.stop 127 t36277 t34918))
(.left true 503828125000000000000000000
(.stop 95 t36279 t34883)
(.stop 63 t36280 t34883)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t36277 t34885)
(.stop 127 t36277 t34886))
(.right false 562500000000000000000000000
(.stop 95 t36277 t34895)
(.stop 95 t36277 t34896)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36279 t34894)
(.stop 63 t36280 t34894))
(.stop 95 t36278 t34887))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t36281 t34916)
(.stop 127 t36281 t34918))
(.left true 503828125000000000000000000
(.stop 127 t36283 t34883)
(.stop 95 t36284 t34883)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t36281 t34885)
(.stop 127 t36281 t34886))
(.right false 562500000000000000000000000
(.stop 127 t36281 t34895)
(.stop 127 t36281 t34896)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36283 t34894)
(.stop 63 t36284 t34894))
(.stop 95 t36282 t34887)))))
(.left false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t36292 t34888)
(.stop 127 t36293 t34888))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t36277 t34892)
(.stop 127 t36277 t34893))
(.right false 687500000000000000000000000
(.stop 127 t36277 t34890)
(.stop 127 t36277 t34891))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36279 t34888)
(.stop 95 t36280 t34888))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36279 t34889)
(.stop 95 t36279 t34899))
(.stop 63 t36280 t35546))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t36281 t34897)
(.stop 127 t36281 t34898))
(.left true 503828125000000000000000000
(.stop 127 t36283 t34888)
(.stop 95 t36284 t34888)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t36281 t34892)
(.stop 127 t36281 t34893))
(.right false 687500000000000000000000000
(.stop 127 t36281 t34890)
(.stop 127 t36281 t34891)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36283 t34889)
(.stop 63 t36284 t34889))
(.stop 127 t36282 t34899))))))
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t36288 t35547)
(.stop 47 t36289 t35547))
(.left true 795078125000000000000000000
(.stop 63 t36288 t35548)
(.stop 47 t36289 t35548)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t36286 t35547)
(.stop 47 t36287 t35547))
(.left true 795078125000000000000000000
(.stop 95 t36286 t35548)
(.stop 47 t36287 t35548))))
(.left false 625000000000000000000000000
(.stop 47 t36290 t35549)
(.right false 625000000000000000000000000
(.stop 47 t36291 t35547)
(.stop 47 t36291 t35548)))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t36277 t34906)
(.stop 95 t36277 t34907))
(.stop 47 t36278 t34900))
(.left true 412812500000000000000000000
(.stop 63 t36277 t34901)
(.stop 47 t36278 t34901)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t36281 t34906)
(.stop 95 t36281 t34907))
(.stop 63 t36282 t34900))
(.left true 412812500000000000000000000
(.stop 63 t36281 t34901)
(.stop 47 t36282 t34901))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t36277 t34903)
(.stop 95 t36277 t34904))
(.stop 63 t36278 t34902))
(.left true 412812500000000000000000000
(.stop 95 t36277 t34905)
(.stop 47 t36278 t34905)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t36281 t34903)
(.stop 95 t36281 t34904))
(.stop 63 t36282 t34902))
(.left true 412812500000000000000000000
(.stop 95 t36281 t34905)
(.stop 47 t36282 t34905)))))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36399 t34911)
(.stop 31 t36399 t34912))
(.right true 1231953125000000000000000000
(.stop 47 t36400 t34911)
(.stop 31 t36400 t34912)))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36399 t34913)
(.stop 31 t36399 t34914))
(.right true 1231953125000000000000000000
(.stop 47 t36400 t34913)
(.stop 31 t36400 t34914)))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t36285 t35552)
(.right false 625000000000000000000000000
(.stop 31 t36402 t35550)
(.stop 31 t36402 t35551)))
(.stop 31 t36403 t35554))
(.right true 995312500000000000000000000
(.stop 31 t36404 t35552)
(.stop 23 t36404 t35554)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t36292 t34999)
(.stop 127 t36293 t34999))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t36292 t35555)
(.stop 127 t36293 t35555))
(.right false 812500000000000000000000000
(.stop 127 t36277 t34935)
(.stop 159 t36277 t34936))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t36279 t34999)
(.stop 95 t36280 t34999))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36279 t35555)
(.stop 95 t36279 t35556))
(.stop 95 t36280 t35557))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t36292 t35006)
(.stop 127 t36293 t35006))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t36292 t35073)
(.stop 127 t36293 t35073))
(.right false 937500000000000000000000000
(.stop 191 t36277 t35019)
(.stop 159 t36277 t35021))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 159 t36279 t35006)
(.stop 95 t36280 t35006))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t36279 t35073)
(.stop 95 t36279 t35604))
(.stop 95 t36280 t35574)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 159 t36281 t34999)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t36281 t34933)
(.stop 127 t36281 t34934))
(.right false 812500000000000000000000000
(.stop 127 t36281 t34935)
(.stop 127 t36281 t34936))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t36283 t34999)
(.stop 95 t36284 t34999))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36283 t35555)
(.stop 95 t36283 t35556))
(.stop 95 t36284 t35557))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t36281 t35006)
(.right true 503828125000000000000000000
(.stop 159 t36281 t35073)
(.right false 937500000000000000000000000
(.stop 127 t36281 t35019)
(.stop 127 t36281 t35021))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t36283 t35006)
(.stop 95 t36284 t35006))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36283 t35073)
(.stop 95 t36283 t35604))
(.stop 95 t36284 t35574))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t36277 t35030)
(.stop 159 t36277 t35058))
(.stop 95 t36278 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36277 t35033)
(.stop 95 t36277 t35034))
(.stop 47 t36278 t35589)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t36281 t35030)
(.stop 127 t36281 t35058))
(.stop 95 t36282 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36281 t35033)
(.stop 95 t36281 t35034))
(.stop 47 t36282 t35589))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t36277 t35110)
(.stop 159 t36277 t35111))
(.stop 95 t36278 t35605))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36277 t35061)
(.stop 95 t36277 t35117))
(.stop 63 t36278 t35590)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t36281 t35110)
(.stop 127 t36281 t35111))
(.stop 95 t36282 t35605))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36281 t35061)
(.stop 95 t36281 t35117))
(.stop 63 t36282 t35590)))))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t36399 t35118)
(.stop 63 t36399 t35119))
(.stop 47 t36399 t35063))
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t36400 t35118)
(.stop 63 t36400 t35119))
(.stop 47 t36400 t35063)))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36399 t35064)
(.left true 412812500000000000000000000
(.stop 63 t36277 t35065)
(.stop 47 t36278 t35065)))
(.stop 47 t36399 t35066))
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t36400 t35064)
(.stop 95 t36400 t35065))
(.stop 47 t36400 t35066))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t36288 t35586)
(.stop 47 t36289 t35586))
(.left true 795078125000000000000000000
(.stop 127 t36288 t35587)
(.stop 47 t36289 t35587)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36286 t34999)
(.stop 47 t36286 t35557))
(.stop 47 t36287 t35586))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36286 t35006)
(.stop 63 t36286 t35574))
(.stop 47 t36287 t35587))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.stop 31 t36290 t35586)
(.stop 47 t36290 t35587))
(.right false 875000000000000000000000000
(.stop 47 t36291 t35586)
(.stop 47 t36291 t35587))))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t36285 t35591)
(.stop 47 t36402 t35591))
(.stop 23 t36403 t35592))
(.left false 625000000000000000000000000
(.stop 23 t36290 t35606)
(.stop 23 t36291 t35606)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t36285 t35593)
(.stop 47 t36402 t35593))
(.stop 31 t36403 t35594))
(.right true 995312500000000000000000000
(.stop 23 t36404 t35593)
(.stop 23 t36404 t35594)))))))
(.right false 750000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t36303 t34916)
(.stop 127 t36303 t34918))
(.left true 503828125000000000000000000
(.stop 127 t36304 t34883)
(.stop 95 t36305 t34883)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 255 t36303 t34885)
(.stop 159 t36303 t34886))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t36414 t34895)
(.stop 95 t36415 t34895))
(.stop 159 t36303 t34896)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t34894)
(.stop 63 t36305 t34894))
(.left true 503828125000000000000000000
(.stop 95 t36304 t34887)
(.stop 47 t36305 t34887)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t36312 t34916)
(.stop 127 t36312 t34918))
(.left true 503828125000000000000000000
(.stop 159 t36315 t34883)
(.stop 127 t36316 t34883)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t36306 t34885)
(.stop 127 t36307 t34885))
(.stop 255 t36312 t34886))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t36306 t34895)
(.stop 127 t36307 t34895))
(.left false 937500000000000000000000000
(.stop 95 t36306 t34896)
(.stop 127 t36307 t34896))))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t36315 t34894)
(.stop 95 t36316 t34894))
(.right false 562500000000000000000000000
(.stop 95 t36408 t34895)
(.stop 95 t36408 t34896))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 191 t36303 t34888)
(.left true 503828125000000000000000000
(.stop 127 t36304 t34888)
(.stop 95 t36305 t34888)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t36303 t34892)
(.stop 127 t36303 t34893))
(.right false 687500000000000000000000000
(.stop 127 t36303 t34890)
(.stop 127 t36303 t34891)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t34889)
(.stop 95 t36305 t34889))
(.left true 503828125000000000000000000
(.stop 95 t36304 t34899)
(.stop 63 t36305 t34899)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 191 t36312 t34888)
(.left true 503828125000000000000000000
(.stop 127 t36315 t34888)
(.stop 95 t36316 t34888)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t36312 t34892)
(.stop 127 t36312 t34893))
(.right false 687500000000000000000000000
(.stop 159 t36312 t34890)
(.stop 159 t36312 t34891)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36315 t34889)
(.stop 95 t36316 t34889))
(.left true 503828125000000000000000000
(.stop 95 t36315 t34899)
(.stop 63 t36316 t34899)))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36317 t34883)
(.stop 63 t36317 t34884))
(.stop 63 t36318 t35547))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t36317 t34888)
(.stop 63 t36317 t35546))
(.stop 63 t36318 t35548)))
(.right false 625000000000000000000000000
(.stop 47 t36319 t35547)
(.stop 47 t36319 t35548)))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36322 t34883)
(.stop 63 t36322 t34884))
(.stop 63 t36323 t35547))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36322 t34888)
(.stop 63 t36322 t35546))
(.stop 63 t36323 t35548)))
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t36326 t35547)
(.stop 31 t36327 t35547))
(.left true 1231953125000000000000000000
(.stop 47 t36326 t35548)
(.stop 31 t36327 t35548))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t36303 t34906)
(.stop 95 t36303 t34907))
(.stop 63 t36405 t34900))
(.left true 412812500000000000000000000
(.stop 63 t36303 t34901)
(.stop 47 t36405 t34901)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t36312 t34906)
(.stop 127 t36312 t34907))
(.stop 63 t36408 t34900))
(.left true 412812500000000000000000000
(.stop 63 t36312 t34901)
(.stop 47 t36408 t34901))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t36303 t34903)
(.stop 127 t36303 t34904))
(.stop 63 t36405 t34902))
(.left true 412812500000000000000000000
(.stop 95 t36303 t34905)
(.stop 47 t36405 t34905)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t36312 t34903)
(.stop 127 t36312 t34904))
(.stop 95 t36408 t34902))
(.left true 412812500000000000000000000
(.stop 95 t36312 t34905)
(.stop 47 t36408 t34905)))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36409 t34911)
(.stop 31 t36409 t34912))
(.right true 1231953125000000000000000000
(.stop 47 t36410 t34911)
(.stop 31 t36410 t34912)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36409 t34913)
(.stop 31 t36409 t34914))
(.right true 1231953125000000000000000000
(.stop 63 t36410 t34913)
(.stop 31 t36410 t34914)))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36411 t35550)
(.stop 47 t36411 t35551))
(.stop 23 t36319 t35552))
(.left true 995312500000000000000000000
(.stop 23 t36411 t35554)
(.stop 15 t36319 t35554)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t36412 t35550)
(.stop 47 t36412 t35551))
(.stop 23 t36413 t35552))
(.left true 995312500000000000000000000
(.stop 31 t36412 t35554)
(.stop 23 t36413 t35554))))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t36303 t34999)
(.left true 503828125000000000000000000
(.stop 127 t36304 t34999)
(.stop 95 t36305 t34999)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 191 t36303 t35555)
(.right false 812500000000000000000000000
(.stop 127 t36303 t34935)
(.stop 127 t36303 t34936)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t35555)
(.stop 95 t36305 t35555))
(.stop 127 t36405 t35556))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t36303 t35006)
(.right true 503828125000000000000000000
(.stop 127 t36303 t35073)
(.right false 937500000000000000000000000
(.stop 127 t36303 t35019)
(.stop 127 t36303 t35021))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t36304 t35006)
(.stop 95 t36305 t35006))
(.left true 503828125000000000000000000
(.stop 127 t36304 t35574)
(.stop 95 t36305 t35574)))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t36312 t34999)
(.stop 159 t36408 t34999))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 191 t36312 t35555)
(.right false 812500000000000000000000000
(.stop 127 t36312 t34935)
(.stop 127 t36312 t34936)))
(.right true 503828125000000000000000000
(.stop 127 t36408 t35555)
(.stop 127 t36408 t35556))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t36312 t35006)
(.stop 127 t36408 t35006))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t36312 t35073)
(.stop 255 t36312 t35604))
(.right true 503828125000000000000000000
(.stop 127 t36408 t35073)
(.stop 95 t36408 t35604))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t36303 t35030)
(.stop 95 t36303 t35058))
(.stop 95 t36405 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36303 t35033)
(.stop 95 t36303 t35034))
(.stop 47 t36405 t35589)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t36312 t35030)
(.stop 95 t36312 t35058))
(.stop 95 t36408 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t36312 t35033)
(.stop 95 t36312 t35034))
(.stop 47 t36408 t35589))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36303 t35110)
(.stop 95 t36303 t35111))
(.stop 95 t36405 t35605))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36303 t35061)
(.stop 95 t36303 t35117))
(.stop 63 t36405 t35590)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36312 t35110)
(.stop 95 t36312 t35111))
(.stop 95 t36408 t35605))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t36312 t35061)
(.stop 95 t36312 t35117))
(.stop 63 t36408 t35590)))))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 95 t36409 t35062)
(.stop 47 t36409 t35063))
(.right true 1231953125000000000000000000
(.stop 95 t36410 t35062)
(.stop 47 t36410 t35063)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t36409 t35064)
(.stop 63 t36409 t35065))
(.stop 47 t36409 t35066))
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t36410 t35064)
(.stop 63 t36410 t35065))
(.stop 47 t36410 t35066))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36317 t34999)
(.stop 63 t36317 t35557))
(.stop 63 t36318 t35586))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36317 t35006)
(.stop 63 t36317 t35574))
(.stop 63 t36318 t35587)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36322 t34999)
(.stop 63 t36322 t35557))
(.stop 63 t36323 t35586))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t36322 t35006)
(.stop 63 t36322 t35574))
(.stop 63 t36323 t35587))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t36319 t35586)
(.stop 47 t36319 t35587))
(.right false 875000000000000000000000000
(.stop 63 t36413 t35586)
(.left true 1231953125000000000000000000
(.stop 47 t36326 t35587)
(.stop 31 t36327 t35587)))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36411 t35591)
(.stop 23 t36411 t35592))
(.stop 31 t36319 t35606))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t36411 t35593)
(.stop 23 t36319 t35593))
(.stop 47 t36416 t35594)))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36412 t35591)
(.stop 23 t36412 t35592))
(.stop 31 t36413 t35606))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36412 t35593)
(.stop 23 t36412 t35594))
(.stop 31 t36413 t35709))))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36401 t35127)
(.stop 31 t36401 t35128))
(.stop 31 t36417 t35613))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t36401 t35129)
(.stop 23 t36401 t35130))
(.stop 15 t36417 t35711)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36418 t35127)
(.left false 875000000000000000000000000
(.stop 31 t36409 t35128)
(.stop 31 t36410 t35128)))
(.left false 875000000000000000000000000
(.stop 23 t36416 t35613)
(.stop 23 t36420 t35613)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t36418 t35129)
(.stop 23 t36418 t35130))
(.stop 23 t36419 t35711))))
(.left false 750000000000000000000000000
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36421 t35133)
(.left true 631250000000000000000000000
(.stop 15 t36401 t35134)
(.stop 11 t36417 t35134)))
(.right false 625000000000000000000000000
(.stop 15 t36421 t35135)
(.left true 631250000000000000000000000
(.stop 11 t36401 t35136)
(.stop 11 t36417 t35136))))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36418 t35131)
(.stop 15 t36419 t35131))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t36418 t35135)
(.stop 11 t36419 t35135))
(.left true 631250000000000000000000000
(.stop 11 t36418 t35136)
(.stop 11 t36419 t35136))))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t36401 t35137)
(.stop 23 t36401 t35138))
(.stop 23 t36417 t35616))
(.left true 631250000000000000000000000
(.stop 23 t36401 t35139)
(.stop 15 t36417 t35139)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t36401 t35140)
(.stop 23 t36401 t35141))
(.stop 23 t36417 t35617))
(.left true 631250000000000000000000000
(.stop 31 t36401 t35142)
(.stop 15 t36417 t35142))))
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t36409 t35616)
(.stop 31 t36410 t35616))
(.left false 875000000000000000000000000
(.stop 23 t36416 t35616)
(.stop 23 t36420 t35616)))
(.left true 631250000000000000000000000
(.stop 23 t36418 t35139)
(.stop 15 t36419 t35139)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t36418 t35140)
(.stop 23 t36418 t35141))
(.left false 875000000000000000000000000
(.stop 23 t36416 t35617)
(.stop 23 t36420 t35617)))
(.left true 631250000000000000000000000
(.stop 31 t36418 t35142)
(.stop 23 t36419 t35142)))))
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36401 t35143)
(.stop 11 t36417 t35143))
(.left true 631250000000000000000000000
(.stop 15 t36401 t35144)
(.stop 11 t36417 t35144)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36401 t35145)
(.stop 15 t36417 t35145))
(.right true 4435703125000000000000000000
(.stop 47 t36421 t35147)
(.left true 631250000000000000000000000
(.stop 11 t36401 t35148)
(.stop 11 t36417 t35148)))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36418 t35143)
(.stop 15 t36419 t35143))
(.left true 631250000000000000000000000
(.stop 11 t36418 t35144)
(.stop 11 t36419 t35144)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36418 t35145)
(.stop 15 t36419 t35145))
(.left true 631250000000000000000000000
(.stop 15 t36418 t35146)
(.stop 15 t36419 t35146))))))))
(.left false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t36328 t35549)
(.stop 23 t36329 t35549))
(.stop 23 t36422 t35607))
(.left false 625000000000000000000000000
(.stop 23 t36331 t35612)
(.right true 631250000000000000000000000
(.stop 15 t36332 t35549)
(.stop 15 t36332 t35607))))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t36328 t35608)
(.stop 23 t36329 t35608))
(.right false 875000000000000000000000000
(.stop 23 t36422 t35606)
(.stop 23 t36422 t35709)))
(.right true 631250000000000000000000000
(.stop 23 t36330 t35608)
(.stop 23 t36330 t35609))))
(.right false 750000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t36335 t35612)
(.stop 15 t36336 t35612))
(.left false 625000000000000000000000000
(.stop 15 t36337 t35612)
(.stop 15 t36338 t35612)))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t36335 t35608)
(.stop 11 t36335 t35609))
(.right true 631250000000000000000000000
(.stop 15 t36336 t35608)
(.stop 11 t36336 t35609)))
(.left false 625000000000000000000000000
(.stop 23 t36337 t36396)
(.right true 631250000000000000000000000
(.stop 11 t36338 t35608)
(.stop 11 t36338 t35609))))))
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t36422 t35614)
(.stop 11 t36330 t35614))
(.right true 3907812500000000000000000000
(.stop 11 t36423 t35131)
(.stop 11 t36423 t35132)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t36333 t35614)
(.stop 11 t36334 t35614))
(.left true 3907812500000000000000000000
(.stop 11 t36333 t35615)
(.stop 11 t36334 t35615))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.stop 23 t36423 t35622)
(.right true 2160312500000000000000000000
(.stop 15 t36423 t35617)
(.stop 11 t36423 t35142)))
(.left true 3907812500000000000000000000
(.stop 11 t36333 t35624)
(.stop 11 t36334 t35624)))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t36423 t35143)
(.stop 11 t36423 t35144))
(.right true 3907812500000000000000000000
(.stop 11 t36423 t35145)
(.stop 11 t36423 t35146)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t36424 t35143)
(.stop 7 t36424 t35144))
(.right true 3907812500000000000000000000
(.stop 11 t36424 t35145)
(.stop 11 t36424 t35146)))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t36339 t35549)
(.stop 23 t36339 t35607))
(.right true 631250000000000000000000000
(.stop 15 t36340 t35549)
(.stop 15 t36340 t35607)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t36341 t35549)
(.stop 23 t36341 t35607))
(.right true 631250000000000000000000000
(.stop 23 t36342 t35549)
(.stop 15 t36342 t35607))))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t36339 t35608)
(.stop 23 t36339 t35609))
(.right true 631250000000000000000000000
(.stop 15 t36340 t35608)
(.stop 15 t36340 t35609)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t36341 t35608)
(.stop 31 t36341 t35609))
(.right true 631250000000000000000000000
(.stop 23 t36342 t35608)
(.stop 15 t36342 t35609)))))
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t36343 t35612)
(.left true 4435703125000000000000000000
(.stop 11 t36427 t35612)
(.stop 11 t36428 t35612)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t36345 t35549)
(.stop 11 t36345 t35607))
(.left true 4435703125000000000000000000
(.stop 15 t36347 t35612)
(.stop 15 t36348 t35612))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t36343 t35608)
(.stop 11 t36343 t35609))
(.right true 631250000000000000000000000
(.stop 11 t36344 t35608)
(.stop 11 t36344 t35609)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t36345 t35608)
(.stop 15 t36345 t35609))
(.right true 631250000000000000000000000
(.stop 15 t36346 t35608)
(.stop 15 t36346 t35609))))))
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.stop 23 t36425 t35614)
(.left true 2160312500000000000000000000
(.stop 11 t36341 t35614)
(.stop 11 t36342 t35614)))
(.right true 3907812500000000000000000000
(.stop 15 t36434 t35131)
(.stop 23 t36434 t35132)))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t36343 t35614)
(.stop 11 t36344 t35614))
(.left true 3907812500000000000000000000
(.stop 11 t36345 t35614)
(.stop 11 t36346 t35614)))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t36343 t35615)
(.stop 7 t36344 t35615))
(.left true 3907812500000000000000000000
(.stop 11 t36345 t35615)
(.stop 11 t36346 t35615)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 15 t36425 t35622)
(.stop 23 t36425 t35623))
(.right false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t36341 t35622)
(.stop 11 t36342 t35622))
(.left true 2160312500000000000000000000
(.stop 11 t36341 t35623)
(.stop 11 t36342 t35623))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t36434 t35143)
(.stop 11 t36434 t35144))
(.right true 3907812500000000000000000000
(.stop 15 t36434 t35145)
(.left false 875000000000000000000000000
(.stop 7 t36425 t35146)
(.stop 11 t36426 t35146)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t36343 t35624)
(.stop 11 t36344 t35624))
(.left true 3907812500000000000000000000
(.stop 11 t36345 t35624)
(.right false 875000000000000000000000000
(.stop 7 t36346 t35622)
(.stop 7 t36346 t35623))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t36343 t35625)
(.stop 7 t36344 t35625))
(.right true 3907812500000000000000000000
(.stop 7 t36433 t35145)
(.stop 7 t36433 t35146)))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t36345 t35625)
(.stop 7 t36346 t35625))
(.left true 3907812500000000000000000000
(.stop 7 t36345 t35626)
(.stop 7 t36346 t35626))))))))))))

theorem tree00_ok : Route.test 92 359 61533157171732 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R068
