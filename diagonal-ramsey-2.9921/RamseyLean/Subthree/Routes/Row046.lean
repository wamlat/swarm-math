import Subthree.CheckedTree
import Subthree.Sides.Part276
import Subthree.Sides.Part277
import Subthree.Sides.Part278
import Subthree.Sides.Part279
import Subthree.Sides.Part280
import Subthree.Sides.Part281
import Subthree.Sides.Part282
import Subthree.Sides.Part283
import Subthree.Sides.Part300
import Subthree.Sides.Part301
import Subthree.Sides.Part302
import Subthree.Sides.Part303

/-! All 2722 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R046
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,12,10,0,87144193,61322280342279⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,0⟩
def gy : Grid := ⟨200,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,235000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,235000000000000000000000000,0,285000000000000000000000000,0,755000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,755000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t23747 : Card gx false := ⟨Group300.side23747,Group300.side23747_sound⟩
def t21161 : Card gy true := ⟨Group276.side21161,Group276.side21161_sound⟩
def t23748 : Card gx false := ⟨Group300.side23748,Group300.side23748_sound⟩
def t21163 : Card gy true := ⟨Group276.side21163,Group276.side21163_sound⟩
def t23749 : Card gx false := ⟨Group300.side23749,Group300.side23749_sound⟩
def t23750 : Card gx false := ⟨Group300.side23750,Group300.side23750_sound⟩
def t23751 : Card gx false := ⟨Group300.side23751,Group300.side23751_sound⟩
def t21167 : Card gy true := ⟨Group276.side21167,Group276.side21167_sound⟩
def t21168 : Card gy true := ⟨Group276.side21168,Group276.side21168_sound⟩
def t23752 : Card gx false := ⟨Group300.side23752,Group300.side23752_sound⟩
def t23753 : Card gx false := ⟨Group300.side23753,Group300.side23753_sound⟩
def t21171 : Card gy true := ⟨Group276.side21171,Group276.side21171_sound⟩
def t21172 : Card gy true := ⟨Group276.side21172,Group276.side21172_sound⟩
def t21173 : Card gy true := ⟨Group276.side21173,Group276.side21173_sound⟩
def t21271 : Card gy true := ⟨Group277.side21271,Group277.side21271_sound⟩
def t21174 : Card gy true := ⟨Group276.side21174,Group276.side21174_sound⟩
def t21175 : Card gy true := ⟨Group276.side21175,Group276.side21175_sound⟩
def t21176 : Card gy true := ⟨Group276.side21176,Group276.side21176_sound⟩
def t21177 : Card gy true := ⟨Group276.side21177,Group276.side21177_sound⟩
def t23754 : Card gx false := ⟨Group300.side23754,Group300.side23754_sound⟩
def t23755 : Card gx false := ⟨Group300.side23755,Group300.side23755_sound⟩
def t23756 : Card gx false := ⟨Group300.side23756,Group300.side23756_sound⟩
def t23757 : Card gx false := ⟨Group300.side23757,Group300.side23757_sound⟩
def t23758 : Card gx false := ⟨Group300.side23758,Group300.side23758_sound⟩
def t23759 : Card gx false := ⟨Group300.side23759,Group300.side23759_sound⟩
def t23760 : Card gx false := ⟨Group300.side23760,Group300.side23760_sound⟩
def t23761 : Card gx false := ⟨Group300.side23761,Group300.side23761_sound⟩
def t23762 : Card gx false := ⟨Group300.side23762,Group300.side23762_sound⟩
def t21375 : Card gy true := ⟨Group278.side21375,Group278.side21375_sound⟩
def t21376 : Card gy true := ⟨Group278.side21376,Group278.side21376_sound⟩
def t23763 : Card gx false := ⟨Group300.side23763,Group300.side23763_sound⟩
def t23764 : Card gx false := ⟨Group300.side23764,Group300.side23764_sound⟩
def t23765 : Card gx false := ⟨Group300.side23765,Group300.side23765_sound⟩
def t23766 : Card gx false := ⟨Group300.side23766,Group300.side23766_sound⟩
def t21194 : Card gy true := ⟨Group276.side21194,Group276.side21194_sound⟩
def t23767 : Card gx false := ⟨Group300.side23767,Group300.side23767_sound⟩
def t21195 : Card gy true := ⟨Group276.side21195,Group276.side21195_sound⟩
def t23768 : Card gx false := ⟨Group300.side23768,Group300.side23768_sound⟩
def t23769 : Card gx false := ⟨Group300.side23769,Group300.side23769_sound⟩
def t21198 : Card gy true := ⟨Group276.side21198,Group276.side21198_sound⟩
def t21199 : Card gy true := ⟨Group276.side21199,Group276.side21199_sound⟩
def t23770 : Card gx false := ⟨Group300.side23770,Group300.side23770_sound⟩
def t23771 : Card gx false := ⟨Group300.side23771,Group300.side23771_sound⟩
def t23772 : Card gx false := ⟨Group300.side23772,Group300.side23772_sound⟩
def t23773 : Card gx false := ⟨Group300.side23773,Group300.side23773_sound⟩
def t21207 : Card gy true := ⟨Group276.side21207,Group276.side21207_sound⟩
def t21208 : Card gy true := ⟨Group276.side21208,Group276.side21208_sound⟩
def t23774 : Card gx false := ⟨Group300.side23774,Group300.side23774_sound⟩
def t23775 : Card gx false := ⟨Group300.side23775,Group300.side23775_sound⟩
def t23776 : Card gx false := ⟨Group301.side23776,Group301.side23776_sound⟩
def t23777 : Card gx false := ⟨Group301.side23777,Group301.side23777_sound⟩
def t23778 : Card gx false := ⟨Group301.side23778,Group301.side23778_sound⟩
def t23779 : Card gx false := ⟨Group301.side23779,Group301.side23779_sound⟩
def t21213 : Card gy true := ⟨Group276.side21213,Group276.side21213_sound⟩
def t21214 : Card gy true := ⟨Group276.side21214,Group276.side21214_sound⟩
def t21215 : Card gy true := ⟨Group276.side21215,Group276.side21215_sound⟩
def t21216 : Card gy true := ⟨Group276.side21216,Group276.side21216_sound⟩
def t21217 : Card gy true := ⟨Group276.side21217,Group276.side21217_sound⟩
def t21231 : Card gy true := ⟨Group277.side21231,Group277.side21231_sound⟩
def t21232 : Card gy true := ⟨Group277.side21232,Group277.side21232_sound⟩
def t21218 : Card gy true := ⟨Group276.side21218,Group276.side21218_sound⟩
def t21219 : Card gy true := ⟨Group277.side21219,Group277.side21219_sound⟩
def t21225 : Card gy true := ⟨Group277.side21225,Group277.side21225_sound⟩
def t21220 : Card gy true := ⟨Group277.side21220,Group277.side21220_sound⟩
def t21221 : Card gy true := ⟨Group277.side21221,Group277.side21221_sound⟩
def t23780 : Card gx false := ⟨Group301.side23780,Group301.side23780_sound⟩
def t23781 : Card gx false := ⟨Group301.side23781,Group301.side23781_sound⟩
def t23782 : Card gx false := ⟨Group301.side23782,Group301.side23782_sound⟩
def t23783 : Card gx false := ⟨Group301.side23783,Group301.side23783_sound⟩
def t23784 : Card gx false := ⟨Group301.side23784,Group301.side23784_sound⟩
def t23785 : Card gx false := ⟨Group301.side23785,Group301.side23785_sound⟩
def t23786 : Card gx false := ⟨Group301.side23786,Group301.side23786_sound⟩
def t23787 : Card gx false := ⟨Group301.side23787,Group301.side23787_sound⟩
def t23788 : Card gx false := ⟨Group301.side23788,Group301.side23788_sound⟩
def t23789 : Card gx false := ⟨Group301.side23789,Group301.side23789_sound⟩
def t23790 : Card gx false := ⟨Group301.side23790,Group301.side23790_sound⟩
def t23791 : Card gx false := ⟨Group301.side23791,Group301.side23791_sound⟩
def t23792 : Card gx false := ⟨Group301.side23792,Group301.side23792_sound⟩
def t23793 : Card gx false := ⟨Group301.side23793,Group301.side23793_sound⟩
def t23794 : Card gx false := ⟨Group301.side23794,Group301.side23794_sound⟩
def t23795 : Card gx false := ⟨Group301.side23795,Group301.side23795_sound⟩
def t23796 : Card gx false := ⟨Group301.side23796,Group301.side23796_sound⟩
def t23797 : Card gx false := ⟨Group301.side23797,Group301.side23797_sound⟩
def t21253 : Card gy true := ⟨Group277.side21253,Group277.side21253_sound⟩
def t23798 : Card gx false := ⟨Group301.side23798,Group301.side23798_sound⟩
def t21255 : Card gy true := ⟨Group277.side21255,Group277.side21255_sound⟩
def t21256 : Card gy true := ⟨Group277.side21256,Group277.side21256_sound⟩
def t23799 : Card gx false := ⟨Group301.side23799,Group301.side23799_sound⟩
def t23800 : Card gx false := ⟨Group301.side23800,Group301.side23800_sound⟩
def t23801 : Card gx false := ⟨Group301.side23801,Group301.side23801_sound⟩
def t23802 : Card gx false := ⟨Group301.side23802,Group301.side23802_sound⟩
def t23803 : Card gx false := ⟨Group301.side23803,Group301.side23803_sound⟩
def t23804 : Card gx false := ⟨Group301.side23804,Group301.side23804_sound⟩
def t23805 : Card gx false := ⟨Group301.side23805,Group301.side23805_sound⟩
def t23806 : Card gx false := ⟨Group301.side23806,Group301.side23806_sound⟩
def t23807 : Card gx false := ⟨Group301.side23807,Group301.side23807_sound⟩
def t23808 : Card gx false := ⟨Group301.side23808,Group301.side23808_sound⟩
def t23809 : Card gx false := ⟨Group301.side23809,Group301.side23809_sound⟩
def t23810 : Card gx false := ⟨Group301.side23810,Group301.side23810_sound⟩
def t21269 : Card gy true := ⟨Group277.side21269,Group277.side21269_sound⟩
def t21270 : Card gy true := ⟨Group277.side21270,Group277.side21270_sound⟩
def t23811 : Card gx false := ⟨Group301.side23811,Group301.side23811_sound⟩
def t23812 : Card gx false := ⟨Group301.side23812,Group301.side23812_sound⟩
def t23813 : Card gx false := ⟨Group301.side23813,Group301.side23813_sound⟩
def t23814 : Card gx false := ⟨Group301.side23814,Group301.side23814_sound⟩
def t23815 : Card gx false := ⟨Group301.side23815,Group301.side23815_sound⟩
def t23816 : Card gx false := ⟨Group301.side23816,Group301.side23816_sound⟩
def t23817 : Card gx false := ⟨Group301.side23817,Group301.side23817_sound⟩
def t23818 : Card gx false := ⟨Group301.side23818,Group301.side23818_sound⟩
def t23819 : Card gx false := ⟨Group301.side23819,Group301.side23819_sound⟩
def t23820 : Card gx false := ⟨Group301.side23820,Group301.side23820_sound⟩
def t23821 : Card gx false := ⟨Group301.side23821,Group301.side23821_sound⟩
def t23822 : Card gx false := ⟨Group301.side23822,Group301.side23822_sound⟩
def t23823 : Card gx false := ⟨Group301.side23823,Group301.side23823_sound⟩
def t23824 : Card gx false := ⟨Group301.side23824,Group301.side23824_sound⟩
def t23825 : Card gx false := ⟨Group301.side23825,Group301.side23825_sound⟩
def t21180 : Card gy true := ⟨Group276.side21180,Group276.side21180_sound⟩
def t21181 : Card gy true := ⟨Group276.side21181,Group276.side21181_sound⟩
def t23826 : Card gx false := ⟨Group301.side23826,Group301.side23826_sound⟩
def t23827 : Card gx false := ⟨Group301.side23827,Group301.side23827_sound⟩
def t21302 : Card gy true := ⟨Group277.side21302,Group277.side21302_sound⟩
def t21303 : Card gy true := ⟨Group277.side21303,Group277.side21303_sound⟩
def t21304 : Card gy true := ⟨Group277.side21304,Group277.side21304_sound⟩
def t21305 : Card gy true := ⟨Group277.side21305,Group277.side21305_sound⟩
def t23828 : Card gx false := ⟨Group301.side23828,Group301.side23828_sound⟩
def t23829 : Card gx false := ⟨Group301.side23829,Group301.side23829_sound⟩
def t23830 : Card gx false := ⟨Group301.side23830,Group301.side23830_sound⟩
def t23831 : Card gx false := ⟨Group301.side23831,Group301.side23831_sound⟩
def t23832 : Card gx false := ⟨Group301.side23832,Group301.side23832_sound⟩
def t23833 : Card gx false := ⟨Group301.side23833,Group301.side23833_sound⟩
def t23834 : Card gx false := ⟨Group301.side23834,Group301.side23834_sound⟩
def t23835 : Card gx false := ⟨Group301.side23835,Group301.side23835_sound⟩
def t23836 : Card gx false := ⟨Group301.side23836,Group301.side23836_sound⟩
def t23837 : Card gx false := ⟨Group301.side23837,Group301.side23837_sound⟩
def t23838 : Card gx false := ⟨Group301.side23838,Group301.side23838_sound⟩
def t23839 : Card gx false := ⟨Group301.side23839,Group301.side23839_sound⟩
def t23840 : Card gx false := ⟨Group301.side23840,Group301.side23840_sound⟩
def t23841 : Card gx false := ⟨Group301.side23841,Group301.side23841_sound⟩
def t23842 : Card gx false := ⟨Group301.side23842,Group301.side23842_sound⟩
def t23843 : Card gx false := ⟨Group301.side23843,Group301.side23843_sound⟩
def t23844 : Card gx false := ⟨Group301.side23844,Group301.side23844_sound⟩
def t23845 : Card gx false := ⟨Group301.side23845,Group301.side23845_sound⟩
def t23846 : Card gx false := ⟨Group301.side23846,Group301.side23846_sound⟩
def t23847 : Card gx false := ⟨Group301.side23847,Group301.side23847_sound⟩
def t23848 : Card gx false := ⟨Group301.side23848,Group301.side23848_sound⟩
def t23849 : Card gx false := ⟨Group301.side23849,Group301.side23849_sound⟩
def t23850 : Card gx false := ⟨Group301.side23850,Group301.side23850_sound⟩
def t23851 : Card gx false := ⟨Group301.side23851,Group301.side23851_sound⟩
def t23852 : Card gx false := ⟨Group301.side23852,Group301.side23852_sound⟩
def t23853 : Card gx false := ⟨Group301.side23853,Group301.side23853_sound⟩
def t23854 : Card gx false := ⟨Group301.side23854,Group301.side23854_sound⟩
def t23855 : Card gx false := ⟨Group301.side23855,Group301.side23855_sound⟩
def t23856 : Card gx false := ⟨Group301.side23856,Group301.side23856_sound⟩
def t23857 : Card gx false := ⟨Group301.side23857,Group301.side23857_sound⟩
def t21362 : Card gy true := ⟨Group278.side21362,Group278.side21362_sound⟩
def t23858 : Card gx false := ⟨Group301.side23858,Group301.side23858_sound⟩
def t21365 : Card gy true := ⟨Group278.side21365,Group278.side21365_sound⟩
def t23859 : Card gx false := ⟨Group301.side23859,Group301.side23859_sound⟩
def t23860 : Card gx false := ⟨Group301.side23860,Group301.side23860_sound⟩
def t23861 : Card gx false := ⟨Group301.side23861,Group301.side23861_sound⟩
def t23862 : Card gx false := ⟨Group301.side23862,Group301.side23862_sound⟩
def t23863 : Card gx false := ⟨Group301.side23863,Group301.side23863_sound⟩
def t23864 : Card gx false := ⟨Group301.side23864,Group301.side23864_sound⟩
def t23865 : Card gx false := ⟨Group301.side23865,Group301.side23865_sound⟩
def t23866 : Card gx false := ⟨Group301.side23866,Group301.side23866_sound⟩
def t23867 : Card gx false := ⟨Group301.side23867,Group301.side23867_sound⟩
def t23868 : Card gx false := ⟨Group301.side23868,Group301.side23868_sound⟩
def t23869 : Card gx false := ⟨Group301.side23869,Group301.side23869_sound⟩
def t23870 : Card gx false := ⟨Group301.side23870,Group301.side23870_sound⟩
def t23871 : Card gx false := ⟨Group301.side23871,Group301.side23871_sound⟩
def t23872 : Card gx false := ⟨Group301.side23872,Group301.side23872_sound⟩
def t23873 : Card gx false := ⟨Group301.side23873,Group301.side23873_sound⟩
def t23874 : Card gx false := ⟨Group301.side23874,Group301.side23874_sound⟩
def t23875 : Card gx false := ⟨Group301.side23875,Group301.side23875_sound⟩
def t23876 : Card gx false := ⟨Group301.side23876,Group301.side23876_sound⟩
def t21386 : Card gy true := ⟨Group278.side21386,Group278.side21386_sound⟩
def t21387 : Card gy true := ⟨Group278.side21387,Group278.side21387_sound⟩
def t21388 : Card gy true := ⟨Group278.side21388,Group278.side21388_sound⟩
def t21389 : Card gy true := ⟨Group278.side21389,Group278.side21389_sound⟩
def t21392 : Card gy true := ⟨Group278.side21392,Group278.side21392_sound⟩
def t21393 : Card gy true := ⟨Group278.side21393,Group278.side21393_sound⟩
def t23877 : Card gx false := ⟨Group301.side23877,Group301.side23877_sound⟩
def t23878 : Card gx false := ⟨Group301.side23878,Group301.side23878_sound⟩
def t23879 : Card gx false := ⟨Group301.side23879,Group301.side23879_sound⟩
def t23880 : Card gx false := ⟨Group301.side23880,Group301.side23880_sound⟩
def t23881 : Card gx false := ⟨Group301.side23881,Group301.side23881_sound⟩
def t23882 : Card gx false := ⟨Group301.side23882,Group301.side23882_sound⟩
def t23883 : Card gx false := ⟨Group301.side23883,Group301.side23883_sound⟩
def t23884 : Card gx false := ⟨Group301.side23884,Group301.side23884_sound⟩
def t23885 : Card gx false := ⟨Group301.side23885,Group301.side23885_sound⟩
def t23886 : Card gx false := ⟨Group301.side23886,Group301.side23886_sound⟩
def t21400 : Card gy true := ⟨Group278.side21400,Group278.side21400_sound⟩
def t21401 : Card gy true := ⟨Group278.side21401,Group278.side21401_sound⟩
def t21462 : Card gy true := ⟨Group279.side21462,Group279.side21462_sound⟩
def t21459 : Card gy true := ⟨Group279.side21459,Group279.side21459_sound⟩
def t21314 : Card gy true := ⟨Group278.side21314,Group278.side21314_sound⟩
def t21310 : Card gy true := ⟨Group277.side21310,Group277.side21310_sound⟩
def t21311 : Card gy true := ⟨Group277.side21311,Group277.side21311_sound⟩
def t21318 : Card gy true := ⟨Group278.side21318,Group278.side21318_sound⟩
def t21319 : Card gy true := ⟨Group278.side21319,Group278.side21319_sound⟩
def t21315 : Card gy true := ⟨Group278.side21315,Group278.side21315_sound⟩
def t23887 : Card gx false := ⟨Group301.side23887,Group301.side23887_sound⟩
def t23888 : Card gx false := ⟨Group301.side23888,Group301.side23888_sound⟩
def t23889 : Card gx false := ⟨Group301.side23889,Group301.side23889_sound⟩
def t23890 : Card gx false := ⟨Group301.side23890,Group301.side23890_sound⟩
def t23891 : Card gx false := ⟨Group301.side23891,Group301.side23891_sound⟩
def t23892 : Card gx false := ⟨Group301.side23892,Group301.side23892_sound⟩
def t23893 : Card gx false := ⟨Group301.side23893,Group301.side23893_sound⟩
def t23894 : Card gx false := ⟨Group302.side23894,Group302.side23894_sound⟩
def t23895 : Card gx false := ⟨Group302.side23895,Group302.side23895_sound⟩
def t23896 : Card gx false := ⟨Group302.side23896,Group302.side23896_sound⟩
def t23897 : Card gx false := ⟨Group302.side23897,Group302.side23897_sound⟩
def t23898 : Card gx false := ⟨Group302.side23898,Group302.side23898_sound⟩
def t23899 : Card gx false := ⟨Group302.side23899,Group302.side23899_sound⟩
def t23900 : Card gx false := ⟨Group302.side23900,Group302.side23900_sound⟩
def t23901 : Card gx false := ⟨Group302.side23901,Group302.side23901_sound⟩
def t23902 : Card gx false := ⟨Group302.side23902,Group302.side23902_sound⟩
def t23903 : Card gx false := ⟨Group302.side23903,Group302.side23903_sound⟩
def t23904 : Card gx false := ⟨Group302.side23904,Group302.side23904_sound⟩
def t23905 : Card gx false := ⟨Group302.side23905,Group302.side23905_sound⟩
def t23906 : Card gx false := ⟨Group302.side23906,Group302.side23906_sound⟩
def t23907 : Card gx false := ⟨Group302.side23907,Group302.side23907_sound⟩
def t23908 : Card gx false := ⟨Group302.side23908,Group302.side23908_sound⟩
def t23909 : Card gx false := ⟨Group302.side23909,Group302.side23909_sound⟩
def t23910 : Card gx false := ⟨Group302.side23910,Group302.side23910_sound⟩
def t23911 : Card gx false := ⟨Group302.side23911,Group302.side23911_sound⟩
def t23912 : Card gx false := ⟨Group302.side23912,Group302.side23912_sound⟩
def t23913 : Card gx false := ⟨Group302.side23913,Group302.side23913_sound⟩
def t23914 : Card gx false := ⟨Group302.side23914,Group302.side23914_sound⟩
def t23915 : Card gx false := ⟨Group302.side23915,Group302.side23915_sound⟩
def t23916 : Card gx false := ⟨Group302.side23916,Group302.side23916_sound⟩
def t23917 : Card gx false := ⟨Group302.side23917,Group302.side23917_sound⟩
def t23918 : Card gx false := ⟨Group302.side23918,Group302.side23918_sound⟩
def t23919 : Card gx false := ⟨Group302.side23919,Group302.side23919_sound⟩
def t23920 : Card gx false := ⟨Group302.side23920,Group302.side23920_sound⟩
def t23921 : Card gx false := ⟨Group302.side23921,Group302.side23921_sound⟩
def t23922 : Card gx false := ⟨Group302.side23922,Group302.side23922_sound⟩
def t23923 : Card gx false := ⟨Group302.side23923,Group302.side23923_sound⟩
def t23924 : Card gx false := ⟨Group302.side23924,Group302.side23924_sound⟩
def t21489 : Card gy true := ⟨Group280.side21489,Group280.side21489_sound⟩
def t21490 : Card gy true := ⟨Group280.side21490,Group280.side21490_sound⟩
def t23925 : Card gx false := ⟨Group302.side23925,Group302.side23925_sound⟩
def t21495 : Card gy true := ⟨Group280.side21495,Group280.side21495_sound⟩
def t21496 : Card gy true := ⟨Group280.side21496,Group280.side21496_sound⟩
def t23926 : Card gx false := ⟨Group302.side23926,Group302.side23926_sound⟩
def t23927 : Card gx false := ⟨Group302.side23927,Group302.side23927_sound⟩
def t23928 : Card gx false := ⟨Group302.side23928,Group302.side23928_sound⟩
def t23929 : Card gx false := ⟨Group302.side23929,Group302.side23929_sound⟩
def t23930 : Card gx false := ⟨Group302.side23930,Group302.side23930_sound⟩
def t23931 : Card gx false := ⟨Group302.side23931,Group302.side23931_sound⟩
def t23932 : Card gx false := ⟨Group302.side23932,Group302.side23932_sound⟩
def t23933 : Card gx false := ⟨Group302.side23933,Group302.side23933_sound⟩
def t23934 : Card gx false := ⟨Group302.side23934,Group302.side23934_sound⟩
def t23935 : Card gx false := ⟨Group302.side23935,Group302.side23935_sound⟩
def t21535 : Card gy true := ⟨Group281.side21535,Group281.side21535_sound⟩
def t21509 : Card gy true := ⟨Group280.side21509,Group280.side21509_sound⟩
def t21497 : Card gy true := ⟨Group280.side21497,Group280.side21497_sound⟩
def t21498 : Card gy true := ⟨Group280.side21498,Group280.side21498_sound⟩
def t21499 : Card gy true := ⟨Group280.side21499,Group280.side21499_sound⟩
def t21500 : Card gy true := ⟨Group280.side21500,Group280.side21500_sound⟩
def t23936 : Card gx false := ⟨Group302.side23936,Group302.side23936_sound⟩
def t23937 : Card gx false := ⟨Group302.side23937,Group302.side23937_sound⟩
def t23938 : Card gx false := ⟨Group302.side23938,Group302.side23938_sound⟩
def t21521 : Card gy true := ⟨Group280.side21521,Group280.side21521_sound⟩
def t21522 : Card gy true := ⟨Group280.side21522,Group280.side21522_sound⟩
def t23939 : Card gx false := ⟨Group302.side23939,Group302.side23939_sound⟩
def t23940 : Card gx false := ⟨Group302.side23940,Group302.side23940_sound⟩
def t21506 : Card gy true := ⟨Group280.side21506,Group280.side21506_sound⟩
def t21507 : Card gy true := ⟨Group280.side21507,Group280.side21507_sound⟩
def t23941 : Card gx false := ⟨Group302.side23941,Group302.side23941_sound⟩
def t23942 : Card gx false := ⟨Group302.side23942,Group302.side23942_sound⟩
def t23943 : Card gx false := ⟨Group302.side23943,Group302.side23943_sound⟩
def t23944 : Card gx false := ⟨Group302.side23944,Group302.side23944_sound⟩
def t23945 : Card gx false := ⟨Group302.side23945,Group302.side23945_sound⟩
def t23946 : Card gx false := ⟨Group302.side23946,Group302.side23946_sound⟩
def t23947 : Card gx false := ⟨Group302.side23947,Group302.side23947_sound⟩
def t23948 : Card gx false := ⟨Group302.side23948,Group302.side23948_sound⟩
def t23949 : Card gx false := ⟨Group302.side23949,Group302.side23949_sound⟩
def t23950 : Card gx false := ⟨Group302.side23950,Group302.side23950_sound⟩
def t23951 : Card gx false := ⟨Group302.side23951,Group302.side23951_sound⟩
def t23952 : Card gx false := ⟨Group302.side23952,Group302.side23952_sound⟩
def t23953 : Card gx false := ⟨Group302.side23953,Group302.side23953_sound⟩
def t23954 : Card gx false := ⟨Group302.side23954,Group302.side23954_sound⟩
def t23955 : Card gx false := ⟨Group302.side23955,Group302.side23955_sound⟩
def t23956 : Card gx false := ⟨Group302.side23956,Group302.side23956_sound⟩
def t21530 : Card gy true := ⟨Group280.side21530,Group280.side21530_sound⟩
def t21531 : Card gy true := ⟨Group281.side21531,Group281.side21531_sound⟩
def t23957 : Card gx false := ⟨Group302.side23957,Group302.side23957_sound⟩
def t21564 : Card gy true := ⟨Group281.side21564,Group281.side21564_sound⟩
def t23958 : Card gx false := ⟨Group302.side23958,Group302.side23958_sound⟩
def t21566 : Card gy true := ⟨Group281.side21566,Group281.side21566_sound⟩
def t23959 : Card gx false := ⟨Group302.side23959,Group302.side23959_sound⟩
def t23960 : Card gx false := ⟨Group302.side23960,Group302.side23960_sound⟩
def t23961 : Card gx false := ⟨Group302.side23961,Group302.side23961_sound⟩
def t23962 : Card gx false := ⟨Group302.side23962,Group302.side23962_sound⟩
def t23963 : Card gx false := ⟨Group302.side23963,Group302.side23963_sound⟩
def t21571 : Card gy true := ⟨Group281.side21571,Group281.side21571_sound⟩
def t21572 : Card gy true := ⟨Group281.side21572,Group281.side21572_sound⟩
def t21573 : Card gy true := ⟨Group281.side21573,Group281.side21573_sound⟩
def t21574 : Card gy true := ⟨Group281.side21574,Group281.side21574_sound⟩
def t23964 : Card gx false := ⟨Group302.side23964,Group302.side23964_sound⟩
def t23965 : Card gx false := ⟨Group302.side23965,Group302.side23965_sound⟩
def t23966 : Card gx false := ⟨Group302.side23966,Group302.side23966_sound⟩
def t23967 : Card gx false := ⟨Group302.side23967,Group302.side23967_sound⟩
def t21543 : Card gy true := ⟨Group281.side21543,Group281.side21543_sound⟩
def t21544 : Card gy true := ⟨Group281.side21544,Group281.side21544_sound⟩
def t21541 : Card gy true := ⟨Group281.side21541,Group281.side21541_sound⟩
def t21542 : Card gy true := ⟨Group281.side21542,Group281.side21542_sound⟩
def t23968 : Card gx false := ⟨Group302.side23968,Group302.side23968_sound⟩
def t21545 : Card gy true := ⟨Group281.side21545,Group281.side21545_sound⟩
def t21546 : Card gy true := ⟨Group281.side21546,Group281.side21546_sound⟩
def t21586 : Card gy true := ⟨Group281.side21586,Group281.side21586_sound⟩
def t21587 : Card gy true := ⟨Group281.side21587,Group281.side21587_sound⟩
def t23969 : Card gx false := ⟨Group302.side23969,Group302.side23969_sound⟩
def t23970 : Card gx false := ⟨Group302.side23970,Group302.side23970_sound⟩
def t23971 : Card gx false := ⟨Group302.side23971,Group302.side23971_sound⟩
def t23972 : Card gx false := ⟨Group302.side23972,Group302.side23972_sound⟩
def t23973 : Card gx false := ⟨Group302.side23973,Group302.side23973_sound⟩
def t23974 : Card gx false := ⟨Group302.side23974,Group302.side23974_sound⟩
def t23975 : Card gx false := ⟨Group302.side23975,Group302.side23975_sound⟩
def t23976 : Card gx false := ⟨Group302.side23976,Group302.side23976_sound⟩
def t23977 : Card gx false := ⟨Group302.side23977,Group302.side23977_sound⟩
def t23978 : Card gx false := ⟨Group302.side23978,Group302.side23978_sound⟩
def t23979 : Card gx false := ⟨Group302.side23979,Group302.side23979_sound⟩
def t23980 : Card gx false := ⟨Group302.side23980,Group302.side23980_sound⟩
def t23981 : Card gx false := ⟨Group302.side23981,Group302.side23981_sound⟩
def t23982 : Card gx false := ⟨Group302.side23982,Group302.side23982_sound⟩
def t23983 : Card gx false := ⟨Group302.side23983,Group302.side23983_sound⟩
def t23984 : Card gx false := ⟨Group302.side23984,Group302.side23984_sound⟩
def t23985 : Card gx false := ⟨Group302.side23985,Group302.side23985_sound⟩
def t23986 : Card gx false := ⟨Group302.side23986,Group302.side23986_sound⟩
def t23987 : Card gx false := ⟨Group302.side23987,Group302.side23987_sound⟩
def t23988 : Card gx false := ⟨Group303.side23988,Group303.side23988_sound⟩
def t23989 : Card gx false := ⟨Group303.side23989,Group303.side23989_sound⟩
def t23990 : Card gx false := ⟨Group303.side23990,Group303.side23990_sound⟩
def t23991 : Card gx false := ⟨Group303.side23991,Group303.side23991_sound⟩
def t21517 : Card gy true := ⟨Group280.side21517,Group280.side21517_sound⟩
def t21518 : Card gy true := ⟨Group280.side21518,Group280.side21518_sound⟩
def t23992 : Card gx false := ⟨Group303.side23992,Group303.side23992_sound⟩
def t23993 : Card gx false := ⟨Group303.side23993,Group303.side23993_sound⟩
def t23994 : Card gx false := ⟨Group303.side23994,Group303.side23994_sound⟩
def t23995 : Card gy true := ⟨Group303.side23995,Group303.side23995_sound⟩
def t23996 : Card gy true := ⟨Group303.side23996,Group303.side23996_sound⟩
def t21591 : Card gy true := ⟨Group281.side21591,Group281.side21591_sound⟩
def t21592 : Card gy true := ⟨Group281.side21592,Group281.side21592_sound⟩
def t21593 : Card gy true := ⟨Group281.side21593,Group281.side21593_sound⟩
def t21594 : Card gy true := ⟨Group281.side21594,Group281.side21594_sound⟩
def t21595 : Card gy true := ⟨Group281.side21595,Group281.side21595_sound⟩
def t21596 : Card gy true := ⟨Group281.side21596,Group281.side21596_sound⟩
def t21597 : Card gy true := ⟨Group281.side21597,Group281.side21597_sound⟩
def t21598 : Card gy true := ⟨Group281.side21598,Group281.side21598_sound⟩
def t21599 : Card gy true := ⟨Group281.side21599,Group281.side21599_sound⟩
def t21600 : Card gy true := ⟨Group281.side21600,Group281.side21600_sound⟩
def t21611 : Card gy true := ⟨Group281.side21611,Group281.side21611_sound⟩
def t21612 : Card gy true := ⟨Group281.side21612,Group281.side21612_sound⟩
def t21607 : Card gy true := ⟨Group281.side21607,Group281.side21607_sound⟩
def t21608 : Card gy true := ⟨Group281.side21608,Group281.side21608_sound⟩
def t23997 : Card gx false := ⟨Group303.side23997,Group303.side23997_sound⟩
def t23998 : Card gx false := ⟨Group303.side23998,Group303.side23998_sound⟩
def t23999 : Card gx false := ⟨Group303.side23999,Group303.side23999_sound⟩
def t24000 : Card gx false := ⟨Group303.side24000,Group303.side24000_sound⟩
def t24001 : Card gx false := ⟨Group303.side24001,Group303.side24001_sound⟩
def t24002 : Card gx false := ⟨Group303.side24002,Group303.side24002_sound⟩
def t24003 : Card gx false := ⟨Group303.side24003,Group303.side24003_sound⟩
def t24004 : Card gx false := ⟨Group303.side24004,Group303.side24004_sound⟩
def t24005 : Card gx false := ⟨Group303.side24005,Group303.side24005_sound⟩
def t24006 : Card gx false := ⟨Group303.side24006,Group303.side24006_sound⟩
def t24007 : Card gx false := ⟨Group303.side24007,Group303.side24007_sound⟩
def t24008 : Card gx false := ⟨Group303.side24008,Group303.side24008_sound⟩
def t24009 : Card gx false := ⟨Group303.side24009,Group303.side24009_sound⟩
def t24010 : Card gx false := ⟨Group303.side24010,Group303.side24010_sound⟩
def t24011 : Card gx false := ⟨Group303.side24011,Group303.side24011_sound⟩
def t24012 : Card gx false := ⟨Group303.side24012,Group303.side24012_sound⟩
def t24013 : Card gx false := ⟨Group303.side24013,Group303.side24013_sound⟩
def t24014 : Card gx false := ⟨Group303.side24014,Group303.side24014_sound⟩
def t21455 : Card gy true := ⟨Group279.side21455,Group279.side21455_sound⟩
def t21456 : Card gy true := ⟨Group279.side21456,Group279.side21456_sound⟩
def t24015 : Card gx false := ⟨Group303.side24015,Group303.side24015_sound⟩
def t24016 : Card gx false := ⟨Group303.side24016,Group303.side24016_sound⟩
def t21637 : Card gy true := ⟨Group282.side21637,Group282.side21637_sound⟩
def t21638 : Card gy true := ⟨Group282.side21638,Group282.side21638_sound⟩
def t21669 : Card gy true := ⟨Group282.side21669,Group282.side21669_sound⟩
def t21671 : Card gy true := ⟨Group282.side21671,Group282.side21671_sound⟩
def t21640 : Card gy true := ⟨Group282.side21640,Group282.side21640_sound⟩
def t24017 : Card gx false := ⟨Group303.side24017,Group303.side24017_sound⟩
def t21641 : Card gy true := ⟨Group282.side21641,Group282.side21641_sound⟩
def t21642 : Card gy true := ⟨Group282.side21642,Group282.side21642_sound⟩
def t21649 : Card gy true := ⟨Group282.side21649,Group282.side21649_sound⟩
def t21650 : Card gy true := ⟨Group282.side21650,Group282.side21650_sound⟩
def t21651 : Card gy true := ⟨Group282.side21651,Group282.side21651_sound⟩
def t21652 : Card gy true := ⟨Group282.side21652,Group282.side21652_sound⟩
def t21655 : Card gy true := ⟨Group282.side21655,Group282.side21655_sound⟩
def t21656 : Card gy true := ⟨Group282.side21656,Group282.side21656_sound⟩
def t21653 : Card gy true := ⟨Group282.side21653,Group282.side21653_sound⟩
def t21654 : Card gy true := ⟨Group282.side21654,Group282.side21654_sound⟩
def t21663 : Card gy true := ⟨Group282.side21663,Group282.side21663_sound⟩
def t21664 : Card gy true := ⟨Group282.side21664,Group282.side21664_sound⟩
def t21665 : Card gy true := ⟨Group282.side21665,Group282.side21665_sound⟩
def t21666 : Card gy true := ⟨Group282.side21666,Group282.side21666_sound⟩
def t24018 : Card gx false := ⟨Group303.side24018,Group303.side24018_sound⟩
def t21673 : Card gy true := ⟨Group282.side21673,Group282.side21673_sound⟩
def t21674 : Card gy true := ⟨Group282.side21674,Group282.side21674_sound⟩
def t21675 : Card gy true := ⟨Group282.side21675,Group282.side21675_sound⟩
def t21676 : Card gy true := ⟨Group282.side21676,Group282.side21676_sound⟩
def t21670 : Card gy true := ⟨Group282.side21670,Group282.side21670_sound⟩
def t21672 : Card gy true := ⟨Group282.side21672,Group282.side21672_sound⟩
def t21677 : Card gy true := ⟨Group282.side21677,Group282.side21677_sound⟩
def t21678 : Card gy true := ⟨Group282.side21678,Group282.side21678_sound⟩
def t21679 : Card gy true := ⟨Group282.side21679,Group282.side21679_sound⟩
def t21680 : Card gy true := ⟨Group282.side21680,Group282.side21680_sound⟩
def t24019 : Card gx false := ⟨Group303.side24019,Group303.side24019_sound⟩
def t24020 : Card gx false := ⟨Group303.side24020,Group303.side24020_sound⟩
def t24021 : Card gx false := ⟨Group303.side24021,Group303.side24021_sound⟩
def t24022 : Card gx false := ⟨Group303.side24022,Group303.side24022_sound⟩
def t24023 : Card gx false := ⟨Group303.side24023,Group303.side24023_sound⟩
def t24024 : Card gx false := ⟨Group303.side24024,Group303.side24024_sound⟩
def t24025 : Card gx false := ⟨Group303.side24025,Group303.side24025_sound⟩
def t24026 : Card gx false := ⟨Group303.side24026,Group303.side24026_sound⟩
def t24027 : Card gx false := ⟨Group303.side24027,Group303.side24027_sound⟩
def t24028 : Card gx false := ⟨Group303.side24028,Group303.side24028_sound⟩
def t24029 : Card gx false := ⟨Group303.side24029,Group303.side24029_sound⟩
def t24030 : Card gx false := ⟨Group303.side24030,Group303.side24030_sound⟩
def t24031 : Card gx false := ⟨Group303.side24031,Group303.side24031_sound⟩
def t24032 : Card gx false := ⟨Group303.side24032,Group303.side24032_sound⟩
def t24033 : Card gx false := ⟨Group303.side24033,Group303.side24033_sound⟩
def t24034 : Card gx false := ⟨Group303.side24034,Group303.side24034_sound⟩
def t24035 : Card gx false := ⟨Group303.side24035,Group303.side24035_sound⟩
def t24036 : Card gx false := ⟨Group303.side24036,Group303.side24036_sound⟩
def t24037 : Card gx false := ⟨Group303.side24037,Group303.side24037_sound⟩
def t24038 : Card gx false := ⟨Group303.side24038,Group303.side24038_sound⟩
def t24039 : Card gx false := ⟨Group303.side24039,Group303.side24039_sound⟩
def t24040 : Card gx false := ⟨Group303.side24040,Group303.side24040_sound⟩
def t24041 : Card gx false := ⟨Group303.side24041,Group303.side24041_sound⟩
def t24042 : Card gx false := ⟨Group303.side24042,Group303.side24042_sound⟩
def t24043 : Card gx false := ⟨Group303.side24043,Group303.side24043_sound⟩
def t24044 : Card gx false := ⟨Group303.side24044,Group303.side24044_sound⟩
def t24045 : Card gx false := ⟨Group303.side24045,Group303.side24045_sound⟩
def t24046 : Card gx false := ⟨Group303.side24046,Group303.side24046_sound⟩
def t21710 : Card gy true := ⟨Group282.side21710,Group282.side21710_sound⟩
def t21711 : Card gy true := ⟨Group282.side21711,Group282.side21711_sound⟩
def t21716 : Card gy true := ⟨Group282.side21716,Group282.side21716_sound⟩
def t21720 : Card gy true := ⟨Group282.side21720,Group282.side21720_sound⟩
def t21721 : Card gy true := ⟨Group282.side21721,Group282.side21721_sound⟩
def t21722 : Card gy true := ⟨Group282.side21722,Group282.side21722_sound⟩
def t21723 : Card gy true := ⟨Group282.side21723,Group282.side21723_sound⟩
def t21724 : Card gy true := ⟨Group282.side21724,Group282.side21724_sound⟩
def t21725 : Card gy true := ⟨Group282.side21725,Group282.side21725_sound⟩
def t24047 : Card gx false := ⟨Group303.side24047,Group303.side24047_sound⟩
def t24048 : Card gx false := ⟨Group303.side24048,Group303.side24048_sound⟩
def t21748 : Card gy true := ⟨Group283.side21748,Group283.side21748_sound⟩
def t21749 : Card gy true := ⟨Group283.side21749,Group283.side21749_sound⟩
def t21750 : Card gy true := ⟨Group283.side21750,Group283.side21750_sound⟩
def t21751 : Card gy true := ⟨Group283.side21751,Group283.side21751_sound⟩
def t24049 : Card gx false := ⟨Group303.side24049,Group303.side24049_sound⟩
def t24050 : Card gx false := ⟨Group303.side24050,Group303.side24050_sound⟩
def t21752 : Card gy true := ⟨Group283.side21752,Group283.side21752_sound⟩
def t21753 : Card gy true := ⟨Group283.side21753,Group283.side21753_sound⟩
def t21754 : Card gy true := ⟨Group283.side21754,Group283.side21754_sound⟩
def t21755 : Card gy true := ⟨Group283.side21755,Group283.side21755_sound⟩
def t21762 : Card gy true := ⟨Group283.side21762,Group283.side21762_sound⟩
def t21763 : Card gy true := ⟨Group283.side21763,Group283.side21763_sound⟩
def t21756 : Card gy true := ⟨Group283.side21756,Group283.side21756_sound⟩
def t21757 : Card gy true := ⟨Group283.side21757,Group283.side21757_sound⟩
def t21758 : Card gy true := ⟨Group283.side21758,Group283.side21758_sound⟩
def t21759 : Card gy true := ⟨Group283.side21759,Group283.side21759_sound⟩
def t21764 : Card gy true := ⟨Group283.side21764,Group283.side21764_sound⟩
def t21765 : Card gy true := ⟨Group283.side21765,Group283.side21765_sound⟩
def t21760 : Card gy true := ⟨Group283.side21760,Group283.side21760_sound⟩
def t21761 : Card gy true := ⟨Group283.side21761,Group283.side21761_sound⟩
def t24051 : Card gx false := ⟨Group303.side24051,Group303.side24051_sound⟩
def t21728 : Card gy true := ⟨Group282.side21728,Group282.side21728_sound⟩
def t21729 : Card gy true := ⟨Group282.side21729,Group282.side21729_sound⟩
def t24052 : Card gx false := ⟨Group303.side24052,Group303.side24052_sound⟩
def t24053 : Card gx false := ⟨Group303.side24053,Group303.side24053_sound⟩
def t24054 : Card gx false := ⟨Group303.side24054,Group303.side24054_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t23747 t21161)
(.left false 125000000000000000000000000
(.stop 63 t23748 t21163)
(.stop 95 t23749 t21163)))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t23750 t21161)
(.stop 63 t23751 t21161))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23750 t21167)
(.stop 95 t23750 t21168))
(.right false 283125000000000000000000000
(.stop 95 t23751 t21167)
(.left true 176250000000000000000000000
(.stop 63 t23753 t21168)
(.stop 95 t23752 t21168))))))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t23748 t21171)
(.right true 176250000000000000000000000
(.stop 63 t23749 t21173)
(.stop 95 t23749 t21172)))
(.left false 125000000000000000000000000
(.stop 95 t23748 t21271)
(.right true 176250000000000000000000000
(.stop 63 t23749 t21175)
(.stop 95 t23749 t21174))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23750 t21173)
(.right false 471875000000000000000000000
(.stop 95 t23750 t21176)
(.stop 95 t23750 t21177)))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t23753 t21173)
(.stop 95 t23752 t21173))
(.left true 176250000000000000000000000
(.stop 95 t23753 t21172)
(.right false 471875000000000000000000000
(.stop 95 t23752 t21176)
(.stop 95 t23752 t21177)))))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23750 t21175)
(.left true 176250000000000000000000000
(.stop 95 t23755 t21174)
(.stop 95 t23754 t21174)))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t23753 t21175)
(.stop 95 t23752 t21175))
(.left true 176250000000000000000000000
(.stop 95 t23753 t21174)
(.stop 127 t23752 t21174)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23756 t21161)
(.stop 95 t23757 t21161))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23756 t21167)
(.left true 176250000000000000000000000
(.stop 63 t23759 t21167)
(.stop 95 t23758 t21167)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t23761 t21168)
(.stop 95 t23759 t21168))
(.left false 625000000000000000000000000
(.stop 95 t23760 t21168)
(.stop 95 t23758 t21168)))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23762 t21375)
(.stop 95 t23762 t21376))
(.right false 94375000000000000000000000
(.stop 63 t23763 t21375)
(.stop 95 t23763 t21376)))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t23766 t21167)
(.left false 875000000000000000000000000
(.stop 95 t23764 t21167)
(.stop 95 t23765 t21167)))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23768 t21168)
(.stop 95 t23769 t21168))
(.right true 176250000000000000000000000
(.stop 95 t23767 t21195)
(.left false 875000000000000000000000000
(.stop 95 t23764 t21194)
(.stop 95 t23765 t21194)))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t23761 t21173)
(.stop 95 t23759 t21173))
(.left false 625000000000000000000000000
(.stop 95 t23760 t21173)
(.stop 95 t23758 t21173)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23761 t21172)
(.stop 127 t23759 t21172))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23760 t21176)
(.stop 95 t23760 t21177))
(.right false 471875000000000000000000000
(.stop 95 t23758 t21176)
(.stop 95 t23758 t21177)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23761 t21175)
(.stop 95 t23759 t21175))
(.left false 625000000000000000000000000
(.stop 95 t23760 t21175)
(.stop 95 t23758 t21175)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t23773 t21174)
(.stop 159 t23772 t21174))
(.left false 625000000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t23760 t21199)
(.stop 127 t23760 t21198))
(.right true 220312500000000000000000000
(.stop 95 t23758 t21199)
(.left true 220312500000000000000000000
(.stop 95 t23771 t21198)
(.stop 95 t23770 t21198)))))))
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23768 t21173)
(.stop 95 t23769 t21173))
(.right true 102812500000000000000000000
(.stop 95 t23767 t21208)
(.left false 875000000000000000000000000
(.stop 95 t23764 t21207)
(.stop 95 t23765 t21207))))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23766 t21176)
(.stop 159 t23766 t21177))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23764 t21176)
(.stop 95 t23765 t21176))
(.left false 875000000000000000000000000
(.stop 95 t23764 t21177)
(.stop 95 t23765 t21177)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23768 t21175)
(.stop 95 t23769 t21175))
(.right true 102812500000000000000000000
(.stop 95 t23767 t21214)
(.stop 127 t23767 t21213)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t23779 t21174)
(.stop 127 t23778 t21174))
(.right true 220312500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23764 t21199)
(.stop 95 t23765 t21199))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t23775 t21198)
(.stop 95 t23774 t21198))
(.left true 220312500000000000000000000
(.stop 95 t23777 t21198)
(.stop 95 t23776 t21198))))))))))

theorem tree11_ok : Route.test 92 359 61322280342279 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t23747 t21215)
(.right false 283125000000000000000000000
(.stop 63 t23747 t21216)
(.left false 125000000000000000000000000
(.stop 63 t23748 t21217)
(.stop 63 t23749 t21217))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t23750 t21215)
(.right false 94375000000000000000000000
(.stop 63 t23751 t21231)
(.stop 63 t23751 t21232)))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23750 t21216)
(.stop 95 t23750 t21217))
(.right false 283125000000000000000000000
(.stop 127 t23751 t21216)
(.left true 176250000000000000000000000
(.stop 95 t23753 t21217)
(.stop 95 t23752 t21217))))))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23748 t21218)
(.stop 63 t23748 t21219))
(.right false 471875000000000000000000000
(.stop 95 t23749 t21218)
(.stop 95 t23749 t21219)))
(.left false 375000000000000000000000000
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t23755 t21218)
(.stop 95 t23754 t21218))
(.left true 176250000000000000000000000
(.stop 95 t23755 t21219)
(.stop 95 t23754 t21219)))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t23753 t21218)
(.stop 95 t23752 t21218))
(.left true 176250000000000000000000000
(.stop 95 t23753 t21219)
(.stop 127 t23752 t21219)))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t23748 t21225)
(.right false 660625000000000000000000000
(.stop 95 t23749 t21220)
(.stop 127 t23749 t21221)))
(.left false 375000000000000000000000000
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23755 t21220)
(.stop 95 t23755 t21221))
(.left false 312500000000000000000000000
(.stop 127 t23780 t21225)
(.stop 127 t23781 t21225)))
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23753 t21220)
(.stop 127 t23753 t21221))
(.right false 660625000000000000000000000
(.stop 127 t23752 t21220)
(.stop 127 t23752 t21221)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23756 t21231)
(.stop 95 t23756 t21232))
(.right false 94375000000000000000000000
(.stop 95 t23757 t21231)
(.stop 191 t23757 t21232)))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t23761 t21216)
(.stop 95 t23760 t21216))
(.left true 176250000000000000000000000
(.stop 63 t23759 t21216)
(.stop 95 t23758 t21216)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23761 t21217)
(.stop 95 t23759 t21217))
(.left false 625000000000000000000000000
(.stop 95 t23760 t21217)
(.stop 95 t23758 t21217)))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t23762 t21231)
(.left true 176250000000000000000000000
(.stop 63 t23768 t21232)
(.stop 95 t23764 t21232)))
(.right false 94375000000000000000000000
(.stop 95 t23763 t21231)
(.left true 176250000000000000000000000
(.stop 63 t23769 t21232)
(.stop 95 t23765 t21232))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23768 t21216)
(.stop 95 t23769 t21216))
(.left false 875000000000000000000000000
(.stop 95 t23764 t21216)
(.stop 95 t23765 t21216)))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23768 t21217)
(.stop 95 t23769 t21217))
(.left false 875000000000000000000000000
(.stop 127 t23764 t21217)
(.stop 127 t23765 t21217))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23761 t21218)
(.stop 95 t23759 t21218))
(.left false 625000000000000000000000000
(.stop 95 t23761 t21219)
(.stop 95 t23759 t21219)))
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t23760 t21218)
(.stop 127 t23758 t21218))
(.left false 625000000000000000000000000
(.stop 127 t23760 t21219)
(.stop 127 t23758 t21219))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23773 t21220)
(.stop 95 t23773 t21221))
(.left false 625000000000000000000000000
(.stop 127 t23782 t21225)
(.stop 127 t23783 t21225)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23760 t21220)
(.stop 127 t23760 t21221))
(.right false 660625000000000000000000000
(.stop 127 t23758 t21220)
(.left true 220312500000000000000000000
(.stop 127 t23771 t21221)
(.stop 127 t23770 t21221))))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t23779 t21218)
(.stop 127 t23778 t21218))
(.left true 102812500000000000000000000
(.stop 95 t23779 t21219)
(.stop 127 t23778 t21219)))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t23775 t21218)
(.stop 127 t23774 t21218))
(.left true 220312500000000000000000000
(.stop 95 t23777 t21218)
(.stop 127 t23776 t21218)))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t23775 t21219)
(.stop 127 t23774 t21219))
(.left true 220312500000000000000000000
(.stop 127 t23777 t21219)
(.stop 127 t23776 t21219)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23779 t21220)
(.stop 95 t23779 t21221))
(.left false 875000000000000000000000000
(.stop 127 t23784 t21225)
(.stop 127 t23785 t21225)))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t23775 t21220)
(.stop 127 t23774 t21220))
(.left true 220312500000000000000000000
(.stop 127 t23775 t21221)
(.stop 127 t23774 t21221)))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t23777 t21220)
(.stop 127 t23776 t21220))
(.left true 220312500000000000000000000
(.stop 127 t23777 t21221)
(.stop 127 t23776 t21221)))))))))

theorem tree10_ok : Route.test 92 359 61322280342279 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t23786 t21161)
(.stop 63 t23787 t21161))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23788 t21163)
(.stop 63 t23789 t21163))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23790 t21167)
(.stop 63 t23790 t21168))
(.left true 402519531250000000000000000
(.stop 63 t23791 t21163)
(.stop 63 t23792 t21163)))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23793 t21161)
(.stop 47 t23793 t21163))
(.right false 188750000000000000000000000
(.stop 47 t23794 t21161)
(.left true 700332031250000000000000000
(.stop 47 t23795 t21163)
(.stop 47 t23796 t21163))))
(.left false 125000000000000000000000000
(.stop 31 t23797 t21253)
(.stop 47 t23798 t21253))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23788 t21255)
(.stop 63 t23788 t21256))
(.left true 402519531250000000000000000
(.stop 95 t23799 t21171)
(.stop 63 t23800 t21171)))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23790 t21173)
(.right false 471875000000000000000000000
(.stop 63 t23790 t21176)
(.stop 95 t23790 t21177)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23791 t21255)
(.left false 187500000000000000000000000
(.stop 63 t23801 t21256)
(.stop 63 t23802 t21256)))
(.right false 471875000000000000000000000
(.stop 63 t23792 t21255)
(.stop 95 t23792 t21256)))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23788 t21175)
(.stop 95 t23788 t21174))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23799 t21175)
(.stop 63 t23799 t21174))
(.right true 176250000000000000000000000
(.stop 47 t23800 t21175)
(.stop 63 t23800 t21174))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23790 t21175)
(.left false 187500000000000000000000000
(.stop 95 t23803 t21174)
(.stop 95 t23804 t21174)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23791 t21175)
(.left false 187500000000000000000000000
(.stop 95 t23801 t21174)
(.stop 95 t23802 t21174)))
(.left false 187500000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t23805 t21175)
(.stop 63 t23805 t21174))
(.right true 176250000000000000000000000
(.stop 63 t23806 t21175)
(.stop 95 t23806 t21174)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23807 t21171)
(.stop 47 t23808 t21171))
(.left true 700332031250000000000000000
(.stop 63 t23795 t21171)
(.stop 47 t23796 t21171)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23807 t21271)
(.stop 47 t23808 t21271))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t23809 t21271)
(.right false 660625000000000000000000000
(.stop 63 t23810 t21269)
(.stop 63 t23810 t21270)))
(.stop 47 t23796 t21271))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23797 t21171)
(.stop 47 t23797 t21271))
(.right false 566250000000000000000000000
(.stop 47 t23798 t21171)
(.stop 47 t23798 t21271))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23811 t21161)
(.stop 63 t23812 t21161))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23811 t21167)
(.stop 95 t23811 t21168))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t23813 t21167)
(.stop 63 t23814 t21167))
(.left true 402519531250000000000000000
(.stop 95 t23813 t21168)
(.stop 95 t23814 t21168)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23815 t21161)
(.left true 402519531250000000000000000
(.stop 95 t23816 t21161)
(.stop 63 t23817 t21161)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t23815 t21167)
(.right true 176250000000000000000000000
(.stop 95 t23815 t21195)
(.stop 95 t23815 t21194)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23816 t21167)
(.stop 95 t23817 t21167))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23816 t21195)
(.stop 95 t23816 t21194))
(.left false 437500000000000000000000000
(.stop 63 t23818 t21168)
(.stop 95 t23819 t21168)))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23811 t21173)
(.right false 471875000000000000000000000
(.stop 95 t23811 t21176)
(.stop 95 t23811 t21177)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t23820 t21173)
(.stop 95 t23821 t21173))
(.right false 471875000000000000000000000
(.stop 95 t23813 t21176)
(.left false 312500000000000000000000000
(.stop 63 t23820 t21177)
(.stop 95 t23821 t21177))))
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23822 t21255)
(.stop 63 t23822 t21256))
(.right true 176250000000000000000000000
(.stop 63 t23823 t21173)
(.stop 127 t23823 t21172)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t23811 t21175)
(.left false 312500000000000000000000000
(.stop 95 t23824 t21174)
(.stop 127 t23825 t21174)))
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t23820 t21175)
(.stop 63 t23822 t21175))
(.left true 402519531250000000000000000
(.stop 127 t23820 t21174)
(.stop 127 t23822 t21174)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23821 t21175)
(.stop 95 t23823 t21175))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23821 t21180)
(.stop 95 t23821 t21181))
(.right false 660625000000000000000000000
(.stop 95 t23823 t21180)
(.stop 95 t23823 t21181)))))))
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23815 t21208)
(.stop 95 t23815 t21207))
(.right false 471875000000000000000000000
(.stop 95 t23815 t21176)
(.stop 95 t23815 t21177)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23816 t21208)
(.right false 471875000000000000000000000
(.stop 95 t23816 t21302)
(.stop 95 t23816 t21303)))
(.left false 437500000000000000000000000
(.stop 95 t23818 t21173)
(.right false 471875000000000000000000000
(.stop 63 t23819 t21304)
(.stop 95 t23819 t21305))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 127 t23816 t21176)
(.left false 437500000000000000000000000
(.stop 95 t23826 t21177)
(.stop 95 t23827 t21177)))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t23818 t21176)
(.stop 95 t23819 t21176))
(.left false 437500000000000000000000000
(.stop 95 t23818 t21177)
(.stop 127 t23819 t21177))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23815 t21214)
(.stop 95 t23815 t21213))
(.left false 437500000000000000000000000
(.stop 127 t23828 t21174)
(.right false 660625000000000000000000000
(.stop 95 t23829 t21180)
(.stop 95 t23829 t21181))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23816 t21214)
(.stop 127 t23816 t21213))
(.left false 437500000000000000000000000
(.stop 127 t23818 t21175)
(.right true 102812500000000000000000000
(.stop 63 t23819 t21214)
(.stop 95 t23819 t21213))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23826 t21180)
(.stop 127 t23826 t21181))
(.right false 660625000000000000000000000
(.stop 127 t23827 t21180)
(.stop 127 t23827 t21181)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23818 t21180)
(.left true 463012695312500000000000000
(.stop 95 t23830 t21181)
(.stop 95 t23831 t21181)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23832 t21180)
(.stop 95 t23833 t21180))
(.left true 463012695312500000000000000
(.stop 95 t23832 t21181)
(.stop 95 t23833 t21181))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23834 t21161)
(.stop 47 t23835 t21161))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t23836 t21163)
(.stop 63 t23837 t21163))
(.stop 47 t23835 t21163)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23838 t21161)
(.stop 47 t23839 t21161))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 95 t23838 t21167)
(.left false 437500000000000000000000000
(.stop 63 t23840 t21168)
(.stop 63 t23841 t21168)))
(.left false 437500000000000000000000000
(.stop 47 t23842 t21163)
(.stop 47 t23843 t21163)))))
(.left false 375000000000000000000000000
(.stop 47 t23844 t21253)
(.left true 1147050781250000000000000000
(.stop 47 t23845 t21253)
(.stop 31 t23846 t21253))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t23836 t21171)
(.right false 471875000000000000000000000
(.stop 63 t23837 t21255)
(.stop 63 t23837 t21256)))
(.stop 63 t23835 t21171))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23836 t21175)
(.stop 95 t23836 t21174))
(.right true 176250000000000000000000000
(.stop 63 t23837 t21175)
(.right false 660625000000000000000000000
(.stop 63 t23837 t21180)
(.stop 95 t23837 t21181))))
(.left false 312500000000000000000000000
(.stop 47 t23847 t21271)
(.stop 63 t23848 t21271))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23840 t21255)
(.right true 176250000000000000000000000
(.stop 63 t23840 t21305)
(.stop 95 t23840 t21177)))
(.right true 176250000000000000000000000
(.stop 95 t23841 t21173)
(.right false 471875000000000000000000000
(.stop 95 t23841 t21176)
(.stop 95 t23841 t21177))))
(.left false 437500000000000000000000000
(.stop 63 t23842 t21171)
(.right false 471875000000000000000000000
(.stop 63 t23843 t21255)
(.stop 63 t23843 t21256))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t23840 t21175)
(.right true 102812500000000000000000000
(.stop 63 t23841 t21214)
(.stop 95 t23841 t21213)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23840 t21180)
(.stop 127 t23840 t21181))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23849 t21180)
(.stop 63 t23850 t21180))
(.left true 611918945312500000000000000
(.stop 95 t23849 t21181)
(.stop 95 t23850 t21181)))))
(.left false 437500000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t23851 t21271)
(.stop 47 t23852 t21271))
(.right true 176250000000000000000000000
(.stop 63 t23843 t21175)
(.left true 798051757812500000000000000
(.stop 63 t23853 t21174)
(.stop 47 t23854 t21174)))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23844 t21171)
(.left true 1147050781250000000000000000
(.stop 47 t23855 t21271)
(.stop 31 t23856 t21271)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23845 t21171)
(.stop 31 t23846 t21171))
(.left true 1147050781250000000000000000
(.stop 47 t23845 t21271)
(.stop 31 t23846 t21271))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t23857 t21253)
(.stop 47 t23857 t21362))
(.stop 31 t23858 t21365))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t23859 t21253)
(.stop 31 t23860 t21253))
(.left false 375000000000000000000000000
(.stop 31 t23859 t21362)
(.stop 31 t23860 t21362)))
(.right false 377500000000000000000000000
(.stop 23 t23861 t21253)
(.stop 23 t23861 t21362))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t23862 t21365)
(.stop 15 t23863 t21365))
(.left true 3883203125000000000000000000
(.stop 23 t23864 t21365)
(.stop 15 t23865 t21365)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23866 t21161)
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23867 t21375)
(.stop 95 t23867 t21376))
(.right false 94375000000000000000000000
(.stop 63 t23868 t21375)
(.left false 562500000000000000000000000
(.stop 63 t23869 t21376)
(.stop 63 t23870 t21376)))))
(.left true 309453125000000000000000000
(.stop 95 t23871 t21161)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23872 t21375)
(.left false 687500000000000000000000000
(.stop 63 t23873 t21375)
(.stop 95 t23874 t21375)))
(.left true 402519531250000000000000000
(.stop 95 t23872 t21376)
(.left false 687500000000000000000000000
(.stop 95 t23873 t21376)
(.left true 463012695312500000000000000
(.stop 95 t23875 t21376)
(.stop 95 t23876 t21376)))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23866 t21167)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23867 t21387)
(.stop 95 t23867 t21386))
(.left false 562500000000000000000000000
(.stop 95 t23869 t21167)
(.right true 176250000000000000000000000
(.stop 95 t23870 t21387)
(.stop 95 t23870 t21386)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23866 t21195)
(.stop 95 t23866 t21194))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23867 t21195)
(.stop 127 t23867 t21194))
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23869 t21195)
(.stop 95 t23870 t21195))
(.left false 562500000000000000000000000
(.stop 95 t23869 t21194)
(.stop 95 t23870 t21194))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23871 t21167)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23872 t21387)
(.stop 95 t23872 t21386))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23873 t21387)
(.stop 127 t23874 t21387))
(.left false 687500000000000000000000000
(.stop 95 t23873 t21386)
(.right false 235937500000000000000000000
(.stop 95 t23874 t21388)
(.stop 95 t23874 t21389))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23871 t21195)
(.stop 95 t23871 t21194))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t23872 t21195)
(.left false 687500000000000000000000000
(.stop 127 t23873 t21195)
(.right true 102812500000000000000000000
(.stop 95 t23874 t21393)
(.stop 95 t23874 t21392))))
(.left true 402519531250000000000000000
(.stop 127 t23872 t21194)
(.left false 687500000000000000000000000
(.stop 127 t23873 t21194)
(.left true 463012695312500000000000000
(.stop 95 t23875 t21194)
(.stop 127 t23876 t21194)))))))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23866 t21208)
(.stop 95 t23866 t21207))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23867 t21208)
(.right false 471875000000000000000000000
(.stop 95 t23867 t21302)
(.stop 95 t23867 t21303)))
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23869 t21208)
(.stop 95 t23870 t21208))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23869 t21302)
(.stop 95 t23870 t21302))
(.left false 562500000000000000000000000
(.stop 95 t23869 t21303)
(.stop 95 t23870 t21303))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23866 t21176)
(.stop 127 t23866 t21177))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23877 t21176)
(.stop 95 t23878 t21176))
(.left false 562500000000000000000000000
(.stop 127 t23869 t21176)
(.left true 463012695312500000000000000
(.stop 95 t23879 t21176)
(.stop 95 t23880 t21176))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23877 t21177)
(.stop 127 t23878 t21177))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23881 t21177)
(.stop 95 t23882 t21177))
(.left true 463012695312500000000000000
(.stop 95 t23879 t21177)
(.stop 95 t23880 t21177)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23871 t21208)
(.stop 95 t23871 t21207))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23872 t21208)
(.left false 687500000000000000000000000
(.stop 95 t23873 t21208)
(.right false 471875000000000000000000000
(.stop 95 t23874 t21462)
(.stop 95 t23874 t21459))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23872 t21302)
(.stop 95 t23872 t21303))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23873 t21302)
(.stop 95 t23874 t21302))
(.left false 687500000000000000000000000
(.stop 95 t23873 t21303)
(.stop 127 t23874 t21303))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23871 t21176)
(.stop 127 t23871 t21177))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23883 t21176)
(.stop 127 t23884 t21176))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23885 t21176)
(.stop 95 t23886 t21176))
(.left true 463012695312500000000000000
(.stop 127 t23875 t21176)
(.stop 127 t23876 t21176))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23872 t21401)
(.stop 159 t23872 t21400))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t23885 t21177)
(.stop 127 t23886 t21177))
(.right true 220312500000000000000000000
(.stop 159 t23874 t21401)
(.left true 463012695312500000000000000
(.stop 127 t23875 t21400)
(.stop 127 t23876 t21400)))))))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23866 t21214)
(.stop 95 t23866 t21213))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23867 t21214)
(.stop 127 t23867 t21213))
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23869 t21214)
(.stop 95 t23870 t21214))
(.left false 562500000000000000000000000
(.stop 191 t23869 t21213)
(.right false 660625000000000000000000000
(.stop 95 t23870 t21318)
(.stop 95 t23870 t21319))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t23866 t21199)
(.right false 660625000000000000000000000
(.stop 127 t23866 t21314)
(.stop 127 t23866 t21310)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t23877 t21180)
(.stop 127 t23878 t21180))
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t23877 t21311)
(.stop 127 t23877 t21310))
(.right true 220312500000000000000000000
(.stop 95 t23878 t21311)
(.stop 127 t23878 t21310))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23881 t21180)
(.stop 127 t23882 t21180))
(.left true 463012695312500000000000000
(.stop 127 t23881 t21181)
(.stop 127 t23882 t21181)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t23879 t21180)
(.stop 127 t23880 t21180))
(.left true 463012695312500000000000000
(.stop 127 t23879 t21181)
(.right true 220312500000000000000000000
(.stop 127 t23880 t21311)
(.stop 127 t23880 t21310))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23871 t21214)
(.stop 95 t23871 t21213))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23872 t21214)
(.left false 687500000000000000000000000
(.stop 95 t23873 t21214)
(.stop 127 t23874 t21214)))
(.left true 402519531250000000000000000
(.stop 127 t23872 t21213)
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23873 t21318)
(.stop 127 t23873 t21319))
(.right false 660625000000000000000000000
(.stop 127 t23874 t21318)
(.stop 127 t23874 t21319))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23871 t21199)
(.right false 660625000000000000000000000
(.stop 127 t23871 t21314)
(.stop 127 t23871 t21310)))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23872 t21315)
(.stop 127 t23872 t21311))
(.right false 660625000000000000000000000
(.stop 159 t23872 t21314)
(.stop 191 t23872 t21310)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.stop 191 t23873 t21315)
(.left true 463012695312500000000000000
(.stop 127 t23885 t21314)
(.stop 127 t23886 t21314)))
(.right true 220312500000000000000000000
(.stop 191 t23874 t21315)
(.left true 463012695312500000000000000
(.stop 127 t23875 t21314)
(.stop 127 t23876 t21314))))
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23885 t21311)
(.stop 127 t23886 t21311))
(.left true 463012695312500000000000000
(.stop 127 t23885 t21310)
(.stop 127 t23886 t21310)))
(.right true 220312500000000000000000000
(.stop 255 t23874 t21311)
(.left true 463012695312500000000000000
(.stop 127 t23875 t21310)
(.stop 127 t23876 t21310)))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23887 t21161)
(.stop 95 t23888 t21161))
(.left false 562500000000000000000000000
(.stop 47 t23889 t21161)
(.stop 63 t23890 t21161)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23887 t21167)
(.stop 95 t23888 t21167))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23887 t21195)
(.stop 95 t23887 t21194))
(.right true 176250000000000000000000000
(.stop 95 t23888 t21195)
(.stop 95 t23888 t21194))))
(.left false 562500000000000000000000000
(.stop 95 t23889 t21163)
(.right false 283125000000000000000000000
(.stop 63 t23890 t21167)
(.stop 63 t23890 t21168)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 687500000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23891 t21375)
(.stop 95 t23891 t21376))
(.right false 94375000000000000000000000
(.stop 95 t23892 t21375)
(.left true 611918945312500000000000000
(.stop 95 t23893 t21376)
(.stop 95 t23894 t21376))))
(.left false 687500000000000000000000000
(.stop 95 t23895 t21161)
(.left true 798051757812500000000000000
(.stop 95 t23896 t21161)
(.stop 63 t23897 t21161))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23898 t21167)
(.stop 95 t23899 t21167))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23893 t21387)
(.stop 95 t23894 t21387))
(.left true 611918945312500000000000000
(.stop 95 t23893 t21386)
(.stop 95 t23894 t21386))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23891 t21195)
(.left true 611918945312500000000000000
(.stop 95 t23893 t21195)
(.stop 95 t23894 t21195)))
(.left false 687500000000000000000000000
(.stop 127 t23891 t21194)
(.left true 611918945312500000000000000
(.stop 95 t23893 t21194)
(.stop 95 t23894 t21194)))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23895 t21167)
(.left true 798051757812500000000000000
(.stop 95 t23896 t21167)
(.stop 63 t23897 t21167)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23900 t21168)
(.stop 63 t23901 t21168))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t23896 t21195)
(.stop 95 t23896 t21194))
(.stop 63 t23897 t21168)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23902 t21161)
(.stop 47 t23902 t21163))
(.stop 31 t23903 t21253))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 63 t23904 t21161)
(.left false 687500000000000000000000000
(.stop 47 t23905 t21163)
(.stop 63 t23906 t21163)))
(.stop 47 t23907 t21253))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23887 t21304)
(.stop 95 t23887 t21305))
(.right false 471875000000000000000000000
(.stop 95 t23888 t21304)
(.stop 159 t23888 t21305)))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23887 t21176)
(.stop 127 t23888 t21176))
(.left false 562500000000000000000000000
(.stop 127 t23887 t21177)
(.left true 611918945312500000000000000
(.stop 95 t23908 t21177)
(.stop 95 t23909 t21177)))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23889 t21255)
(.stop 127 t23889 t21256))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t23910 t21173)
(.stop 47 t23911 t21173))
(.right false 471875000000000000000000000
(.stop 95 t23890 t21176)
(.stop 95 t23890 t21177)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23887 t21214)
(.left true 611918945312500000000000000
(.stop 95 t23912 t21213)
(.stop 95 t23913 t21213)))
(.right true 102812500000000000000000000
(.stop 95 t23888 t21214)
(.left true 611918945312500000000000000
(.stop 95 t23908 t21213)
(.stop 95 t23909 t21213))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23912 t21180)
(.stop 95 t23913 t21180))
(.left true 611918945312500000000000000
(.stop 127 t23912 t21181)
(.stop 95 t23913 t21181)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23908 t21180)
(.stop 95 t23909 t21180))
(.left true 611918945312500000000000000
(.stop 191 t23908 t21181)
(.stop 127 t23909 t21181)))))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23889 t21175)
(.left true 798051757812500000000000000
(.stop 95 t23914 t21174)
(.stop 63 t23915 t21174)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23910 t21175)
(.stop 63 t23911 t21175))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t23910 t21180)
(.stop 95 t23910 t21181))
(.stop 63 t23911 t21174))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23898 t21304)
(.stop 95 t23899 t21304))
(.right true 102812500000000000000000000
(.stop 95 t23891 t21459)
(.stop 95 t23891 t21303)))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23893 t21208)
(.stop 95 t23894 t21208))
(.right false 471875000000000000000000000
(.stop 95 t23892 t21302)
(.stop 127 t23892 t21303))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23898 t21176)
(.stop 95 t23899 t21176))
(.left true 611918945312500000000000000
(.stop 127 t23893 t21176)
(.stop 95 t23894 t21176)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23898 t21177)
(.stop 95 t23899 t21177))
(.left true 611918945312500000000000000
(.stop 159 t23893 t21177)
(.stop 127 t23894 t21177)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 63 t23900 t21304)
(.stop 63 t23900 t21305))
(.stop 63 t23901 t21173))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23896 t21304)
(.stop 95 t23896 t21305))
(.stop 95 t23897 t21173)))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23895 t21176)
(.left true 798051757812500000000000000
(.stop 95 t23900 t21177)
(.stop 63 t23901 t21177)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23896 t21176)
(.stop 63 t23897 t21176))
(.left true 798051757812500000000000000
(.stop 95 t23896 t21177)
(.stop 63 t23897 t21177))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23891 t21214)
(.left true 611918945312500000000000000
(.stop 95 t23893 t21214)
(.stop 95 t23894 t21214)))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23891 t21318)
(.stop 95 t23891 t21319))
(.right false 660625000000000000000000000
(.stop 127 t23892 t21318)
(.stop 127 t23892 t21319))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23898 t21180)
(.stop 127 t23899 t21180))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23898 t21311)
(.stop 159 t23898 t21310))
(.right true 220312500000000000000000000
(.stop 95 t23899 t21311)
(.stop 127 t23899 t21310))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23893 t21315)
(.stop 127 t23893 t21314))
(.stop 159 t23894 t21180))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23893 t21311)
(.stop 159 t23893 t21310))
(.right true 220312500000000000000000000
(.stop 127 t23894 t21311)
(.stop 127 t23894 t21310))))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t23900 t21214)
(.stop 95 t23900 t21213))
(.stop 63 t23901 t21175))
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t23896 t21214)
(.stop 95 t23896 t21213))
(.stop 95 t23897 t21175)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t23900 t21180)
(.stop 95 t23900 t21181))
(.stop 95 t23901 t21174))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t23896 t21180)
(.stop 127 t23896 t21181))
(.stop 95 t23897 t21174)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t23902 t21171)
(.stop 31 t23903 t21171))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t23916 t21271)
(.stop 63 t23917 t21271))
(.stop 47 t23903 t21271)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23905 t21171)
(.left true 1021411132812500000000000000
(.stop 63 t23918 t21171)
(.stop 47 t23919 t21171)))
(.stop 47 t23907 t21171))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23905 t21271)
(.right true 176250000000000000000000000
(.stop 63 t23906 t21175)
(.stop 63 t23906 t21174)))
(.stop 47 t23907 t21271)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t23920 t21161)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23921 t21375)
(.left false 812500000000000000000000000
(.stop 95 t23922 t21375)
(.left true 463012695312500000000000000
(.stop 95 t23923 t21375)
(.stop 95 t23924 t21375))))
(.left true 402519531250000000000000000
(.stop 127 t23921 t21376)
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t23922 t21490)
(.stop 159 t23922 t21489))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23923 t21490)
(.stop 95 t23924 t21490))
(.right false 141562500000000000000000000
(.stop 95 t23925 t21495)
(.stop 95 t23925 t21496)))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23926 t21375)
(.stop 95 t23926 t21376))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23927 t21375)
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21375)
(.stop 95 t23929 t21375))
(.left true 463012695312500000000000000
(.stop 95 t23930 t21375)
(.stop 127 t23931 t21375))))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t23932 t21376)
(.stop 95 t23933 t21376))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21490)
(.stop 159 t23929 t21490))
(.right false 141562500000000000000000000
(.stop 127 t23934 t21495)
(.stop 127 t23934 t21496)))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t21490)
(.right false 141562500000000000000000000
(.stop 95 t23931 t21535)
(.stop 95 t23931 t21509)))
(.right false 141562500000000000000000000
(.stop 159 t23935 t21495)
(.stop 127 t23935 t21496))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 159 t23920 t21167)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23921 t21387)
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23922 t21498)
(.stop 127 t23922 t21497))
(.right true 102812500000000000000000000
(.stop 95 t23925 t21498)
(.left true 463012695312500000000000000
(.stop 95 t23923 t21497)
(.stop 95 t23924 t21497)))))
(.left true 402519531250000000000000000
(.stop 127 t23921 t21386)
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23922 t21388)
(.stop 127 t23922 t21389))
(.right false 235937500000000000000000000
(.stop 127 t23925 t21388)
(.stop 127 t23925 t21389))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23920 t21195)
(.stop 95 t23920 t21194))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 159 t23921 t21195)
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23922 t21393)
(.stop 127 t23922 t21392))
(.right true 102812500000000000000000000
(.stop 95 t23925 t21393)
(.stop 159 t23925 t21392))))
(.left true 402519531250000000000000000
(.stop 159 t23921 t21194)
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23922 t21499)
(.stop 127 t23922 t21500))
(.right false 330312500000000000000000000
(.stop 127 t23925 t21499)
(.stop 159 t23925 t21500)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23926 t21387)
(.stop 95 t23926 t21386))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t23927 t21387)
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21498)
(.stop 95 t23929 t21498))
(.left true 463012695312500000000000000
(.stop 95 t23928 t21497)
(.stop 127 t23929 t21497)))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t21498)
(.stop 95 t23931 t21498))
(.left true 463012695312500000000000000
(.stop 95 t23930 t21497)
(.stop 127 t23931 t21497)))))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23927 t21388)
(.stop 95 t23927 t21389))
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t23934 t21388)
(.stop 127 t23934 t21389))
(.right false 235937500000000000000000000
(.stop 127 t23935 t21388)
(.stop 127 t23935 t21389))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t21195)
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23927 t21393)
(.stop 95 t23927 t21392))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21393)
(.stop 95 t23929 t21393))
(.left true 463012695312500000000000000
(.stop 95 t23930 t21393)
(.stop 127 t23931 t21393)))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21392)
(.stop 127 t23929 t21392))
(.left true 463012695312500000000000000
(.stop 95 t23930 t21392)
(.stop 127 t23931 t21392))))))
(.left true 309453125000000000000000000
(.stop 95 t23926 t21194)
(.left true 402519531250000000000000000
(.stop 159 t23927 t21194)
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 159 t23934 t21499)
(.stop 191 t23934 t21500))
(.right false 330312500000000000000000000
(.stop 159 t23935 t21499)
(.stop 191 t23935 t21500)))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23936 t21375)
(.stop 95 t23937 t21375))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t23938 t21521)
(.stop 95 t23938 t21522))
(.left false 843750000000000000000000000
(.stop 95 t23939 t21375)
(.stop 95 t23940 t21375))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t23936 t21506)
(.stop 95 t23936 t21507))
(.stop 255 t23937 t21376))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t23938 t21535)
(.stop 95 t23938 t21509))
(.right false 141562500000000000000000000
(.stop 95 t23938 t21495)
(.stop 95 t23938 t21496)))
(.right false 141562500000000000000000000
(.stop 95 t23941 t21506)
(.right true 176250000000000000000000000
(.stop 95 t23941 t21509)
(.stop 95 t23941 t21496))))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t23942 t21375)
(.stop 63 t23943 t21375))
(.left true 798051757812500000000000000
(.stop 95 t23942 t21376)
(.stop 63 t23943 t21376)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23944 t21375)
(.stop 63 t23945 t21375))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t23944 t21506)
(.stop 127 t23944 t21507))
(.stop 95 t23945 t21376)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23936 t21387)
(.stop 127 t23937 t21387))
(.left true 611918945312500000000000000
(.stop 159 t23936 t21386)
(.stop 127 t23937 t21386)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t23938 t21498)
(.stop 159 t23938 t21497))
(.right true 102812500000000000000000000
(.stop 95 t23941 t21498)
(.stop 159 t23941 t21497)))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t23938 t21388)
(.stop 127 t23938 t21389))
(.right false 235937500000000000000000000
(.stop 95 t23941 t21388)
(.stop 95 t23941 t21389)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t23936 t21393)
(.stop 95 t23936 t21392))
(.right true 102812500000000000000000000
(.stop 95 t23937 t21393)
(.stop 95 t23937 t21392)))
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t23938 t21393)
(.stop 127 t23938 t21392))
(.right true 102812500000000000000000000
(.stop 95 t23941 t21393)
(.stop 127 t23941 t21392))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23936 t21194)
(.stop 127 t23937 t21194))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23938 t21499)
(.stop 127 t23938 t21500))
(.right false 330312500000000000000000000
(.stop 127 t23941 t21499)
(.stop 127 t23941 t21500))))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t23942 t21387)
(.stop 95 t23942 t21386))
(.stop 63 t23943 t21167))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23944 t21498)
(.stop 127 t23944 t21497))
(.right false 235937500000000000000000000
(.stop 95 t23944 t21388)
(.stop 95 t23944 t21389)))
(.stop 159 t23945 t21167)))
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t21195)
(.stop 63 t23943 t21195))
(.left true 798051757812500000000000000
(.stop 95 t23942 t21194)
(.stop 63 t23943 t21194)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t23944 t21393)
(.stop 127 t23944 t21392))
(.stop 95 t23945 t21195))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t23944 t21499)
(.stop 127 t23944 t21500))
(.stop 95 t23945 t21194)))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21521)
(.stop 95 t23947 t21521))
(.left false 906250000000000000000000000
(.stop 95 t23946 t21522)
(.stop 95 t23947 t21522)))
(.left false 906250000000000000000000000
(.stop 127 t23948 t21375)
(.right false 47187500000000000000000000
(.stop 95 t23949 t21521)
(.stop 95 t23949 t21522))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t21521)
(.left true 571202392578125000000000000
(.stop 95 t23951 t21521)
(.stop 95 t23952 t21521)))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23953 t21522)
(.stop 95 t23954 t21522))
(.left true 571202392578125000000000000
(.stop 95 t23951 t21522)
(.stop 127 t23952 t21522))))
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t21521)
(.stop 95 t23956 t21521))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.stop 95 t23955 t21531)
(.stop 95 t23955 t21530))
(.right true 176250000000000000000000000
(.stop 95 t23956 t21531)
(.stop 95 t23956 t21530))))
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21564)
(.stop 95 t23958 t21564))
(.left false 984375000000000000000000000
(.stop 95 t23957 t21566)
(.stop 95 t23958 t21566)))
(.left false 984375000000000000000000000
(.stop 95 t23959 t21521)
(.right false 23593750000000000000000000
(.stop 127 t23960 t21564)
(.left true 677356262207031250000000000
(.stop 95 t23961 t21566)
(.stop 95 t23962 t21566)))))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21531)
(.right false 70781250000000000000000000
(.stop 95 t23958 t21573)
(.stop 127 t23958 t21574)))
(.right false 70781250000000000000000000
(.stop 127 t23963 t21571)
(.stop 127 t23963 t21572)))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23959 t21531)
(.left true 677356262207031250000000000
(.right false 70781250000000000000000000
(.stop 95 t23961 t21573)
(.stop 127 t23961 t21574))
(.right false 70781250000000000000000000
(.stop 95 t23962 t21573)
(.stop 127 t23962 t21574))))
(.left false 984375000000000000000000000
(.stop 95 t23959 t21530)
(.right false 70781250000000000000000000
(.stop 95 t23960 t21571)
(.stop 95 t23960 t21572)))))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21535)
(.stop 95 t23947 t21535))
(.left false 906250000000000000000000000
(.stop 95 t23946 t21509)
(.stop 127 t23947 t21509)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21495)
(.stop 95 t23947 t21495))
(.stop 159 t23964 t21496)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21506)
(.left true 654962158203125000000000000
(.stop 127 t23965 t21506)
(.stop 95 t23966 t21506)))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21509)
(.left true 654962158203125000000000000
(.stop 95 t23965 t21509)
(.stop 95 t23966 t21509)))
(.left false 906250000000000000000000000
(.stop 95 t23948 t21496)
(.stop 95 t23949 t21496)))))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23953 t21535)
(.stop 95 t23954 t21535))
(.left true 571202392578125000000000000
(.stop 95 t23951 t21535)
(.stop 127 t23952 t21535)))
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23950 t21544)
(.stop 95 t23950 t21543))
(.right true 102812500000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23951 t21544)
(.stop 95 t23952 t21544))
(.stop 127 t23967 t21543))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21495)
(.left true 571202392578125000000000000
(.stop 95 t23951 t21495)
(.stop 95 t23952 t21495)))
(.left false 968750000000000000000000000
(.stop 127 t23950 t21496)
(.stop 127 t23967 t21496))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t23955 t21535)
(.stop 127 t23956 t21535))
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.stop 95 t23955 t21544)
(.stop 95 t23955 t21543))
(.right true 102812500000000000000000000
(.stop 95 t23956 t21544)
(.stop 95 t23956 t21543))))
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21546)
(.stop 127 t23958 t21546))
(.left false 984375000000000000000000000
(.stop 95 t23957 t21545)
(.stop 127 t23958 t21545)))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t21546)
(.left true 677356262207031250000000000
(.stop 127 t23961 t21546)
(.stop 127 t23962 t21546)))
(.left false 984375000000000000000000000
(.stop 95 t23959 t21545)
(.stop 127 t23960 t21545))))
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21544)
(.right true 55078125000000000000000000
(.stop 95 t23958 t21587)
(.stop 95 t23958 t21586)))
(.stop 127 t23963 t21543))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23959 t21544)
(.right true 55078125000000000000000000
(.stop 127 t23960 t21587)
(.stop 127 t23960 t21586)))
(.left false 984375000000000000000000000
(.stop 95 t23959 t21543)
(.stop 127 t23960 t21543))))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t21495)
(.stop 95 t23956 t21495))
(.left true 654962158203125000000000000
(.right false 117968750000000000000000000
(.stop 95 t23963 t21541)
(.stop 95 t23963 t21542))
(.right false 117968750000000000000000000
(.stop 127 t23968 t21541)
(.stop 127 t23968 t21542))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t21496)
(.stop 95 t23956 t21496))
(.left true 654962158203125000000000000
(.stop 127 t23963 t21496)
(.stop 127 t23968 t21496))))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t21375)
(.right false 47187500000000000000000000
(.stop 95 t23970 t21521)
(.stop 127 t23970 t21522)))
(.stop 127 t23971 t21375))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t21506)
(.left true 748028564453125000000000000
(.stop 95 t23972 t21506)
(.stop 95 t23973 t21506)))
(.left false 906250000000000000000000000
(.stop 127 t23969 t21507)
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t23972 t21509)
(.stop 95 t23973 t21509))
(.stop 95 t23970 t21496))))
(.left false 906250000000000000000000000
(.stop 95 t23974 t21376)
(.stop 127 t23975 t21376))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t23976 t21521)
(.stop 95 t23977 t21521))
(.left true 748028564453125000000000000
(.stop 127 t23976 t21522)
(.stop 95 t23977 t21522)))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t21521)
(.right false 23593750000000000000000000
(.stop 127 t23979 t21564)
(.left true 723889465332031250000000000
(.stop 95 t23980 t21566)
(.stop 95 t23981 t21566))))
(.left false 984375000000000000000000000
(.stop 95 t23982 t21521)
(.stop 95 t23983 t21521)))
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23978 t21531)
(.stop 95 t23978 t21530))
(.right true 176250000000000000000000000
(.left true 723889465332031250000000000
(.right false 70781250000000000000000000
(.stop 95 t23980 t21573)
(.stop 127 t23980 t21574))
(.stop 127 t23981 t21531))
(.right false 70781250000000000000000000
(.stop 95 t23979 t21571)
(.stop 95 t23979 t21572))))
(.left false 984375000000000000000000000
(.stop 95 t23982 t21522)
(.right true 176250000000000000000000000
(.stop 95 t23983 t21531)
(.stop 95 t23983 t21530))))))
(.left false 968750000000000000000000000
(.stop 95 t23984 t21375)
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.stop 95 t23985 t21521)
(.stop 95 t23985 t21522))
(.stop 95 t23986 t21375))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 176250000000000000000000000
(.stop 127 t23976 t21535)
(.stop 95 t23976 t21495))
(.stop 95 t23977 t21506))
(.left true 748028564453125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t21546)
(.left true 723889465332031250000000000
(.stop 127 t23980 t21546)
(.stop 95 t23981 t21546)))
(.left false 984375000000000000000000000
(.stop 95 t23978 t21545)
(.stop 159 t23979 t21545)))
(.left false 984375000000000000000000000
(.stop 95 t23978 t21495)
(.stop 127 t23979 t21495)))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t21546)
(.stop 95 t23983 t21546))
(.stop 95 t23987 t21545))
(.stop 95 t23987 t21495))))
(.left false 968750000000000000000000000
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.stop 95 t23976 t21544)
(.stop 95 t23976 t21543))
(.stop 95 t23977 t21509))
(.left true 748028564453125000000000000
(.stop 95 t23976 t21496)
(.stop 95 t23977 t21496)))
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23978 t21544)
(.left true 723889465332031250000000000
(.right true 55078125000000000000000000
(.stop 95 t23980 t21587)
(.stop 95 t23980 t21586))
(.stop 127 t23981 t21544)))
(.left false 984375000000000000000000000
(.stop 95 t23978 t21543)
(.stop 127 t23979 t21543)))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t21544)
(.stop 95 t23983 t21544))
(.stop 95 t23987 t21543)))
(.left true 748028564453125000000000000
(.stop 127 t23988 t21496)
(.stop 95 t23987 t21496)))))
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t23984 t21506)
(.left true 850401611328125000000000000
(.stop 95 t23989 t21507)
(.stop 95 t23990 t21507)))
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23985 t21506)
(.stop 95 t23986 t21506))
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.stop 95 t23985 t21509)
(.stop 95 t23985 t21496))
(.stop 95 t23986 t21507))))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21498)
(.stop 127 t23947 t21498))
(.right false 235937500000000000000000000
(.stop 127 t23964 t21517)
(.stop 127 t23964 t21518)))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21498)
(.left true 654962158203125000000000000
(.stop 95 t23965 t21498)
(.stop 95 t23966 t21498)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21517)
(.stop 95 t23949 t21517))
(.left false 906250000000000000000000000
(.stop 95 t23948 t21518)
(.stop 95 t23949 t21518)))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t23964 t21388)
(.stop 127 t23964 t21389))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21388)
(.stop 127 t23949 t21388))
(.stop 319 t23991 t21389))))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23953 t21498)
(.stop 127 t23954 t21498))
(.left true 571202392578125000000000000
(.stop 95 t23951 t21498)
(.right true 55078125000000000000000000
(.stop 95 t23952 t23996)
(.stop 127 t23952 t23995))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21517)
(.stop 127 t23967 t21517))
(.left false 968750000000000000000000000
(.stop 127 t23950 t21518)
(.stop 127 t23967 t21518))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.stop 127 t23955 t21591)
(.stop 127 t23955 t21592))
(.right false 235937500000000000000000000
(.stop 127 t23956 t21591)
(.stop 127 t23956 t21592)))
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21594)
(.stop 127 t23958 t21594))
(.stop 127 t23963 t21593))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21596)
(.stop 127 t23958 t21596))
(.stop 95 t23963 t21595)))
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t21594)
(.left true 677356262207031250000000000
(.stop 95 t23961 t21594)
(.stop 95 t23962 t21594)))
(.stop 127 t23968 t21593))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t21596)
(.left true 677356262207031250000000000
(.stop 127 t23961 t21596)
(.stop 127 t23962 t21596)))
(.stop 127 t23968 t21595)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t21517)
(.stop 95 t23956 t21517))
(.left true 654962158203125000000000000
(.stop 127 t23963 t21517)
(.stop 127 t23968 t21517)))
(.left false 968750000000000000000000000
(.stop 127 t23993 t21518)
(.left true 654962158203125000000000000
(.stop 127 t23963 t21518)
(.stop 127 t23968 t21518))))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21388)
(.stop 127 t23967 t21388))
(.stop 159 t23992 t21389))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23993 t21388)
(.left true 654962158203125000000000000
(.stop 127 t23963 t21388)
(.stop 127 t23968 t21388)))
(.left false 968750000000000000000000000
(.stop 127 t23993 t21389)
(.stop 159 t23994 t21389))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21393)
(.right true 55078125000000000000000000
(.stop 95 t23947 t21600)
(.stop 95 t23947 t21599)))
(.left false 906250000000000000000000000
(.stop 95 t23948 t21393)
(.left true 654962158203125000000000000
(.stop 127 t23965 t21393)
(.stop 127 t23966 t21393))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23964 t21597)
(.stop 127 t23964 t21598))
(.left false 906250000000000000000000000
(.stop 127 t23948 t21392)
(.right false 330312500000000000000000000
(.stop 127 t23949 t21597)
(.stop 127 t23949 t21598)))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t23950 t21600)
(.stop 127 t23950 t21599))
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23951 t21600)
(.stop 95 t23952 t21600))
(.stop 127 t23967 t21599)))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23955 t21600)
(.stop 95 t23955 t21599))
(.right true 55078125000000000000000000
(.stop 95 t23956 t21600)
(.stop 95 t23956 t21599)))
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23957 t21600)
(.right false 330312500000000000000000000
(.stop 127 t23958 t21611)
(.stop 127 t23958 t21612)))
(.stop 127 t23963 t21599))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23959 t21600)
(.right false 330312500000000000000000000
(.left true 677356262207031250000000000
(.stop 127 t23961 t21611)
(.stop 127 t23962 t21611))
(.left true 677356262207031250000000000
(.stop 127 t23961 t21612)
(.stop 127 t23962 t21612))))
(.right false 330312500000000000000000000
(.stop 127 t23968 t21607)
(.stop 95 t23968 t21608))))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21597)
(.stop 127 t23967 t21597))
(.stop 159 t23992 t21598))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23993 t21597)
(.stop 127 t23993 t21598))
(.right false 330312500000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t23963 t21597)
(.stop 127 t23968 t21597))
(.stop 159 t23994 t21598))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23964 t21499)
(.stop 159 t23964 t21500))
(.right false 330312500000000000000000000
(.stop 191 t23991 t21499)
(.stop 191 t23991 t21500)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 159 t23992 t21499)
(.stop 159 t23992 t21500))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23993 t21499)
(.stop 159 t23994 t21499))
(.left false 968750000000000000000000000
(.stop 127 t23993 t21500)
(.stop 127 t23994 t21500)))))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t21498)
(.left true 748028564453125000000000000
(.stop 95 t23972 t21498)
(.stop 95 t23973 t21498)))
(.left false 906250000000000000000000000
(.stop 127 t23969 t21497)
(.right false 235937500000000000000000000
(.stop 95 t23970 t21517)
(.stop 95 t23970 t21518))))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t21388)
(.stop 95 t23970 t21388))
(.left false 906250000000000000000000000
(.stop 95 t23969 t21389)
(.stop 127 t23970 t21389))))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23974 t21387)
(.stop 127 t23975 t21387))
(.right false 235937500000000000000000000
(.stop 95 t23971 t21388)
(.stop 95 t23971 t21389))))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.stop 127 t23976 t21591)
(.stop 127 t23976 t21592))
(.stop 127 t23977 t21498))
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t21594)
(.left true 723889465332031250000000000
(.stop 95 t23980 t21594)
(.stop 95 t23981 t21594)))
(.stop 127 t23988 t21593))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t21596)
(.left true 723889465332031250000000000
(.stop 127 t23980 t21596)
(.stop 95 t23981 t21596)))
(.stop 127 t23988 t21595)))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t21591)
(.stop 127 t23983 t21591))
(.right true 55078125000000000000000000
(.stop 127 t23987 t21596)
(.stop 95 t23987 t21595)))))
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t23976 t21517)
(.stop 95 t23977 t21517))
(.stop 159 t23997 t21518))
(.right false 235937500000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23988 t21517)
(.stop 95 t23987 t21517))
(.left true 748028564453125000000000000
(.stop 127 t23988 t21518)
(.stop 95 t23987 t21518)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t21388)
(.left true 748028564453125000000000000
(.stop 127 t23988 t21388)
(.stop 95 t23987 t21388)))
(.left false 968750000000000000000000000
(.stop 127 t23997 t21389)
(.stop 159 t23998 t21389))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23984 t21498)
(.stop 95 t23984 t21497))
(.right true 102812500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23985 t21498)
(.stop 95 t23986 t21498))
(.left true 850401611328125000000000000
(.stop 95 t23985 t21497)
(.stop 95 t23986 t21497))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23984 t21388)
(.stop 95 t23999 t21388))
(.stop 191 t24000 t21389)))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t21393)
(.left true 748028564453125000000000000
(.stop 95 t23972 t21393)
(.stop 95 t23973 t21393)))
(.left false 906250000000000000000000000
(.stop 127 t23969 t21392)
(.left true 748028564453125000000000000
(.stop 127 t23972 t21392)
(.stop 95 t23973 t21392))))
(.right true 102812500000000000000000000
(.stop 127 t23971 t21393)
(.stop 127 t23971 t21392)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 255 t24001 t21499)
(.stop 159 t24001 t21500))
(.stop 159 t23971 t21194)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23976 t21600)
(.stop 95 t23976 t21599))
(.right true 55078125000000000000000000
(.stop 95 t23977 t21600)
(.stop 95 t23977 t21599)))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23978 t21600)
(.left true 723889465332031250000000000
(.right false 330312500000000000000000000
(.stop 127 t23980 t21611)
(.stop 127 t23980 t21612))
(.stop 127 t23981 t21600)))
(.right false 330312500000000000000000000
(.stop 127 t23988 t21607)
(.stop 95 t23988 t21608)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t21600)
(.stop 127 t23983 t21600))
(.stop 127 t23987 t21599))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 159 t23976 t21392)
(.stop 127 t23977 t21392))
(.left true 748028564453125000000000000
(.right false 330312500000000000000000000
(.stop 127 t23988 t21597)
(.stop 127 t23988 t21598))
(.stop 159 t23987 t21392))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23984 t21393)
(.left true 850401611328125000000000000
(.stop 127 t23985 t21393)
(.stop 95 t23986 t21393)))
(.left false 968750000000000000000000000
(.stop 95 t23984 t21392)
(.stop 127 t23999 t21392))))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t21499)
(.stop 127 t23998 t21499))
(.left false 968750000000000000000000000
(.stop 127 t23997 t21500)
(.stop 127 t23998 t21500)))
(.left false 968750000000000000000000000
(.stop 127 t23984 t21194)
(.stop 191 t23999 t21194)))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t24002 t21161)
(.left true 1021411132812500000000000000
(.stop 63 t24003 t21161)
(.stop 47 t24004 t21161)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24002 t21167)
(.stop 63 t24002 t21168))
(.right false 283125000000000000000000000
(.stop 95 t24005 t21167)
(.left true 1021411132812500000000000000
(.stop 63 t24003 t21168)
(.stop 47 t24004 t21168)))))
(.right false 188750000000000000000000000
(.stop 47 t24006 t21161)
(.stop 63 t24006 t21163)))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24007 t21161)
(.stop 47 t24008 t21161))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 95 t24009 t21375)
(.stop 127 t24009 t21376))
(.stop 63 t24010 t21161)))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24007 t21167)
(.stop 47 t24008 t21167))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t24007 t21195)
(.stop 63 t24007 t21194))
(.stop 63 t24008 t21168)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 127 t24009 t21387)
(.stop 95 t24009 t21386))
(.stop 63 t24010 t21167))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24011 t21195)
(.stop 95 t24012 t21195))
(.stop 95 t24009 t21194))
(.stop 63 t24010 t21168)))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t24013 t21161)
(.stop 47 t24014 t21161))
(.left false 937500000000000000000000000
(.stop 47 t24013 t21163)
(.stop 95 t24014 t21163)))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23920 t21208)
(.stop 95 t23920 t21207))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t23921 t21208)
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23922 t21462)
(.stop 95 t23922 t21459))
(.right false 471875000000000000000000000
(.stop 127 t23925 t21462)
(.stop 127 t23925 t21459))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23921 t21302)
(.stop 95 t23921 t21303))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t23922 t21302)
(.stop 159 t23925 t21302))
(.left false 812500000000000000000000000
(.stop 127 t23922 t21303)
(.stop 127 t23925 t21303))))))
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23926 t21208)
(.stop 127 t23926 t21207))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23927 t21462)
(.stop 95 t23927 t21459))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21462)
(.stop 95 t23929 t21462))
(.left true 463012695312500000000000000
(.stop 95 t23928 t21459)
(.stop 95 t23929 t21459)))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t21462)
(.stop 127 t23931 t21462))
(.left true 463012695312500000000000000
(.stop 95 t23930 t21459)
(.stop 159 t23931 t21459)))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23927 t21302)
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21302)
(.stop 127 t23929 t21302))
(.left true 463012695312500000000000000
(.stop 95 t23930 t21302)
(.stop 127 t23931 t21302))))
(.left true 402519531250000000000000000
(.stop 95 t23927 t21303)
(.left false 937500000000000000000000000
(.stop 159 t23934 t21303)
(.stop 159 t23935 t21303)))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23920 t21176)
(.stop 127 t23920 t21177))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23921 t21456)
(.stop 127 t23921 t21455))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24015 t21176)
(.stop 159 t24016 t21176))
(.right true 220312500000000000000000000
(.stop 191 t23925 t21456)
(.stop 255 t23925 t21455))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23921 t21401)
(.stop 127 t23921 t21400))
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t23922 t21401)
(.stop 191 t23925 t21401))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24015 t21400)
(.stop 127 t24016 t21400))
(.stop 191 t23925 t21400))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t21176)
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23927 t21456)
(.stop 127 t23927 t21455))
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.stop 255 t23934 t21456)
(.stop 191 t23934 t21455))
(.right true 220312500000000000000000000
(.stop 191 t23935 t21456)
(.stop 159 t23935 t21455)))))
(.left true 309453125000000000000000000
(.stop 127 t23926 t21177)
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23927 t21401)
(.stop 127 t23927 t21400))
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t23934 t21401)
(.stop 159 t23935 t21401))
(.left false 937500000000000000000000000
(.stop 159 t23934 t21400)
(.stop 159 t23935 t21400))))))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23920 t21214)
(.stop 95 t23920 t21213))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23921 t21214)
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23922 t21637)
(.stop 95 t23922 t21638))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23923 t21637)
(.stop 95 t23924 t21637))
(.left true 463012695312500000000000000
(.stop 95 t23923 t21638)
(.stop 95 t23924 t21638)))))
(.left true 402519531250000000000000000
(.stop 159 t23921 t21213)
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23922 t21318)
(.stop 127 t23922 t21319))
(.right false 660625000000000000000000000
(.stop 127 t23925 t21318)
(.stop 127 t23925 t21319))))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t21214)
(.left true 402519531250000000000000000
(.stop 127 t23927 t21214)
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21640)
(.stop 95 t23929 t21640))
(.right false 660625000000000000000000000
(.stop 95 t23934 t21669)
(.stop 95 t23934 t21671)))
(.right true 55078125000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t21640)
(.stop 95 t23931 t21640))
(.right false 660625000000000000000000000
(.stop 95 t23935 t21669)
(.stop 95 t23935 t21671))))))
(.left true 309453125000000000000000000
(.stop 95 t23926 t21213)
(.left true 402519531250000000000000000
(.stop 159 t23927 t21213)
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t23934 t21318)
(.stop 127 t23934 t21319))
(.right false 660625000000000000000000000
(.stop 159 t23935 t21318)
(.stop 127 t23935 t21319)))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23920 t21199)
(.stop 159 t23920 t21198))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23921 t21315)
(.stop 127 t23921 t21311))
(.right false 660625000000000000000000000
(.stop 127 t23921 t21314)
(.stop 127 t23921 t21310)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t23922 t21315)
(.stop 191 t23925 t21315))
(.left false 812500000000000000000000000
(.stop 191 t23922 t21311)
(.stop 191 t23925 t21311)))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24015 t21314)
(.stop 127 t24016 t21314))
(.stop 191 t23925 t21314))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24015 t21310)
(.stop 127 t24016 t21310))
(.stop 191 t23925 t21310))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23926 t21199)
(.stop 127 t23926 t21198))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23927 t21315)
(.stop 127 t23927 t21311))
(.right false 660625000000000000000000000
(.stop 127 t23927 t21314)
(.stop 127 t23927 t21310)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t23934 t21315)
(.stop 159 t23935 t21315))
(.left false 937500000000000000000000000
(.stop 159 t23934 t21311)
(.stop 159 t23935 t21311)))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t23934 t21314)
(.stop 127 t23935 t21314))
(.left false 937500000000000000000000000
(.stop 159 t23934 t21310)
(.stop 127 t23935 t21310)))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23936 t21462)
(.stop 95 t23936 t21459))
(.right false 471875000000000000000000000
(.stop 95 t23937 t21462)
(.stop 95 t23937 t21459)))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23938 t21462)
(.stop 127 t23938 t21459))
(.right false 471875000000000000000000000
(.stop 95 t23941 t21462)
(.stop 127 t23941 t21459))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23936 t21302)
(.stop 95 t23937 t21302))
(.left true 611918945312500000000000000
(.stop 127 t23938 t21302)
(.stop 127 t23941 t21302)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23936 t21303)
(.stop 95 t23937 t21303))
(.left true 611918945312500000000000000
(.stop 127 t23938 t21303)
(.stop 127 t23941 t21303)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23936 t21456)
(.stop 127 t23936 t21455))
(.stop 159 t23937 t21176))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t23938 t21456)
(.stop 159 t23938 t21455))
(.right true 220312500000000000000000000
(.stop 127 t23941 t21456)
(.stop 127 t23941 t21455))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23936 t21401)
(.stop 127 t23936 t21400))
(.right true 220312500000000000000000000
(.stop 127 t23937 t21401)
(.stop 127 t23937 t21400)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23938 t21401)
(.stop 159 t23938 t21400))
(.right true 220312500000000000000000000
(.stop 127 t23941 t21401)
(.stop 127 t23941 t21400))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 127 t23942 t21304)
(.right true 102812500000000000000000000
(.stop 95 t23942 t21459)
(.stop 95 t23942 t21303)))
(.right false 471875000000000000000000000
(.stop 63 t23943 t21304)
(.stop 95 t23943 t21305)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23944 t21462)
(.stop 95 t23944 t21459))
(.stop 95 t23945 t21208))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t23944 t21302)
(.stop 95 t23945 t21302))
(.left true 798051757812500000000000000
(.stop 127 t23944 t21303)
(.stop 95 t23945 t21303)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t23942 t21176)
(.stop 95 t23943 t21176))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23944 t21456)
(.stop 127 t23944 t21455))
(.stop 95 t23945 t21176)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t23942 t21177)
(.stop 95 t23943 t21177))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23944 t21401)
(.stop 127 t23944 t21400))
(.stop 95 t23945 t21177))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21656)
(.stop 95 t23947 t21656))
(.stop 127 t23964 t21655))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21654)
(.stop 95 t23947 t21654))
(.stop 127 t23964 t21653)))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21462)
(.right true 55078125000000000000000000
(.stop 95 t23949 t21656)
(.stop 95 t23949 t21655)))
(.left false 906250000000000000000000000
(.stop 127 t23948 t21459)
(.right true 55078125000000000000000000
(.stop 95 t23949 t21654)
(.stop 95 t23949 t21653)))))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21656)
(.left true 571202392578125000000000000
(.stop 95 t23951 t21656)
(.stop 95 t23952 t21656)))
(.left false 968750000000000000000000000
(.stop 95 t23950 t21655)
(.stop 127 t23967 t21655)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21654)
(.left true 571202392578125000000000000
(.stop 95 t23951 t21654)
(.stop 127 t23952 t21654)))
(.stop 159 t23992 t21653)))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t21656)
(.stop 127 t23956 t21656))
(.stop 127 t23993 t21655))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 127 t23957 t21656)
(.right true 28457031250000000000000000
(.stop 127 t23958 t21664)
(.stop 95 t23958 t21663)))
(.left false 984375000000000000000000000
(.stop 127 t23959 t21656)
(.right true 28457031250000000000000000
(.left true 677356262207031250000000000
(.stop 95 t23961 t21664)
(.stop 127 t23962 t21664))
(.stop 95 t23960 t21663))))
(.left true 654962158203125000000000000
(.stop 127 t23963 t21655)
(.stop 127 t23968 t21655))))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t23955 t21654)
(.stop 127 t23956 t21654))
(.stop 127 t23993 t21653))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21666)
(.stop 127 t23958 t21666))
(.stop 95 t23963 t21665))
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 95 t23959 t21666)
(.stop 95 t23959 t21665))
(.right true 28457031250000000000000000
(.left true 677356262207031250000000000
(.stop 127 t23961 t21666)
(.stop 127 t23962 t21666))
(.stop 95 t23960 t21665))))
(.left true 654962158203125000000000000
(.stop 95 t23963 t21653)
(.stop 95 t23968 t21653)))))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.left false 906250000000000000000000000
(.stop 127 t23946 t21302)
(.stop 127 t23947 t21302))
(.left false 906250000000000000000000000
(.stop 127 t23948 t21302)
(.stop 159 t23949 t21302)))
(.left true 611918945312500000000000000
(.stop 159 t23964 t21303)
(.left false 906250000000000000000000000
(.stop 127 t23948 t21303)
(.stop 127 t23949 t21303))))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21302)
(.stop 159 t23967 t21302))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t23955 t21302)
(.stop 127 t23956 t21302))
(.right true 143203125000000000000000000
(.stop 127 t23994 t21650)
(.stop 127 t23994 t21649))))
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t23992 t21652)
(.stop 127 t23992 t21651))
(.left false 968750000000000000000000000
(.stop 159 t23993 t21303)
(.right true 143203125000000000000000000
(.stop 127 t23994 t21652)
(.stop 127 t23994 t21651)))))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t23964 t21456)
(.stop 159 t23964 t21455))
(.right true 220312500000000000000000000
(.stop 255 t23991 t21456)
(.stop 159 t23991 t21455)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t23992 t21456)
(.stop 159 t23992 t21455))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t24017 t21641)
(.stop 127 t24017 t21642))
(.stop 191 t24017 t21455))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t23964 t21401)
(.stop 159 t23964 t21400))
(.right true 220312500000000000000000000
(.stop 159 t23991 t21401)
(.stop 159 t23991 t21400)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t23992 t21401)
(.stop 127 t23992 t21400))
(.right true 220312500000000000000000000
(.stop 191 t24017 t21401)
(.stop 159 t24017 t21400))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t21462)
(.left true 748028564453125000000000000
(.stop 127 t23972 t21462)
(.stop 95 t23973 t21462)))
(.left false 906250000000000000000000000
(.stop 127 t23969 t21459)
(.left true 748028564453125000000000000
(.stop 127 t23972 t21459)
(.stop 95 t23973 t21459))))
(.right false 471875000000000000000000000
(.stop 127 t23971 t21462)
(.left false 906250000000000000000000000
(.stop 95 t23974 t21459)
(.stop 95 t23975 t21459))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t23969 t21302)
(.stop 127 t23970 t21302))
(.stop 127 t23971 t21302))
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t23969 t21303)
(.stop 127 t23970 t21303))
(.stop 95 t23971 t21303))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 127 t23976 t21656)
(.stop 95 t23976 t21655))
(.right true 55078125000000000000000000
(.stop 95 t23977 t21656)
(.stop 95 t23977 t21655)))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23978 t21656)
(.left true 723889465332031250000000000
(.right true 28457031250000000000000000
(.stop 95 t23980 t21664)
(.stop 95 t23980 t21663))
(.right true 28457031250000000000000000
(.stop 95 t23981 t21664)
(.stop 95 t23981 t21663))))
(.stop 127 t23988 t21655))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t21656)
(.stop 127 t23983 t21656))
(.stop 95 t23987 t21655))))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23976 t21654)
(.stop 95 t23977 t21654))
(.stop 127 t23997 t21653))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 95 t23978 t21666)
(.stop 95 t23978 t21665))
(.right true 28457031250000000000000000
(.left true 723889465332031250000000000
(.stop 127 t23980 t21666)
(.stop 95 t23981 t21666))
(.stop 95 t23979 t21665)))
(.left false 984375000000000000000000000
(.stop 95 t23982 t21654)
(.stop 127 t23983 t21654)))
(.left true 748028564453125000000000000
(.stop 95 t23988 t21653)
(.stop 95 t23987 t21653)))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23984 t21462)
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23985 t21656)
(.stop 95 t23985 t21655))
(.stop 95 t23986 t21462)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t21459)
(.stop 95 t23990 t21459))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23985 t21654)
(.stop 95 t23985 t21653))
(.stop 95 t23986 t21459)))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23976 t21302)
(.stop 127 t23977 t21302))
(.left true 748028564453125000000000000
(.stop 127 t23988 t21302)
(.stop 127 t23987 t21302)))
(.left false 968750000000000000000000000
(.stop 95 t23984 t21302)
(.stop 127 t23999 t21302)))
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 159 t23997 t21303)
(.left true 748028564453125000000000000
(.stop 127 t23988 t21303)
(.stop 127 t23987 t21303)))
(.left false 968750000000000000000000000
(.stop 95 t23984 t21303)
(.stop 127 t23999 t21303))))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 255 t24001 t21456)
(.stop 159 t24001 t21455))
(.stop 127 t23971 t21176))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t21456)
(.stop 127 t23998 t21456))
(.stop 159 t24018 t21455))
(.left false 968750000000000000000000000
(.stop 127 t23984 t21176)
(.stop 127 t23999 t21176))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24001 t21401)
(.stop 127 t24001 t21400))
(.stop 127 t23971 t21177))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24018 t21401)
(.stop 127 t24018 t21400))
(.right true 220312500000000000000000000
(.stop 127 t24000 t21401)
(.stop 127 t24000 t21400))))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t21214)
(.stop 95 t23937 t21214))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 127 t23938 t21637)
(.stop 159 t23938 t21638))
(.right false 660625000000000000000000000
(.stop 127 t23941 t21637)
(.stop 159 t23941 t21638))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t21318)
(.stop 95 t23937 t21318))
(.left true 611918945312500000000000000
(.stop 127 t23936 t21319)
(.stop 95 t23937 t21319)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23938 t21318)
(.stop 127 t23941 t21318))
(.left true 611918945312500000000000000
(.stop 127 t23938 t21319)
(.stop 127 t23941 t21319)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23936 t21315)
(.stop 159 t23936 t21314))
(.right true 220312500000000000000000000
(.stop 127 t23937 t21315)
(.stop 127 t23937 t21314)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23936 t21311)
(.stop 159 t23936 t21310))
(.right true 220312500000000000000000000
(.stop 127 t23937 t21311)
(.stop 127 t23937 t21310))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t23938 t21315)
(.stop 159 t23938 t21314))
(.right true 220312500000000000000000000
(.stop 127 t23941 t21315)
(.stop 159 t23941 t21314)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t23938 t21311)
(.stop 159 t23938 t21310))
(.right true 220312500000000000000000000
(.stop 127 t23941 t21311)
(.stop 159 t23941 t21310))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t21214)
(.stop 63 t23943 t21214))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t23942 t21318)
(.stop 95 t23942 t21319))
(.stop 95 t23943 t21213)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t23944 t21637)
(.stop 127 t23944 t21638))
(.stop 95 t23945 t21214))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t23944 t21318)
(.stop 127 t23944 t21319))
(.stop 127 t23945 t21213))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t23942 t21180)
(.stop 159 t23942 t21181))
(.right false 660625000000000000000000000
(.stop 95 t23943 t21180)
(.stop 95 t23943 t21181)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23944 t21315)
(.stop 127 t23944 t21314))
(.right true 220312500000000000000000000
(.stop 127 t23944 t21311)
(.stop 127 t23944 t21310)))
(.right false 660625000000000000000000000
(.stop 95 t23945 t21180)
(.stop 127 t23945 t21181))))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21670)
(.stop 95 t23947 t21670))
(.stop 95 t23964 t21669))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21672)
(.stop 95 t23947 t21672))
(.stop 95 t23964 t21671)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21670)
(.stop 95 t23949 t21670))
(.stop 127 t23991 t21669))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21672)
(.stop 95 t23949 t21672))
(.stop 127 t23991 t21671))))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21670)
(.left true 571202392578125000000000000
(.stop 95 t23951 t21670)
(.stop 127 t23952 t21670)))
(.stop 127 t23992 t21669))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21672)
(.left true 571202392578125000000000000
(.stop 95 t23951 t21672)
(.stop 127 t23952 t21672)))
(.stop 127 t23992 t21671)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t23955 t21670)
(.stop 127 t23956 t21670))
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21678)
(.stop 127 t23958 t21678))
(.stop 95 t23963 t21677))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t21678)
(.left true 677356262207031250000000000
(.stop 127 t23961 t21678)
(.stop 127 t23962 t21678)))
(.stop 95 t23968 t21677))))
(.left false 968750000000000000000000000
(.stop 95 t23993 t21669)
(.stop 127 t23994 t21669)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t23955 t21672)
(.stop 127 t23956 t21672))
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21680)
(.stop 127 t23958 t21680))
(.stop 95 t23963 t21679))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t21680)
(.left true 677356262207031250000000000
(.stop 127 t23961 t21680)
(.stop 127 t23962 t21680)))
(.stop 95 t23968 t21679))))
(.left false 968750000000000000000000000
(.stop 95 t23993 t21671)
(.stop 127 t23994 t21671))))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t21318)
(.right true 143203125000000000000000000
(.stop 127 t23991 t21674)
(.stop 127 t23991 t21673)))
(.left true 611918945312500000000000000
(.stop 127 t23964 t21319)
(.stop 159 t23991 t21319)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23992 t21318)
(.right true 143203125000000000000000000
(.stop 127 t24017 t21674)
(.stop 127 t24017 t21673)))
(.left true 611918945312500000000000000
(.stop 127 t23992 t21319)
(.right true 143203125000000000000000000
(.stop 127 t24017 t21676)
(.stop 127 t24017 t21675))))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t23969 t21637)
(.right true 55078125000000000000000000
(.stop 95 t23970 t21670)
(.stop 95 t23970 t21669)))
(.left false 906250000000000000000000000
(.stop 127 t23969 t21638)
(.right true 55078125000000000000000000
(.stop 127 t23970 t21672)
(.stop 95 t23970 t21671))))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23974 t21637)
(.stop 95 t23975 t21637))
(.left false 906250000000000000000000000
(.stop 95 t23974 t21638)
(.stop 95 t23975 t21638))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t23969 t21318)
(.stop 127 t23970 t21318))
(.stop 159 t24001 t21319))
(.right false 660625000000000000000000000
(.stop 95 t23971 t21318)
(.stop 95 t23971 t21319))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23976 t21670)
(.stop 95 t23977 t21670))
(.stop 95 t23997 t21669))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 95 t23978 t21678)
(.stop 95 t23978 t21677))
(.right true 28457031250000000000000000
(.left true 723889465332031250000000000
(.stop 127 t23980 t21678)
(.stop 95 t23981 t21678))
(.stop 95 t23979 t21677)))
(.left false 984375000000000000000000000
(.stop 95 t23982 t21670)
(.stop 127 t23983 t21670)))
(.stop 127 t23998 t21669)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23976 t21672)
(.stop 95 t23977 t21672))
(.stop 95 t23997 t21671))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t21680)
(.left true 723889465332031250000000000
(.stop 127 t23980 t21680)
(.stop 95 t23981 t21680)))
(.stop 95 t23988 t21679))
(.left false 984375000000000000000000000
(.stop 95 t23982 t21672)
(.right true 28457031250000000000000000
(.stop 95 t23983 t21680)
(.stop 95 t23983 t21679))))
(.stop 127 t23998 t21671))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t21637)
(.stop 95 t23990 t21637))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23985 t21670)
(.stop 95 t23985 t21669))
(.stop 95 t23986 t21637)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t21638)
(.stop 95 t23990 t21638))
(.right true 55078125000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23985 t21672)
(.stop 95 t23986 t21672))
(.stop 95 t23999 t21671)))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t21318)
(.stop 127 t23998 t21318))
(.left false 968750000000000000000000000
(.stop 127 t23997 t21319)
(.stop 127 t23998 t21319)))
(.right false 660625000000000000000000000
(.stop 127 t24000 t21318)
(.stop 127 t24000 t21319))))))
(.left true 700332031250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23964 t21315)
(.stop 159 t23991 t21315))
(.left true 611918945312500000000000000
(.stop 159 t23964 t21311)
(.stop 159 t23991 t21311)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23992 t21315)
(.stop 159 t24017 t21315))
(.left true 611918945312500000000000000
(.stop 127 t23992 t21311)
(.stop 159 t24017 t21311))))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23964 t21314)
(.stop 159 t23991 t21314))
(.left true 611918945312500000000000000
(.stop 127 t23992 t21314)
(.stop 159 t24017 t21314)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23964 t21310)
(.stop 159 t23991 t21310))
(.left true 611918945312500000000000000
(.stop 127 t23992 t21310)
(.stop 159 t24017 t21310)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24001 t21315)
(.stop 127 t24001 t21314))
(.right true 220312500000000000000000000
(.stop 127 t24001 t21311)
(.stop 127 t24001 t21310)))
(.right false 660625000000000000000000000
(.stop 127 t23971 t21180)
(.stop 127 t23971 t21181)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t24018 t21315)
(.stop 127 t24018 t21314))
(.right true 220312500000000000000000000
(.stop 127 t24018 t21311)
(.stop 127 t24018 t21310)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24000 t21315)
(.stop 127 t24000 t21314))
(.right true 220312500000000000000000000
(.stop 127 t24000 t21311)
(.stop 127 t24000 t21310)))))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24002 t21173)
(.stop 127 t24002 t21172))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24003 t21173)
(.stop 47 t24004 t21173))
(.right false 471875000000000000000000000
(.stop 95 t24005 t21176)
(.stop 95 t24005 t21177))))
(.left false 812500000000000000000000000
(.stop 47 t24019 t21171)
(.stop 47 t24020 t21171)))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t24002 t21175)
(.left true 1021411132812500000000000000
(.stop 95 t24003 t21175)
(.stop 63 t24004 t21175)))
(.left false 812500000000000000000000000
(.stop 127 t24002 t21174)
(.left true 1021411132812500000000000000
(.stop 95 t24003 t21174)
(.stop 63 t24004 t21174))))
(.left false 812500000000000000000000000
(.stop 47 t24019 t21271)
(.stop 47 t24020 t21271))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24007 t21304)
(.stop 95 t24007 t21305))
(.stop 63 t24008 t21173))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24007 t21176)
(.stop 47 t24008 t21176))
(.left true 1021411132812500000000000000
(.stop 95 t24007 t21177)
(.stop 63 t24008 t21177))))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24009 t21462)
(.stop 95 t24009 t21459))
(.right false 471875000000000000000000000
(.stop 95 t24009 t21302)
(.stop 95 t24009 t21303)))
(.stop 95 t24010 t21173))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24009 t21176)
(.stop 63 t24010 t21176))
(.left true 1021411132812500000000000000
(.stop 95 t24009 t21177)
(.stop 63 t24010 t21177)))))
(.left false 937500000000000000000000000
(.stop 63 t24013 t21171)
(.left true 1281997070312500000000000000
(.stop 63 t24021 t21171)
(.stop 47 t24022 t21171))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24007 t21214)
(.stop 95 t24007 t21213))
(.stop 63 t24008 t21175))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24011 t21214)
(.stop 95 t24012 t21214))
(.stop 127 t24009 t21213))
(.stop 127 t24010 t21175)))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t24007 t21174)
(.stop 63 t24008 t21174))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24009 t21180)
(.stop 95 t24009 t21181))
(.stop 95 t24010 t21174))))
(.left false 937500000000000000000000000
(.stop 95 t24013 t21271)
(.right true 176250000000000000000000000
(.stop 95 t24014 t21175)
(.stop 63 t24014 t21174))))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24023 t21253)
(.stop 47 t24023 t21362))
(.right false 377500000000000000000000000
(.stop 47 t24024 t21253)
(.left true 1742675781250000000000000000
(.stop 31 t24025 t21362)
(.stop 23 t24026 t21362))))
(.left false 625000000000000000000000000
(.stop 23 t24027 t21365)
(.right false 377500000000000000000000000
(.stop 23 t24028 t21253)
(.stop 23 t24028 t21362))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t24029 t21365)
(.stop 23 t24030 t21365))
(.left false 625000000000000000000000000
(.stop 15 t24031 t21365)
(.stop 15 t24032 t21365))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t24033 t21253)
(.stop 23 t24034 t21253))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t24033 t21171)
(.stop 31 t24033 t21271))
(.stop 31 t24034 t21362)))
(.right false 377500000000000000000000000
(.stop 23 t24035 t21253)
(.stop 31 t24035 t21362)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 63 t24036 t21253)
(.stop 31 t24037 t21253))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24036 t21171)
(.stop 47 t24036 t21271))
(.stop 31 t24037 t21362)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t24038 t21253)
(.stop 23 t24039 t21253))
(.left true 2487207031250000000000000000
(.stop 23 t24038 t21362)
(.stop 23 t24039 t21362)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t24040 t21365)
(.stop 15 t24041 t21365))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t24042 t21365)
(.stop 15 t24043 t21365))
(.left true 4422988281250000000000000000
(.stop 15 t24044 t21365)
(.stop 11 t24045 t21365))))))))

theorem tree01_ok : Route.test 92 359 61322280342279 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t23786 t21215)
(.left true 309453125000000000000000000
(.stop 63 t23790 t21215)
(.stop 63 t24046 t21215)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23788 t21710)
(.stop 63 t23789 t21710))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23790 t21216)
(.stop 63 t23790 t21217))
(.right false 283125000000000000000000000
(.stop 63 t24046 t21216)
(.stop 95 t24046 t21217)))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23793 t21215)
(.stop 47 t23793 t21710))
(.right false 188750000000000000000000000
(.stop 47 t23794 t21215)
(.left true 700332031250000000000000000
(.stop 47 t23795 t21710)
(.stop 47 t23796 t21710))))
(.left false 125000000000000000000000000
(.stop 47 t23797 t21711)
(.stop 47 t23798 t21711))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23788 t21218)
(.stop 63 t23788 t21219))
(.right false 471875000000000000000000000
(.stop 63 t23789 t21218)
(.left true 402519531250000000000000000
(.stop 63 t23799 t21219)
(.stop 63 t23800 t21219))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23790 t21218)
(.stop 127 t23790 t21219))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23791 t21218)
(.stop 95 t23791 t21219))
(.right false 471875000000000000000000000
(.stop 63 t23792 t21218)
(.stop 63 t23792 t21219)))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23788 t21220)
(.stop 95 t23788 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 63 t23799 t21220)
(.stop 95 t23799 t21221))
(.right false 660625000000000000000000000
(.stop 63 t23800 t21220)
(.stop 63 t23800 t21221))))
(.left true 309453125000000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23803 t21220)
(.stop 95 t23803 t21221))
(.right false 660625000000000000000000000
(.stop 95 t23804 t21220)
(.stop 95 t23804 t21221)))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.stop 127 t23801 t21225)
(.right false 660625000000000000000000000
(.stop 95 t23802 t21220)
(.stop 95 t23802 t21221)))
(.left false 187500000000000000000000000
(.stop 95 t23805 t21225)
(.right false 660625000000000000000000000
(.stop 63 t23806 t21220)
(.stop 63 t23806 t21221)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23807 t21716)
(.stop 47 t23808 t21716))
(.left true 700332031250000000000000000
(.stop 63 t23795 t21716)
(.stop 47 t23796 t21716)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23807 t21225)
(.stop 47 t23808 t21225))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t23809 t21225)
(.stop 63 t23810 t21225))
(.stop 47 t23796 t21225))))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t23797 t21716)
(.stop 47 t23798 t21716))
(.left false 125000000000000000000000000
(.stop 47 t23797 t21225)
(.stop 47 t23798 t21225))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23811 t21215)
(.left true 402519531250000000000000000
(.stop 63 t23813 t21215)
(.stop 63 t23814 t21215)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23811 t21216)
(.stop 95 t23811 t21217))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t23813 t21216)
(.stop 63 t23814 t21216))
(.left true 402519531250000000000000000
(.stop 95 t23813 t21217)
(.stop 63 t23814 t21217)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23815 t21215)
(.left true 402519531250000000000000000
(.stop 95 t23816 t21215)
(.stop 95 t23817 t21215)))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23815 t21216)
(.left true 402519531250000000000000000
(.stop 95 t23816 t21216)
(.stop 95 t23817 t21216)))
(.left true 309453125000000000000000000
(.stop 127 t23815 t21217)
(.left true 402519531250000000000000000
(.stop 95 t23816 t21217)
(.left false 437500000000000000000000000
(.stop 63 t23818 t21217)
(.stop 95 t23819 t21217)))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23834 t21215)
(.stop 47 t23835 t21215))
(.left true 700332031250000000000000000
(.stop 95 t23834 t21710)
(.stop 47 t23835 t21710)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23838 t21215)
(.stop 47 t23839 t21215))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23838 t21216)
(.left false 437500000000000000000000000
(.stop 63 t23840 t21217)
(.stop 63 t23841 t21217)))
(.stop 95 t23839 t21710))))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23855 t21711)
(.stop 31 t23856 t21711))
(.left true 1147050781250000000000000000
(.stop 47 t23845 t21711)
(.stop 31 t23846 t21711)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t23824 t21218)
(.stop 95 t23825 t21218))
(.left false 312500000000000000000000000
(.stop 95 t23824 t21219)
(.stop 95 t23825 t21219)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 127 t23813 t21218)
(.left false 312500000000000000000000000
(.stop 95 t23820 t21219)
(.stop 95 t23821 t21219)))
(.right false 471875000000000000000000000
(.stop 95 t23814 t21218)
(.left false 312500000000000000000000000
(.stop 63 t23822 t21219)
(.stop 95 t23823 t21219)))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 159 t23815 t21218)
(.left false 437500000000000000000000000
(.stop 95 t23828 t21219)
(.stop 127 t23829 t21219)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t23826 t21218)
(.stop 95 t23827 t21218))
(.left false 437500000000000000000000000
(.stop 95 t23818 t21218)
(.stop 95 t23819 t21218)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t23826 t21219)
(.stop 95 t23827 t21219))
(.left false 437500000000000000000000000
(.stop 95 t23818 t21219)
(.stop 127 t23819 t21219))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23824 t21220)
(.stop 95 t23824 t21221))
(.right false 660625000000000000000000000
(.stop 95 t23825 t21220)
(.stop 127 t23825 t21221)))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23820 t21220)
(.stop 95 t23820 t21221))
(.right false 660625000000000000000000000
(.stop 95 t23822 t21220)
(.stop 95 t23822 t21221)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23821 t21220)
(.stop 95 t23821 t21221))
(.right false 660625000000000000000000000
(.stop 95 t23823 t21220)
(.stop 95 t23823 t21221)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t23828 t21220)
(.stop 127 t23829 t21220))
(.left false 437500000000000000000000000
(.stop 127 t23828 t21221)
(.stop 127 t23829 t21221)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23826 t21220)
(.stop 127 t23826 t21221))
(.right false 660625000000000000000000000
(.stop 127 t23827 t21220)
(.stop 127 t23827 t21221)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23818 t21220)
(.stop 159 t23818 t21221))
(.right false 660625000000000000000000000
(.stop 191 t23819 t21220)
(.left true 463012695312500000000000000
(.stop 95 t23832 t21221)
(.stop 95 t23833 t21221))))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t23836 t21716)
(.stop 95 t23837 t21716))
(.stop 63 t23835 t21716))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t23836 t21220)
(.stop 63 t23836 t21221))
(.right false 660625000000000000000000000
(.stop 63 t23837 t21220)
(.stop 95 t23837 t21221)))
(.left false 312500000000000000000000000
(.stop 47 t23847 t21225)
(.stop 63 t23848 t21225))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t23840 t21218)
(.stop 95 t23841 t21218))
(.left false 437500000000000000000000000
(.stop 95 t23840 t21219)
(.stop 95 t23841 t21219)))
(.left false 437500000000000000000000000
(.stop 63 t23842 t21716)
(.stop 95 t23843 t21716)))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23840 t21220)
(.stop 127 t23840 t21221))
(.right false 660625000000000000000000000
(.stop 159 t23841 t21220)
(.left true 611918945312500000000000000
(.stop 95 t23849 t21221)
(.stop 95 t23850 t21221))))
(.left false 437500000000000000000000000
(.stop 95 t23842 t21225)
(.right false 660625000000000000000000000
(.stop 63 t23843 t21220)
(.stop 63 t23843 t21221))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23844 t21716)
(.left true 1147050781250000000000000000
(.stop 47 t23855 t21225)
(.stop 31 t23856 t21225)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23845 t21716)
(.stop 31 t23846 t21716))
(.left true 1147050781250000000000000000
(.stop 47 t23845 t21225)
(.stop 31 t23846 t21225))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t23857 t21711)
(.stop 47 t23857 t21720))
(.stop 31 t23858 t21721))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t23859 t21711)
(.stop 31 t23860 t21711))
(.left false 375000000000000000000000000
(.stop 31 t23859 t21720)
(.stop 31 t23860 t21720)))
(.right false 377500000000000000000000000
(.stop 23 t23861 t21711)
(.stop 23 t23861 t21720))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t23862 t21721)
(.stop 15 t23863 t21721))
(.left true 3883203125000000000000000000
(.stop 23 t23864 t21721)
(.stop 23 t23865 t21721)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23866 t21231)
(.stop 95 t23866 t21232))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t23867 t21231)
(.stop 63 t23868 t21231))
(.left true 402519531250000000000000000
(.stop 95 t23867 t21232)
(.stop 95 t23868 t21232))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23871 t21231)
(.stop 95 t23871 t21232))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23872 t21231)
(.left false 687500000000000000000000000
(.stop 63 t23873 t21231)
(.stop 95 t23874 t21231)))
(.left true 402519531250000000000000000
(.stop 95 t23872 t21232)
(.left false 687500000000000000000000000
(.stop 95 t23873 t21232)
(.stop 127 t23874 t21232))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23866 t21216)
(.left true 402519531250000000000000000
(.stop 127 t23867 t21216)
(.left false 562500000000000000000000000
(.stop 95 t23869 t21216)
(.stop 95 t23870 t21216))))
(.left true 309453125000000000000000000
(.stop 127 t23866 t21217)
(.left true 402519531250000000000000000
(.stop 159 t23867 t21217)
(.left false 562500000000000000000000000
(.stop 95 t23869 t21217)
(.stop 127 t23870 t21217)))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t23871 t21216)
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23872 t21722)
(.stop 95 t23872 t21723))
(.left false 687500000000000000000000000
(.stop 127 t23873 t21216)
(.right false 235937500000000000000000000
(.stop 95 t23874 t21722)
(.stop 95 t23874 t21723)))))
(.left true 309453125000000000000000000
(.stop 159 t23871 t21217)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23872 t21724)
(.stop 127 t23872 t21725))
(.left false 687500000000000000000000000
(.stop 159 t23873 t21217)
(.right false 330312500000000000000000000
(.stop 127 t23874 t21724)
(.stop 127 t23874 t21725))))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.stop 63 t24047 t21231)
(.left false 562500000000000000000000000
(.stop 63 t23887 t21232)
(.stop 63 t23888 t21232)))
(.left false 562500000000000000000000000
(.stop 47 t23889 t21215)
(.stop 63 t23890 t21215)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23887 t21216)
(.stop 95 t23888 t21216))
(.left false 562500000000000000000000000
(.stop 95 t23887 t21217)
(.stop 95 t23888 t21217)))
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t23889 t21216)
(.stop 63 t23890 t21216))
(.left false 562500000000000000000000000
(.stop 63 t23889 t21217)
(.stop 63 t23890 t21217)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23891 t21231)
(.stop 95 t23892 t21231))
(.left false 687500000000000000000000000
(.stop 95 t23891 t21232)
(.left true 611918945312500000000000000
(.stop 95 t23893 t21232)
(.stop 95 t23894 t21232))))
(.left false 687500000000000000000000000
(.stop 95 t23895 t21215)
(.right false 94375000000000000000000000
(.stop 63 t24048 t21231)
(.stop 95 t24048 t21232))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t23891 t21216)
(.left true 611918945312500000000000000
(.stop 95 t23893 t21216)
(.stop 95 t23894 t21216)))
(.left false 687500000000000000000000000
(.stop 159 t23891 t21217)
(.left true 611918945312500000000000000
(.stop 127 t23893 t21217)
(.stop 95 t23894 t21217))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23895 t21216)
(.left true 798051757812500000000000000
(.stop 95 t23896 t21216)
(.stop 63 t23897 t21216)))
(.left false 687500000000000000000000000
(.stop 95 t23895 t21217)
(.left true 798051757812500000000000000
(.stop 95 t23896 t21217)
(.stop 63 t23897 t21217)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23902 t21215)
(.stop 47 t23902 t21710))
(.stop 31 t23903 t21711))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 95 t23904 t21215)
(.left false 687500000000000000000000000
(.stop 47 t23905 t21710)
(.stop 63 t23906 t21710)))
(.stop 47 t23907 t21711)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 159 t23866 t21218)
(.stop 191 t23866 t21219))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23877 t21218)
(.stop 127 t23878 t21218))
(.left false 562500000000000000000000000
(.stop 127 t23869 t21218)
(.stop 159 t23870 t21218)))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t23877 t21219)
(.stop 127 t23878 t21219))
(.left false 562500000000000000000000000
(.stop 159 t23869 t21219)
(.left true 463012695312500000000000000
(.stop 95 t23879 t21219)
(.stop 95 t23880 t21219))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 159 t23871 t21218)
(.stop 159 t23871 t21219))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 127 t23883 t21218)
(.stop 127 t23884 t21218))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23885 t21218)
(.stop 127 t23886 t21218))
(.left true 463012695312500000000000000
(.stop 127 t23875 t21218)
(.stop 127 t23876 t21218))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 127 t23883 t21219)
(.stop 127 t23884 t21219))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t23885 t21219)
(.stop 127 t23886 t21219))
(.left true 463012695312500000000000000
(.stop 127 t23875 t21219)
(.stop 127 t23876 t21219)))))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 191 t23866 t21220)
(.stop 191 t23866 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t23877 t21220)
(.stop 127 t23878 t21220))
(.left false 562500000000000000000000000
(.stop 127 t23877 t21221)
(.stop 127 t23878 t21221)))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23881 t21220)
(.stop 127 t23882 t21220))
(.left true 463012695312500000000000000
(.stop 127 t23879 t21220)
(.stop 127 t23880 t21220)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t23881 t21221)
(.stop 127 t23882 t21221))
(.left true 463012695312500000000000000
(.stop 127 t23879 t21221)
(.stop 159 t23880 t21221))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t23871 t21220)
(.stop 159 t23871 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t23883 t21220)
(.stop 127 t23884 t21220))
(.left false 687500000000000000000000000
(.stop 127 t23883 t21221)
(.stop 127 t23884 t21221)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t23885 t21220)
(.stop 127 t23886 t21220))
(.left true 463012695312500000000000000
(.stop 127 t23875 t21220)
(.stop 127 t23876 t21220)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t23885 t21221)
(.stop 159 t23886 t21221))
(.left true 463012695312500000000000000
(.stop 127 t23875 t21221)
(.stop 159 t23876 t21221))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23887 t21218)
(.stop 127 t23888 t21218))
(.left false 562500000000000000000000000
(.stop 159 t23887 t21219)
(.left true 611918945312500000000000000
(.stop 95 t23908 t21219)
(.stop 95 t23909 t21219))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23889 t21218)
(.stop 63 t23889 t21219))
(.right false 471875000000000000000000000
(.stop 95 t23890 t21218)
(.stop 95 t23890 t21219))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23898 t21218)
(.stop 95 t23899 t21218))
(.left true 611918945312500000000000000
(.stop 127 t23893 t21218)
(.stop 127 t23894 t21218)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23898 t21219)
(.stop 95 t23899 t21219))
(.left true 611918945312500000000000000
(.stop 127 t23893 t21219)
(.stop 127 t23894 t21219))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t23895 t21218)
(.left true 798051757812500000000000000
(.stop 95 t23896 t21218)
(.stop 63 t23897 t21218)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23900 t21219)
(.stop 63 t23901 t21219))
(.left true 798051757812500000000000000
(.stop 95 t23896 t21219)
(.stop 63 t23897 t21219))))))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23912 t21220)
(.stop 95 t23913 t21220))
(.left true 611918945312500000000000000
(.stop 127 t23912 t21221)
(.stop 95 t23913 t21221)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23908 t21220)
(.stop 95 t23909 t21220))
(.left true 611918945312500000000000000
(.stop 127 t23908 t21221)
(.stop 127 t23909 t21221))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23889 t21220)
(.stop 95 t23889 t21221))
(.right false 660625000000000000000000000
(.stop 159 t23890 t21220)
(.left true 798051757812500000000000000
(.stop 95 t23910 t21221)
(.stop 63 t23911 t21221)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23898 t21220)
(.stop 127 t23899 t21220))
(.left true 611918945312500000000000000
(.stop 159 t23893 t21220)
(.stop 127 t23894 t21220)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23898 t21221)
(.stop 159 t23899 t21221))
(.left true 611918945312500000000000000
(.stop 191 t23893 t21221)
(.stop 159 t23894 t21221))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23900 t21220)
(.stop 63 t23901 t21220))
(.left true 798051757812500000000000000
(.stop 95 t23900 t21221)
(.stop 63 t23901 t21221)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23896 t21220)
(.stop 63 t23897 t21220))
(.left true 798051757812500000000000000
(.stop 127 t23896 t21221)
(.stop 95 t23897 t21221)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t23902 t21716)
(.stop 31 t23903 t21716))
(.left true 1147050781250000000000000000
(.stop 95 t23902 t21225)
(.stop 31 t23903 t21225)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23905 t21716)
(.stop 63 t23906 t21716))
(.stop 47 t23907 t21716))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23905 t21225)
(.stop 95 t23906 t21225))
(.stop 47 t23907 t21225)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23920 t21231)
(.left true 402519531250000000000000000
(.stop 95 t23921 t21231)
(.left false 812500000000000000000000000
(.stop 95 t23922 t21231)
(.left true 463012695312500000000000000
(.stop 95 t23923 t21231)
(.stop 95 t23924 t21231)))))
(.left true 309453125000000000000000000
(.stop 95 t23920 t21232)
(.left true 402519531250000000000000000
(.right false 141562500000000000000000000
(.stop 95 t23921 t21748)
(.stop 95 t23921 t21749))
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t23922 t21748)
(.stop 95 t23922 t21749))
(.right false 141562500000000000000000000
(.stop 95 t23925 t21748)
(.stop 127 t23925 t21749))))))
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t21231)
(.left true 402519531250000000000000000
(.stop 95 t23927 t21231)
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21231)
(.stop 127 t23929 t21231))
(.right false 47187500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t21750)
(.stop 95 t23931 t21750))
(.left true 463012695312500000000000000
(.stop 95 t23930 t21751)
(.stop 95 t23931 t21751))))))
(.left true 309453125000000000000000000
(.stop 95 t23926 t21232)
(.left true 402519531250000000000000000
(.right false 141562500000000000000000000
(.stop 95 t23927 t21748)
(.stop 95 t23927 t21749))
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t21748)
(.stop 95 t23929 t21748))
(.left true 463012695312500000000000000
(.stop 95 t23928 t21749)
(.stop 95 t23929 t21749)))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t21748)
(.stop 95 t23931 t21748))
(.left true 463012695312500000000000000
(.stop 95 t23930 t21749)
(.stop 95 t23931 t21749))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23920 t21722)
(.stop 95 t23920 t21723))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23921 t21722)
(.stop 127 t23921 t21723))
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t23922 t21722)
(.stop 127 t23925 t21722))
(.left false 812500000000000000000000000
(.stop 127 t23922 t21723)
(.stop 127 t23925 t21723)))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t23920 t21724)
(.stop 127 t23920 t21725))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23921 t21724)
(.stop 127 t23921 t21725))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23922 t21724)
(.stop 127 t23922 t21725))
(.right false 330312500000000000000000000
(.stop 127 t23925 t21724)
(.stop 127 t23925 t21725))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23926 t21722)
(.stop 95 t23926 t21723))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 127 t23927 t21722)
(.stop 127 t23927 t21723))
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t23934 t21722)
(.stop 159 t23935 t21722))
(.left false 937500000000000000000000000
(.stop 127 t23934 t21723)
(.stop 127 t23935 t21723)))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23926 t21724)
(.stop 127 t23926 t21725))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23927 t21724)
(.stop 127 t23927 t21725))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23934 t21724)
(.stop 127 t23934 t21725))
(.right false 330312500000000000000000000
(.stop 127 t23935 t21724)
(.stop 127 t23935 t21725))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23936 t21231)
(.stop 95 t23937 t21231))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t23938 t21750)
(.stop 95 t23938 t21751))
(.right false 47187500000000000000000000
(.stop 95 t23941 t21750)
(.stop 95 t23941 t21751))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t21232)
(.stop 95 t23937 t21232))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t23938 t21748)
(.stop 95 t23938 t21749))
(.right false 141562500000000000000000000
(.stop 95 t23941 t21748)
(.stop 127 t23941 t21749)))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t23942 t21231)
(.stop 63 t23943 t21231))
(.left true 798051757812500000000000000
(.stop 95 t23942 t21232)
(.stop 63 t23943 t21232)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t24049 t21231)
(.stop 95 t24050 t21231))
(.stop 63 t23945 t21231))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t23944 t21748)
(.stop 95 t23944 t21749))
(.stop 95 t23945 t21232)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t23936 t21722)
(.stop 95 t23936 t21723))
(.right false 235937500000000000000000000
(.stop 95 t23937 t21722)
(.stop 95 t23937 t21723)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23938 t21722)
(.stop 127 t23941 t21722))
(.left true 611918945312500000000000000
(.stop 127 t23938 t21723)
(.stop 127 t23941 t21723))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 95 t23936 t21724)
(.stop 95 t23936 t21725))
(.stop 159 t23937 t21217))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23938 t21724)
(.stop 127 t23938 t21725))
(.right false 330312500000000000000000000
(.stop 127 t23941 t21724)
(.stop 127 t23941 t21725)))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t21216)
(.stop 63 t23943 t21216))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t23944 t21722)
(.stop 95 t23944 t21723))
(.stop 95 t23945 t21216)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t21217)
(.stop 63 t23943 t21217))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t23944 t21724)
(.stop 95 t23944 t21725))
(.stop 95 t23945 t21217))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21750)
(.stop 95 t23947 t21750))
(.left false 906250000000000000000000000
(.stop 95 t23946 t21751)
(.stop 95 t23947 t21751)))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21750)
(.stop 127 t23949 t21750))
(.left false 906250000000000000000000000
(.stop 95 t23948 t21751)
(.left true 654962158203125000000000000
(.stop 95 t23965 t21751)
(.stop 95 t23966 t21751)))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23953 t21750)
(.stop 95 t23954 t21750))
(.left true 571202392578125000000000000
(.stop 95 t23951 t21750)
(.right true 247500000000000000000000000
(.stop 95 t23952 t21752)
(.stop 95 t23952 t21753))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23953 t21751)
(.stop 95 t23954 t21751))
(.left true 571202392578125000000000000
(.stop 95 t23951 t21751)
(.right true 247500000000000000000000000
(.stop 95 t23952 t21754)
(.stop 95 t23952 t21755)))))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t23955 t21752)
(.stop 95 t23955 t21753))
(.right true 247500000000000000000000000
(.stop 95 t23956 t21752)
(.stop 95 t23956 t21753)))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t21762)
(.stop 95 t23958 t21762))
(.left false 984375000000000000000000000
(.stop 95 t23957 t21763)
(.stop 95 t23958 t21763)))
(.stop 95 t23963 t21753))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t21752)
(.right false 23593750000000000000000000
(.stop 127 t23960 t21762)
(.stop 127 t23960 t21763)))
(.stop 95 t23968 t21753))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t23955 t21754)
(.stop 95 t23955 t21755))
(.right true 247500000000000000000000000
(.stop 95 t23956 t21754)
(.stop 95 t23956 t21755)))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t23963 t21756)
(.stop 127 t23963 t21757))
(.stop 95 t23963 t21755))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t21756)
(.stop 95 t23960 t21756))
(.stop 127 t23968 t21757))
(.stop 95 t23968 t21755)))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t21748)
(.stop 127 t23947 t21748))
(.left false 906250000000000000000000000
(.stop 95 t23946 t21749)
(.stop 127 t23947 t21749)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t21748)
(.left true 654962158203125000000000000
(.stop 95 t23965 t21748)
(.stop 95 t23966 t21748)))
(.left false 906250000000000000000000000
(.stop 95 t23948 t21749)
(.stop 127 t23949 t21749))))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23953 t21748)
(.stop 95 t23954 t21748))
(.left true 571202392578125000000000000
(.stop 95 t23951 t21748)
(.stop 159 t23952 t21748)))
(.left false 968750000000000000000000000
(.stop 159 t23950 t21749)
(.left true 571202392578125000000000000
(.stop 95 t23951 t21749)
(.stop 127 t23952 t21749))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t23955 t21758)
(.stop 95 t23955 t21759))
(.right true 247500000000000000000000000
(.stop 95 t23956 t21758)
(.stop 95 t23956 t21759)))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 95 t23963 t21764)
(.stop 95 t23963 t21765))
(.stop 95 t23963 t21759))
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 95 t23968 t21764)
(.stop 95 t23968 t21765))
(.stop 95 t23968 t21759))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t23955 t21749)
(.stop 127 t23956 t21749))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 127 t23963 t21760)
(.stop 95 t23963 t21761))
(.right true 247500000000000000000000000
(.stop 127 t23968 t21760)
(.stop 95 t23968 t21761))))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t23969 t21750)
(.stop 95 t23969 t21751))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t23972 t21750)
(.stop 95 t23973 t21750))
(.left true 748028564453125000000000000
(.stop 95 t23972 t21751)
(.stop 95 t23973 t21751))))
(.left false 906250000000000000000000000
(.stop 63 t23974 t21231)
(.stop 95 t23975 t21231)))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t21748)
(.left true 748028564453125000000000000
(.stop 95 t23972 t21748)
(.stop 95 t23973 t21748)))
(.left false 906250000000000000000000000
(.stop 95 t23969 t21749)
(.stop 127 t23970 t21749)))
(.right false 141562500000000000000000000
(.stop 95 t23971 t21748)
(.stop 95 t23971 t21749))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t23976 t21752)
(.stop 95 t23976 t21753))
(.stop 95 t23977 t21750))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t23976 t21754)
(.stop 95 t23976 t21755))
(.stop 95 t23977 t21751)))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t21752)
(.right false 23593750000000000000000000
(.stop 127 t23979 t21762)
(.stop 127 t23979 t21763)))
(.stop 95 t23988 t21753))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t21752)
(.stop 95 t23983 t21752))
(.stop 95 t23987 t21753)))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t21754)
(.right false 70781250000000000000000000
(.stop 95 t23979 t21756)
(.stop 95 t23979 t21757)))
(.stop 95 t23988 t21755))
(.right true 247500000000000000000000000
(.stop 127 t23987 t21754)
(.stop 63 t23987 t21755)))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t21231)
(.stop 63 t23990 t21231))
(.right false 47187500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23985 t21750)
(.stop 95 t23986 t21750))
(.left true 850401611328125000000000000
(.stop 95 t23985 t21751)
(.stop 63 t23986 t21751)))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 159 t23976 t21748)
(.stop 95 t23977 t21748))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t23988 t21764)
(.stop 95 t23988 t21765))
(.stop 95 t23988 t21759))
(.right true 247500000000000000000000000
(.stop 95 t23987 t21758)
(.stop 95 t23987 t21759))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23976 t21749)
(.stop 95 t23977 t21749))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 127 t23988 t21760)
(.stop 95 t23988 t21761))
(.stop 95 t23987 t21749))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23984 t21748)
(.stop 127 t23999 t21748))
(.left false 968750000000000000000000000
(.stop 95 t23984 t21749)
(.stop 95 t23999 t21749)))))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t23964 t21722)
(.left false 906250000000000000000000000
(.stop 95 t23948 t21722)
(.stop 127 t23949 t21722)))
(.left true 611918945312500000000000000
(.stop 127 t23964 t21723)
(.stop 127 t23991 t21723)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.stop 127 t23950 t21722)
(.stop 127 t23967 t21722))
(.left false 968750000000000000000000000
(.stop 127 t23993 t21722)
(.stop 255 t23994 t21722)))
(.left true 611918945312500000000000000
(.stop 127 t23992 t21723)
(.left false 968750000000000000000000000
(.stop 127 t23993 t21723)
(.stop 127 t23994 t21723)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t21722)
(.stop 127 t23970 t21722))
(.stop 159 t24001 t21723))
(.right false 235937500000000000000000000
(.stop 95 t23971 t21722)
(.stop 95 t23971 t21723)))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t21722)
(.left true 748028564453125000000000000
(.stop 127 t23988 t21722)
(.stop 95 t23987 t21722)))
(.left false 968750000000000000000000000
(.stop 127 t23997 t21723)
(.stop 127 t23998 t21723)))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23984 t21722)
(.stop 95 t23999 t21722))
(.stop 127 t24000 t21723)))))
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23964 t21724)
(.stop 127 t23964 t21725))
(.right false 330312500000000000000000000
(.stop 127 t23991 t21724)
(.stop 127 t23991 t21725)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23992 t21724)
(.stop 127 t23992 t21725))
(.right false 330312500000000000000000000
(.stop 127 t24017 t21724)
(.stop 127 t24017 t21725))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24001 t21724)
(.stop 127 t24001 t21725))
(.stop 127 t23971 t21217))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24018 t21724)
(.stop 127 t24018 t21725))
(.right false 330312500000000000000000000
(.stop 95 t24000 t21724)
(.stop 95 t24000 t21725))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t24002 t21215)
(.left true 1021411132812500000000000000
(.stop 63 t24003 t21215)
(.stop 47 t24004 t21215)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24002 t21216)
(.stop 63 t24002 t21217))
(.right false 283125000000000000000000000
(.stop 95 t24005 t21216)
(.stop 95 t24005 t21217))))
(.right false 188750000000000000000000000
(.stop 47 t24006 t21215)
(.stop 47 t24006 t21710)))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t24007 t21231)
(.stop 63 t24007 t21232))
(.stop 47 t24008 t21215))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 95 t24009 t21231)
(.stop 95 t24009 t21232))
(.stop 63 t24010 t21215)))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24007 t21216)
(.stop 47 t24008 t21216))
(.stop 159 t24051 t21217))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24009 t21216)
(.stop 63 t24010 t21216))
(.left true 1021411132812500000000000000
(.stop 95 t24009 t21217)
(.stop 63 t24010 t21217)))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t24013 t21215)
(.stop 47 t24014 t21215))
(.left false 937500000000000000000000000
(.stop 47 t24013 t21710)
(.stop 63 t24014 t21710)))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 191 t23920 t21218)
(.left true 402519531250000000000000000
(.right false 424687500000000000000000000
(.stop 127 t23921 t21728)
(.stop 127 t23921 t21729))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24015 t21218)
(.stop 127 t24016 t21218))
(.left true 463012695312500000000000000
(.stop 127 t23923 t21218)
(.stop 127 t23924 t21218)))))
(.left true 309453125000000000000000000
(.stop 159 t23920 t21219)
(.left true 402519531250000000000000000
(.stop 191 t23921 t21219)
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24015 t21219)
(.stop 127 t24016 t21219))
(.stop 191 t23925 t21219)))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 159 t23926 t21218)
(.left true 402519531250000000000000000
(.right false 424687500000000000000000000
(.stop 127 t23927 t21728)
(.stop 127 t23927 t21729))
(.left false 937500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t23934 t21728)
(.stop 127 t23934 t21729))
(.stop 191 t23935 t21218))))
(.left true 309453125000000000000000000
(.stop 159 t23926 t21219)
(.left true 402519531250000000000000000
(.stop 159 t23927 t21219)
(.left false 937500000000000000000000000
(.stop 159 t23934 t21219)
(.stop 159 t23935 t21219))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23920 t21220)
(.stop 127 t23920 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 159 t23921 t21220)
(.stop 159 t23921 t21221))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24015 t21220)
(.stop 127 t24016 t21220))
(.stop 191 t23925 t21220))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24015 t21221)
(.stop 127 t24016 t21221))
(.stop 191 t23925 t21221)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23926 t21220)
(.stop 127 t23926 t21221))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23927 t21220)
(.stop 127 t23927 t21221))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t23934 t21220)
(.stop 127 t23935 t21220))
(.left false 937500000000000000000000000
(.stop 159 t23934 t21221)
(.stop 127 t23935 t21221)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23936 t21218)
(.stop 127 t23937 t21218))
(.left true 611918945312500000000000000
(.stop 159 t23938 t21218)
(.stop 159 t23941 t21218)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23936 t21219)
(.stop 127 t23937 t21219))
(.left true 611918945312500000000000000
(.stop 159 t23938 t21219)
(.stop 159 t23941 t21219))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t23942 t21218)
(.stop 95 t23943 t21218))
(.left true 798051757812500000000000000
(.stop 127 t23944 t21218)
(.stop 95 t23945 t21218)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t23942 t21219)
(.stop 95 t23943 t21219))
(.left true 798051757812500000000000000
(.stop 127 t23944 t21219)
(.stop 95 t23945 t21219)))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t23964 t21218)
(.stop 255 t23991 t21218))
(.left true 611918945312500000000000000
(.stop 159 t23992 t21218)
(.right false 424687500000000000000000000
(.stop 127 t24017 t21728)
(.stop 127 t24017 t21729))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23964 t21219)
(.stop 159 t23991 t21219))
(.left true 611918945312500000000000000
(.stop 127 t23992 t21219)
(.stop 159 t24017 t21219))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t24001 t21218)
(.stop 95 t23971 t21218))
(.left true 798051757812500000000000000
(.stop 191 t24018 t21218)
(.stop 127 t24000 t21218)))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t24001 t21219)
(.stop 95 t23971 t21219))
(.left true 798051757812500000000000000
(.stop 127 t24018 t21219)
(.stop 127 t24000 t21219))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23936 t21220)
(.stop 127 t23937 t21220))
(.left true 611918945312500000000000000
(.stop 159 t23938 t21220)
(.stop 159 t23941 t21220)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t23936 t21221)
(.stop 159 t23937 t21221))
(.left true 611918945312500000000000000
(.stop 159 t23938 t21221)
(.stop 159 t23941 t21221))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t23942 t21220)
(.stop 95 t23943 t21220))
(.left true 798051757812500000000000000
(.stop 127 t23942 t21221)
(.stop 95 t23943 t21221)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t23944 t21220)
(.stop 95 t23945 t21220))
(.left true 798051757812500000000000000
(.stop 127 t23944 t21221)
(.stop 95 t23945 t21221)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t21220)
(.stop 159 t23991 t21220))
(.left true 611918945312500000000000000
(.stop 127 t23992 t21220)
(.stop 159 t24017 t21220)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t21221)
(.stop 159 t23991 t21221))
(.left true 611918945312500000000000000
(.stop 127 t23992 t21221)
(.stop 127 t24017 t21221))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24001 t21220)
(.stop 95 t23971 t21220))
(.left true 798051757812500000000000000
(.stop 127 t24001 t21221)
(.stop 95 t23971 t21221)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24018 t21220)
(.stop 127 t24000 t21220))
(.left true 798051757812500000000000000
(.stop 127 t24018 t21221)
(.stop 95 t24000 t21221)))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24002 t21218)
(.stop 63 t24002 t21219))
(.right false 471875000000000000000000000
(.stop 95 t24005 t21218)
(.stop 95 t24005 t21219)))
(.stop 63 t24006 t21716))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 127 t24002 t21225)
(.left true 1021411132812500000000000000
(.stop 95 t24003 t21225)
(.stop 63 t24004 t21225)))
(.stop 63 t24006 t21225)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t24051 t21218)
(.stop 95 t24051 t21219))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24009 t21218)
(.stop 63 t24010 t21218))
(.stop 159 t24052 t21219)))
(.left false 937500000000000000000000000
(.stop 47 t24013 t21716)
(.stop 63 t24014 t21716)))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24007 t21225)
(.stop 63 t24008 t21225))
(.left true 1021411132812500000000000000
(.stop 127 t24009 t21225)
(.stop 63 t24010 t21225)))
(.left false 937500000000000000000000000
(.stop 47 t24013 t21225)
(.stop 47 t24014 t21225)))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t24023 t21711)
(.stop 47 t24024 t21711))
(.left false 625000000000000000000000000
(.stop 47 t24023 t21720)
(.left true 1742675781250000000000000000
(.stop 31 t24025 t21720)
(.stop 23 t24026 t21720))))
(.left false 625000000000000000000000000
(.stop 31 t24027 t21721)
(.right false 377500000000000000000000000
(.stop 23 t24028 t21711)
(.stop 23 t24028 t21720))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t24029 t21721)
(.stop 23 t24030 t21721))
(.left false 625000000000000000000000000
(.stop 15 t24031 t21721)
(.stop 15 t24032 t21721))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t24033 t21711)
(.stop 23 t24034 t21711))
(.left true 1742675781250000000000000000
(.stop 47 t24033 t21720)
(.stop 23 t24034 t21720)))
(.right false 377500000000000000000000000
(.stop 23 t24035 t21711)
(.stop 23 t24035 t21720)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 31 t24053 t21711)
(.stop 47 t24054 t21711))
(.stop 31 t24037 t21711))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24036 t21716)
(.stop 47 t24036 t21225))
(.stop 31 t24037 t21720)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t24038 t21711)
(.stop 23 t24039 t21711))
(.left true 2487207031250000000000000000
(.stop 23 t24038 t21720)
(.stop 23 t24039 t21720)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 31 t24040 t21721)
(.stop 23 t24041 t21721))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t24042 t21721)
(.stop 15 t24043 t21721))
(.left true 4422988281250000000000000000
(.stop 15 t24044 t21721)
(.stop 15 t24045 t21721))))))))

theorem tree00_ok : Route.test 92 359 61322280342279 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R046
