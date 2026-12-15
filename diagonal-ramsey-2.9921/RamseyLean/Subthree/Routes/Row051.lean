import Subthree.CheckedTree
import Subthree.Sides.Part300
import Subthree.Sides.Part301
import Subthree.Sides.Part302
import Subthree.Sides.Part303
import Subthree.Sides.Part324
import Subthree.Sides.Part325
import Subthree.Sides.Part326

/-! All 2269 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R051
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,12,11,0,87391347,61496199333558⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,0⟩
def gy : Grid := ⟨220,92,0,0⟩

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
def t26001 : Card gy true := ⟨Group324.side26001,Group324.side26001_sound⟩
def t23748 : Card gx false := ⟨Group300.side23748,Group300.side23748_sound⟩
def t26002 : Card gy true := ⟨Group324.side26002,Group324.side26002_sound⟩
def t23749 : Card gx false := ⟨Group300.side23749,Group300.side23749_sound⟩
def t23750 : Card gx false := ⟨Group300.side23750,Group300.side23750_sound⟩
def t23751 : Card gx false := ⟨Group300.side23751,Group300.side23751_sound⟩
def t26003 : Card gy true := ⟨Group324.side26003,Group324.side26003_sound⟩
def t26004 : Card gy true := ⟨Group324.side26004,Group324.side26004_sound⟩
def t26005 : Card gy true := ⟨Group324.side26005,Group324.side26005_sound⟩
def t26006 : Card gy true := ⟨Group324.side26006,Group324.side26006_sound⟩
def t26007 : Card gy true := ⟨Group324.side26007,Group324.side26007_sound⟩
def t26008 : Card gy true := ⟨Group324.side26008,Group324.side26008_sound⟩
def t26009 : Card gy true := ⟨Group324.side26009,Group324.side26009_sound⟩
def t26010 : Card gy true := ⟨Group324.side26010,Group324.side26010_sound⟩
def t26011 : Card gy true := ⟨Group324.side26011,Group324.side26011_sound⟩
def t26012 : Card gy true := ⟨Group324.side26012,Group324.side26012_sound⟩
def t23752 : Card gx false := ⟨Group300.side23752,Group300.side23752_sound⟩
def t23753 : Card gx false := ⟨Group300.side23753,Group300.side23753_sound⟩
def t23754 : Card gx false := ⟨Group300.side23754,Group300.side23754_sound⟩
def t23755 : Card gx false := ⟨Group300.side23755,Group300.side23755_sound⟩
def t23756 : Card gx false := ⟨Group300.side23756,Group300.side23756_sound⟩
def t23757 : Card gx false := ⟨Group300.side23757,Group300.side23757_sound⟩
def t23760 : Card gx false := ⟨Group300.side23760,Group300.side23760_sound⟩
def t23758 : Card gx false := ⟨Group300.side23758,Group300.side23758_sound⟩
def t26013 : Card gx false := ⟨Group324.side26013,Group324.side26013_sound⟩
def t23762 : Card gx false := ⟨Group300.side23762,Group300.side23762_sound⟩
def t23763 : Card gx false := ⟨Group300.side23763,Group300.side23763_sound⟩
def t23764 : Card gx false := ⟨Group300.side23764,Group300.side23764_sound⟩
def t23765 : Card gx false := ⟨Group300.side23765,Group300.side23765_sound⟩
def t23766 : Card gx false := ⟨Group300.side23766,Group300.side23766_sound⟩
def t23767 : Card gx false := ⟨Group300.side23767,Group300.side23767_sound⟩
def t26014 : Card gy true := ⟨Group324.side26014,Group324.side26014_sound⟩
def t26015 : Card gy true := ⟨Group324.side26015,Group324.side26015_sound⟩
def t23761 : Card gx false := ⟨Group300.side23761,Group300.side23761_sound⟩
def t23759 : Card gx false := ⟨Group300.side23759,Group300.side23759_sound⟩
def t26016 : Card gy true := ⟨Group324.side26016,Group324.side26016_sound⟩
def t26017 : Card gy true := ⟨Group324.side26017,Group324.side26017_sound⟩
def t26018 : Card gy true := ⟨Group324.side26018,Group324.side26018_sound⟩
def t26019 : Card gy true := ⟨Group324.side26019,Group324.side26019_sound⟩
def t23772 : Card gx false := ⟨Group300.side23772,Group300.side23772_sound⟩
def t23773 : Card gx false := ⟨Group300.side23773,Group300.side23773_sound⟩
def t23778 : Card gx false := ⟨Group301.side23778,Group301.side23778_sound⟩
def t23779 : Card gx false := ⟨Group301.side23779,Group301.side23779_sound⟩
def t23776 : Card gx false := ⟨Group301.side23776,Group301.side23776_sound⟩
def t23777 : Card gx false := ⟨Group301.side23777,Group301.side23777_sound⟩
def t26020 : Card gy true := ⟨Group324.side26020,Group324.side26020_sound⟩
def t26021 : Card gy true := ⟨Group324.side26021,Group324.side26021_sound⟩
def t26022 : Card gy true := ⟨Group324.side26022,Group324.side26022_sound⟩
def t26023 : Card gy true := ⟨Group324.side26023,Group324.side26023_sound⟩
def t26024 : Card gy true := ⟨Group325.side26024,Group325.side26024_sound⟩
def t26025 : Card gy true := ⟨Group325.side26025,Group325.side26025_sound⟩
def t26026 : Card gy true := ⟨Group325.side26026,Group325.side26026_sound⟩
def t26027 : Card gy true := ⟨Group325.side26027,Group325.side26027_sound⟩
def t26028 : Card gy true := ⟨Group325.side26028,Group325.side26028_sound⟩
def t26029 : Card gy true := ⟨Group325.side26029,Group325.side26029_sound⟩
def t26030 : Card gy true := ⟨Group325.side26030,Group325.side26030_sound⟩
def t23780 : Card gx false := ⟨Group301.side23780,Group301.side23780_sound⟩
def t23781 : Card gx false := ⟨Group301.side23781,Group301.side23781_sound⟩
def t26031 : Card gy true := ⟨Group325.side26031,Group325.side26031_sound⟩
def t26032 : Card gy true := ⟨Group325.side26032,Group325.side26032_sound⟩
def t23768 : Card gx false := ⟨Group300.side23768,Group300.side23768_sound⟩
def t23769 : Card gx false := ⟨Group300.side23769,Group300.side23769_sound⟩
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
def t26033 : Card gy true := ⟨Group325.side26033,Group325.side26033_sound⟩
def t23798 : Card gx false := ⟨Group301.side23798,Group301.side23798_sound⟩
def t23799 : Card gx false := ⟨Group301.side23799,Group301.side23799_sound⟩
def t23800 : Card gx false := ⟨Group301.side23800,Group301.side23800_sound⟩
def t26034 : Card gy true := ⟨Group325.side26034,Group325.side26034_sound⟩
def t26035 : Card gy true := ⟨Group325.side26035,Group325.side26035_sound⟩
def t23805 : Card gx false := ⟨Group301.side23805,Group301.side23805_sound⟩
def t23806 : Card gx false := ⟨Group301.side23806,Group301.side23806_sound⟩
def t23801 : Card gx false := ⟨Group301.side23801,Group301.side23801_sound⟩
def t23802 : Card gx false := ⟨Group301.side23802,Group301.side23802_sound⟩
def t23807 : Card gx false := ⟨Group301.side23807,Group301.side23807_sound⟩
def t23808 : Card gx false := ⟨Group301.side23808,Group301.side23808_sound⟩
def t23809 : Card gx false := ⟨Group301.side23809,Group301.side23809_sound⟩
def t23810 : Card gx false := ⟨Group301.side23810,Group301.side23810_sound⟩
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
def t26036 : Card gy true := ⟨Group325.side26036,Group325.side26036_sound⟩
def t26037 : Card gy true := ⟨Group325.side26037,Group325.side26037_sound⟩
def t23828 : Card gx false := ⟨Group301.side23828,Group301.side23828_sound⟩
def t23829 : Card gx false := ⟨Group301.side23829,Group301.side23829_sound⟩
def t23826 : Card gx false := ⟨Group301.side23826,Group301.side23826_sound⟩
def t23827 : Card gx false := ⟨Group301.side23827,Group301.side23827_sound⟩
def t23834 : Card gx false := ⟨Group301.side23834,Group301.side23834_sound⟩
def t23835 : Card gx false := ⟨Group301.side23835,Group301.side23835_sound⟩
def t23838 : Card gx false := ⟨Group301.side23838,Group301.side23838_sound⟩
def t23839 : Card gx false := ⟨Group301.side23839,Group301.side23839_sound⟩
def t23840 : Card gx false := ⟨Group301.side23840,Group301.side23840_sound⟩
def t23841 : Card gx false := ⟨Group301.side23841,Group301.side23841_sound⟩
def t23844 : Card gx false := ⟨Group301.side23844,Group301.side23844_sound⟩
def t23845 : Card gx false := ⟨Group301.side23845,Group301.side23845_sound⟩
def t23846 : Card gx false := ⟨Group301.side23846,Group301.side23846_sound⟩
def t23836 : Card gx false := ⟨Group301.side23836,Group301.side23836_sound⟩
def t23837 : Card gx false := ⟨Group301.side23837,Group301.side23837_sound⟩
def t26038 : Card gy true := ⟨Group325.side26038,Group325.side26038_sound⟩
def t26039 : Card gy true := ⟨Group325.side26039,Group325.side26039_sound⟩
def t23847 : Card gx false := ⟨Group301.side23847,Group301.side23847_sound⟩
def t23848 : Card gx false := ⟨Group301.side23848,Group301.side23848_sound⟩
def t23842 : Card gx false := ⟨Group301.side23842,Group301.side23842_sound⟩
def t23843 : Card gx false := ⟨Group301.side23843,Group301.side23843_sound⟩
def t23855 : Card gx false := ⟨Group301.side23855,Group301.side23855_sound⟩
def t23856 : Card gx false := ⟨Group301.side23856,Group301.side23856_sound⟩
def t23857 : Card gx false := ⟨Group301.side23857,Group301.side23857_sound⟩
def t26040 : Card gy true := ⟨Group325.side26040,Group325.side26040_sound⟩
def t23858 : Card gx false := ⟨Group301.side23858,Group301.side23858_sound⟩
def t26041 : Card gy true := ⟨Group325.side26041,Group325.side26041_sound⟩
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
def t26042 : Card gy true := ⟨Group325.side26042,Group325.side26042_sound⟩
def t26043 : Card gy true := ⟨Group325.side26043,Group325.side26043_sound⟩
def t23871 : Card gx false := ⟨Group301.side23871,Group301.side23871_sound⟩
def t23872 : Card gx false := ⟨Group301.side23872,Group301.side23872_sound⟩
def t23873 : Card gx false := ⟨Group301.side23873,Group301.side23873_sound⟩
def t23874 : Card gx false := ⟨Group301.side23874,Group301.side23874_sound⟩
def t23869 : Card gx false := ⟨Group301.side23869,Group301.side23869_sound⟩
def t23870 : Card gx false := ⟨Group301.side23870,Group301.side23870_sound⟩
def t26044 : Card gy true := ⟨Group325.side26044,Group325.side26044_sound⟩
def t26045 : Card gy true := ⟨Group325.side26045,Group325.side26045_sound⟩
def t23877 : Card gx false := ⟨Group301.side23877,Group301.side23877_sound⟩
def t23878 : Card gx false := ⟨Group301.side23878,Group301.side23878_sound⟩
def t26046 : Card gy true := ⟨Group325.side26046,Group325.side26046_sound⟩
def t26047 : Card gy true := ⟨Group325.side26047,Group325.side26047_sound⟩
def t23875 : Card gx false := ⟨Group301.side23875,Group301.side23875_sound⟩
def t23876 : Card gx false := ⟨Group301.side23876,Group301.side23876_sound⟩
def t26048 : Card gy true := ⟨Group325.side26048,Group325.side26048_sound⟩
def t26049 : Card gy true := ⟨Group325.side26049,Group325.side26049_sound⟩
def t23885 : Card gx false := ⟨Group301.side23885,Group301.side23885_sound⟩
def t23886 : Card gx false := ⟨Group301.side23886,Group301.side23886_sound⟩
def t23881 : Card gx false := ⟨Group301.side23881,Group301.side23881_sound⟩
def t23882 : Card gx false := ⟨Group301.side23882,Group301.side23882_sound⟩
def t23879 : Card gx false := ⟨Group301.side23879,Group301.side23879_sound⟩
def t23880 : Card gx false := ⟨Group301.side23880,Group301.side23880_sound⟩
def t26050 : Card gy true := ⟨Group325.side26050,Group325.side26050_sound⟩
def t26051 : Card gy true := ⟨Group325.side26051,Group325.side26051_sound⟩
def t26052 : Card gy true := ⟨Group325.side26052,Group325.side26052_sound⟩
def t26053 : Card gy true := ⟨Group325.side26053,Group325.side26053_sound⟩
def t26054 : Card gy true := ⟨Group325.side26054,Group325.side26054_sound⟩
def t26055 : Card gy true := ⟨Group325.side26055,Group325.side26055_sound⟩
def t23887 : Card gx false := ⟨Group301.side23887,Group301.side23887_sound⟩
def t23888 : Card gx false := ⟨Group301.side23888,Group301.side23888_sound⟩
def t26056 : Card gx false := ⟨Group325.side26056,Group325.side26056_sound⟩
def t23889 : Card gx false := ⟨Group301.side23889,Group301.side23889_sound⟩
def t23890 : Card gx false := ⟨Group301.side23890,Group301.side23890_sound⟩
def t23891 : Card gx false := ⟨Group301.side23891,Group301.side23891_sound⟩
def t23892 : Card gx false := ⟨Group301.side23892,Group301.side23892_sound⟩
def t23895 : Card gx false := ⟨Group302.side23895,Group302.side23895_sound⟩
def t23896 : Card gx false := ⟨Group302.side23896,Group302.side23896_sound⟩
def t23897 : Card gx false := ⟨Group302.side23897,Group302.side23897_sound⟩
def t23902 : Card gx false := ⟨Group302.side23902,Group302.side23902_sound⟩
def t23903 : Card gx false := ⟨Group302.side23903,Group302.side23903_sound⟩
def t23904 : Card gx false := ⟨Group302.side23904,Group302.side23904_sound⟩
def t23905 : Card gx false := ⟨Group302.side23905,Group302.side23905_sound⟩
def t23906 : Card gx false := ⟨Group302.side23906,Group302.side23906_sound⟩
def t23907 : Card gx false := ⟨Group302.side23907,Group302.side23907_sound⟩
def t26057 : Card gy true := ⟨Group325.side26057,Group325.side26057_sound⟩
def t26058 : Card gy true := ⟨Group325.side26058,Group325.side26058_sound⟩
def t23908 : Card gx false := ⟨Group302.side23908,Group302.side23908_sound⟩
def t23909 : Card gx false := ⟨Group302.side23909,Group302.side23909_sound⟩
def t23914 : Card gx false := ⟨Group302.side23914,Group302.side23914_sound⟩
def t23915 : Card gx false := ⟨Group302.side23915,Group302.side23915_sound⟩
def t23910 : Card gx false := ⟨Group302.side23910,Group302.side23910_sound⟩
def t23911 : Card gx false := ⟨Group302.side23911,Group302.side23911_sound⟩
def t23893 : Card gx false := ⟨Group301.side23893,Group301.side23893_sound⟩
def t23894 : Card gx false := ⟨Group302.side23894,Group302.side23894_sound⟩
def t24048 : Card gx false := ⟨Group303.side24048,Group303.side24048_sound⟩
def t23900 : Card gx false := ⟨Group302.side23900,Group302.side23900_sound⟩
def t23901 : Card gx false := ⟨Group302.side23901,Group302.side23901_sound⟩
def t23898 : Card gx false := ⟨Group302.side23898,Group302.side23898_sound⟩
def t23899 : Card gx false := ⟨Group302.side23899,Group302.side23899_sound⟩
def t23916 : Card gx false := ⟨Group302.side23916,Group302.side23916_sound⟩
def t23917 : Card gx false := ⟨Group302.side23917,Group302.side23917_sound⟩
def t23920 : Card gx false := ⟨Group302.side23920,Group302.side23920_sound⟩
def t23921 : Card gx false := ⟨Group302.side23921,Group302.side23921_sound⟩
def t23922 : Card gx false := ⟨Group302.side23922,Group302.side23922_sound⟩
def t23925 : Card gx false := ⟨Group302.side23925,Group302.side23925_sound⟩
def t26059 : Card gy true := ⟨Group325.side26059,Group325.side26059_sound⟩
def t26060 : Card gy true := ⟨Group325.side26060,Group325.side26060_sound⟩
def t23926 : Card gx false := ⟨Group302.side23926,Group302.side23926_sound⟩
def t23927 : Card gx false := ⟨Group302.side23927,Group302.side23927_sound⟩
def t23934 : Card gx false := ⟨Group302.side23934,Group302.side23934_sound⟩
def t23930 : Card gx false := ⟨Group302.side23930,Group302.side23930_sound⟩
def t23931 : Card gx false := ⟨Group302.side23931,Group302.side23931_sound⟩
def t26061 : Card gy true := ⟨Group325.side26061,Group325.side26061_sound⟩
def t26062 : Card gy true := ⟨Group325.side26062,Group325.side26062_sound⟩
def t23928 : Card gx false := ⟨Group302.side23928,Group302.side23928_sound⟩
def t23929 : Card gx false := ⟨Group302.side23929,Group302.side23929_sound⟩
def t23935 : Card gx false := ⟨Group302.side23935,Group302.side23935_sound⟩
def t26063 : Card gy true := ⟨Group325.side26063,Group325.side26063_sound⟩
def t26064 : Card gy true := ⟨Group325.side26064,Group325.side26064_sound⟩
def t26065 : Card gy true := ⟨Group325.side26065,Group325.side26065_sound⟩
def t26066 : Card gy true := ⟨Group325.side26066,Group325.side26066_sound⟩
def t26067 : Card gy true := ⟨Group325.side26067,Group325.side26067_sound⟩
def t26068 : Card gy true := ⟨Group325.side26068,Group325.side26068_sound⟩
def t26069 : Card gy true := ⟨Group325.side26069,Group325.side26069_sound⟩
def t26070 : Card gy true := ⟨Group325.side26070,Group325.side26070_sound⟩
def t26071 : Card gx false := ⟨Group325.side26071,Group325.side26071_sound⟩
def t23938 : Card gx false := ⟨Group302.side23938,Group302.side23938_sound⟩
def t23941 : Card gx false := ⟨Group302.side23941,Group302.side23941_sound⟩
def t23936 : Card gx false := ⟨Group302.side23936,Group302.side23936_sound⟩
def t23937 : Card gx false := ⟨Group302.side23937,Group302.side23937_sound⟩
def t26072 : Card gy true := ⟨Group325.side26072,Group325.side26072_sound⟩
def t26073 : Card gy true := ⟨Group325.side26073,Group325.side26073_sound⟩
def t23942 : Card gx false := ⟨Group302.side23942,Group302.side23942_sound⟩
def t23943 : Card gx false := ⟨Group302.side23943,Group302.side23943_sound⟩
def t23944 : Card gx false := ⟨Group302.side23944,Group302.side23944_sound⟩
def t23945 : Card gx false := ⟨Group302.side23945,Group302.side23945_sound⟩
def t23964 : Card gx false := ⟨Group302.side23964,Group302.side23964_sound⟩
def t26074 : Card gy true := ⟨Group325.side26074,Group325.side26074_sound⟩
def t26075 : Card gy true := ⟨Group325.side26075,Group325.side26075_sound⟩
def t23948 : Card gx false := ⟨Group302.side23948,Group302.side23948_sound⟩
def t23949 : Card gx false := ⟨Group302.side23949,Group302.side23949_sound⟩
def t23950 : Card gx false := ⟨Group302.side23950,Group302.side23950_sound⟩
def t23967 : Card gx false := ⟨Group302.side23967,Group302.side23967_sound⟩
def t23955 : Card gx false := ⟨Group302.side23955,Group302.side23955_sound⟩
def t23956 : Card gx false := ⟨Group302.side23956,Group302.side23956_sound⟩
def t23963 : Card gx false := ⟨Group302.side23963,Group302.side23963_sound⟩
def t23959 : Card gx false := ⟨Group302.side23959,Group302.side23959_sound⟩
def t23960 : Card gx false := ⟨Group302.side23960,Group302.side23960_sound⟩
def t26076 : Card gy true := ⟨Group325.side26076,Group325.side26076_sound⟩
def t26077 : Card gy true := ⟨Group325.side26077,Group325.side26077_sound⟩
def t26078 : Card gy true := ⟨Group325.side26078,Group325.side26078_sound⟩
def t23957 : Card gx false := ⟨Group302.side23957,Group302.side23957_sound⟩
def t26079 : Card gy true := ⟨Group325.side26079,Group325.side26079_sound⟩
def t23958 : Card gx false := ⟨Group302.side23958,Group302.side23958_sound⟩
def t23961 : Card gx false := ⟨Group302.side23961,Group302.side23961_sound⟩
def t23962 : Card gx false := ⟨Group302.side23962,Group302.side23962_sound⟩
def t26080 : Card gy true := ⟨Group325.side26080,Group325.side26080_sound⟩
def t26081 : Card gy true := ⟨Group325.side26081,Group325.side26081_sound⟩
def t26082 : Card gy true := ⟨Group325.side26082,Group325.side26082_sound⟩
def t23946 : Card gx false := ⟨Group302.side23946,Group302.side23946_sound⟩
def t26083 : Card gy true := ⟨Group325.side26083,Group325.side26083_sound⟩
def t23947 : Card gx false := ⟨Group302.side23947,Group302.side23947_sound⟩
def t23965 : Card gx false := ⟨Group302.side23965,Group302.side23965_sound⟩
def t23966 : Card gx false := ⟨Group302.side23966,Group302.side23966_sound⟩
def t23991 : Card gx false := ⟨Group303.side23991,Group303.side23991_sound⟩
def t23992 : Card gx false := ⟨Group303.side23992,Group303.side23992_sound⟩
def t26084 : Card gy true := ⟨Group325.side26084,Group325.side26084_sound⟩
def t26085 : Card gy true := ⟨Group325.side26085,Group325.side26085_sound⟩
def t23993 : Card gx false := ⟨Group303.side23993,Group303.side23993_sound⟩
def t23968 : Card gx false := ⟨Group302.side23968,Group302.side23968_sound⟩
def t26086 : Card gy true := ⟨Group325.side26086,Group325.side26086_sound⟩
def t26087 : Card gy true := ⟨Group325.side26087,Group325.side26087_sound⟩
def t23969 : Card gx false := ⟨Group302.side23969,Group302.side23969_sound⟩
def t23972 : Card gx false := ⟨Group302.side23972,Group302.side23972_sound⟩
def t23973 : Card gx false := ⟨Group302.side23973,Group302.side23973_sound⟩
def t23974 : Card gx false := ⟨Group302.side23974,Group302.side23974_sound⟩
def t23975 : Card gx false := ⟨Group302.side23975,Group302.side23975_sound⟩
def t23970 : Card gx false := ⟨Group302.side23970,Group302.side23970_sound⟩
def t23976 : Card gx false := ⟨Group302.side23976,Group302.side23976_sound⟩
def t23977 : Card gx false := ⟨Group302.side23977,Group302.side23977_sound⟩
def t23978 : Card gx false := ⟨Group302.side23978,Group302.side23978_sound⟩
def t23980 : Card gx false := ⟨Group302.side23980,Group302.side23980_sound⟩
def t23981 : Card gx false := ⟨Group302.side23981,Group302.side23981_sound⟩
def t23982 : Card gx false := ⟨Group302.side23982,Group302.side23982_sound⟩
def t26088 : Card gx false := ⟨Group325.side26088,Group325.side26088_sound⟩
def t26089 : Card gx false := ⟨Group325.side26089,Group325.side26089_sound⟩
def t23979 : Card gx false := ⟨Group302.side23979,Group302.side23979_sound⟩
def t23983 : Card gx false := ⟨Group302.side23983,Group302.side23983_sound⟩
def t23989 : Card gx false := ⟨Group303.side23989,Group303.side23989_sound⟩
def t23990 : Card gx false := ⟨Group303.side23990,Group303.side23990_sound⟩
def t23985 : Card gx false := ⟨Group302.side23985,Group302.side23985_sound⟩
def t23986 : Card gx false := ⟨Group302.side23986,Group302.side23986_sound⟩
def t23988 : Card gx false := ⟨Group303.side23988,Group303.side23988_sound⟩
def t23987 : Card gx false := ⟨Group302.side23987,Group302.side23987_sound⟩
def t23997 : Card gx false := ⟨Group303.side23997,Group303.side23997_sound⟩
def t26090 : Card gy true := ⟨Group325.side26090,Group325.side26090_sound⟩
def t26091 : Card gy true := ⟨Group325.side26091,Group325.side26091_sound⟩
def t23994 : Card gx false := ⟨Group303.side23994,Group303.side23994_sound⟩
def t23953 : Card gx false := ⟨Group302.side23953,Group302.side23953_sound⟩
def t23954 : Card gx false := ⟨Group302.side23954,Group302.side23954_sound⟩
def t23951 : Card gx false := ⟨Group302.side23951,Group302.side23951_sound⟩
def t23952 : Card gx false := ⟨Group302.side23952,Group302.side23952_sound⟩
def t26092 : Card gy true := ⟨Group325.side26092,Group325.side26092_sound⟩
def t26093 : Card gy true := ⟨Group325.side26093,Group325.side26093_sound⟩
def t26094 : Card gy true := ⟨Group325.side26094,Group325.side26094_sound⟩
def t26095 : Card gy true := ⟨Group325.side26095,Group325.side26095_sound⟩
def t26096 : Card gy true := ⟨Group325.side26096,Group325.side26096_sound⟩
def t26097 : Card gy true := ⟨Group325.side26097,Group325.side26097_sound⟩
def t24017 : Card gx false := ⟨Group303.side24017,Group303.side24017_sound⟩
def t26098 : Card gy true := ⟨Group325.side26098,Group325.side26098_sound⟩
def t26099 : Card gy true := ⟨Group325.side26099,Group325.side26099_sound⟩
def t26100 : Card gy true := ⟨Group325.side26100,Group325.side26100_sound⟩
def t26101 : Card gy true := ⟨Group325.side26101,Group325.side26101_sound⟩
def t26102 : Card gy true := ⟨Group325.side26102,Group325.side26102_sound⟩
def t26103 : Card gy true := ⟨Group325.side26103,Group325.side26103_sound⟩
def t24001 : Card gx false := ⟨Group303.side24001,Group303.side24001_sound⟩
def t23971 : Card gx false := ⟨Group302.side23971,Group302.side23971_sound⟩
def t23998 : Card gx false := ⟨Group303.side23998,Group303.side23998_sound⟩
def t23984 : Card gx false := ⟨Group302.side23984,Group302.side23984_sound⟩
def t23999 : Card gx false := ⟨Group303.side23999,Group303.side23999_sound⟩
def t24000 : Card gx false := ⟨Group303.side24000,Group303.side24000_sound⟩
def t24018 : Card gx false := ⟨Group303.side24018,Group303.side24018_sound⟩
def t24002 : Card gx false := ⟨Group303.side24002,Group303.side24002_sound⟩
def t24003 : Card gx false := ⟨Group303.side24003,Group303.side24003_sound⟩
def t24004 : Card gx false := ⟨Group303.side24004,Group303.side24004_sound⟩
def t24006 : Card gx false := ⟨Group303.side24006,Group303.side24006_sound⟩
def t24007 : Card gx false := ⟨Group303.side24007,Group303.side24007_sound⟩
def t24008 : Card gx false := ⟨Group303.side24008,Group303.side24008_sound⟩
def t24009 : Card gx false := ⟨Group303.side24009,Group303.side24009_sound⟩
def t24011 : Card gx false := ⟨Group303.side24011,Group303.side24011_sound⟩
def t24012 : Card gx false := ⟨Group303.side24012,Group303.side24012_sound⟩
def t24010 : Card gx false := ⟨Group303.side24010,Group303.side24010_sound⟩
def t24013 : Card gx false := ⟨Group303.side24013,Group303.side24013_sound⟩
def t24014 : Card gx false := ⟨Group303.side24014,Group303.side24014_sound⟩
def t24021 : Card gx false := ⟨Group303.side24021,Group303.side24021_sound⟩
def t24022 : Card gx false := ⟨Group303.side24022,Group303.side24022_sound⟩
def t24015 : Card gx false := ⟨Group303.side24015,Group303.side24015_sound⟩
def t24016 : Card gx false := ⟨Group303.side24016,Group303.side24016_sound⟩
def t26104 : Card gy true := ⟨Group325.side26104,Group325.side26104_sound⟩
def t26105 : Card gy true := ⟨Group325.side26105,Group325.side26105_sound⟩
def t26106 : Card gy true := ⟨Group325.side26106,Group325.side26106_sound⟩
def t26107 : Card gy true := ⟨Group325.side26107,Group325.side26107_sound⟩
def t26108 : Card gy true := ⟨Group325.side26108,Group325.side26108_sound⟩
def t26109 : Card gy true := ⟨Group325.side26109,Group325.side26109_sound⟩
def t26110 : Card gy true := ⟨Group325.side26110,Group325.side26110_sound⟩
def t26111 : Card gy true := ⟨Group325.side26111,Group325.side26111_sound⟩
def t26112 : Card gy true := ⟨Group325.side26112,Group325.side26112_sound⟩
def t26113 : Card gy true := ⟨Group325.side26113,Group325.side26113_sound⟩
def t26114 : Card gy true := ⟨Group325.side26114,Group325.side26114_sound⟩
def t26115 : Card gy true := ⟨Group325.side26115,Group325.side26115_sound⟩
def t26116 : Card gy true := ⟨Group325.side26116,Group325.side26116_sound⟩
def t26117 : Card gy true := ⟨Group325.side26117,Group325.side26117_sound⟩
def t26118 : Card gy true := ⟨Group325.side26118,Group325.side26118_sound⟩
def t26119 : Card gy true := ⟨Group326.side26119,Group326.side26119_sound⟩
def t26120 : Card gy true := ⟨Group326.side26120,Group326.side26120_sound⟩
def t26121 : Card gy true := ⟨Group326.side26121,Group326.side26121_sound⟩
def t26122 : Card gy true := ⟨Group326.side26122,Group326.side26122_sound⟩
def t26123 : Card gy true := ⟨Group326.side26123,Group326.side26123_sound⟩
def t26124 : Card gy true := ⟨Group326.side26124,Group326.side26124_sound⟩
def t26125 : Card gy true := ⟨Group326.side26125,Group326.side26125_sound⟩
def t26126 : Card gy true := ⟨Group326.side26126,Group326.side26126_sound⟩
def t26127 : Card gy true := ⟨Group326.side26127,Group326.side26127_sound⟩
def t24019 : Card gx false := ⟨Group303.side24019,Group303.side24019_sound⟩
def t24020 : Card gx false := ⟨Group303.side24020,Group303.side24020_sound⟩
def t24051 : Card gx false := ⟨Group303.side24051,Group303.side24051_sound⟩
def t26128 : Card gx false := ⟨Group326.side26128,Group326.side26128_sound⟩
def t26129 : Card gx false := ⟨Group326.side26129,Group326.side26129_sound⟩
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
def t24053 : Card gx false := ⟨Group303.side24053,Group303.side24053_sound⟩
def t24054 : Card gx false := ⟨Group303.side24054,Group303.side24054_sound⟩
def t24037 : Card gx false := ⟨Group303.side24037,Group303.side24037_sound⟩
def t24036 : Card gx false := ⟨Group303.side24036,Group303.side24036_sound⟩
def t24038 : Card gx false := ⟨Group303.side24038,Group303.side24038_sound⟩
def t24039 : Card gx false := ⟨Group303.side24039,Group303.side24039_sound⟩
def t24040 : Card gx false := ⟨Group303.side24040,Group303.side24040_sound⟩
def t24041 : Card gx false := ⟨Group303.side24041,Group303.side24041_sound⟩
def t24042 : Card gx false := ⟨Group303.side24042,Group303.side24042_sound⟩
def t24043 : Card gx false := ⟨Group303.side24043,Group303.side24043_sound⟩
def t24044 : Card gx false := ⟨Group303.side24044,Group303.side24044_sound⟩
def t24045 : Card gx false := ⟨Group303.side24045,Group303.side24045_sound⟩
def t26130 : Card gy true := ⟨Group326.side26130,Group326.side26130_sound⟩
def t24046 : Card gx false := ⟨Group303.side24046,Group303.side24046_sound⟩
def t26131 : Card gy true := ⟨Group326.side26131,Group326.side26131_sound⟩
def t23803 : Card gx false := ⟨Group301.side23803,Group301.side23803_sound⟩
def t23804 : Card gx false := ⟨Group301.side23804,Group301.side23804_sound⟩
def t26132 : Card gy true := ⟨Group326.side26132,Group326.side26132_sound⟩
def t26133 : Card gy true := ⟨Group326.side26133,Group326.side26133_sound⟩
def t26134 : Card gy true := ⟨Group326.side26134,Group326.side26134_sound⟩
def t26135 : Card gy true := ⟨Group326.side26135,Group326.side26135_sound⟩
def t26136 : Card gy true := ⟨Group326.side26136,Group326.side26136_sound⟩
def t26137 : Card gy true := ⟨Group326.side26137,Group326.side26137_sound⟩
def t26138 : Card gy true := ⟨Group326.side26138,Group326.side26138_sound⟩
def t26139 : Card gy true := ⟨Group326.side26139,Group326.side26139_sound⟩
def t26140 : Card gy true := ⟨Group326.side26140,Group326.side26140_sound⟩
def t26141 : Card gy true := ⟨Group326.side26141,Group326.side26141_sound⟩
def t26142 : Card gy true := ⟨Group326.side26142,Group326.side26142_sound⟩
def t26143 : Card gy true := ⟨Group326.side26143,Group326.side26143_sound⟩
def t26144 : Card gy true := ⟨Group326.side26144,Group326.side26144_sound⟩
def t26145 : Card gy true := ⟨Group326.side26145,Group326.side26145_sound⟩
def t26146 : Card gy true := ⟨Group326.side26146,Group326.side26146_sound⟩
def t26147 : Card gy true := ⟨Group326.side26147,Group326.side26147_sound⟩
def t26148 : Card gy true := ⟨Group326.side26148,Group326.side26148_sound⟩
def t26149 : Card gy true := ⟨Group326.side26149,Group326.side26149_sound⟩
def t26150 : Card gy true := ⟨Group326.side26150,Group326.side26150_sound⟩
def t26151 : Card gy true := ⟨Group326.side26151,Group326.side26151_sound⟩
def t24005 : Card gx false := ⟨Group303.side24005,Group303.side24005_sound⟩
def t24052 : Card gx false := ⟨Group303.side24052,Group303.side24052_sound⟩
def t26152 : Card gx false := ⟨Group326.side26152,Group326.side26152_sound⟩
def t26153 : Card gx false := ⟨Group326.side26153,Group326.side26153_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t23747 t26001)
(.left false 125000000000000000000000000
(.stop 63 t23748 t26002)
(.stop 63 t23749 t26002)))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t23750 t26001)
(.stop 63 t23751 t26001))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23750 t26003)
(.stop 63 t23750 t26004))
(.right false 283125000000000000000000000
(.stop 63 t23751 t26003)
(.stop 95 t23751 t26004)))))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t23748 t26005)
(.right true 176250000000000000000000000
(.stop 63 t23749 t26007)
(.stop 95 t23749 t26006)))
(.left false 125000000000000000000000000
(.stop 95 t23748 t26008)
(.right true 176250000000000000000000000
(.stop 63 t23749 t26010)
(.stop 95 t23749 t26009))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23750 t26007)
(.right false 471875000000000000000000000
(.stop 63 t23750 t26011)
(.stop 95 t23750 t26012)))
(.right true 176250000000000000000000000
(.stop 95 t23751 t26007)
(.left true 176250000000000000000000000
(.stop 95 t23753 t26006)
(.stop 95 t23752 t26006))))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23750 t26010)
(.left true 176250000000000000000000000
(.stop 95 t23755 t26009)
(.stop 95 t23754 t26009)))
(.right true 176250000000000000000000000
(.stop 95 t23751 t26010)
(.left true 176250000000000000000000000
(.stop 95 t23753 t26009)
(.stop 95 t23752 t26009)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t23756 t26001)
(.stop 95 t23757 t26001))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23756 t26003)
(.stop 95 t23757 t26003))
(.left true 176250000000000000000000000
(.stop 127 t26013 t26004)
(.left false 625000000000000000000000000
(.stop 95 t23760 t26004)
(.stop 95 t23758 t26004)))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23762 t26001)
(.stop 95 t23763 t26001))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t23766 t26003)
(.left false 875000000000000000000000000
(.stop 95 t23764 t26003)
(.stop 95 t23765 t26003)))
(.left true 176250000000000000000000000
(.stop 95 t23766 t26004)
(.right true 176250000000000000000000000
(.stop 95 t23767 t26015)
(.stop 127 t23767 t26014))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t26013 t26007)
(.left false 625000000000000000000000000
(.stop 95 t23761 t26006)
(.stop 95 t23759 t26006)))
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23760 t26007)
(.stop 95 t23758 t26007))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23760 t26011)
(.stop 95 t23760 t26012))
(.right false 471875000000000000000000000
(.stop 95 t23758 t26011)
(.stop 95 t23758 t26012)))))
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t26013 t26010)
(.left true 102812500000000000000000000
(.stop 95 t23773 t26009)
(.stop 95 t23772 t26009)))
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23760 t26010)
(.stop 95 t23758 t26010))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23760 t26016)
(.stop 95 t23760 t26017))
(.right true 220312500000000000000000000
(.stop 95 t23758 t26019)
(.stop 95 t23758 t26018))))))
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 127 t23766 t26007)
(.left false 875000000000000000000000000
(.stop 95 t23764 t26007)
(.stop 95 t23765 t26007)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t23779 t26006)
(.stop 127 t23778 t26006))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23764 t26011)
(.stop 95 t23765 t26011))
(.left false 875000000000000000000000000
(.stop 95 t23764 t26012)
(.stop 95 t23765 t26012)))))
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23766 t26010)
(.left true 102812500000000000000000000
(.stop 95 t23779 t26009)
(.stop 95 t23778 t26009)))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23767 t26021)
(.stop 95 t23767 t26020))
(.left false 875000000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t23764 t26019)
(.stop 127 t23764 t26018))
(.right true 220312500000000000000000000
(.stop 95 t23765 t26019)
(.left true 220312500000000000000000000
(.stop 95 t23777 t26018)
(.stop 95 t23776 t26018))))))))))

theorem tree11_ok : Route.test 92 359 61496199333558 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t23747 t26022)
(.right false 283125000000000000000000000
(.stop 63 t23747 t26023)
(.stop 63 t23747 t26024)))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t23750 t26022)
(.stop 63 t23751 t26022))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23750 t26023)
(.stop 95 t23750 t26024))
(.right false 283125000000000000000000000
(.stop 95 t23751 t26023)
(.stop 95 t23751 t26024)))))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t23748 t26025)
(.right false 471875000000000000000000000
(.stop 63 t23749 t26026)
(.stop 95 t23749 t26027)))
(.left false 375000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23750 t26026)
(.stop 127 t23750 t26027))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t23753 t26026)
(.stop 95 t23752 t26026))
(.left true 176250000000000000000000000
(.stop 95 t23753 t26027)
(.stop 95 t23752 t26027)))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t23748 t26028)
(.right false 660625000000000000000000000
(.stop 95 t23749 t26029)
(.stop 95 t23749 t26030)))
(.left false 375000000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t23755 t26028)
(.left false 312500000000000000000000000
(.stop 95 t23780 t26028)
(.stop 95 t23781 t26028)))
(.left true 176250000000000000000000000
(.stop 127 t23753 t26028)
(.right false 660625000000000000000000000
(.stop 95 t23752 t26029)
(.stop 95 t23752 t26030)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23756 t26031)
(.stop 63 t23756 t26032))
(.right false 94375000000000000000000000
(.stop 63 t23757 t26031)
(.stop 95 t23757 t26032)))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23756 t26023)
(.left true 176250000000000000000000000
(.stop 63 t23759 t26023)
(.stop 95 t23758 t26023)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t23761 t26024)
(.stop 95 t23759 t26024))
(.left false 625000000000000000000000000
(.stop 95 t23760 t26024)
(.stop 95 t23758 t26024)))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23762 t26031)
(.stop 95 t23762 t26032))
(.right false 94375000000000000000000000
(.stop 95 t23763 t26031)
(.stop 95 t23763 t26032)))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t23766 t26023)
(.left false 875000000000000000000000000
(.stop 95 t23764 t26023)
(.stop 95 t23765 t26023)))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23768 t26024)
(.stop 95 t23769 t26024))
(.left false 875000000000000000000000000
(.stop 95 t23764 t26024)
(.stop 95 t23765 t26024))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23761 t26026)
(.stop 95 t23759 t26026))
(.left false 625000000000000000000000000
(.stop 95 t23761 t26027)
(.stop 95 t23759 t26027)))
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t23760 t26026)
(.stop 95 t23758 t26026))
(.left false 625000000000000000000000000
(.stop 95 t23760 t26027)
(.stop 95 t23758 t26027))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t23773 t26028)
(.left false 625000000000000000000000000
(.stop 95 t23782 t26028)
(.stop 95 t23783 t26028)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23760 t26029)
(.stop 95 t23760 t26030))
(.right false 660625000000000000000000000
(.stop 95 t23758 t26029)
(.stop 127 t23758 t26030)))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t23779 t26026)
(.stop 95 t23778 t26026))
(.left true 102812500000000000000000000
(.stop 95 t23779 t26027)
(.stop 95 t23778 t26027)))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23764 t26026)
(.stop 95 t23765 t26026))
(.left false 875000000000000000000000000
(.stop 95 t23764 t26027)
(.stop 127 t23765 t26027))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t23779 t26028)
(.left false 875000000000000000000000000
(.stop 95 t23784 t26028)
(.stop 95 t23785 t26028)))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23764 t26029)
(.stop 127 t23764 t26030))
(.right false 660625000000000000000000000
(.stop 127 t23765 t26029)
(.stop 127 t23765 t26030))))))))

theorem tree10_ok : Route.test 92 359 61496199333558 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t23786 t26001)
(.stop 63 t23787 t26001))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23788 t26002)
(.stop 63 t23789 t26002))
(.left true 309453125000000000000000000
(.stop 95 t23790 t26002)
(.left true 402519531250000000000000000
(.stop 63 t23791 t26002)
(.stop 63 t23792 t26002)))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23793 t26001)
(.stop 47 t23793 t26002))
(.right false 188750000000000000000000000
(.stop 47 t23794 t26001)
(.left true 700332031250000000000000000
(.stop 47 t23795 t26002)
(.stop 47 t23796 t26002))))
(.left false 125000000000000000000000000
(.stop 31 t23797 t26033)
(.stop 47 t23798 t26033))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23788 t26005)
(.left true 402519531250000000000000000
(.stop 63 t23799 t26005)
(.stop 63 t23800 t26005)))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23790 t26007)
(.stop 95 t23790 t26006))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23791 t26034)
(.stop 63 t23791 t26035))
(.left false 187500000000000000000000000
(.stop 63 t23805 t26005)
(.stop 63 t23806 t26005)))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23788 t26010)
(.stop 63 t23788 t26009))
(.left true 402519531250000000000000000
(.stop 95 t23799 t26008)
(.stop 63 t23800 t26008)))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23790 t26010)
(.stop 95 t23790 t26009))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23791 t26010)
(.left false 187500000000000000000000000
(.stop 63 t23801 t26009)
(.stop 95 t23802 t26009)))
(.left false 187500000000000000000000000
(.stop 63 t23805 t26008)
(.stop 95 t23806 t26008))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t23793 t26005)
(.left true 700332031250000000000000000
(.stop 63 t23795 t26005)
(.stop 47 t23796 t26005)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23807 t26008)
(.stop 47 t23808 t26008))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t23809 t26008)
(.stop 63 t23810 t26008))
(.stop 47 t23796 t26008))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23797 t26005)
(.stop 47 t23797 t26008))
(.right false 566250000000000000000000000
(.stop 47 t23798 t26005)
(.stop 47 t23798 t26008))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23811 t26001)
(.stop 63 t23812 t26001))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23811 t26003)
(.stop 95 t23811 t26004))
(.right false 283125000000000000000000000
(.stop 95 t23812 t26003)
(.left true 402519531250000000000000000
(.stop 63 t23813 t26004)
(.stop 63 t23814 t26004)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23815 t26001)
(.left true 402519531250000000000000000
(.stop 63 t23816 t26001)
(.stop 63 t23817 t26001)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t23815 t26003)
(.stop 95 t23815 t26004))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23816 t26003)
(.stop 95 t23817 t26003))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23816 t26015)
(.stop 95 t23816 t26014))
(.left false 437500000000000000000000000
(.stop 63 t23818 t26004)
(.stop 95 t23819 t26004)))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23811 t26007)
(.right false 471875000000000000000000000
(.stop 95 t23811 t26011)
(.stop 95 t23811 t26012)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23813 t26007)
(.left false 312500000000000000000000000
(.stop 95 t23820 t26006)
(.stop 95 t23821 t26006)))
(.left false 312500000000000000000000000
(.stop 95 t23822 t26005)
(.right true 176250000000000000000000000
(.stop 63 t23823 t26007)
(.stop 95 t23823 t26006)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23811 t26010)
(.left false 312500000000000000000000000
(.stop 95 t23824 t26009)
(.stop 95 t23825 t26009)))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23820 t26010)
(.stop 95 t23820 t26009))
(.right true 176250000000000000000000000
(.stop 63 t23822 t26010)
(.stop 95 t23822 t26009)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23821 t26010)
(.stop 63 t23823 t26010))
(.left true 402519531250000000000000000
(.stop 127 t23821 t26009)
(.stop 127 t23823 t26009))))))
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t23815 t26007)
(.right false 471875000000000000000000000
(.stop 95 t23815 t26011)
(.stop 95 t23815 t26012)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23816 t26037)
(.stop 95 t23816 t26036))
(.left false 437500000000000000000000000
(.stop 63 t23818 t26007)
(.stop 95 t23819 t26007)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23816 t26011)
(.stop 127 t23816 t26012))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t23818 t26011)
(.stop 95 t23819 t26011))
(.left false 437500000000000000000000000
(.stop 95 t23818 t26012)
(.stop 95 t23819 t26012))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t23815 t26010)
(.left false 437500000000000000000000000
(.stop 127 t23828 t26009)
(.stop 127 t23829 t26009)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23816 t26021)
(.stop 95 t23816 t26020))
(.left false 437500000000000000000000000
(.stop 95 t23818 t26010)
(.right true 102812500000000000000000000
(.stop 63 t23819 t26021)
(.stop 95 t23819 t26020))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23826 t26016)
(.stop 95 t23826 t26017))
(.right false 660625000000000000000000000
(.stop 95 t23827 t26016)
(.stop 95 t23827 t26017)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23818 t26016)
(.stop 95 t23818 t26017))
(.right false 660625000000000000000000000
(.stop 95 t23819 t26016)
(.stop 127 t23819 t26017)))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23834 t26001)
(.stop 47 t23835 t26001))
(.left true 700332031250000000000000000
(.stop 63 t23834 t26002)
(.stop 47 t23835 t26002)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23838 t26001)
(.stop 47 t23839 t26001))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23838 t26003)
(.left false 437500000000000000000000000
(.stop 63 t23840 t26004)
(.stop 63 t23841 t26004)))
(.stop 63 t23839 t26002))))
(.left false 375000000000000000000000000
(.stop 47 t23844 t26033)
(.left true 1147050781250000000000000000
(.stop 47 t23845 t26033)
(.stop 31 t23846 t26033))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t23836 t26005)
(.stop 95 t23837 t26005))
(.stop 47 t23835 t26005))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t23836 t26038)
(.stop 63 t23836 t26039))
(.right true 176250000000000000000000000
(.stop 63 t23837 t26010)
(.stop 95 t23837 t26009)))
(.left false 312500000000000000000000000
(.stop 47 t23847 t26008)
(.stop 63 t23848 t26008))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23840 t26034)
(.stop 95 t23840 t26035))
(.right true 176250000000000000000000000
(.stop 95 t23841 t26007)
(.right false 471875000000000000000000000
(.stop 63 t23841 t26011)
(.stop 95 t23841 t26012))))
(.left false 437500000000000000000000000
(.stop 47 t23842 t26005)
(.stop 63 t23843 t26005)))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23840 t26010)
(.right false 660625000000000000000000000
(.stop 63 t23840 t26016)
(.stop 95 t23840 t26017)))
(.right true 176250000000000000000000000
(.stop 95 t23841 t26010)
(.right false 660625000000000000000000000
(.stop 95 t23841 t26016)
(.stop 95 t23841 t26017))))
(.left false 437500000000000000000000000
(.stop 63 t23842 t26008)
(.right true 176250000000000000000000000
(.stop 63 t23843 t26010)
(.stop 95 t23843 t26009))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23844 t26005)
(.left true 1147050781250000000000000000
(.stop 47 t23855 t26008)
(.stop 31 t23856 t26008)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23845 t26005)
(.stop 31 t23846 t26005))
(.left true 1147050781250000000000000000
(.stop 47 t23845 t26008)
(.stop 31 t23846 t26008))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t23857 t26033)
(.stop 31 t23857 t26040))
(.stop 31 t23858 t26041))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t23859 t26033)
(.stop 31 t23860 t26033))
(.left false 375000000000000000000000000
(.stop 31 t23859 t26040)
(.stop 31 t23860 t26040)))
(.right false 377500000000000000000000000
(.stop 23 t23861 t26033)
(.stop 23 t23861 t26040))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t23862 t26041)
(.stop 15 t23863 t26041))
(.left true 3883203125000000000000000000
(.stop 23 t23864 t26041)
(.stop 23 t23865 t26041)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23866 t26001)
(.left true 402519531250000000000000000
(.stop 95 t23867 t26001)
(.right false 94375000000000000000000000
(.stop 63 t23868 t26042)
(.stop 95 t23868 t26043))))
(.left true 309453125000000000000000000
(.stop 95 t23871 t26001)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t23872 t26042)
(.left false 687500000000000000000000000
(.stop 63 t23873 t26042)
(.stop 95 t23874 t26042)))
(.left true 402519531250000000000000000
(.stop 95 t23872 t26043)
(.left false 687500000000000000000000000
(.stop 95 t23873 t26043)
(.stop 95 t23874 t26043))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23866 t26003)
(.left true 402519531250000000000000000
(.stop 95 t23867 t26003)
(.left false 562500000000000000000000000
(.stop 63 t23869 t26003)
(.stop 95 t23870 t26003))))
(.left true 309453125000000000000000000
(.stop 159 t23866 t26004)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23867 t26015)
(.stop 95 t23867 t26014))
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23869 t26015)
(.stop 95 t23870 t26015))
(.left false 562500000000000000000000000
(.stop 95 t23869 t26014)
(.stop 95 t23870 t26014))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23871 t26003)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23872 t26045)
(.stop 95 t23872 t26044))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23873 t26045)
(.stop 95 t23874 t26045))
(.left false 687500000000000000000000000
(.stop 95 t23873 t26044)
(.stop 95 t23874 t26044)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23871 t26015)
(.stop 95 t23871 t26014))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23872 t26015)
(.left false 687500000000000000000000000
(.stop 95 t23873 t26015)
(.stop 127 t23874 t26015)))
(.left true 402519531250000000000000000
(.stop 95 t23872 t26014)
(.left false 687500000000000000000000000
(.stop 95 t23873 t26014)
(.stop 127 t23874 t26014))))))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23866 t26037)
(.stop 95 t23866 t26036))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23867 t26037)
(.stop 127 t23867 t26036))
(.right true 102812500000000000000000000
(.stop 95 t23868 t26037)
(.right false 471875000000000000000000000
(.stop 95 t23868 t26046)
(.stop 127 t23868 t26047)))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23866 t26011)
(.stop 95 t23866 t26012))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23867 t26011)
(.left false 562500000000000000000000000
(.stop 95 t23869 t26011)
(.stop 95 t23870 t26011)))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23877 t26012)
(.stop 95 t23878 t26012))
(.left false 562500000000000000000000000
(.stop 95 t23869 t26012)
(.stop 127 t23870 t26012))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23871 t26037)
(.stop 95 t23871 t26036))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23872 t26037)
(.left false 687500000000000000000000000
(.stop 95 t23873 t26037)
(.stop 95 t23874 t26037)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23872 t26046)
(.stop 95 t23872 t26047))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23873 t26046)
(.stop 95 t23874 t26046))
(.left false 687500000000000000000000000
(.stop 95 t23873 t26047)
(.stop 95 t23874 t26047))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23871 t26011)
(.stop 95 t23871 t26012))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t23872 t26011)
(.left false 687500000000000000000000000
(.stop 127 t23873 t26011)
(.left true 463012695312500000000000000
(.stop 95 t23875 t26011)
(.stop 95 t23876 t26011))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23872 t26049)
(.stop 127 t23872 t26048))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23885 t26012)
(.stop 95 t23886 t26012))
(.left true 463012695312500000000000000
(.stop 95 t23875 t26012)
(.stop 127 t23876 t26012))))))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t23866 t26010)
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23867 t26021)
(.stop 95 t23867 t26020))
(.right true 102812500000000000000000000
(.stop 95 t23868 t26021)
(.left false 562500000000000000000000000
(.stop 95 t23869 t26020)
(.stop 127 t23870 t26020)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23866 t26016)
(.stop 127 t23866 t26017))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23877 t26016)
(.stop 127 t23878 t26016))
(.left false 562500000000000000000000000
(.stop 127 t23877 t26017)
(.stop 127 t23878 t26017)))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23869 t26016)
(.left true 463012695312500000000000000
(.stop 95 t23881 t26017)
(.stop 95 t23882 t26017)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23879 t26016)
(.stop 95 t23880 t26016))
(.left true 463012695312500000000000000
(.stop 95 t23879 t26017)
(.stop 127 t23880 t26017)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23871 t26021)
(.stop 95 t23871 t26020))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23872 t26021)
(.left false 687500000000000000000000000
(.stop 95 t23873 t26021)
(.stop 95 t23874 t26021)))
(.left true 402519531250000000000000000
(.stop 127 t23872 t26020)
(.left false 687500000000000000000000000
(.stop 191 t23873 t26020)
(.right false 660625000000000000000000000
(.stop 95 t23874 t26054)
(.stop 95 t23874 t26055))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23871 t26019)
(.stop 159 t23871 t26018))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23872 t26052)
(.stop 127 t23872 t26053))
(.right false 660625000000000000000000000
(.stop 127 t23872 t26050)
(.stop 159 t23872 t26051)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23885 t26016)
(.stop 127 t23886 t26016))
(.right true 220312500000000000000000000
(.stop 127 t23874 t26052)
(.stop 159 t23874 t26050)))
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23873 t26053)
(.stop 191 t23873 t26051))
(.right true 220312500000000000000000000
(.stop 127 t23874 t26053)
(.stop 191 t23874 t26051))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23887 t26001)
(.stop 95 t23888 t26001))
(.stop 95 t26056 t26001))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23887 t26003)
(.stop 95 t23888 t26003))
(.left false 562500000000000000000000000
(.stop 95 t23887 t26004)
(.right true 176250000000000000000000000
(.stop 63 t23888 t26015)
(.stop 95 t23888 t26014))))
(.left false 562500000000000000000000000
(.stop 63 t23889 t26002)
(.right false 283125000000000000000000000
(.stop 63 t23890 t26003)
(.stop 63 t23890 t26004)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 687500000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23891 t26042)
(.stop 95 t23891 t26043))
(.right false 94375000000000000000000000
(.stop 95 t23892 t26042)
(.stop 95 t23892 t26043)))
(.left false 687500000000000000000000000
(.stop 63 t23895 t26001)
(.left true 798051757812500000000000000
(.stop 95 t23896 t26001)
(.stop 63 t23897 t26001))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t23891 t26003)
(.right true 176250000000000000000000000
(.stop 95 t23892 t26045)
(.stop 95 t23892 t26044)))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23891 t26015)
(.stop 127 t23892 t26015))
(.left false 687500000000000000000000000
(.stop 95 t23891 t26014)
(.stop 127 t23892 t26014))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23895 t26003)
(.left true 798051757812500000000000000
(.stop 63 t23896 t26003)
(.stop 63 t23897 t26003)))
(.left false 687500000000000000000000000
(.stop 127 t23895 t26004)
(.left true 798051757812500000000000000
(.stop 95 t23896 t26004)
(.stop 63 t23897 t26004)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23902 t26001)
(.stop 47 t23902 t26002))
(.stop 31 t23903 t26033))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 63 t23904 t26001)
(.left false 687500000000000000000000000
(.stop 47 t23905 t26002)
(.stop 63 t23906 t26002)))
(.stop 47 t23907 t26033))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23887 t26057)
(.stop 95 t23887 t26058))
(.right false 471875000000000000000000000
(.stop 95 t23888 t26057)
(.stop 95 t23888 t26058)))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23887 t26011)
(.stop 95 t23888 t26011))
(.left false 562500000000000000000000000
(.stop 95 t23887 t26012)
(.stop 95 t23888 t26012))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23889 t26034)
(.stop 63 t23889 t26035))
(.right true 176250000000000000000000000
(.stop 95 t23890 t26007)
(.right false 471875000000000000000000000
(.stop 63 t23890 t26011)
(.stop 95 t23890 t26012)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23887 t26021)
(.stop 95 t23887 t26020))
(.right true 102812500000000000000000000
(.stop 63 t23888 t26021)
(.stop 127 t23888 t26020)))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23887 t26016)
(.stop 127 t23887 t26017))
(.right false 660625000000000000000000000
(.stop 127 t23888 t26016)
(.left true 611918945312500000000000000
(.stop 95 t23908 t26017)
(.stop 95 t23909 t26017)))))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23889 t26010)
(.left true 798051757812500000000000000
(.stop 95 t23914 t26009)
(.stop 47 t23915 t26009)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t23910 t26010)
(.stop 63 t23911 t26010))
(.left true 798051757812500000000000000
(.stop 95 t23910 t26009)
(.stop 63 t23911 t26009))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23891 t26057)
(.stop 127 t23891 t26058))
(.right true 102812500000000000000000000
(.stop 95 t23892 t26037)
(.right false 471875000000000000000000000
(.stop 95 t23892 t26046)
(.stop 95 t23892 t26047))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23891 t26011)
(.left true 611918945312500000000000000
(.stop 95 t23893 t26011)
(.stop 95 t23894 t26011)))
(.left false 687500000000000000000000000
(.stop 127 t23891 t26012)
(.left true 611918945312500000000000000
(.stop 127 t23893 t26012)
(.stop 95 t23894 t26012)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23900 t26007)
(.stop 63 t23901 t26007))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23896 t26057)
(.stop 95 t23896 t26058))
(.stop 63 t23897 t26007)))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23895 t26011)
(.stop 95 t23895 t26012))
(.right false 471875000000000000000000000
(.stop 127 t24048 t26011)
(.left true 798051757812500000000000000
(.stop 95 t23896 t26012)
(.stop 63 t23897 t26012))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23891 t26021)
(.stop 95 t23892 t26021))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23891 t26054)
(.stop 95 t23891 t26055))
(.right false 660625000000000000000000000
(.stop 95 t23892 t26054)
(.stop 95 t23892 t26055))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23898 t26016)
(.stop 95 t23899 t26016))
(.left true 611918945312500000000000000
(.stop 127 t23898 t26017)
(.stop 95 t23899 t26017)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23893 t26016)
(.stop 127 t23894 t26016))
(.left true 611918945312500000000000000
(.stop 159 t23893 t26017)
(.stop 127 t23894 t26017)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23900 t26010)
(.stop 63 t23901 t26010))
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t23896 t26021)
(.stop 95 t23896 t26020))
(.stop 95 t23897 t26010)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t23900 t26009)
(.stop 63 t23901 t26009))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t23896 t26016)
(.stop 95 t23896 t26017))
(.stop 95 t23897 t26009)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t23902 t26005)
(.stop 31 t23903 t26005))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t23916 t26008)
(.stop 47 t23917 t26008))
(.stop 31 t23903 t26008)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23905 t26005)
(.stop 95 t23906 t26005))
(.stop 47 t23907 t26005))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23905 t26008)
(.right true 176250000000000000000000000
(.stop 63 t23906 t26010)
(.stop 63 t23906 t26009)))
(.stop 47 t23907 t26008)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23920 t26001)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23921 t26042)
(.left false 812500000000000000000000000
(.stop 95 t23922 t26042)
(.stop 95 t23925 t26042)))
(.left true 402519531250000000000000000
(.stop 95 t23921 t26043)
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23922 t26060)
(.stop 95 t23922 t26059))
(.right true 176250000000000000000000000
(.stop 127 t23925 t26060)
(.stop 127 t23925 t26059))))))
(.left true 309453125000000000000000000
(.stop 95 t23926 t26001)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23927 t26042)
(.left false 937500000000000000000000000
(.stop 127 t23934 t26042)
(.left true 463012695312500000000000000
(.stop 95 t23930 t26042)
(.stop 95 t23931 t26042))))
(.left true 402519531250000000000000000
(.stop 95 t23927 t26043)
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t26060)
(.stop 95 t23929 t26060))
(.right false 141562500000000000000000000
(.stop 95 t23934 t26061)
(.stop 95 t23934 t26062)))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t26060)
(.stop 95 t23931 t26060))
(.right false 141562500000000000000000000
(.stop 95 t23935 t26061)
(.stop 95 t23935 t26062))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23920 t26003)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23921 t26045)
(.stop 95 t23921 t26044))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23922 t26066)
(.stop 95 t23922 t26065))
(.right true 102812500000000000000000000
(.stop 95 t23925 t26066)
(.stop 127 t23925 t26065)))
(.left false 812500000000000000000000000
(.stop 255 t23922 t26044)
(.right false 235937500000000000000000000
(.stop 95 t23925 t26063)
(.stop 95 t23925 t26064))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23920 t26015)
(.stop 95 t23920 t26014))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23921 t26015)
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23922 t26070)
(.stop 95 t23922 t26069))
(.right true 102812500000000000000000000
(.stop 95 t23925 t26070)
(.stop 127 t23925 t26069))))
(.left true 402519531250000000000000000
(.stop 127 t23921 t26014)
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t23922 t26067)
(.stop 127 t23922 t26068))
(.right false 330312500000000000000000000
(.stop 127 t23925 t26067)
(.stop 127 t23925 t26068)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t26003)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23927 t26045)
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23934 t26066)
(.stop 127 t23934 t26065))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t26066)
(.stop 95 t23931 t26066))
(.left true 463012695312500000000000000
(.stop 95 t23930 t26065)
(.stop 95 t23931 t26065)))))
(.left true 402519531250000000000000000
(.stop 95 t23927 t26044)
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23934 t26063)
(.stop 127 t23934 t26064))
(.right false 235937500000000000000000000
(.stop 95 t23935 t26063)
(.stop 127 t23935 t26064))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t26015)
(.left true 402519531250000000000000000
(.stop 127 t23927 t26015)
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t23934 t26070)
(.stop 127 t23934 t26069))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t26070)
(.stop 95 t23931 t26070))
(.stop 127 t23935 t26069)))))
(.left true 309453125000000000000000000
(.stop 95 t23926 t26014)
(.left true 402519531250000000000000000
(.stop 127 t23927 t26014)
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23934 t26067)
(.stop 127 t23934 t26068))
(.right false 330312500000000000000000000
(.stop 127 t23935 t26067)
(.stop 127 t23935 t26068)))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26071 t26042)
(.left true 611918945312500000000000000
(.stop 95 t23938 t26042)
(.stop 95 t23941 t26042)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23936 t26043)
(.stop 95 t23937 t26043))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t23938 t26072)
(.stop 95 t23938 t26073))
(.right false 141562500000000000000000000
(.stop 95 t23941 t26072)
(.stop 95 t23941 t26073)))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t23942 t26042)
(.stop 95 t23942 t26043))
(.stop 63 t23943 t26001))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23944 t26042)
(.stop 63 t23945 t26042))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t23944 t26072)
(.stop 95 t23944 t26073))
(.stop 95 t23945 t26043)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23936 t26045)
(.stop 95 t23937 t26045))
(.left true 611918945312500000000000000
(.stop 95 t23936 t26044)
(.stop 95 t23937 t26044)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t23938 t26066)
(.stop 95 t23938 t26065))
(.right true 102812500000000000000000000
(.stop 95 t23941 t26066)
(.stop 95 t23941 t26065)))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t23938 t26063)
(.stop 95 t23938 t26064))
(.right false 235937500000000000000000000
(.stop 95 t23941 t26063)
(.stop 95 t23941 t26064)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26015)
(.stop 95 t23937 t26015))
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t23938 t26070)
(.stop 127 t23938 t26069))
(.right true 102812500000000000000000000
(.stop 95 t23941 t26070)
(.stop 127 t23941 t26069))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26014)
(.stop 95 t23937 t26014))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 95 t23938 t26067)
(.stop 127 t23938 t26068))
(.stop 191 t23941 t26014)))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t23942 t26003)
(.stop 63 t23943 t26003))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23944 t26066)
(.stop 95 t23944 t26065))
(.right false 235937500000000000000000000
(.stop 95 t23944 t26063)
(.stop 95 t23944 t26064)))
(.right true 176250000000000000000000000
(.stop 95 t23945 t26045)
(.stop 95 t23945 t26044))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t23942 t26015)
(.stop 95 t23942 t26014))
(.stop 95 t23943 t26004))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t23944 t26070)
(.stop 95 t23944 t26069))
(.stop 95 t23945 t26015))
(.left true 798051757812500000000000000
(.stop 127 t23944 t26014)
(.stop 95 t23945 t26014)))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t23964 t26074)
(.stop 95 t23964 t26075))
(.left false 906250000000000000000000000
(.stop 95 t23948 t26042)
(.right false 47187500000000000000000000
(.stop 95 t23949 t26074)
(.stop 95 t23949 t26075))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26074)
(.stop 95 t23967 t26074))
(.left false 968750000000000000000000000
(.stop 95 t23950 t26075)
(.stop 127 t23967 t26075)))
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26074)
(.stop 95 t23956 t26074))
(.left true 654962158203125000000000000
(.stop 95 t23955 t26075)
(.stop 127 t23956 t26075)))
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t23963 t26074)
(.left false 984375000000000000000000000
(.stop 95 t23959 t26074)
(.right false 23593750000000000000000000
(.stop 127 t23960 t26076)
(.stop 127 t23960 t26077))))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t26079)
(.stop 95 t23958 t26079))
(.stop 95 t23963 t26078))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23959 t26079)
(.left true 677356262207031250000000000
(.stop 127 t23961 t26079)
(.right false 70781250000000000000000000
(.stop 95 t23962 t26080)
(.stop 127 t23962 t26081))))
(.left false 984375000000000000000000000
(.stop 95 t23959 t26078)
(.stop 127 t23960 t26078))))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t23964 t26082)
(.left false 906250000000000000000000000
(.stop 95 t23946 t26083)
(.stop 95 t23947 t26083)))
(.right false 141562500000000000000000000
(.stop 95 t23964 t26061)
(.stop 95 t23964 t26062)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t26072)
(.left true 654962158203125000000000000
(.stop 95 t23965 t26072)
(.stop 95 t23966 t26072)))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t26083)
(.left true 654962158203125000000000000
(.stop 95 t23965 t26083)
(.stop 95 t23966 t26083)))
(.stop 191 t23991 t26062))))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26082)
(.stop 127 t23967 t26082))
(.left false 968750000000000000000000000
(.stop 127 t23950 t26083)
(.right true 102812500000000000000000000
(.stop 95 t23967 t26085)
(.stop 95 t23967 t26084))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26061)
(.stop 95 t23967 t26061))
(.stop 127 t23992 t26062)))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26082)
(.stop 127 t23956 t26082))
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.stop 95 t23955 t26085)
(.stop 95 t23955 t26084))
(.right true 102812500000000000000000000
(.stop 95 t23956 t26085)
(.stop 95 t23956 t26084))))
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.stop 127 t23963 t26087)
(.stop 95 t23963 t26086))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t26087)
(.left true 677356262207031250000000000
(.stop 95 t23961 t26087)
(.stop 127 t23962 t26087)))
(.left false 984375000000000000000000000
(.stop 95 t23959 t26086)
(.stop 127 t23960 t26086))))
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.stop 127 t23963 t26085)
(.stop 95 t23963 t26084))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23959 t26085)
(.left true 677356262207031250000000000
(.stop 127 t23961 t26085)
(.stop 159 t23962 t26085)))
(.stop 127 t23968 t26084)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23993 t26061)
(.left true 654962158203125000000000000
(.stop 95 t23963 t26061)
(.stop 127 t23968 t26061)))
(.left false 968750000000000000000000000
(.stop 127 t23993 t26062)
(.left true 654962158203125000000000000
(.stop 95 t23963 t26062)
(.stop 127 t23968 t26062))))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t26042)
(.left true 748028564453125000000000000
(.stop 95 t23972 t26042)
(.stop 95 t23973 t26042)))
(.left false 906250000000000000000000000
(.stop 95 t23974 t26042)
(.stop 95 t23975 t26042)))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t26072)
(.left true 748028564453125000000000000
(.stop 95 t23972 t26072)
(.stop 95 t23973 t26072)))
(.left false 906250000000000000000000000
(.stop 127 t23969 t26073)
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t23972 t26083)
(.stop 95 t23973 t26083))
(.stop 95 t23970 t26062))))
(.left false 906250000000000000000000000
(.stop 95 t23974 t26043)
(.right false 141562500000000000000000000
(.stop 95 t23975 t26072)
(.stop 95 t23975 t26073)))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right false 47187500000000000000000000
(.stop 95 t23976 t26074)
(.stop 127 t23976 t26075))
(.right false 47187500000000000000000000
(.stop 95 t23977 t26074)
(.stop 95 t23977 t26075)))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t26074)
(.left true 723889465332031250000000000
(.stop 127 t23980 t26074)
(.stop 127 t23981 t26074)))
(.left false 984375000000000000000000000
(.stop 95 t23982 t26074)
(.left true 772749328613281250000000000
(.stop 95 t26088 t26074)
(.stop 95 t26089 t26074))))
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23978 t26079)
(.stop 95 t23978 t26078))
(.right true 176250000000000000000000000
(.left true 723889465332031250000000000
(.right false 70781250000000000000000000
(.stop 95 t23980 t26080)
(.stop 127 t23980 t26081))
(.right false 70781250000000000000000000
(.stop 95 t23981 t26080)
(.stop 127 t23981 t26081)))
(.stop 127 t23979 t26078)))
(.left false 984375000000000000000000000
(.stop 95 t23982 t26075)
(.right true 176250000000000000000000000
(.left true 772749328613281250000000000
(.stop 95 t26088 t26079)
(.stop 95 t26089 t26079))
(.stop 95 t23983 t26078))))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t26042)
(.stop 95 t23990 t26042))
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.stop 95 t23985 t26074)
(.stop 95 t23985 t26075))
(.stop 95 t23986 t26042))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 176250000000000000000000000
(.stop 127 t23976 t26082)
(.stop 95 t23976 t26061))
(.right true 176250000000000000000000000
(.stop 95 t23977 t26082)
(.stop 95 t23977 t26061)))
(.left true 748028564453125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t26087)
(.left true 723889465332031250000000000
(.stop 127 t23980 t26087)
(.stop 127 t23981 t26087)))
(.left false 984375000000000000000000000
(.stop 95 t23978 t26086)
(.stop 127 t23979 t26086)))
(.stop 127 t23988 t26061))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t26087)
(.stop 127 t23983 t26087))
(.stop 127 t23987 t26086))
(.stop 95 t23987 t26061))))
(.left false 968750000000000000000000000
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.stop 95 t23976 t26085)
(.stop 95 t23976 t26084))
(.stop 127 t23977 t26083))
(.stop 127 t23997 t26062))
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23978 t26085)
(.left true 723889465332031250000000000
(.stop 127 t23980 t26085)
(.stop 127 t23981 t26085)))
(.stop 127 t23988 t26084))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t26085)
(.left true 772749328613281250000000000
(.stop 127 t26088 t26085)
(.stop 95 t26089 t26085)))
(.stop 95 t23987 t26084)))
(.left true 748028564453125000000000000
(.stop 95 t23988 t26062)
(.stop 95 t23987 t26062)))))
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t26072)
(.stop 95 t23990 t26072))
(.left true 850401611328125000000000000
(.stop 95 t23989 t26073)
(.stop 95 t23990 t26073)))
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.stop 95 t23985 t26082)
(.stop 95 t23985 t26061))
(.stop 95 t23986 t26072))
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23985 t26085)
(.stop 95 t23985 t26084))
(.stop 95 t23985 t26062))
(.stop 95 t23986 t26073))))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t26066)
(.stop 95 t23947 t26066))
(.right false 235937500000000000000000000
(.stop 95 t23964 t26090)
(.stop 95 t23964 t26091)))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t26066)
(.left true 654962158203125000000000000
(.stop 95 t23965 t26066)
(.stop 95 t23966 t26066)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t26090)
(.stop 95 t23949 t26090))
(.stop 127 t23991 t26091))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t23964 t26063)
(.stop 127 t23964 t26064))
(.right false 235937500000000000000000000
(.stop 127 t23991 t26063)
(.stop 127 t23991 t26064))))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t23953 t26066)
(.stop 95 t23954 t26066))
(.left true 571202392578125000000000000
(.stop 95 t23951 t26066)
(.stop 127 t23952 t26066)))
(.right false 235937500000000000000000000
(.stop 127 t23992 t26090)
(.stop 127 t23992 t26091)))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.stop 95 t23955 t26092)
(.stop 95 t23955 t26093))
(.right false 235937500000000000000000000
(.stop 127 t23956 t26092)
(.stop 127 t23956 t26093)))
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t23963 t26095)
(.stop 95 t23963 t26094))
(.right true 55078125000000000000000000
(.stop 127 t23963 t26097)
(.stop 95 t23963 t26096)))
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t26095)
(.stop 127 t23960 t26095))
(.stop 127 t23968 t26094))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t26097)
(.left true 677356262207031250000000000
(.stop 95 t23961 t26097)
(.stop 127 t23962 t26097)))
(.stop 95 t23968 t26096)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23993 t26090)
(.left true 654962158203125000000000000
(.stop 95 t23963 t26090)
(.stop 127 t23968 t26090)))
(.left false 968750000000000000000000000
(.stop 127 t23993 t26091)
(.left true 654962158203125000000000000
(.stop 95 t23963 t26091)
(.stop 127 t23968 t26091))))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t23992 t26063)
(.stop 127 t23992 t26064))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23993 t26063)
(.stop 127 t23994 t26063))
(.left false 968750000000000000000000000
(.stop 127 t23993 t26064)
(.stop 127 t23994 t26064))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 906250000000000000000000000
(.stop 95 t23946 t26070)
(.stop 127 t23947 t26070))
(.left false 906250000000000000000000000
(.stop 95 t23948 t26070)
(.left true 654962158203125000000000000
(.stop 127 t23965 t26070)
(.stop 127 t23966 t26070))))
(.left true 611918945312500000000000000
(.stop 159 t23964 t26069)
(.left false 906250000000000000000000000
(.stop 127 t23948 t26069)
(.stop 127 t23949 t26069))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t23950 t26101)
(.stop 95 t23950 t26100))
(.right true 55078125000000000000000000
(.stop 127 t23967 t26101)
(.stop 95 t23967 t26100)))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23955 t26101)
(.stop 95 t23955 t26100))
(.right true 55078125000000000000000000
(.stop 127 t23956 t26101)
(.stop 95 t23956 t26100)))
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t26101)
(.stop 127 t23958 t26101))
(.stop 127 t23963 t26100))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23959 t26101)
(.right false 330312500000000000000000000
(.left true 677356262207031250000000000
(.stop 95 t23961 t26102)
(.stop 127 t23962 t26102))
(.left true 677356262207031250000000000
(.stop 127 t23961 t26103)
(.stop 127 t23962 t26103))))
(.stop 127 t23968 t26100)))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23992 t26098)
(.stop 127 t23992 t26099))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23993 t26098)
(.stop 127 t23993 t26099))
(.right false 330312500000000000000000000
(.stop 127 t23994 t26098)
(.stop 127 t23994 t26099))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23964 t26067)
(.stop 127 t23964 t26068))
(.right false 330312500000000000000000000
(.stop 127 t23991 t26067)
(.stop 127 t23991 t26068)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23992 t26067)
(.stop 127 t23992 t26068))
(.right false 330312500000000000000000000
(.stop 191 t24017 t26067)
(.stop 159 t24017 t26068))))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t26066)
(.left true 748028564453125000000000000
(.stop 95 t23972 t26066)
(.stop 95 t23973 t26066)))
(.left false 906250000000000000000000000
(.stop 95 t23969 t26065)
(.right false 235937500000000000000000000
(.stop 95 t23970 t26090)
(.stop 95 t23970 t26091))))
(.right false 235937500000000000000000000
(.stop 159 t24001 t26063)
(.stop 127 t24001 t26064)))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23974 t26045)
(.right true 102812500000000000000000000
(.stop 95 t23975 t26066)
(.stop 95 t23975 t26065)))
(.right false 235937500000000000000000000
(.stop 95 t23971 t26063)
(.stop 95 t23971 t26064))))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.stop 127 t23976 t26092)
(.stop 127 t23976 t26093))
(.right false 235937500000000000000000000
(.stop 95 t23977 t26092)
(.stop 95 t23977 t26093)))
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23978 t26092)
(.right true 55078125000000000000000000
(.stop 159 t23979 t26095)
(.stop 95 t23979 t26094)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t26097)
(.left true 723889465332031250000000000
(.stop 127 t23980 t26097)
(.stop 127 t23981 t26097)))
(.stop 95 t23988 t26096)))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t26092)
(.right true 55078125000000000000000000
(.stop 127 t23983 t26095)
(.stop 95 t23983 t26094)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t26097)
(.stop 127 t23983 t26097))
(.stop 95 t23987 t26096)))))
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t23997 t26090)
(.stop 127 t23997 t26091))
(.right false 235937500000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23988 t26090)
(.stop 95 t23987 t26090))
(.left true 748028564453125000000000000
(.stop 127 t23988 t26091)
(.stop 95 t23987 t26091)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t26063)
(.stop 127 t23998 t26063))
(.left false 968750000000000000000000000
(.stop 127 t23997 t26064)
(.stop 127 t23998 t26064))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t26066)
(.stop 95 t23990 t26066))
(.stop 127 t23984 t26065))
(.right true 102812500000000000000000000
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.stop 95 t23985 t26092)
(.stop 95 t23985 t26093))
(.stop 95 t23986 t26066))
(.left true 850401611328125000000000000
(.stop 127 t23985 t26065)
(.stop 95 t23986 t26065))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23984 t26063)
(.stop 95 t23999 t26063))
(.stop 127 t24000 t26064)))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t26070)
(.left true 748028564453125000000000000
(.stop 95 t23972 t26070)
(.stop 95 t23973 t26070)))
(.left false 906250000000000000000000000
(.stop 95 t23969 t26069)
(.stop 127 t23970 t26069)))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23974 t26070)
(.stop 95 t23975 t26070))
(.stop 127 t23971 t26069)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24001 t26067)
(.stop 127 t24001 t26068))
(.stop 127 t23971 t26014)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23976 t26101)
(.stop 95 t23976 t26100))
(.right true 55078125000000000000000000
(.stop 95 t23977 t26101)
(.stop 95 t23977 t26100)))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23978 t26101)
(.left true 723889465332031250000000000
(.right false 330312500000000000000000000
(.stop 127 t23980 t26102)
(.stop 127 t23980 t26103))
(.right false 330312500000000000000000000
(.stop 127 t23981 t26102)
(.stop 127 t23981 t26103))))
(.stop 127 t23988 t26100))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t26101)
(.left true 772749328613281250000000000
(.stop 127 t26088 t26101)
(.stop 95 t26089 t26101)))
(.stop 127 t23987 t26100))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23976 t26069)
(.stop 127 t23977 t26069))
(.left true 748028564453125000000000000
(.stop 191 t23988 t26069)
(.stop 127 t23987 t26069))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t26070)
(.stop 95 t23990 t26070))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23985 t26101)
(.stop 95 t23985 t26100))
(.stop 95 t23986 t26070)))
(.left false 968750000000000000000000000
(.stop 95 t23984 t26069)
(.stop 127 t23999 t26069))))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t26067)
(.stop 127 t23998 t26067))
(.stop 159 t24018 t26068))
(.left false 968750000000000000000000000
(.stop 127 t23984 t26014)
(.stop 127 t23999 t26014)))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t24002 t26001)
(.left true 1021411132812500000000000000
(.stop 63 t24003 t26001)
(.stop 47 t24004 t26001)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24002 t26003)
(.stop 63 t24002 t26004))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24003 t26003)
(.stop 47 t24004 t26003))
(.left true 1021411132812500000000000000
(.stop 63 t24003 t26004)
(.stop 47 t24004 t26004)))))
(.right false 188750000000000000000000000
(.stop 47 t24006 t26001)
(.stop 63 t24006 t26002)))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t24007 t26042)
(.stop 63 t24007 t26043))
(.stop 63 t24008 t26001))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 95 t24009 t26042)
(.left false 968750000000000000000000000
(.stop 95 t24011 t26043)
(.stop 95 t24012 t26043)))
(.stop 63 t24010 t26001)))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24007 t26003)
(.stop 63 t24008 t26003))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t24007 t26015)
(.stop 63 t24007 t26014))
(.stop 63 t24008 t26004)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24011 t26045)
(.stop 95 t24012 t26045))
(.stop 95 t24009 t26044))
(.stop 63 t24010 t26003))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24011 t26015)
(.stop 127 t24012 t26015))
(.stop 95 t24009 t26014))
(.stop 95 t24010 t26004)))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t24013 t26001)
(.stop 63 t24014 t26001))
(.left false 937500000000000000000000000
(.stop 47 t24013 t26002)
(.left true 1281997070312500000000000000
(.stop 47 t24021 t26002)
(.stop 47 t24022 t26002))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23920 t26037)
(.stop 95 t23920 t26036))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23921 t26037)
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23922 t26106)
(.stop 95 t23922 t26107))
(.right false 471875000000000000000000000
(.stop 95 t23925 t26106)
(.stop 95 t23925 t26107))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23921 t26046)
(.stop 95 t23921 t26047))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t23922 t26046)
(.stop 127 t23925 t26046))
(.left false 812500000000000000000000000
(.stop 127 t23922 t26047)
(.stop 127 t23925 t26047))))))
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23926 t26037)
(.stop 95 t23926 t26036))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23927 t26037)
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t23934 t26106)
(.left true 463012695312500000000000000
(.stop 95 t23928 t26107)
(.stop 95 t23929 t26107)))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t26106)
(.stop 95 t23931 t26106))
(.left true 463012695312500000000000000
(.stop 95 t23930 t26107)
(.stop 95 t23931 t26107)))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23927 t26046)
(.left false 937500000000000000000000000
(.stop 127 t23934 t26046)
(.stop 127 t23935 t26046)))
(.left true 402519531250000000000000000
(.stop 95 t23927 t26047)
(.left false 937500000000000000000000000
(.stop 127 t23934 t26047)
(.stop 127 t23935 t26047)))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23920 t26011)
(.stop 95 t23920 t26012))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t23921 t26011)
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24015 t26011)
(.stop 127 t24016 t26011))
(.right true 220312500000000000000000000
(.stop 127 t23925 t26105)
(.stop 159 t23925 t26104))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23921 t26049)
(.stop 127 t23921 t26048))
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23922 t26049)
(.stop 159 t23922 t26048))
(.right true 220312500000000000000000000
(.stop 159 t23925 t26049)
(.stop 159 t23925 t26048))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t26011)
(.left true 402519531250000000000000000
(.stop 127 t23927 t26011)
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t23934 t26105)
(.stop 159 t23934 t26104))
(.right true 220312500000000000000000000
(.stop 127 t23935 t26105)
(.stop 127 t23935 t26104)))))
(.left true 309453125000000000000000000
(.stop 95 t23926 t26012)
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23927 t26049)
(.stop 127 t23927 t26048))
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t23934 t26049)
(.stop 127 t23935 t26049))
(.left false 937500000000000000000000000
(.stop 127 t23934 t26048)
(.stop 127 t23935 t26048))))))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t23920 t26021)
(.stop 95 t23920 t26020))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23921 t26021)
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23922 t26108)
(.stop 95 t23922 t26109))
(.right false 660625000000000000000000000
(.stop 127 t23925 t26108)
(.stop 127 t23925 t26109))))
(.left true 402519531250000000000000000
(.stop 127 t23921 t26020)
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23922 t26054)
(.stop 127 t23922 t26055))
(.right false 660625000000000000000000000
(.stop 127 t23925 t26054)
(.stop 127 t23925 t26055))))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t26021)
(.left true 402519531250000000000000000
(.stop 95 t23927 t26021)
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t26108)
(.stop 95 t23929 t26108))
(.left true 463012695312500000000000000
(.stop 95 t23928 t26109)
(.stop 95 t23929 t26109)))
(.right true 55078125000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23930 t26111)
(.stop 95 t23931 t26111))
(.stop 127 t23935 t26110)))))
(.left true 309453125000000000000000000
(.stop 95 t23926 t26020)
(.left true 402519531250000000000000000
(.stop 127 t23927 t26020)
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23934 t26054)
(.stop 127 t23934 t26055))
(.right false 660625000000000000000000000
(.stop 127 t23935 t26054)
(.stop 127 t23935 t26055)))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23920 t26019)
(.stop 127 t23920 t26018))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23921 t26052)
(.stop 127 t23921 t26053))
(.right false 660625000000000000000000000
(.stop 127 t23921 t26050)
(.stop 127 t23921 t26051)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t23922 t26052)
(.stop 159 t23925 t26052))
(.left false 812500000000000000000000000
(.stop 159 t23922 t26053)
(.stop 159 t23925 t26053)))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t23922 t26050)
(.stop 159 t23925 t26050))
(.left false 812500000000000000000000000
(.stop 159 t23922 t26051)
(.stop 159 t23925 t26051))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t23926 t26019)
(.stop 127 t23926 t26018))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 191 t23927 t26019)
(.right false 660625000000000000000000000
(.stop 127 t23927 t26050)
(.stop 127 t23927 t26051)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t23934 t26052)
(.stop 127 t23935 t26052))
(.left false 937500000000000000000000000
(.stop 159 t23934 t26053)
(.stop 127 t23935 t26053)))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t23934 t26050)
(.stop 127 t23935 t26050))
(.left false 937500000000000000000000000
(.stop 127 t23934 t26051)
(.stop 127 t23935 t26051)))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26037)
(.stop 95 t23937 t26037))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23938 t26106)
(.stop 95 t23938 t26107))
(.right false 471875000000000000000000000
(.stop 95 t23941 t26106)
(.stop 95 t23941 t26107))))
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t26071 t26046)
(.stop 159 t26071 t26047))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23938 t26046)
(.stop 127 t23941 t26046))
(.left true 611918945312500000000000000
(.stop 127 t23938 t26047)
(.stop 127 t23941 t26047)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26011)
(.stop 127 t23937 t26011))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23938 t26105)
(.stop 127 t23938 t26104))
(.stop 191 t23941 t26011)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23936 t26012)
(.stop 127 t23937 t26012))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23938 t26049)
(.stop 127 t23938 t26048))
(.right true 220312500000000000000000000
(.stop 127 t23941 t26049)
(.stop 127 t23941 t26048))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23942 t26057)
(.stop 127 t23942 t26058))
(.right false 471875000000000000000000000
(.stop 95 t23943 t26057)
(.stop 95 t23943 t26058)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23944 t26106)
(.stop 95 t23944 t26107))
(.stop 95 t23945 t26037))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t23944 t26046)
(.stop 95 t23944 t26047))
(.right false 471875000000000000000000000
(.stop 95 t23945 t26046)
(.stop 95 t23945 t26047)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t26011)
(.stop 95 t23943 t26011))
(.left true 798051757812500000000000000
(.stop 127 t23944 t26011)
(.stop 95 t23945 t26011)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t26012)
(.stop 95 t23943 t26012))
(.left true 798051757812500000000000000
(.stop 127 t23944 t26012)
(.stop 95 t23945 t26012))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t23964 t26113)
(.stop 95 t23964 t26112))
(.right true 55078125000000000000000000
(.stop 95 t23964 t26115)
(.stop 95 t23964 t26114)))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t23948 t26106)
(.right true 55078125000000000000000000
(.stop 95 t23949 t26113)
(.stop 95 t23949 t26112)))
(.left false 906250000000000000000000000
(.stop 127 t23948 t26107)
(.right true 55078125000000000000000000
(.stop 95 t23949 t26115)
(.stop 95 t23949 t26114)))))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26113)
(.stop 127 t23967 t26113))
(.stop 127 t23992 t26112))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26115)
(.stop 127 t23967 t26115))
(.stop 127 t23992 t26114)))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26113)
(.stop 127 t23956 t26113))
(.stop 127 t23993 t26112))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 95 t23957 t26113)
(.stop 127 t23958 t26113))
(.left false 984375000000000000000000000
(.stop 127 t23959 t26113)
(.right true 28457031250000000000000000
(.left true 677356262207031250000000000
(.stop 95 t23961 t26117)
(.stop 127 t23962 t26117))
(.stop 95 t23960 t26116))))
(.left true 654962158203125000000000000
(.stop 95 t23963 t26112)
(.stop 127 t23968 t26112))))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26115)
(.stop 127 t23956 t26115))
(.stop 95 t23993 t26114))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t23963 t26119)
(.stop 95 t23963 t26118))
(.left false 984375000000000000000000000
(.stop 127 t23959 t26115)
(.right true 28457031250000000000000000
(.left true 677356262207031250000000000
(.stop 95 t23961 t26119)
(.stop 127 t23962 t26119))
(.stop 95 t23960 t26118))))
(.stop 127 t23994 t26114))))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t26046)
(.left false 906250000000000000000000000
(.stop 127 t23948 t26046)
(.stop 127 t23949 t26046)))
(.left true 611918945312500000000000000
(.stop 127 t23964 t26047)
(.stop 159 t23991 t26047)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t23992 t26046)
(.left false 968750000000000000000000000
(.stop 159 t23993 t26046)
(.left true 654962158203125000000000000
(.stop 127 t23963 t26046)
(.stop 127 t23968 t26046))))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26047)
(.left false 968750000000000000000000000
(.stop 127 t23993 t26047)
(.stop 127 t23994 t26047))))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23964 t26105)
(.stop 127 t23964 t26104))
(.right true 220312500000000000000000000
(.stop 159 t23991 t26105)
(.stop 127 t23991 t26104)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23992 t26105)
(.stop 127 t23992 t26104))
(.right true 220312500000000000000000000
(.stop 159 t24017 t26105)
(.stop 159 t24017 t26104))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23964 t26049)
(.stop 127 t23964 t26048))
(.right true 220312500000000000000000000
(.stop 127 t23991 t26049)
(.stop 127 t23991 t26048)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23992 t26049)
(.stop 127 t23992 t26048))
(.right true 220312500000000000000000000
(.stop 159 t24017 t26049)
(.stop 127 t24017 t26048))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t26106)
(.left true 748028564453125000000000000
(.stop 127 t23972 t26106)
(.stop 95 t23973 t26106)))
(.left false 906250000000000000000000000
(.stop 127 t23969 t26107)
(.left true 748028564453125000000000000
(.stop 127 t23972 t26107)
(.stop 95 t23973 t26107))))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23974 t26106)
(.stop 95 t23975 t26106))
(.left false 906250000000000000000000000
(.stop 95 t23974 t26107)
(.stop 95 t23975 t26107))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t26046)
(.stop 127 t23970 t26046))
(.stop 95 t23971 t26046))
(.left true 798051757812500000000000000
(.stop 159 t24001 t26047)
(.stop 95 t23971 t26047))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 127 t23976 t26113)
(.stop 95 t23976 t26112))
(.right true 55078125000000000000000000
(.stop 95 t23977 t26113)
(.stop 95 t23977 t26112)))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t23978 t26113)
(.left true 723889465332031250000000000
(.right true 28457031250000000000000000
(.stop 127 t23980 t26117)
(.stop 95 t23980 t26116))
(.right true 28457031250000000000000000
(.stop 95 t23981 t26117)
(.stop 95 t23981 t26116))))
(.stop 95 t23988 t26112))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t26113)
(.left true 772749328613281250000000000
(.stop 127 t26088 t26113)
(.stop 95 t26089 t26113)))
(.stop 95 t23987 t26112))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 127 t23976 t26115)
(.stop 95 t23976 t26114))
(.right true 55078125000000000000000000
(.stop 95 t23977 t26115)
(.stop 95 t23977 t26114)))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.stop 127 t23978 t26115)
(.right true 28457031250000000000000000
(.left true 723889465332031250000000000
(.stop 127 t23980 t26119)
(.stop 127 t23981 t26119))
(.stop 95 t23979 t26118)))
(.left false 984375000000000000000000000
(.stop 95 t23982 t26115)
(.left true 772749328613281250000000000
(.stop 127 t26088 t26115)
(.stop 95 t26089 t26115))))
(.stop 127 t23998 t26114))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t26106)
(.stop 95 t23990 t26106))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23985 t26113)
(.stop 95 t23985 t26112))
(.stop 95 t23986 t26106)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t26107)
(.stop 95 t23990 t26107))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23985 t26115)
(.stop 95 t23985 t26114))
(.stop 95 t23986 t26107)))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t26046)
(.left true 748028564453125000000000000
(.stop 127 t23988 t26046)
(.stop 127 t23987 t26046)))
(.left false 968750000000000000000000000
(.stop 95 t23984 t26046)
(.stop 127 t23999 t26046)))
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t26047)
(.stop 127 t23998 t26047))
(.stop 159 t24000 t26047)))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24001 t26105)
(.stop 127 t24001 t26104))
(.stop 127 t23971 t26011))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24018 t26105)
(.stop 127 t24018 t26104))
(.left false 968750000000000000000000000
(.stop 127 t23984 t26011)
(.stop 127 t23999 t26011))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24001 t26049)
(.stop 127 t24001 t26048))
(.stop 127 t23971 t26012))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24018 t26049)
(.stop 127 t24018 t26048))
(.stop 159 t24000 t26012)))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23936 t26021)
(.stop 95 t23937 t26021))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 127 t23938 t26108)
(.stop 127 t23938 t26109))
(.right false 660625000000000000000000000
(.stop 127 t23941 t26108)
(.stop 127 t23941 t26109))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t26071 t26054)
(.stop 159 t26071 t26055))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23938 t26054)
(.stop 127 t23941 t26054))
(.left true 611918945312500000000000000
(.stop 127 t23938 t26055)
(.stop 127 t23941 t26055)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23936 t26052)
(.stop 127 t23936 t26050))
(.stop 127 t23937 t26016))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23936 t26053)
(.stop 127 t23936 t26051))
(.stop 159 t23937 t26017)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23938 t26052)
(.stop 127 t23938 t26050))
(.right true 220312500000000000000000000
(.stop 127 t23941 t26052)
(.stop 127 t23941 t26050)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23938 t26053)
(.stop 127 t23938 t26051))
(.right true 220312500000000000000000000
(.stop 127 t23941 t26053)
(.stop 127 t23941 t26051))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t26021)
(.stop 95 t23943 t26021))
(.left true 798051757812500000000000000
(.stop 159 t23942 t26020)
(.stop 95 t23943 t26020)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t23944 t26108)
(.stop 127 t23944 t26109))
(.stop 95 t23945 t26021))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t23944 t26054)
(.stop 95 t23944 t26055))
(.stop 127 t23945 t26020))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t23942 t26016)
(.stop 127 t23942 t26017))
(.stop 127 t23943 t26009))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 159 t23944 t26016)
(.stop 159 t23944 t26017))
(.right false 660625000000000000000000000
(.stop 95 t23945 t26016)
(.stop 95 t23945 t26017))))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t23964 t26121)
(.stop 95 t23964 t26120))
(.right true 55078125000000000000000000
(.stop 127 t23964 t26123)
(.stop 95 t23964 t26122)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t26121)
(.stop 95 t23949 t26121))
(.stop 127 t23991 t26120))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t26123)
(.stop 127 t23949 t26123))
(.stop 95 t23991 t26122))))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26121)
(.stop 127 t23967 t26121))
(.stop 95 t23992 t26120))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26123)
(.stop 127 t23967 t26123))
(.stop 95 t23992 t26122)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26121)
(.stop 127 t23956 t26121))
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t23963 t26125)
(.stop 95 t23963 t26124))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t26125)
(.left true 677356262207031250000000000
(.stop 95 t23961 t26125)
(.stop 127 t23962 t26125)))
(.stop 95 t23968 t26124))))
(.left false 968750000000000000000000000
(.stop 95 t23993 t26120)
(.stop 127 t23994 t26120)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26123)
(.stop 127 t23956 t26123))
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t23963 t26127)
(.stop 95 t23963 t26126))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t26127)
(.left true 677356262207031250000000000
(.stop 95 t23961 t26127)
(.stop 127 t23962 t26127)))
(.stop 95 t23968 t26126))))
(.left false 968750000000000000000000000
(.stop 95 t23993 t26122)
(.stop 95 t23994 t26122))))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t26054)
(.stop 127 t23991 t26054))
(.left true 611918945312500000000000000
(.stop 127 t23964 t26055)
(.stop 127 t23991 t26055)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23992 t26054)
(.stop 191 t24017 t26054))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26055)
(.stop 127 t24017 t26055)))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t23969 t26108)
(.right true 55078125000000000000000000
(.stop 127 t23970 t26121)
(.stop 95 t23970 t26120)))
(.left false 906250000000000000000000000
(.stop 159 t23969 t26109)
(.right true 55078125000000000000000000
(.stop 127 t23970 t26123)
(.stop 95 t23970 t26122))))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23974 t26108)
(.stop 95 t23975 t26108))
(.left false 906250000000000000000000000
(.stop 95 t23974 t26109)
(.stop 95 t23975 t26109))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t24001 t26054)
(.stop 127 t24001 t26055))
(.right false 660625000000000000000000000
(.stop 95 t23971 t26054)
(.stop 95 t23971 t26055))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23976 t26121)
(.stop 95 t23977 t26121))
(.stop 95 t23997 t26120))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.left false 984375000000000000000000000
(.right true 28457031250000000000000000
(.stop 95 t23978 t26125)
(.stop 95 t23978 t26124))
(.right true 28457031250000000000000000
(.left true 723889465332031250000000000
(.stop 127 t23980 t26125)
(.stop 127 t23981 t26125))
(.stop 95 t23979 t26124)))
(.left false 984375000000000000000000000
(.stop 127 t23982 t26121)
(.right true 28457031250000000000000000
(.stop 127 t23983 t26125)
(.stop 95 t23983 t26124))))
(.stop 127 t23998 t26120)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t23976 t26123)
(.stop 95 t23977 t26123))
(.stop 95 t23997 t26122))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t26127)
(.left true 723889465332031250000000000
(.stop 127 t23980 t26127)
(.stop 127 t23981 t26127)))
(.stop 95 t23988 t26126))
(.left false 984375000000000000000000000
(.stop 127 t23982 t26123)
(.right true 28457031250000000000000000
(.stop 127 t23983 t26127)
(.stop 95 t23983 t26126))))
(.stop 95 t23998 t26122))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t23989 t26108)
(.stop 95 t23990 t26108))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23985 t26121)
(.stop 95 t23985 t26120))
(.stop 95 t23986 t26108)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t23989 t26109)
(.stop 95 t23990 t26109))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t23985 t26123)
(.stop 95 t23985 t26122))
(.stop 95 t23986 t26109)))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t23997 t26054)
(.stop 127 t23998 t26054))
(.stop 127 t24018 t26055))
(.right false 660625000000000000000000000
(.stop 127 t24000 t26054)
(.stop 127 t24000 t26055))))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t23964 t26052)
(.stop 127 t23964 t26050))
(.right true 220312500000000000000000000
(.stop 127 t23991 t26052)
(.stop 127 t23991 t26050)))
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23992 t26052)
(.stop 127 t24017 t26052))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26050)
(.stop 127 t24017 t26050))))
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t26053)
(.stop 127 t23991 t26053))
(.left true 611918945312500000000000000
(.stop 127 t23964 t26051)
(.stop 127 t23991 t26051)))
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23992 t26053)
(.stop 127 t24017 t26053))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26051)
(.stop 127 t24017 t26051)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24001 t26052)
(.stop 127 t24001 t26050))
(.right true 220312500000000000000000000
(.stop 127 t24001 t26053)
(.stop 127 t24001 t26051)))
(.right false 660625000000000000000000000
(.stop 127 t23971 t26016)
(.stop 127 t23971 t26017)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24018 t26052)
(.stop 127 t24018 t26050))
(.right true 220312500000000000000000000
(.stop 127 t24018 t26053)
(.stop 127 t24018 t26051)))
(.right false 660625000000000000000000000
(.stop 127 t24000 t26016)
(.stop 127 t24000 t26017))))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24002 t26007)
(.stop 95 t24002 t26006))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24003 t26007)
(.stop 63 t24004 t26007))
(.left true 1021411132812500000000000000
(.stop 95 t24003 t26006)
(.stop 47 t24004 t26006))))
(.left false 812500000000000000000000000
(.stop 47 t24019 t26005)
(.stop 47 t24020 t26005)))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.stop 159 t24002 t26010)
(.stop 95 t24002 t26009))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t24003 t26010)
(.stop 63 t24004 t26010))
(.left true 1021411132812500000000000000
(.stop 95 t24003 t26009)
(.stop 63 t24004 t26009))))
(.left false 812500000000000000000000000
(.stop 47 t24019 t26008)
(.stop 63 t24020 t26008))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24007 t26057)
(.stop 127 t24007 t26058))
(.stop 63 t24008 t26007))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24007 t26011)
(.stop 47 t24008 t26011))
(.stop 127 t24051 t26012)))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24009 t26106)
(.stop 95 t24009 t26046))
(.right true 102812500000000000000000000
(.stop 127 t24009 t26107)
(.stop 95 t24009 t26047)))
(.right false 471875000000000000000000000
(.stop 95 t24010 t26057)
(.stop 95 t24010 t26058)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24009 t26011)
(.stop 63 t24010 t26011))
(.left true 1021411132812500000000000000
(.stop 95 t24009 t26012)
(.stop 63 t24010 t26012)))))
(.left false 937500000000000000000000000
(.stop 63 t24013 t26005)
(.left true 1281997070312500000000000000
(.stop 63 t24021 t26005)
(.stop 47 t24022 t26005))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24007 t26021)
(.stop 95 t24007 t26020))
(.stop 95 t24008 t26010))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24011 t26021)
(.right false 660625000000000000000000000
(.stop 95 t24012 t26108)
(.stop 95 t24012 t26109)))
(.stop 127 t24009 t26020))
(.right true 102812500000000000000000000
(.stop 63 t24010 t26021)
(.stop 63 t24010 t26020))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t24007 t26009)
(.stop 63 t24008 t26009))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24009 t26016)
(.stop 95 t24009 t26017))
(.stop 63 t24010 t26009))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t26128 t26008)
(.stop 47 t26129 t26008))
(.left true 1281997070312500000000000000
(.stop 95 t24021 t26008)
(.stop 47 t24022 t26008))))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24023 t26033)
(.stop 47 t24023 t26040))
(.right false 377500000000000000000000000
(.stop 47 t24024 t26033)
(.left true 1742675781250000000000000000
(.stop 31 t24025 t26040)
(.stop 23 t24026 t26040))))
(.left false 625000000000000000000000000
(.stop 23 t24027 t26041)
(.right false 377500000000000000000000000
(.stop 23 t24028 t26033)
(.stop 23 t24028 t26040))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t24029 t26041)
(.stop 23 t24030 t26041))
(.left false 625000000000000000000000000
(.stop 15 t24031 t26041)
(.stop 15 t24032 t26041))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t24033 t26033)
(.stop 23 t24034 t26033))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t24033 t26005)
(.stop 31 t24033 t26008))
(.stop 31 t24034 t26040)))
(.right false 377500000000000000000000000
(.stop 23 t24035 t26033)
(.stop 31 t24035 t26040)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 31 t24053 t26033)
(.stop 47 t24054 t26033))
(.stop 31 t24037 t26033))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24036 t26005)
(.stop 63 t24036 t26008))
(.stop 31 t24037 t26040)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t24038 t26033)
(.stop 23 t24039 t26033))
(.left true 2487207031250000000000000000
(.stop 23 t24038 t26040)
(.stop 23 t24039 t26040)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t24040 t26041)
(.stop 23 t24041 t26041))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t24042 t26041)
(.stop 15 t24043 t26041))
(.left true 4422988281250000000000000000
(.stop 15 t24044 t26041)
(.stop 15 t24045 t26041))))))))

theorem tree01_ok : Route.test 92 359 61496199333558 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t23786 t26022)
(.stop 95 t23787 t26022))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23788 t26130)
(.stop 63 t23789 t26130))
(.left true 309453125000000000000000000
(.stop 95 t23790 t26130)
(.right false 283125000000000000000000000
(.stop 63 t24046 t26023)
(.stop 63 t24046 t26024)))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23793 t26022)
(.stop 47 t23793 t26130))
(.right false 188750000000000000000000000
(.stop 47 t23794 t26022)
(.stop 63 t23794 t26130)))
(.left false 125000000000000000000000000
(.stop 47 t23797 t26131)
(.stop 47 t23798 t26131))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23788 t26025)
(.right false 471875000000000000000000000
(.stop 63 t23789 t26026)
(.stop 63 t23789 t26027)))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23790 t26026)
(.stop 95 t23790 t26027))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t23791 t26026)
(.stop 63 t23791 t26027))
(.stop 95 t23792 t26025))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23788 t26028)
(.left true 402519531250000000000000000
(.stop 95 t23799 t26028)
(.stop 63 t23800 t26028)))
(.left true 309453125000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t23803 t26028)
(.stop 95 t23804 t26028))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t23801 t26028)
(.stop 95 t23802 t26028))
(.left false 187500000000000000000000000
(.stop 63 t23805 t26028)
(.stop 63 t23806 t26028))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t23793 t26025)
(.left true 700332031250000000000000000
(.stop 63 t23795 t26025)
(.stop 47 t23796 t26025)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23807 t26028)
(.stop 47 t23808 t26028))
(.left true 700332031250000000000000000
(.stop 95 t23795 t26028)
(.stop 47 t23796 t26028))))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t23797 t26025)
(.stop 47 t23798 t26025))
(.left false 125000000000000000000000000
(.stop 47 t23797 t26028)
(.stop 47 t23798 t26028))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23811 t26022)
(.stop 63 t23812 t26022))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23811 t26023)
(.stop 95 t23811 t26024))
(.right false 283125000000000000000000000
(.stop 95 t23812 t26023)
(.left true 402519531250000000000000000
(.stop 63 t23813 t26024)
(.stop 63 t23814 t26024)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23815 t26022)
(.left true 402519531250000000000000000
(.stop 63 t23816 t26022)
(.stop 63 t23817 t26022)))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23815 t26023)
(.left true 402519531250000000000000000
(.stop 63 t23816 t26023)
(.stop 63 t23817 t26023)))
(.left true 309453125000000000000000000
(.stop 95 t23815 t26024)
(.left true 402519531250000000000000000
(.stop 95 t23816 t26024)
(.stop 95 t23817 t26024))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23834 t26022)
(.stop 47 t23835 t26022))
(.left true 700332031250000000000000000
(.stop 63 t23834 t26130)
(.stop 47 t23835 t26130)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23838 t26022)
(.stop 47 t23839 t26022))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t23838 t26023)
(.stop 95 t23838 t26024))
(.stop 63 t23839 t26130))))
(.left false 375000000000000000000000000
(.stop 47 t23844 t26131)
(.left true 1147050781250000000000000000
(.stop 47 t23845 t26131)
(.stop 31 t23846 t26131)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23811 t26026)
(.stop 95 t23811 t26027))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23813 t26026)
(.stop 95 t23813 t26027))
(.right false 471875000000000000000000000
(.stop 63 t23814 t26026)
(.stop 95 t23814 t26027))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23815 t26026)
(.stop 127 t23815 t26027))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23816 t26026)
(.left false 437500000000000000000000000
(.stop 63 t23818 t26026)
(.stop 95 t23819 t26026)))
(.left true 402519531250000000000000000
(.stop 127 t23816 t26027)
(.left false 437500000000000000000000000
(.stop 95 t23818 t26027)
(.stop 95 t23819 t26027))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t23824 t26028)
(.stop 127 t23825 t26028))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23820 t26028)
(.stop 95 t23822 t26028))
(.left true 402519531250000000000000000
(.stop 127 t23821 t26028)
(.right false 660625000000000000000000000
(.stop 63 t23823 t26029)
(.stop 95 t23823 t26030)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23815 t26029)
(.stop 159 t23815 t26030))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23826 t26029)
(.stop 95 t23826 t26030))
(.right false 660625000000000000000000000
(.stop 95 t23827 t26029)
(.stop 95 t23827 t26030)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23818 t26029)
(.stop 95 t23818 t26030))
(.right false 660625000000000000000000000
(.stop 95 t23819 t26029)
(.stop 127 t23819 t26030)))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t23836 t26025)
(.stop 63 t23837 t26025))
(.stop 47 t23835 t26025))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t23836 t26028)
(.stop 127 t23837 t26028))
(.stop 63 t23835 t26028)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t23840 t26026)
(.stop 63 t23841 t26026))
(.left false 437500000000000000000000000
(.stop 63 t23840 t26027)
(.stop 95 t23841 t26027)))
(.left false 437500000000000000000000000
(.stop 47 t23842 t26025)
(.stop 63 t23843 t26025)))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t23840 t26029)
(.stop 95 t23840 t26030))
(.right false 660625000000000000000000000
(.stop 95 t23841 t26029)
(.stop 95 t23841 t26030)))
(.left false 437500000000000000000000000
(.stop 63 t23842 t26028)
(.stop 95 t23843 t26028)))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23844 t26025)
(.left true 1147050781250000000000000000
(.stop 47 t23855 t26028)
(.stop 31 t23856 t26028)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23845 t26025)
(.stop 31 t23846 t26025))
(.left true 1147050781250000000000000000
(.stop 47 t23845 t26028)
(.stop 31 t23846 t26028))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t23857 t26131)
(.stop 31 t23857 t26132))
(.right false 377500000000000000000000000
(.stop 23 t23858 t26131)
(.stop 23 t23858 t26132)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t23859 t26131)
(.stop 31 t23860 t26131))
(.left false 375000000000000000000000000
(.stop 31 t23859 t26132)
(.stop 31 t23860 t26132)))
(.right false 377500000000000000000000000
(.stop 23 t23861 t26131)
(.stop 23 t23861 t26132))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t23862 t26133)
(.stop 23 t23863 t26133))
(.left true 3883203125000000000000000000
(.stop 23 t23864 t26133)
(.stop 23 t23865 t26133)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23866 t26022)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t23867 t26031)
(.stop 63 t23868 t26031))
(.left true 402519531250000000000000000
(.stop 95 t23867 t26032)
(.stop 95 t23868 t26032))))
(.left true 309453125000000000000000000
(.stop 159 t23871 t26022)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23872 t26031)
(.left false 687500000000000000000000000
(.stop 63 t23873 t26031)
(.stop 95 t23874 t26031)))
(.left true 402519531250000000000000000
(.stop 95 t23872 t26032)
(.left false 687500000000000000000000000
(.stop 95 t23873 t26032)
(.stop 95 t23874 t26032))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23866 t26023)
(.left true 402519531250000000000000000
(.stop 95 t23867 t26023)
(.left false 562500000000000000000000000
(.stop 63 t23869 t26023)
(.stop 95 t23870 t26023))))
(.left true 309453125000000000000000000
(.stop 95 t23866 t26024)
(.left true 402519531250000000000000000
(.stop 95 t23867 t26024)
(.left false 562500000000000000000000000
(.stop 95 t23869 t26024)
(.stop 95 t23870 t26024)))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23871 t26023)
(.left true 402519531250000000000000000
(.stop 95 t23872 t26023)
(.left false 687500000000000000000000000
(.stop 95 t23873 t26023)
(.stop 127 t23874 t26023))))
(.left true 309453125000000000000000000
(.stop 95 t23871 t26024)
(.left true 402519531250000000000000000
(.stop 127 t23872 t26024)
(.left false 687500000000000000000000000
(.stop 127 t23873 t26024)
(.stop 159 t23874 t26024)))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23887 t26022)
(.stop 95 t23888 t26022))
(.left false 562500000000000000000000000
(.stop 47 t23889 t26022)
(.stop 63 t23890 t26022)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t23887 t26023)
(.stop 95 t23888 t26023))
(.left false 562500000000000000000000000
(.stop 63 t23887 t26024)
(.stop 95 t23888 t26024)))
(.right false 283125000000000000000000000
(.stop 95 t26056 t26023)
(.left false 562500000000000000000000000
(.stop 63 t23889 t26024)
(.stop 63 t23890 t26024)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23891 t26031)
(.stop 95 t23892 t26031))
(.left false 687500000000000000000000000
(.stop 95 t23891 t26032)
(.stop 95 t23892 t26032)))
(.left false 687500000000000000000000000
(.stop 95 t23895 t26022)
(.right false 94375000000000000000000000
(.stop 63 t24048 t26031)
(.stop 95 t24048 t26032))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23891 t26023)
(.stop 127 t23892 t26023))
(.left false 687500000000000000000000000
(.stop 95 t23891 t26024)
(.stop 127 t23892 t26024)))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23895 t26023)
(.stop 95 t24048 t26023))
(.left false 687500000000000000000000000
(.stop 95 t23895 t26024)
(.stop 127 t24048 t26024))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23902 t26022)
(.stop 47 t23902 t26130))
(.stop 31 t23903 t26131))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 95 t23904 t26022)
(.left false 687500000000000000000000000
(.stop 47 t23905 t26130)
(.stop 63 t23906 t26130)))
(.stop 47 t23907 t26131)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23866 t26026)
(.stop 127 t23866 t26027))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t23867 t26026)
(.left false 562500000000000000000000000
(.stop 95 t23869 t26026)
(.stop 95 t23870 t26026)))
(.left true 402519531250000000000000000
(.stop 127 t23867 t26027)
(.left false 562500000000000000000000000
(.stop 95 t23869 t26027)
(.stop 127 t23870 t26027)))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t23871 t26026)
(.stop 127 t23871 t26027))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t23872 t26026)
(.left false 687500000000000000000000000
(.stop 127 t23873 t26026)
(.stop 127 t23874 t26026)))
(.left true 402519531250000000000000000
(.stop 127 t23872 t26027)
(.left false 687500000000000000000000000
(.stop 159 t23873 t26027)
(.stop 159 t23874 t26027))))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23866 t26029)
(.stop 127 t23866 t26030))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 159 t23867 t26029)
(.left false 562500000000000000000000000
(.stop 95 t23877 t26030)
(.stop 127 t23878 t26030)))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t23869 t26029)
(.stop 159 t23870 t26029))
(.left false 562500000000000000000000000
(.stop 159 t23869 t26030)
(.stop 255 t23870 t26030)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23871 t26029)
(.stop 127 t23871 t26030))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23872 t26029)
(.stop 159 t23872 t26030))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t23873 t26029)
(.stop 191 t23874 t26029))
(.left false 687500000000000000000000000
(.stop 255 t23873 t26030)
(.stop 255 t23874 t26030)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t23887 t26026)
(.stop 95 t23888 t26026))
(.left false 562500000000000000000000000
(.stop 95 t23887 t26027)
(.stop 95 t23888 t26027)))
(.left false 562500000000000000000000000
(.stop 95 t23889 t26025)
(.right false 471875000000000000000000000
(.stop 63 t23890 t26026)
(.stop 95 t23890 t26027))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t23891 t26026)
(.stop 159 t23892 t26026))
(.left false 687500000000000000000000000
(.stop 127 t23891 t26027)
(.left true 611918945312500000000000000
(.stop 127 t23893 t26027)
(.stop 95 t23894 t26027))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t23895 t26026)
(.stop 159 t24048 t26026))
(.left false 687500000000000000000000000
(.stop 95 t23895 t26027)
(.left true 798051757812500000000000000
(.stop 95 t23896 t26027)
(.stop 63 t23897 t26027))))))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t23887 t26029)
(.stop 127 t23887 t26030))
(.right false 660625000000000000000000000
(.stop 127 t23888 t26029)
(.stop 159 t23888 t26030)))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t23889 t26029)
(.stop 95 t23889 t26030))
(.right false 660625000000000000000000000
(.stop 95 t23890 t26029)
(.stop 95 t23890 t26030))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t23891 t26029)
(.left true 611918945312500000000000000
(.stop 127 t23893 t26029)
(.stop 95 t23894 t26029)))
(.left false 687500000000000000000000000
(.stop 191 t23891 t26030)
(.left true 611918945312500000000000000
(.stop 127 t23893 t26030)
(.stop 127 t23894 t26030))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23895 t26029)
(.stop 159 t23895 t26030))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23896 t26029)
(.stop 63 t23897 t26029))
(.left true 798051757812500000000000000
(.stop 95 t23896 t26030)
(.stop 63 t23897 t26030)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t23902 t26025)
(.stop 31 t23903 t26025))
(.left true 1147050781250000000000000000
(.stop 63 t23902 t26028)
(.stop 31 t23903 t26028)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 47 t23905 t26025)
(.stop 63 t23906 t26025))
(.stop 47 t23907 t26025))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 63 t23905 t26028)
(.stop 63 t23906 t26028))
(.stop 47 t23907 t26028)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23920 t26031)
(.stop 95 t23920 t26032))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t23921 t26031)
(.left false 812500000000000000000000000
(.stop 95 t23922 t26031)
(.stop 95 t23925 t26031)))
(.left true 402519531250000000000000000
(.stop 95 t23921 t26032)
(.left false 812500000000000000000000000
(.stop 127 t23922 t26032)
(.right false 141562500000000000000000000
(.stop 95 t23925 t26134)
(.stop 95 t23925 t26135))))))
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23926 t26031)
(.left true 402519531250000000000000000
(.stop 95 t23927 t26031)
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t23928 t26031)
(.stop 95 t23929 t26031))
(.left true 463012695312500000000000000
(.stop 95 t23930 t26031)
(.stop 95 t23931 t26031)))))
(.left true 309453125000000000000000000
(.stop 95 t23926 t26032)
(.left true 402519531250000000000000000
(.stop 95 t23927 t26032)
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t23934 t26134)
(.stop 95 t23934 t26135))
(.right false 141562500000000000000000000
(.stop 95 t23935 t26134)
(.stop 95 t23935 t26135)))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23920 t26023)
(.left true 402519531250000000000000000
(.stop 127 t23921 t26023)
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23922 t26136)
(.stop 95 t23922 t26137))
(.right false 235937500000000000000000000
(.stop 95 t23925 t26136)
(.stop 95 t23925 t26137)))))
(.left true 309453125000000000000000000
(.stop 95 t23920 t26024)
(.left true 402519531250000000000000000
(.stop 127 t23921 t26024)
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t23922 t26138)
(.stop 127 t23922 t26139))
(.right false 330312500000000000000000000
(.stop 127 t23925 t26138)
(.stop 127 t23925 t26139))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23926 t26023)
(.left true 402519531250000000000000000
(.stop 127 t23927 t26023)
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t23934 t26136)
(.stop 127 t23934 t26137))
(.right false 235937500000000000000000000
(.stop 127 t23935 t26136)
(.stop 127 t23935 t26137)))))
(.left true 309453125000000000000000000
(.stop 127 t23926 t26024)
(.left true 402519531250000000000000000
(.stop 127 t23927 t26024)
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t23934 t26138)
(.stop 127 t23934 t26139))
(.right false 330312500000000000000000000
(.stop 127 t23935 t26138)
(.stop 127 t23935 t26139))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t26071 t26031)
(.left true 611918945312500000000000000
(.stop 95 t23938 t26031)
(.stop 95 t23941 t26031)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t23936 t26032)
(.stop 95 t23937 t26032))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t23938 t26134)
(.stop 95 t23938 t26135))
(.right false 141562500000000000000000000
(.stop 95 t23941 t26134)
(.stop 95 t23941 t26135)))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t23942 t26031)
(.stop 63 t23943 t26031))
(.left true 798051757812500000000000000
(.stop 95 t23942 t26032)
(.stop 63 t23943 t26032)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23944 t26031)
(.stop 63 t23945 t26031))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t23944 t26134)
(.stop 95 t23944 t26135))
(.stop 95 t23945 t26032)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26023)
(.stop 95 t23937 t26023))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t23938 t26136)
(.stop 95 t23938 t26137))
(.right false 235937500000000000000000000
(.stop 95 t23941 t26136)
(.stop 95 t23941 t26137))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26024)
(.stop 127 t23937 t26024))
(.left true 611918945312500000000000000
(.stop 159 t23938 t26024)
(.stop 159 t23941 t26024))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t26023)
(.stop 63 t23943 t26023))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t23944 t26136)
(.stop 95 t23944 t26137))
(.stop 95 t23945 t26023)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t26024)
(.stop 63 t23943 t26024))
(.left true 798051757812500000000000000
(.stop 127 t23944 t26024)
(.stop 95 t23945 t26024))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 127 t23964 t26140)
(.stop 127 t23964 t26141))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t26140)
(.stop 95 t23949 t26140))
(.left false 906250000000000000000000000
(.stop 95 t23948 t26141)
(.stop 95 t23949 t26141))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26140)
(.left true 571202392578125000000000000
(.stop 95 t23951 t26140)
(.stop 95 t23952 t26140)))
(.left false 968750000000000000000000000
(.stop 95 t23950 t26141)
(.stop 159 t23967 t26141)))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26140)
(.right true 247500000000000000000000000
(.stop 95 t23956 t26142)
(.stop 95 t23956 t26143)))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 127 t23963 t26142)
(.stop 95 t23963 t26143))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23959 t26142)
(.right false 23593750000000000000000000
(.stop 127 t23960 t26144)
(.stop 95 t23960 t26145)))
(.stop 95 t23968 t26143))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26141)
(.stop 127 t23956 t26141))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t23963 t26146)
(.stop 95 t23963 t26147))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t23968 t26148)
(.stop 95 t23968 t26149))
(.stop 95 t23968 t26147)))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 127 t23964 t26134)
(.stop 127 t23964 t26135))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23948 t26134)
(.stop 95 t23949 t26134))
(.left false 906250000000000000000000000
(.stop 95 t23948 t26135)
(.stop 95 t23949 t26135))))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23950 t26134)
(.stop 127 t23967 t26134))
(.left false 968750000000000000000000000
(.stop 95 t23950 t26135)
(.stop 95 t23967 t26135)))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t23955 t26134)
(.stop 95 t23956 t26134))
(.left true 654962158203125000000000000
(.stop 127 t23963 t26134)
(.right true 247500000000000000000000000
(.stop 95 t23968 t26150)
(.stop 95 t23968 t26151))))
(.left false 968750000000000000000000000
(.stop 127 t23993 t26135)
(.left true 654962158203125000000000000
(.stop 95 t23963 t26135)
(.stop 127 t23968 t26135)))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t23969 t26031)
(.right false 47187500000000000000000000
(.stop 127 t23970 t26140)
(.stop 127 t23970 t26141)))
(.left false 906250000000000000000000000
(.stop 95 t23974 t26031)
(.stop 95 t23975 t26031)))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t23969 t26134)
(.stop 95 t23970 t26134))
(.left false 906250000000000000000000000
(.stop 95 t23969 t26135)
(.stop 95 t23970 t26135)))
(.left false 906250000000000000000000000
(.stop 95 t23974 t26032)
(.stop 95 t23975 t26032))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t23976 t26142)
(.stop 95 t23976 t26143))
(.stop 95 t23977 t26140))
(.left true 748028564453125000000000000
(.stop 127 t23976 t26141)
(.stop 95 t23977 t26141)))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t26142)
(.right false 23593750000000000000000000
(.stop 127 t23979 t26144)
(.stop 95 t23979 t26145)))
(.stop 95 t23988 t26143))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23982 t26142)
(.stop 127 t23983 t26142))
(.stop 95 t23987 t26143)))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t23978 t26146)
(.stop 127 t23979 t26146))
(.stop 95 t23988 t26147))
(.right true 247500000000000000000000000
(.stop 127 t23987 t26146)
(.stop 63 t23987 t26147)))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t23989 t26031)
(.stop 95 t23990 t26031))
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.stop 95 t23985 t26140)
(.stop 95 t23985 t26141))
(.stop 95 t23986 t26031))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t23976 t26134)
(.stop 95 t23977 t26134))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t23988 t26150)
(.stop 95 t23988 t26151))
(.stop 127 t23987 t26134)))
(.left false 968750000000000000000000000
(.stop 127 t23997 t26135)
(.left true 748028564453125000000000000
(.stop 95 t23988 t26135)
(.stop 95 t23987 t26135))))
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t23984 t26134)
(.stop 95 t23984 t26135))
(.right false 141562500000000000000000000
(.stop 127 t23999 t26134)
(.stop 95 t23999 t26135)))))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t26136)
(.stop 127 t23991 t26136))
(.left true 611918945312500000000000000
(.stop 95 t23964 t26137)
(.stop 127 t23991 t26137)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23992 t26136)
(.left false 968750000000000000000000000
(.stop 127 t23993 t26136)
(.stop 127 t23994 t26136)))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26137)
(.stop 127 t24017 t26137))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.stop 127 t24001 t26136)
(.stop 127 t24001 t26137))
(.right false 235937500000000000000000000
(.stop 95 t23971 t26136)
(.stop 95 t23971 t26137)))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t23997 t26136)
(.stop 127 t23998 t26136))
(.stop 127 t24018 t26137))
(.right false 235937500000000000000000000
(.stop 127 t24000 t26136)
(.stop 95 t24000 t26137)))))
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 319 t23964 t26024)
(.right false 330312500000000000000000000
(.stop 127 t23991 t26138)
(.stop 95 t23991 t26139)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t23992 t26138)
(.stop 127 t23992 t26139))
(.right false 330312500000000000000000000
(.stop 127 t24017 t26138)
(.stop 127 t24017 t26139))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t24001 t26138)
(.stop 95 t24001 t26139))
(.stop 95 t23971 t26024))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t24018 t26138)
(.stop 127 t24018 t26139))
(.stop 159 t24000 t26024)))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t24002 t26022)
(.left true 1021411132812500000000000000
(.stop 63 t24003 t26022)
(.stop 47 t24004 t26022)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24002 t26023)
(.stop 63 t24002 t26024))
(.right false 283125000000000000000000000
(.stop 95 t24005 t26023)
(.stop 95 t24005 t26024))))
(.right false 188750000000000000000000000
(.stop 47 t24006 t26022)
(.stop 63 t24006 t26130)))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t24007 t26031)
(.stop 63 t24007 t26032))
(.stop 63 t24008 t26022))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 127 t24009 t26031)
(.stop 95 t24009 t26032))
(.stop 63 t24010 t26022)))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24007 t26023)
(.stop 47 t24008 t26023))
(.stop 127 t24051 t26024))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24009 t26023)
(.stop 63 t24010 t26023))
(.left true 1021411132812500000000000000
(.stop 95 t24009 t26024)
(.stop 63 t24010 t26024)))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t24013 t26022)
(.stop 63 t24014 t26022))
(.left false 937500000000000000000000000
(.stop 47 t24013 t26130)
(.stop 63 t24014 t26130)))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t23920 t26026)
(.left true 402519531250000000000000000
(.stop 127 t23921 t26026)
(.left false 812500000000000000000000000
(.stop 159 t23922 t26026)
(.stop 159 t23925 t26026))))
(.left true 309453125000000000000000000
(.stop 127 t23920 t26027)
(.left true 402519531250000000000000000
(.stop 127 t23921 t26027)
(.left false 812500000000000000000000000
(.stop 159 t23922 t26027)
(.stop 159 t23925 t26027)))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t23926 t26026)
(.left true 402519531250000000000000000
(.stop 127 t23927 t26026)
(.left false 937500000000000000000000000
(.stop 159 t23934 t26026)
(.stop 159 t23935 t26026))))
(.left true 309453125000000000000000000
(.stop 127 t23926 t26027)
(.left true 402519531250000000000000000
(.stop 127 t23927 t26027)
(.left false 937500000000000000000000000
(.stop 127 t23934 t26027)
(.stop 127 t23935 t26027))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23920 t26029)
(.stop 127 t23920 t26030))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23921 t26029)
(.stop 127 t23921 t26030))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t23922 t26029)
(.stop 159 t23925 t26029))
(.left false 812500000000000000000000000
(.stop 191 t23922 t26030)
(.stop 159 t23925 t26030)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23926 t26029)
(.stop 127 t23926 t26030))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t23927 t26029)
(.stop 127 t23927 t26030))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t23934 t26029)
(.stop 127 t23935 t26029))
(.left false 937500000000000000000000000
(.stop 127 t23934 t26030)
(.stop 127 t23935 t26030)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26026)
(.stop 95 t23937 t26026))
(.left true 611918945312500000000000000
(.stop 127 t23938 t26026)
(.stop 127 t23941 t26026)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26027)
(.stop 127 t23937 t26027))
(.left true 611918945312500000000000000
(.stop 127 t23938 t26027)
(.stop 127 t23941 t26027))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t26026)
(.stop 95 t23943 t26026))
(.left true 798051757812500000000000000
(.stop 127 t23944 t26026)
(.stop 95 t23945 t26026)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t26027)
(.stop 95 t23943 t26027))
(.left true 798051757812500000000000000
(.stop 127 t23944 t26027)
(.stop 95 t23945 t26027)))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t26026)
(.stop 127 t23991 t26026))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26026)
(.stop 159 t24017 t26026)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t26027)
(.stop 127 t23991 t26027))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26027)
(.stop 127 t24017 t26027))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24001 t26026)
(.stop 95 t23971 t26026))
(.left true 798051757812500000000000000
(.stop 127 t24018 t26026)
(.stop 127 t24000 t26026)))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24001 t26027)
(.stop 95 t23971 t26027))
(.left true 798051757812500000000000000
(.stop 127 t24018 t26027)
(.stop 95 t24000 t26027))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26029)
(.stop 127 t23937 t26029))
(.left true 611918945312500000000000000
(.stop 127 t23938 t26029)
(.stop 127 t23941 t26029)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23936 t26030)
(.stop 127 t23937 t26030))
(.left true 611918945312500000000000000
(.stop 127 t23938 t26030)
(.stop 127 t23941 t26030))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t23942 t26029)
(.stop 95 t23943 t26029))
(.left true 798051757812500000000000000
(.stop 95 t23942 t26030)
(.stop 95 t23943 t26030)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t23944 t26029)
(.stop 95 t23945 t26029))
(.left true 798051757812500000000000000
(.stop 127 t23944 t26030)
(.stop 95 t23945 t26030)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t26029)
(.stop 127 t23991 t26029))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26029)
(.stop 127 t24017 t26029)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t23964 t26030)
(.stop 127 t23991 t26030))
(.left true 611918945312500000000000000
(.stop 127 t23992 t26030)
(.stop 127 t24017 t26030))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24001 t26029)
(.stop 95 t23971 t26029))
(.left true 798051757812500000000000000
(.stop 127 t24001 t26030)
(.stop 95 t23971 t26030)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24018 t26029)
(.stop 95 t24000 t26029))
(.left true 798051757812500000000000000
(.stop 127 t24018 t26030)
(.stop 95 t24000 t26030)))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24002 t26026)
(.stop 63 t24002 t26027))
(.right false 471875000000000000000000000
(.stop 95 t24005 t26026)
(.stop 95 t24005 t26027)))
(.stop 63 t24006 t26025))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 95 t24002 t26028)
(.left true 1021411132812500000000000000
(.stop 95 t24003 t26028)
(.stop 47 t24004 t26028)))
(.stop 47 t24006 t26028)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24051 t26026)
(.stop 95 t24051 t26027))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24009 t26026)
(.stop 63 t24010 t26026))
(.stop 127 t24052 t26027)))
(.left false 937500000000000000000000000
(.stop 47 t24013 t26025)
(.stop 63 t24014 t26025)))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24007 t26028)
(.stop 63 t24008 t26028))
(.left true 1021411132812500000000000000
(.stop 127 t24009 t26028)
(.stop 63 t24010 t26028)))
(.left false 937500000000000000000000000
(.stop 47 t24013 t26028)
(.stop 47 t24014 t26028)))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t24023 t26131)
(.left true 1742675781250000000000000000
(.stop 31 t24025 t26131)
(.stop 23 t24026 t26131)))
(.left false 625000000000000000000000000
(.stop 47 t24023 t26132)
(.left true 1742675781250000000000000000
(.stop 31 t24025 t26132)
(.stop 23 t24026 t26132))))
(.left false 625000000000000000000000000
(.stop 47 t24027 t26133)
(.right false 377500000000000000000000000
(.stop 23 t24028 t26131)
(.stop 23 t24028 t26132))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t24029 t26133)
(.stop 23 t24030 t26133))
(.left false 625000000000000000000000000
(.stop 15 t24031 t26133)
(.stop 15 t24032 t26133))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t24033 t26131)
(.stop 23 t24034 t26131))
(.left true 1742675781250000000000000000
(.stop 47 t24033 t26132)
(.stop 23 t24034 t26132)))
(.right false 377500000000000000000000000
(.stop 23 t24035 t26131)
(.stop 23 t24035 t26132)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 31 t24053 t26131)
(.stop 47 t24054 t26131))
(.stop 31 t24037 t26131))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24036 t26025)
(.stop 47 t24036 t26028))
(.stop 31 t24037 t26132)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t24038 t26131)
(.stop 23 t24039 t26131))
(.left true 2487207031250000000000000000
(.stop 23 t24038 t26132)
(.stop 23 t24039 t26132)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t26152 t26133)
(.stop 15 t26153 t26133))
(.stop 23 t24041 t26133))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t24042 t26133)
(.stop 15 t24043 t26133))
(.left true 4422988281250000000000000000
(.stop 15 t24044 t26133)
(.stop 15 t24045 t26133))))))))

theorem tree00_ok : Route.test 92 359 61496199333558 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R051
