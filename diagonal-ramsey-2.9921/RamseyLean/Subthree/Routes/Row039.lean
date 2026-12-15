import Subthree.CheckedTree
import Subthree.Sides.Part235
import Subthree.Sides.Part236
import Subthree.Sides.Part237
import Subthree.Sides.Part238
import Subthree.Sides.Part239
import Subthree.Sides.Part240
import Subthree.Sides.Part241
import Subthree.Sides.Part242
import Subthree.Sides.Part243
import Subthree.Sides.Part244
import Subthree.Sides.Part245
import Subthree.Sides.Part246
import Subthree.Sides.Part248
import Subthree.Sides.Part250
import Subthree.Sides.Part257
import Subthree.Sides.Part258
import Subthree.Sides.Part259
import Subthree.Sides.Part260
import Subthree.Sides.Part261
import Subthree.Sides.Part262
import Subthree.Sides.Part263
import Subthree.Sides.Part264
import Subthree.Sides.Part265
import Subthree.Sides.Part266
import Subthree.Sides.Part267
import Subthree.Sides.Part268
import Subthree.Sides.Part269

/-! All 7925 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R039
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,14,11,0,88844070,62518463294930⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,0,0⟩
def gy : Grid := ⟨220,92,0,0⟩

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

def t19794 : Card gx false := ⟨Group257.side19794,Group257.side19794_sound⟩
def t18156 : Card gy true := ⟨Group235.side18156,Group235.side18156_sound⟩
def t19795 : Card gx false := ⟨Group257.side19795,Group257.side19795_sound⟩
def t18158 : Card gy true := ⟨Group235.side18158,Group235.side18158_sound⟩
def t19796 : Card gx false := ⟨Group257.side19796,Group257.side19796_sound⟩
def t19797 : Card gx false := ⟨Group257.side19797,Group257.side19797_sound⟩
def t19798 : Card gx false := ⟨Group257.side19798,Group257.side19798_sound⟩
def t18162 : Card gy true := ⟨Group235.side18162,Group235.side18162_sound⟩
def t18163 : Card gy true := ⟨Group235.side18163,Group235.side18163_sound⟩
def t18164 : Card gy true := ⟨Group236.side18164,Group236.side18164_sound⟩
def t18165 : Card gy true := ⟨Group236.side18165,Group236.side18165_sound⟩
def t18172 : Card gy true := ⟨Group236.side18172,Group236.side18172_sound⟩
def t18173 : Card gy true := ⟨Group236.side18173,Group236.side18173_sound⟩
def t19799 : Card gx false := ⟨Group257.side19799,Group257.side19799_sound⟩
def t18167 : Card gy true := ⟨Group236.side18167,Group236.side18167_sound⟩
def t19800 : Card gx false := ⟨Group257.side19800,Group257.side19800_sound⟩
def t18169 : Card gy true := ⟨Group236.side18169,Group236.side18169_sound⟩
def t19801 : Card gx false := ⟨Group257.side19801,Group257.side19801_sound⟩
def t19802 : Card gx false := ⟨Group257.side19802,Group257.side19802_sound⟩
def t19803 : Card gx false := ⟨Group257.side19803,Group257.side19803_sound⟩
def t19804 : Card gx false := ⟨Group257.side19804,Group257.side19804_sound⟩
def t19805 : Card gx false := ⟨Group257.side19805,Group257.side19805_sound⟩
def t18178 : Card gy true := ⟨Group236.side18178,Group236.side18178_sound⟩
def t18179 : Card gy true := ⟨Group236.side18179,Group236.side18179_sound⟩
def t19806 : Card gx false := ⟨Group257.side19806,Group257.side19806_sound⟩
def t19807 : Card gx false := ⟨Group257.side19807,Group257.side19807_sound⟩
def t19808 : Card gx false := ⟨Group257.side19808,Group257.side19808_sound⟩
def t18185 : Card gy true := ⟨Group236.side18185,Group236.side18185_sound⟩
def t18187 : Card gy true := ⟨Group236.side18187,Group236.side18187_sound⟩
def t19809 : Card gx false := ⟨Group257.side19809,Group257.side19809_sound⟩
def t19810 : Card gx false := ⟨Group257.side19810,Group257.side19810_sound⟩
def t18191 : Card gy true := ⟨Group236.side18191,Group236.side18191_sound⟩
def t18192 : Card gy true := ⟨Group236.side18192,Group236.side18192_sound⟩
def t18193 : Card gy true := ⟨Group236.side18193,Group236.side18193_sound⟩
def t18194 : Card gy true := ⟨Group236.side18194,Group236.side18194_sound⟩
def t18195 : Card gy true := ⟨Group236.side18195,Group236.side18195_sound⟩
def t18835 : Card gy true := ⟨Group245.side18835,Group245.side18835_sound⟩
def t18837 : Card gy true := ⟨Group245.side18837,Group245.side18837_sound⟩
def t18198 : Card gy true := ⟨Group236.side18198,Group236.side18198_sound⟩
def t19811 : Card gx false := ⟨Group257.side19811,Group257.side19811_sound⟩
def t18199 : Card gy true := ⟨Group236.side18199,Group236.side18199_sound⟩
def t19812 : Card gx false := ⟨Group257.side19812,Group257.side19812_sound⟩
def t18201 : Card gy true := ⟨Group236.side18201,Group236.side18201_sound⟩
def t18202 : Card gy true := ⟨Group236.side18202,Group236.side18202_sound⟩
def t18204 : Card gy true := ⟨Group236.side18204,Group236.side18204_sound⟩
def t19813 : Card gx false := ⟨Group257.side19813,Group257.side19813_sound⟩
def t18206 : Card gy true := ⟨Group236.side18206,Group236.side18206_sound⟩
def t19814 : Card gx false := ⟨Group257.side19814,Group257.side19814_sound⟩
def t18208 : Card gy true := ⟨Group236.side18208,Group236.side18208_sound⟩
def t18209 : Card gy true := ⟨Group236.side18209,Group236.side18209_sound⟩
def t19815 : Card gx false := ⟨Group257.side19815,Group257.side19815_sound⟩
def t19816 : Card gx false := ⟨Group257.side19816,Group257.side19816_sound⟩
def t18196 : Card gy true := ⟨Group236.side18196,Group236.side18196_sound⟩
def t18197 : Card gy true := ⟨Group236.side18197,Group236.side18197_sound⟩
def t18212 : Card gy true := ⟨Group236.side18212,Group236.side18212_sound⟩
def t18214 : Card gy true := ⟨Group236.side18214,Group236.side18214_sound⟩
def t18224 : Card gy true := ⟨Group236.side18224,Group236.side18224_sound⟩
def t18225 : Card gy true := ⟨Group236.side18225,Group236.side18225_sound⟩
def t19817 : Card gx false := ⟨Group257.side19817,Group257.side19817_sound⟩
def t19818 : Card gx false := ⟨Group257.side19818,Group257.side19818_sound⟩
def t18226 : Card gy true := ⟨Group236.side18226,Group236.side18226_sound⟩
def t18227 : Card gy true := ⟨Group236.side18227,Group236.side18227_sound⟩
def t19819 : Card gy true := ⟨Group257.side19819,Group257.side19819_sound⟩
def t19820 : Card gx false := ⟨Group257.side19820,Group257.side19820_sound⟩
def t19821 : Card gx false := ⟨Group257.side19821,Group257.side19821_sound⟩
def t18238 : Card gy true := ⟨Group237.side18238,Group237.side18238_sound⟩
def t18239 : Card gy true := ⟨Group237.side18239,Group237.side18239_sound⟩
def t18236 : Card gy true := ⟨Group237.side18236,Group237.side18236_sound⟩
def t18237 : Card gy true := ⟨Group237.side18237,Group237.side18237_sound⟩
def t19822 : Card gx false := ⟨Group257.side19822,Group257.side19822_sound⟩
def t19823 : Card gx false := ⟨Group257.side19823,Group257.side19823_sound⟩
def t18240 : Card gy true := ⟨Group237.side18240,Group237.side18240_sound⟩
def t18241 : Card gy true := ⟨Group237.side18241,Group237.side18241_sound⟩
def t18242 : Card gy true := ⟨Group237.side18242,Group237.side18242_sound⟩
def t18243 : Card gy true := ⟨Group237.side18243,Group237.side18243_sound⟩
def t18244 : Card gy true := ⟨Group237.side18244,Group237.side18244_sound⟩
def t18245 : Card gy true := ⟨Group237.side18245,Group237.side18245_sound⟩
def t19824 : Card gx false := ⟨Group257.side19824,Group257.side19824_sound⟩
def t19825 : Card gx false := ⟨Group257.side19825,Group257.side19825_sound⟩
def t18248 : Card gy true := ⟨Group237.side18248,Group237.side18248_sound⟩
def t18249 : Card gy true := ⟨Group237.side18249,Group237.side18249_sound⟩
def t18250 : Card gy true := ⟨Group237.side18250,Group237.side18250_sound⟩
def t18251 : Card gy true := ⟨Group237.side18251,Group237.side18251_sound⟩
def t19826 : Card gx false := ⟨Group257.side19826,Group257.side19826_sound⟩
def t19827 : Card gx false := ⟨Group257.side19827,Group257.side19827_sound⟩
def t18252 : Card gy true := ⟨Group237.side18252,Group237.side18252_sound⟩
def t18322 : Card gy true := ⟨Group238.side18322,Group238.side18322_sound⟩
def t18253 : Card gy true := ⟨Group237.side18253,Group237.side18253_sound⟩
def t18254 : Card gy true := ⟨Group237.side18254,Group237.side18254_sound⟩
def t19828 : Card gx false := ⟨Group258.side19828,Group258.side19828_sound⟩
def t19829 : Card gx false := ⟨Group258.side19829,Group258.side19829_sound⟩
def t19830 : Card gx false := ⟨Group258.side19830,Group258.side19830_sound⟩
def t19831 : Card gx false := ⟨Group258.side19831,Group258.side19831_sound⟩
def t19832 : Card gx false := ⟨Group258.side19832,Group258.side19832_sound⟩
def t19833 : Card gx false := ⟨Group258.side19833,Group258.side19833_sound⟩
def t19834 : Card gx false := ⟨Group258.side19834,Group258.side19834_sound⟩
def t19835 : Card gx false := ⟨Group258.side19835,Group258.side19835_sound⟩
def t19836 : Card gx false := ⟨Group258.side19836,Group258.side19836_sound⟩
def t18262 : Card gy true := ⟨Group237.side18262,Group237.side18262_sound⟩
def t18264 : Card gy true := ⟨Group237.side18264,Group237.side18264_sound⟩
def t18265 : Card gy true := ⟨Group237.side18265,Group237.side18265_sound⟩
def t18263 : Card gy true := ⟨Group237.side18263,Group237.side18263_sound⟩
def t18323 : Card gy true := ⟨Group238.side18323,Group238.side18323_sound⟩
def t18324 : Card gy true := ⟨Group238.side18324,Group238.side18324_sound⟩
def t18268 : Card gy true := ⟨Group237.side18268,Group237.side18268_sound⟩
def t18269 : Card gy true := ⟨Group237.side18269,Group237.side18269_sound⟩
def t19837 : Card gx false := ⟨Group258.side19837,Group258.side19837_sound⟩
def t19838 : Card gx false := ⟨Group258.side19838,Group258.side19838_sound⟩
def t19839 : Card gx false := ⟨Group258.side19839,Group258.side19839_sound⟩
def t19840 : Card gx false := ⟨Group258.side19840,Group258.side19840_sound⟩
def t19841 : Card gx false := ⟨Group258.side19841,Group258.side19841_sound⟩
def t19842 : Card gx false := ⟨Group258.side19842,Group258.side19842_sound⟩
def t19843 : Card gx false := ⟨Group258.side19843,Group258.side19843_sound⟩
def t19844 : Card gx false := ⟨Group258.side19844,Group258.side19844_sound⟩
def t19845 : Card gx false := ⟨Group258.side19845,Group258.side19845_sound⟩
def t19846 : Card gx false := ⟨Group258.side19846,Group258.side19846_sound⟩
def t19847 : Card gx false := ⟨Group258.side19847,Group258.side19847_sound⟩
def t19848 : Card gx false := ⟨Group258.side19848,Group258.side19848_sound⟩
def t19849 : Card gx false := ⟨Group258.side19849,Group258.side19849_sound⟩
def t19850 : Card gx false := ⟨Group258.side19850,Group258.side19850_sound⟩
def t19851 : Card gx false := ⟨Group258.side19851,Group258.side19851_sound⟩
def t19852 : Card gx false := ⟨Group258.side19852,Group258.side19852_sound⟩
def t19853 : Card gy true := ⟨Group258.side19853,Group258.side19853_sound⟩
def t18301 : Card gy true := ⟨Group238.side18301,Group238.side18301_sound⟩
def t19854 : Card gx false := ⟨Group258.side19854,Group258.side19854_sound⟩
def t18308 : Card gy true := ⟨Group238.side18308,Group238.side18308_sound⟩
def t19855 : Card gx false := ⟨Group258.side19855,Group258.side19855_sound⟩
def t19856 : Card gx false := ⟨Group258.side19856,Group258.side19856_sound⟩
def t19857 : Card gx false := ⟨Group258.side19857,Group258.side19857_sound⟩
def t19858 : Card gx false := ⟨Group258.side19858,Group258.side19858_sound⟩
def t19859 : Card gx false := ⟨Group258.side19859,Group258.side19859_sound⟩
def t19860 : Card gx false := ⟨Group258.side19860,Group258.side19860_sound⟩
def t19861 : Card gx false := ⟨Group258.side19861,Group258.side19861_sound⟩
def t18320 : Card gy true := ⟨Group238.side18320,Group238.side18320_sound⟩
def t18321 : Card gy true := ⟨Group238.side18321,Group238.side18321_sound⟩
def t19862 : Card gx false := ⟨Group258.side19862,Group258.side19862_sound⟩
def t19863 : Card gx false := ⟨Group258.side19863,Group258.side19863_sound⟩
def t19864 : Card gx false := ⟨Group258.side19864,Group258.side19864_sound⟩
def t19865 : Card gx false := ⟨Group258.side19865,Group258.side19865_sound⟩
def t19866 : Card gx false := ⟨Group258.side19866,Group258.side19866_sound⟩
def t19867 : Card gx false := ⟨Group258.side19867,Group258.side19867_sound⟩
def t19868 : Card gx false := ⟨Group258.side19868,Group258.side19868_sound⟩
def t19869 : Card gx false := ⟨Group258.side19869,Group258.side19869_sound⟩
def t19870 : Card gx false := ⟨Group258.side19870,Group258.side19870_sound⟩
def t19871 : Card gx false := ⟨Group258.side19871,Group258.side19871_sound⟩
def t19872 : Card gx false := ⟨Group258.side19872,Group258.side19872_sound⟩
def t19873 : Card gx false := ⟨Group258.side19873,Group258.side19873_sound⟩
def t19874 : Card gx false := ⟨Group258.side19874,Group258.side19874_sound⟩
def t19875 : Card gx false := ⟨Group258.side19875,Group258.side19875_sound⟩
def t19876 : Card gx false := ⟨Group258.side19876,Group258.side19876_sound⟩
def t19877 : Card gx false := ⟨Group258.side19877,Group258.side19877_sound⟩
def t19878 : Card gx false := ⟨Group258.side19878,Group258.side19878_sound⟩
def t19879 : Card gx false := ⟨Group258.side19879,Group258.side19879_sound⟩
def t19880 : Card gx false := ⟨Group258.side19880,Group258.side19880_sound⟩
def t19881 : Card gx false := ⟨Group258.side19881,Group258.side19881_sound⟩
def t19882 : Card gx false := ⟨Group258.side19882,Group258.side19882_sound⟩
def t19883 : Card gx false := ⟨Group258.side19883,Group258.side19883_sound⟩
def t19884 : Card gy true := ⟨Group258.side19884,Group258.side19884_sound⟩
def t19885 : Card gy true := ⟨Group258.side19885,Group258.side19885_sound⟩
def t19886 : Card gx false := ⟨Group258.side19886,Group258.side19886_sound⟩
def t19887 : Card gx false := ⟨Group258.side19887,Group258.side19887_sound⟩
def t19888 : Card gx false := ⟨Group258.side19888,Group258.side19888_sound⟩
def t19889 : Card gx false := ⟨Group258.side19889,Group258.side19889_sound⟩
def t19890 : Card gx false := ⟨Group258.side19890,Group258.side19890_sound⟩
def t18340 : Card gy true := ⟨Group238.side18340,Group238.side18340_sound⟩
def t19891 : Card gx false := ⟨Group258.side19891,Group258.side19891_sound⟩
def t19892 : Card gx false := ⟨Group258.side19892,Group258.side19892_sound⟩
def t19893 : Card gx false := ⟨Group258.side19893,Group258.side19893_sound⟩
def t19894 : Card gx false := ⟨Group258.side19894,Group258.side19894_sound⟩
def t19895 : Card gx false := ⟨Group258.side19895,Group258.side19895_sound⟩
def t19896 : Card gx false := ⟨Group258.side19896,Group258.side19896_sound⟩
def t19897 : Card gx false := ⟨Group258.side19897,Group258.side19897_sound⟩
def t19898 : Card gx false := ⟨Group258.side19898,Group258.side19898_sound⟩
def t19899 : Card gx false := ⟨Group258.side19899,Group258.side19899_sound⟩
def t19900 : Card gx false := ⟨Group258.side19900,Group258.side19900_sound⟩
def t19901 : Card gx false := ⟨Group258.side19901,Group258.side19901_sound⟩
def t19902 : Card gx false := ⟨Group258.side19902,Group258.side19902_sound⟩
def t19903 : Card gx false := ⟨Group258.side19903,Group258.side19903_sound⟩
def t18348 : Card gy true := ⟨Group238.side18348,Group238.side18348_sound⟩
def t19904 : Card gx false := ⟨Group258.side19904,Group258.side19904_sound⟩
def t19905 : Card gx false := ⟨Group258.side19905,Group258.side19905_sound⟩
def t19906 : Card gx false := ⟨Group258.side19906,Group258.side19906_sound⟩
def t19907 : Card gx false := ⟨Group258.side19907,Group258.side19907_sound⟩
def t19908 : Card gx false := ⟨Group258.side19908,Group258.side19908_sound⟩
def t19909 : Card gx false := ⟨Group258.side19909,Group258.side19909_sound⟩
def t19910 : Card gx false := ⟨Group258.side19910,Group258.side19910_sound⟩
def t19911 : Card gx false := ⟨Group258.side19911,Group258.side19911_sound⟩
def t19912 : Card gx false := ⟨Group258.side19912,Group258.side19912_sound⟩
def t19913 : Card gx false := ⟨Group259.side19913,Group259.side19913_sound⟩
def t18181 : Card gy true := ⟨Group236.side18181,Group236.side18181_sound⟩
def t18182 : Card gy true := ⟨Group236.side18182,Group236.side18182_sound⟩
def t19914 : Card gx false := ⟨Group259.side19914,Group259.side19914_sound⟩
def t19915 : Card gx false := ⟨Group259.side19915,Group259.side19915_sound⟩
def t19916 : Card gx false := ⟨Group259.side19916,Group259.side19916_sound⟩
def t19917 : Card gx false := ⟨Group259.side19917,Group259.side19917_sound⟩
def t18361 : Card gy true := ⟨Group238.side18361,Group238.side18361_sound⟩
def t18362 : Card gy true := ⟨Group238.side18362,Group238.side18362_sound⟩
def t19918 : Card gx false := ⟨Group259.side19918,Group259.side19918_sound⟩
def t19919 : Card gx false := ⟨Group259.side19919,Group259.side19919_sound⟩
def t19920 : Card gx false := ⟨Group259.side19920,Group259.side19920_sound⟩
def t19921 : Card gx false := ⟨Group259.side19921,Group259.side19921_sound⟩
def t19922 : Card gx false := ⟨Group259.side19922,Group259.side19922_sound⟩
def t19923 : Card gx false := ⟨Group259.side19923,Group259.side19923_sound⟩
def t19924 : Card gx false := ⟨Group259.side19924,Group259.side19924_sound⟩
def t19925 : Card gx false := ⟨Group259.side19925,Group259.side19925_sound⟩
def t19926 : Card gx false := ⟨Group259.side19926,Group259.side19926_sound⟩
def t19927 : Card gx false := ⟨Group259.side19927,Group259.side19927_sound⟩
def t18383 : Card gy true := ⟨Group239.side18383,Group239.side18383_sound⟩
def t18384 : Card gy true := ⟨Group239.side18384,Group239.side18384_sound⟩
def t18371 : Card gy true := ⟨Group239.side18371,Group239.side18371_sound⟩
def t18372 : Card gy true := ⟨Group239.side18372,Group239.side18372_sound⟩
def t19928 : Card gx false := ⟨Group259.side19928,Group259.side19928_sound⟩
def t19929 : Card gx false := ⟨Group259.side19929,Group259.side19929_sound⟩
def t18504 : Card gy true := ⟨Group241.side18504,Group241.side18504_sound⟩
def t18505 : Card gy true := ⟨Group241.side18505,Group241.side18505_sound⟩
def t18375 : Card gy true := ⟨Group239.side18375,Group239.side18375_sound⟩
def t18376 : Card gy true := ⟨Group239.side18376,Group239.side18376_sound⟩
def t19930 : Card gx false := ⟨Group259.side19930,Group259.side19930_sound⟩
def t19931 : Card gx false := ⟨Group259.side19931,Group259.side19931_sound⟩
def t19932 : Card gx false := ⟨Group259.side19932,Group259.side19932_sound⟩
def t19933 : Card gx false := ⟨Group259.side19933,Group259.side19933_sound⟩
def t19934 : Card gx false := ⟨Group259.side19934,Group259.side19934_sound⟩
def t19935 : Card gx false := ⟨Group259.side19935,Group259.side19935_sound⟩
def t18189 : Card gy true := ⟨Group236.side18189,Group236.side18189_sound⟩
def t18190 : Card gy true := ⟨Group236.side18190,Group236.side18190_sound⟩
def t19936 : Card gx false := ⟨Group259.side19936,Group259.side19936_sound⟩
def t19937 : Card gx false := ⟨Group259.side19937,Group259.side19937_sound⟩
def t18461 : Card gy true := ⟨Group240.side18461,Group240.side18461_sound⟩
def t18463 : Card gy true := ⟨Group240.side18463,Group240.side18463_sound⟩
def t19938 : Card gx false := ⟨Group259.side19938,Group259.side19938_sound⟩
def t19939 : Card gx false := ⟨Group259.side19939,Group259.side19939_sound⟩
def t19940 : Card gx false := ⟨Group259.side19940,Group259.side19940_sound⟩
def t19941 : Card gx false := ⟨Group259.side19941,Group259.side19941_sound⟩
def t19942 : Card gx false := ⟨Group259.side19942,Group259.side19942_sound⟩
def t19943 : Card gx false := ⟨Group259.side19943,Group259.side19943_sound⟩
def t19944 : Card gx false := ⟨Group259.side19944,Group259.side19944_sound⟩
def t19945 : Card gx false := ⟨Group259.side19945,Group259.side19945_sound⟩
def t19946 : Card gx false := ⟨Group259.side19946,Group259.side19946_sound⟩
def t19947 : Card gx false := ⟨Group259.side19947,Group259.side19947_sound⟩
def t19948 : Card gx false := ⟨Group259.side19948,Group259.side19948_sound⟩
def t19949 : Card gx false := ⟨Group259.side19949,Group259.side19949_sound⟩
def t19950 : Card gx false := ⟨Group259.side19950,Group259.side19950_sound⟩
def t19951 : Card gx false := ⟨Group259.side19951,Group259.side19951_sound⟩
def t19952 : Card gx false := ⟨Group259.side19952,Group259.side19952_sound⟩
def t19953 : Card gx false := ⟨Group259.side19953,Group259.side19953_sound⟩
def t19954 : Card gx false := ⟨Group259.side19954,Group259.side19954_sound⟩
def t19955 : Card gx false := ⟨Group259.side19955,Group259.side19955_sound⟩
def t19956 : Card gx false := ⟨Group259.side19956,Group259.side19956_sound⟩
def t19957 : Card gx false := ⟨Group259.side19957,Group259.side19957_sound⟩
def t19958 : Card gy true := ⟨Group259.side19958,Group259.side19958_sound⟩
def t19959 : Card gy true := ⟨Group259.side19959,Group259.side19959_sound⟩
def t19960 : Card gx false := ⟨Group259.side19960,Group259.side19960_sound⟩
def t19961 : Card gx false := ⟨Group259.side19961,Group259.side19961_sound⟩
def t19962 : Card gx false := ⟨Group259.side19962,Group259.side19962_sound⟩
def t19963 : Card gx false := ⟨Group259.side19963,Group259.side19963_sound⟩
def t19964 : Card gx false := ⟨Group259.side19964,Group259.side19964_sound⟩
def t19965 : Card gx false := ⟨Group259.side19965,Group259.side19965_sound⟩
def t19966 : Card gx false := ⟨Group259.side19966,Group259.side19966_sound⟩
def t19967 : Card gx false := ⟨Group259.side19967,Group259.side19967_sound⟩
def t19968 : Card gx false := ⟨Group259.side19968,Group259.side19968_sound⟩
def t19969 : Card gx false := ⟨Group259.side19969,Group259.side19969_sound⟩
def t19970 : Card gx false := ⟨Group259.side19970,Group259.side19970_sound⟩
def t19971 : Card gx false := ⟨Group259.side19971,Group259.side19971_sound⟩
def t19972 : Card gx false := ⟨Group259.side19972,Group259.side19972_sound⟩
def t19973 : Card gx false := ⟨Group259.side19973,Group259.side19973_sound⟩
def t19974 : Card gx false := ⟨Group259.side19974,Group259.side19974_sound⟩
def t19975 : Card gx false := ⟨Group259.side19975,Group259.side19975_sound⟩
def t19976 : Card gy true := ⟨Group259.side19976,Group259.side19976_sound⟩
def t19977 : Card gy true := ⟨Group259.side19977,Group259.side19977_sound⟩
def t19978 : Card gx false := ⟨Group259.side19978,Group259.side19978_sound⟩
def t19979 : Card gx false := ⟨Group259.side19979,Group259.side19979_sound⟩
def t19980 : Card gx false := ⟨Group259.side19980,Group259.side19980_sound⟩
def t19981 : Card gx false := ⟨Group259.side19981,Group259.side19981_sound⟩
def t18464 : Card gy true := ⟨Group240.side18464,Group240.side18464_sound⟩
def t18465 : Card gy true := ⟨Group240.side18465,Group240.side18465_sound⟩
def t19982 : Card gx false := ⟨Group259.side19982,Group259.side19982_sound⟩
def t19983 : Card gx false := ⟨Group259.side19983,Group259.side19983_sound⟩
def t19984 : Card gx false := ⟨Group259.side19984,Group259.side19984_sound⟩
def t19985 : Card gx false := ⟨Group259.side19985,Group259.side19985_sound⟩
def t19986 : Card gx false := ⟨Group259.side19986,Group259.side19986_sound⟩
def t19987 : Card gx false := ⟨Group259.side19987,Group259.side19987_sound⟩
def t19988 : Card gx false := ⟨Group259.side19988,Group259.side19988_sound⟩
def t19989 : Card gx false := ⟨Group259.side19989,Group259.side19989_sound⟩
def t19990 : Card gx false := ⟨Group259.side19990,Group259.side19990_sound⟩
def t19991 : Card gx false := ⟨Group259.side19991,Group259.side19991_sound⟩
def t18412 : Card gy true := ⟨Group239.side18412,Group239.side18412_sound⟩
def t19992 : Card gx false := ⟨Group259.side19992,Group259.side19992_sound⟩
def t19993 : Card gx false := ⟨Group259.side19993,Group259.side19993_sound⟩
def t19994 : Card gx false := ⟨Group259.side19994,Group259.side19994_sound⟩
def t19995 : Card gx false := ⟨Group259.side19995,Group259.side19995_sound⟩
def t19996 : Card gx false := ⟨Group259.side19996,Group259.side19996_sound⟩
def t19997 : Card gx false := ⟨Group259.side19997,Group259.side19997_sound⟩
def t19998 : Card gx false := ⟨Group259.side19998,Group259.side19998_sound⟩
def t19999 : Card gx false := ⟨Group259.side19999,Group259.side19999_sound⟩
def t20000 : Card gx false := ⟨Group259.side20000,Group259.side20000_sound⟩
def t20001 : Card gx false := ⟨Group259.side20001,Group259.side20001_sound⟩
def t20002 : Card gx false := ⟨Group259.side20002,Group259.side20002_sound⟩
def t20003 : Card gx false := ⟨Group259.side20003,Group259.side20003_sound⟩
def t20004 : Card gx false := ⟨Group260.side20004,Group260.side20004_sound⟩
def t20005 : Card gx false := ⟨Group260.side20005,Group260.side20005_sound⟩
def t18479 : Card gy true := ⟨Group240.side18479,Group240.side18479_sound⟩
def t18480 : Card gy true := ⟨Group240.side18480,Group240.side18480_sound⟩
def t20006 : Card gx false := ⟨Group260.side20006,Group260.side20006_sound⟩
def t20007 : Card gx false := ⟨Group260.side20007,Group260.side20007_sound⟩
def t20008 : Card gx false := ⟨Group260.side20008,Group260.side20008_sound⟩
def t20009 : Card gx false := ⟨Group260.side20009,Group260.side20009_sound⟩
def t20010 : Card gx false := ⟨Group260.side20010,Group260.side20010_sound⟩
def t20011 : Card gx false := ⟨Group260.side20011,Group260.side20011_sound⟩
def t18434 : Card gy true := ⟨Group239.side18434,Group239.side18434_sound⟩
def t18435 : Card gy true := ⟨Group239.side18435,Group239.side18435_sound⟩
def t20012 : Card gx false := ⟨Group260.side20012,Group260.side20012_sound⟩
def t20013 : Card gx false := ⟨Group260.side20013,Group260.side20013_sound⟩
def t18450 : Card gy true := ⟨Group240.side18450,Group240.side18450_sound⟩
def t18451 : Card gy true := ⟨Group240.side18451,Group240.side18451_sound⟩
def t18442 : Card gy true := ⟨Group240.side18442,Group240.side18442_sound⟩
def t18443 : Card gy true := ⟨Group240.side18443,Group240.side18443_sound⟩
def t18444 : Card gy true := ⟨Group240.side18444,Group240.side18444_sound⟩
def t18445 : Card gy true := ⟨Group240.side18445,Group240.side18445_sound⟩
def t18446 : Card gy true := ⟨Group240.side18446,Group240.side18446_sound⟩
def t18447 : Card gy true := ⟨Group240.side18447,Group240.side18447_sound⟩
def t20014 : Card gx false := ⟨Group260.side20014,Group260.side20014_sound⟩
def t20015 : Card gx false := ⟨Group260.side20015,Group260.side20015_sound⟩
def t18454 : Card gy true := ⟨Group240.side18454,Group240.side18454_sound⟩
def t18455 : Card gy true := ⟨Group240.side18455,Group240.side18455_sound⟩
def t18452 : Card gy true := ⟨Group240.side18452,Group240.side18452_sound⟩
def t18453 : Card gy true := ⟨Group240.side18453,Group240.side18453_sound⟩
def t20016 : Card gx false := ⟨Group260.side20016,Group260.side20016_sound⟩
def t20017 : Card gx false := ⟨Group260.side20017,Group260.side20017_sound⟩
def t18456 : Card gy true := ⟨Group240.side18456,Group240.side18456_sound⟩
def t18457 : Card gy true := ⟨Group240.side18457,Group240.side18457_sound⟩
def t20018 : Card gx false := ⟨Group260.side20018,Group260.side20018_sound⟩
def t20019 : Card gx false := ⟨Group260.side20019,Group260.side20019_sound⟩
def t18460 : Card gy true := ⟨Group240.side18460,Group240.side18460_sound⟩
def t18462 : Card gy true := ⟨Group240.side18462,Group240.side18462_sound⟩
def t20020 : Card gx false := ⟨Group260.side20020,Group260.side20020_sound⟩
def t20021 : Card gx false := ⟨Group260.side20021,Group260.side20021_sound⟩
def t20022 : Card gx false := ⟨Group260.side20022,Group260.side20022_sound⟩
def t20023 : Card gx false := ⟨Group260.side20023,Group260.side20023_sound⟩
def t18437 : Card gy true := ⟨Group239.side18437,Group239.side18437_sound⟩
def t18439 : Card gy true := ⟨Group239.side18439,Group239.side18439_sound⟩
def t20024 : Card gx false := ⟨Group260.side20024,Group260.side20024_sound⟩
def t20025 : Card gx false := ⟨Group260.side20025,Group260.side20025_sound⟩
def t20026 : Card gx false := ⟨Group260.side20026,Group260.side20026_sound⟩
def t20027 : Card gx false := ⟨Group260.side20027,Group260.side20027_sound⟩
def t20028 : Card gx false := ⟨Group260.side20028,Group260.side20028_sound⟩
def t20029 : Card gx false := ⟨Group260.side20029,Group260.side20029_sound⟩
def t20030 : Card gx false := ⟨Group260.side20030,Group260.side20030_sound⟩
def t20031 : Card gx false := ⟨Group260.side20031,Group260.side20031_sound⟩
def t20032 : Card gx false := ⟨Group260.side20032,Group260.side20032_sound⟩
def t20033 : Card gx false := ⟨Group260.side20033,Group260.side20033_sound⟩
def t20034 : Card gx false := ⟨Group260.side20034,Group260.side20034_sound⟩
def t20035 : Card gx false := ⟨Group260.side20035,Group260.side20035_sound⟩
def t20036 : Card gx false := ⟨Group260.side20036,Group260.side20036_sound⟩
def t20037 : Card gx false := ⟨Group260.side20037,Group260.side20037_sound⟩
def t20038 : Card gx false := ⟨Group260.side20038,Group260.side20038_sound⟩
def t20039 : Card gx false := ⟨Group260.side20039,Group260.side20039_sound⟩
def t20040 : Card gx false := ⟨Group260.side20040,Group260.side20040_sound⟩
def t20041 : Card gx false := ⟨Group260.side20041,Group260.side20041_sound⟩
def t20042 : Card gx false := ⟨Group260.side20042,Group260.side20042_sound⟩
def t20043 : Card gx false := ⟨Group260.side20043,Group260.side20043_sound⟩
def t20044 : Card gx false := ⟨Group260.side20044,Group260.side20044_sound⟩
def t20045 : Card gx false := ⟨Group260.side20045,Group260.side20045_sound⟩
def t20046 : Card gx false := ⟨Group260.side20046,Group260.side20046_sound⟩
def t20047 : Card gx false := ⟨Group260.side20047,Group260.side20047_sound⟩
def t20048 : Card gx false := ⟨Group260.side20048,Group260.side20048_sound⟩
def t20049 : Card gx false := ⟨Group260.side20049,Group260.side20049_sound⟩
def t20050 : Card gx false := ⟨Group261.side20050,Group261.side20050_sound⟩
def t20051 : Card gx false := ⟨Group261.side20051,Group261.side20051_sound⟩
def t20052 : Card gx false := ⟨Group261.side20052,Group261.side20052_sound⟩
def t18482 : Card gy true := ⟨Group240.side18482,Group240.side18482_sound⟩
def t20053 : Card gx false := ⟨Group261.side20053,Group261.side20053_sound⟩
def t18484 : Card gy true := ⟨Group240.side18484,Group240.side18484_sound⟩
def t20054 : Card gx false := ⟨Group261.side20054,Group261.side20054_sound⟩
def t20055 : Card gx false := ⟨Group261.side20055,Group261.side20055_sound⟩
def t20056 : Card gx false := ⟨Group261.side20056,Group261.side20056_sound⟩
def t20057 : Card gx false := ⟨Group261.side20057,Group261.side20057_sound⟩
def t20058 : Card gx false := ⟨Group261.side20058,Group261.side20058_sound⟩
def t20059 : Card gx false := ⟨Group261.side20059,Group261.side20059_sound⟩
def t18436 : Card gy true := ⟨Group239.side18436,Group239.side18436_sound⟩
def t18438 : Card gy true := ⟨Group239.side18438,Group239.side18438_sound⟩
def t20060 : Card gx false := ⟨Group261.side20060,Group261.side20060_sound⟩
def t20061 : Card gx false := ⟨Group261.side20061,Group261.side20061_sound⟩
def t20062 : Card gx false := ⟨Group261.side20062,Group261.side20062_sound⟩
def t20063 : Card gx false := ⟨Group261.side20063,Group261.side20063_sound⟩
def t20064 : Card gx false := ⟨Group261.side20064,Group261.side20064_sound⟩
def t20065 : Card gx false := ⟨Group261.side20065,Group261.side20065_sound⟩
def t20066 : Card gx false := ⟨Group261.side20066,Group261.side20066_sound⟩
def t20067 : Card gx false := ⟨Group261.side20067,Group261.side20067_sound⟩
def t20068 : Card gx false := ⟨Group261.side20068,Group261.side20068_sound⟩
def t20069 : Card gx false := ⟨Group261.side20069,Group261.side20069_sound⟩
def t20070 : Card gx false := ⟨Group261.side20070,Group261.side20070_sound⟩
def t20071 : Card gx false := ⟨Group261.side20071,Group261.side20071_sound⟩
def t20072 : Card gx false := ⟨Group261.side20072,Group261.side20072_sound⟩
def t18496 : Card gy true := ⟨Group241.side18496,Group241.side18496_sound⟩
def t18497 : Card gy true := ⟨Group241.side18497,Group241.side18497_sound⟩
def t18623 : Card gy true := ⟨Group242.side18623,Group242.side18623_sound⟩
def t18624 : Card gy true := ⟨Group242.side18624,Group242.side18624_sound⟩
def t18626 : Card gy true := ⟨Group242.side18626,Group242.side18626_sound⟩
def t18627 : Card gy true := ⟨Group242.side18627,Group242.side18627_sound⟩
def t20073 : Card gx false := ⟨Group261.side20073,Group261.side20073_sound⟩
def t20074 : Card gx false := ⟨Group261.side20074,Group261.side20074_sound⟩
def t20075 : Card gx false := ⟨Group261.side20075,Group261.side20075_sound⟩
def t20076 : Card gx false := ⟨Group261.side20076,Group261.side20076_sound⟩
def t20077 : Card gx false := ⟨Group261.side20077,Group261.side20077_sound⟩
def t20078 : Card gx false := ⟨Group261.side20078,Group261.side20078_sound⟩
def t20079 : Card gx false := ⟨Group261.side20079,Group261.side20079_sound⟩
def t20080 : Card gx false := ⟨Group261.side20080,Group261.side20080_sound⟩
def t20081 : Card gy true := ⟨Group261.side20081,Group261.side20081_sound⟩
def t20082 : Card gy true := ⟨Group261.side20082,Group261.side20082_sound⟩
def t20083 : Card gx false := ⟨Group261.side20083,Group261.side20083_sound⟩
def t20084 : Card gx false := ⟨Group261.side20084,Group261.side20084_sound⟩
def t20085 : Card gy true := ⟨Group261.side20085,Group261.side20085_sound⟩
def t20086 : Card gy true := ⟨Group261.side20086,Group261.side20086_sound⟩
def t20087 : Card gx false := ⟨Group261.side20087,Group261.side20087_sound⟩
def t20088 : Card gx false := ⟨Group261.side20088,Group261.side20088_sound⟩
def t20089 : Card gx false := ⟨Group261.side20089,Group261.side20089_sound⟩
def t20090 : Card gx false := ⟨Group261.side20090,Group261.side20090_sound⟩
def t20091 : Card gy true := ⟨Group261.side20091,Group261.side20091_sound⟩
def t20092 : Card gy true := ⟨Group261.side20092,Group261.side20092_sound⟩
def t20093 : Card gy true := ⟨Group261.side20093,Group261.side20093_sound⟩
def t20094 : Card gy true := ⟨Group262.side20094,Group262.side20094_sound⟩
def t18768 : Card gy true := ⟨Group244.side18768,Group244.side18768_sound⟩
def t18769 : Card gy true := ⟨Group244.side18769,Group244.side18769_sound⟩
def t20095 : Card gy true := ⟨Group262.side20095,Group262.side20095_sound⟩
def t20096 : Card gy true := ⟨Group262.side20096,Group262.side20096_sound⟩
def t20097 : Card gx false := ⟨Group262.side20097,Group262.side20097_sound⟩
def t20098 : Card gx false := ⟨Group262.side20098,Group262.side20098_sound⟩
def t20099 : Card gx false := ⟨Group262.side20099,Group262.side20099_sound⟩
def t20100 : Card gx false := ⟨Group262.side20100,Group262.side20100_sound⟩
def t20101 : Card gy true := ⟨Group262.side20101,Group262.side20101_sound⟩
def t20102 : Card gy true := ⟨Group262.side20102,Group262.side20102_sound⟩
def t20103 : Card gx false := ⟨Group262.side20103,Group262.side20103_sound⟩
def t20104 : Card gx false := ⟨Group262.side20104,Group262.side20104_sound⟩
def t18512 : Card gy true := ⟨Group241.side18512,Group241.side18512_sound⟩
def t18513 : Card gy true := ⟨Group241.side18513,Group241.side18513_sound⟩
def t20105 : Card gx false := ⟨Group262.side20105,Group262.side20105_sound⟩
def t20106 : Card gx false := ⟨Group262.side20106,Group262.side20106_sound⟩
def t20107 : Card gx false := ⟨Group262.side20107,Group262.side20107_sound⟩
def t20108 : Card gx false := ⟨Group262.side20108,Group262.side20108_sound⟩
def t18764 : Card gy true := ⟨Group244.side18764,Group244.side18764_sound⟩
def t18765 : Card gy true := ⟨Group244.side18765,Group244.side18765_sound⟩
def t20109 : Card gy true := ⟨Group262.side20109,Group262.side20109_sound⟩
def t20110 : Card gy true := ⟨Group262.side20110,Group262.side20110_sound⟩
def t20111 : Card gy true := ⟨Group262.side20111,Group262.side20111_sound⟩
def t20112 : Card gy true := ⟨Group262.side20112,Group262.side20112_sound⟩
def t20113 : Card gy true := ⟨Group262.side20113,Group262.side20113_sound⟩
def t20114 : Card gy true := ⟨Group262.side20114,Group262.side20114_sound⟩
def t20115 : Card gy true := ⟨Group262.side20115,Group262.side20115_sound⟩
def t20116 : Card gy true := ⟨Group262.side20116,Group262.side20116_sound⟩
def t20117 : Card gy true := ⟨Group262.side20117,Group262.side20117_sound⟩
def t20118 : Card gy true := ⟨Group262.side20118,Group262.side20118_sound⟩
def t18785 : Card gy true := ⟨Group245.side18785,Group245.side18785_sound⟩
def t18786 : Card gy true := ⟨Group245.side18786,Group245.side18786_sound⟩
def t20119 : Card gx false := ⟨Group262.side20119,Group262.side20119_sound⟩
def t20120 : Card gx false := ⟨Group262.side20120,Group262.side20120_sound⟩
def t20121 : Card gx false := ⟨Group262.side20121,Group262.side20121_sound⟩
def t20122 : Card gx false := ⟨Group262.side20122,Group262.side20122_sound⟩
def t20123 : Card gx false := ⟨Group262.side20123,Group262.side20123_sound⟩
def t20124 : Card gx false := ⟨Group262.side20124,Group262.side20124_sound⟩
def t18766 : Card gy true := ⟨Group244.side18766,Group244.side18766_sound⟩
def t18767 : Card gy true := ⟨Group244.side18767,Group244.side18767_sound⟩
def t20125 : Card gx false := ⟨Group262.side20125,Group262.side20125_sound⟩
def t20126 : Card gx false := ⟨Group262.side20126,Group262.side20126_sound⟩
def t20127 : Card gx false := ⟨Group262.side20127,Group262.side20127_sound⟩
def t20128 : Card gx false := ⟨Group262.side20128,Group262.side20128_sound⟩
def t20129 : Card gx false := ⟨Group262.side20129,Group262.side20129_sound⟩
def t20130 : Card gx false := ⟨Group262.side20130,Group262.side20130_sound⟩
def t18514 : Card gy true := ⟨Group241.side18514,Group241.side18514_sound⟩
def t18515 : Card gy true := ⟨Group241.side18515,Group241.side18515_sound⟩
def t20131 : Card gx false := ⟨Group262.side20131,Group262.side20131_sound⟩
def t20132 : Card gx false := ⟨Group262.side20132,Group262.side20132_sound⟩
def t20133 : Card gx false := ⟨Group262.side20133,Group262.side20133_sound⟩
def t20134 : Card gx false := ⟨Group262.side20134,Group262.side20134_sound⟩
def t20135 : Card gx false := ⟨Group262.side20135,Group262.side20135_sound⟩
def t20136 : Card gx false := ⟨Group262.side20136,Group262.side20136_sound⟩
def t20137 : Card gx false := ⟨Group262.side20137,Group262.side20137_sound⟩
def t20138 : Card gx false := ⟨Group262.side20138,Group262.side20138_sound⟩
def t20139 : Card gx false := ⟨Group262.side20139,Group262.side20139_sound⟩
def t20140 : Card gx false := ⟨Group262.side20140,Group262.side20140_sound⟩
def t20141 : Card gx false := ⟨Group262.side20141,Group262.side20141_sound⟩
def t20142 : Card gx false := ⟨Group262.side20142,Group262.side20142_sound⟩
def t20143 : Card gx false := ⟨Group262.side20143,Group262.side20143_sound⟩
def t20144 : Card gx false := ⟨Group262.side20144,Group262.side20144_sound⟩
def t20145 : Card gx false := ⟨Group262.side20145,Group262.side20145_sound⟩
def t20146 : Card gx false := ⟨Group262.side20146,Group262.side20146_sound⟩
def t20147 : Card gx false := ⟨Group262.side20147,Group262.side20147_sound⟩
def t20148 : Card gx false := ⟨Group262.side20148,Group262.side20148_sound⟩
def t20149 : Card gx false := ⟨Group262.side20149,Group262.side20149_sound⟩
def t20150 : Card gx false := ⟨Group262.side20150,Group262.side20150_sound⟩
def t20151 : Card gx false := ⟨Group262.side20151,Group262.side20151_sound⟩
def t20152 : Card gx false := ⟨Group262.side20152,Group262.side20152_sound⟩
def t20153 : Card gx false := ⟨Group262.side20153,Group262.side20153_sound⟩
def t20154 : Card gx false := ⟨Group262.side20154,Group262.side20154_sound⟩
def t20155 : Card gx false := ⟨Group262.side20155,Group262.side20155_sound⟩
def t20156 : Card gx false := ⟨Group262.side20156,Group262.side20156_sound⟩
def t20157 : Card gx false := ⟨Group263.side20157,Group263.side20157_sound⟩
def t20158 : Card gx false := ⟨Group263.side20158,Group263.side20158_sound⟩
def t20159 : Card gx false := ⟨Group263.side20159,Group263.side20159_sound⟩
def t20160 : Card gx false := ⟨Group263.side20160,Group263.side20160_sound⟩
def t20161 : Card gx false := ⟨Group263.side20161,Group263.side20161_sound⟩
def t20162 : Card gx false := ⟨Group263.side20162,Group263.side20162_sound⟩
def t18466 : Card gy true := ⟨Group240.side18466,Group240.side18466_sound⟩
def t18467 : Card gy true := ⟨Group240.side18467,Group240.side18467_sound⟩
def t20163 : Card gx false := ⟨Group263.side20163,Group263.side20163_sound⟩
def t20164 : Card gx false := ⟨Group263.side20164,Group263.side20164_sound⟩
def t20165 : Card gx false := ⟨Group263.side20165,Group263.side20165_sound⟩
def t20166 : Card gx false := ⟨Group263.side20166,Group263.side20166_sound⟩
def t20167 : Card gx false := ⟨Group263.side20167,Group263.side20167_sound⟩
def t20168 : Card gx false := ⟨Group263.side20168,Group263.side20168_sound⟩
def t18574 : Card gy true := ⟨Group242.side18574,Group242.side18574_sound⟩
def t18575 : Card gy true := ⟨Group242.side18575,Group242.side18575_sound⟩
def t20169 : Card gx false := ⟨Group263.side20169,Group263.side20169_sound⟩
def t20170 : Card gx false := ⟨Group263.side20170,Group263.side20170_sound⟩
def t20171 : Card gx false := ⟨Group263.side20171,Group263.side20171_sound⟩
def t20172 : Card gx false := ⟨Group263.side20172,Group263.side20172_sound⟩
def t20173 : Card gx false := ⟨Group263.side20173,Group263.side20173_sound⟩
def t20174 : Card gx false := ⟨Group263.side20174,Group263.side20174_sound⟩
def t20175 : Card gx false := ⟨Group263.side20175,Group263.side20175_sound⟩
def t20176 : Card gx false := ⟨Group263.side20176,Group263.side20176_sound⟩
def t20177 : Card gx false := ⟨Group263.side20177,Group263.side20177_sound⟩
def t20178 : Card gx false := ⟨Group263.side20178,Group263.side20178_sound⟩
def t20179 : Card gx false := ⟨Group263.side20179,Group263.side20179_sound⟩
def t20180 : Card gx false := ⟨Group263.side20180,Group263.side20180_sound⟩
def t20181 : Card gx false := ⟨Group263.side20181,Group263.side20181_sound⟩
def t20182 : Card gx false := ⟨Group263.side20182,Group263.side20182_sound⟩
def t20183 : Card gx false := ⟨Group263.side20183,Group263.side20183_sound⟩
def t20184 : Card gx false := ⟨Group263.side20184,Group263.side20184_sound⟩
def t20185 : Card gx false := ⟨Group263.side20185,Group263.side20185_sound⟩
def t20186 : Card gx false := ⟨Group263.side20186,Group263.side20186_sound⟩
def t20187 : Card gx false := ⟨Group263.side20187,Group263.side20187_sound⟩
def t20188 : Card gx false := ⟨Group263.side20188,Group263.side20188_sound⟩
def t20189 : Card gx false := ⟨Group263.side20189,Group263.side20189_sound⟩
def t20190 : Card gx false := ⟨Group263.side20190,Group263.side20190_sound⟩
def t18648 : Card gy true := ⟨Group243.side18648,Group243.side18648_sound⟩
def t18649 : Card gy true := ⟨Group243.side18649,Group243.side18649_sound⟩
def t20191 : Card gx false := ⟨Group263.side20191,Group263.side20191_sound⟩
def t20192 : Card gx false := ⟨Group263.side20192,Group263.side20192_sound⟩
def t20193 : Card gx false := ⟨Group263.side20193,Group263.side20193_sound⟩
def t20194 : Card gx false := ⟨Group263.side20194,Group263.side20194_sound⟩
def t20195 : Card gx false := ⟨Group263.side20195,Group263.side20195_sound⟩
def t20196 : Card gx false := ⟨Group263.side20196,Group263.side20196_sound⟩
def t18650 : Card gy true := ⟨Group243.side18650,Group243.side18650_sound⟩
def t18651 : Card gy true := ⟨Group243.side18651,Group243.side18651_sound⟩
def t20197 : Card gx false := ⟨Group263.side20197,Group263.side20197_sound⟩
def t20198 : Card gx false := ⟨Group263.side20198,Group263.side20198_sound⟩
def t20199 : Card gx false := ⟨Group263.side20199,Group263.side20199_sound⟩
def t20200 : Card gy true := ⟨Group263.side20200,Group263.side20200_sound⟩
def t20201 : Card gy true := ⟨Group263.side20201,Group263.side20201_sound⟩
def t20202 : Card gx false := ⟨Group263.side20202,Group263.side20202_sound⟩
def t18593 : Card gy true := ⟨Group242.side18593,Group242.side18593_sound⟩
def t18594 : Card gy true := ⟨Group242.side18594,Group242.side18594_sound⟩
def t18533 : Card gy true := ⟨Group241.side18533,Group241.side18533_sound⟩
def t18534 : Card gy true := ⟨Group241.side18534,Group241.side18534_sound⟩
def t20203 : Card gx false := ⟨Group263.side20203,Group263.side20203_sound⟩
def t20204 : Card gx false := ⟨Group263.side20204,Group263.side20204_sound⟩
def t20205 : Card gx false := ⟨Group263.side20205,Group263.side20205_sound⟩
def t20206 : Card gx false := ⟨Group263.side20206,Group263.side20206_sound⟩
def t20207 : Card gx false := ⟨Group263.side20207,Group263.side20207_sound⟩
def t20208 : Card gx false := ⟨Group263.side20208,Group263.side20208_sound⟩
def t20209 : Card gx false := ⟨Group263.side20209,Group263.side20209_sound⟩
def t20210 : Card gy true := ⟨Group263.side20210,Group263.side20210_sound⟩
def t20211 : Card gy true := ⟨Group263.side20211,Group263.side20211_sound⟩
def t20212 : Card gx false := ⟨Group263.side20212,Group263.side20212_sound⟩
def t20213 : Card gx false := ⟨Group263.side20213,Group263.side20213_sound⟩
def t20214 : Card gx false := ⟨Group263.side20214,Group263.side20214_sound⟩
def t20215 : Card gx false := ⟨Group263.side20215,Group263.side20215_sound⟩
def t20216 : Card gx false := ⟨Group263.side20216,Group263.side20216_sound⟩
def t20217 : Card gx false := ⟨Group263.side20217,Group263.side20217_sound⟩
def t20218 : Card gx false := ⟨Group263.side20218,Group263.side20218_sound⟩
def t20219 : Card gx false := ⟨Group263.side20219,Group263.side20219_sound⟩
def t20220 : Card gx false := ⟨Group263.side20220,Group263.side20220_sound⟩
def t20221 : Card gx false := ⟨Group263.side20221,Group263.side20221_sound⟩
def t20222 : Card gx false := ⟨Group264.side20222,Group264.side20222_sound⟩
def t20223 : Card gx false := ⟨Group264.side20223,Group264.side20223_sound⟩
def t20224 : Card gx false := ⟨Group264.side20224,Group264.side20224_sound⟩
def t20225 : Card gx false := ⟨Group264.side20225,Group264.side20225_sound⟩
def t20226 : Card gx false := ⟨Group264.side20226,Group264.side20226_sound⟩
def t20227 : Card gx false := ⟨Group264.side20227,Group264.side20227_sound⟩
def t20228 : Card gx false := ⟨Group264.side20228,Group264.side20228_sound⟩
def t20229 : Card gx false := ⟨Group264.side20229,Group264.side20229_sound⟩
def t20230 : Card gx false := ⟨Group264.side20230,Group264.side20230_sound⟩
def t20231 : Card gx false := ⟨Group264.side20231,Group264.side20231_sound⟩
def t20232 : Card gx false := ⟨Group264.side20232,Group264.side20232_sound⟩
def t20233 : Card gx false := ⟨Group264.side20233,Group264.side20233_sound⟩
def t20234 : Card gx false := ⟨Group264.side20234,Group264.side20234_sound⟩
def t20235 : Card gx false := ⟨Group264.side20235,Group264.side20235_sound⟩
def t20236 : Card gx false := ⟨Group264.side20236,Group264.side20236_sound⟩
def t20237 : Card gx false := ⟨Group264.side20237,Group264.side20237_sound⟩
def t20238 : Card gx false := ⟨Group264.side20238,Group264.side20238_sound⟩
def t18610 : Card gy true := ⟨Group242.side18610,Group242.side18610_sound⟩
def t18611 : Card gy true := ⟨Group242.side18611,Group242.side18611_sound⟩
def t18620 : Card gy true := ⟨Group242.side18620,Group242.side18620_sound⟩
def t18621 : Card gy true := ⟨Group242.side18621,Group242.side18621_sound⟩
def t18618 : Card gy true := ⟨Group242.side18618,Group242.side18618_sound⟩
def t18619 : Card gy true := ⟨Group242.side18619,Group242.side18619_sound⟩
def t20239 : Card gx false := ⟨Group264.side20239,Group264.side20239_sound⟩
def t20240 : Card gx false := ⟨Group264.side20240,Group264.side20240_sound⟩
def t18749 : Card gy true := ⟨Group244.side18749,Group244.side18749_sound⟩
def t18750 : Card gy true := ⟨Group244.side18750,Group244.side18750_sound⟩
def t20241 : Card gx false := ⟨Group264.side20241,Group264.side20241_sound⟩
def t20242 : Card gx false := ⟨Group264.side20242,Group264.side20242_sound⟩
def t18548 : Card gy true := ⟨Group241.side18548,Group241.side18548_sound⟩
def t18549 : Card gy true := ⟨Group241.side18549,Group241.side18549_sound⟩
def t20243 : Card gy true := ⟨Group264.side20243,Group264.side20243_sound⟩
def t20244 : Card gy true := ⟨Group264.side20244,Group264.side20244_sound⟩
def t18756 : Card gy true := ⟨Group244.side18756,Group244.side18756_sound⟩
def t18757 : Card gy true := ⟨Group244.side18757,Group244.side18757_sound⟩
def t20245 : Card gx false := ⟨Group264.side20245,Group264.side20245_sound⟩
def t20246 : Card gx false := ⟨Group264.side20246,Group264.side20246_sound⟩
def t20247 : Card gx false := ⟨Group264.side20247,Group264.side20247_sound⟩
def t20248 : Card gx false := ⟨Group264.side20248,Group264.side20248_sound⟩
def t20249 : Card gx false := ⟨Group264.side20249,Group264.side20249_sound⟩
def t20250 : Card gx false := ⟨Group264.side20250,Group264.side20250_sound⟩
def t20251 : Card gx false := ⟨Group264.side20251,Group264.side20251_sound⟩
def t20252 : Card gx false := ⟨Group264.side20252,Group264.side20252_sound⟩
def t20253 : Card gx false := ⟨Group264.side20253,Group264.side20253_sound⟩
def t20254 : Card gx false := ⟨Group264.side20254,Group264.side20254_sound⟩
def t20255 : Card gx false := ⟨Group264.side20255,Group264.side20255_sound⟩
def t20256 : Card gx false := ⟨Group264.side20256,Group264.side20256_sound⟩
def t20257 : Card gx false := ⟨Group264.side20257,Group264.side20257_sound⟩
def t20258 : Card gx false := ⟨Group264.side20258,Group264.side20258_sound⟩
def t20259 : Card gx false := ⟨Group264.side20259,Group264.side20259_sound⟩
def t20260 : Card gx false := ⟨Group264.side20260,Group264.side20260_sound⟩
def t20261 : Card gx false := ⟨Group264.side20261,Group264.side20261_sound⟩
def t20262 : Card gx false := ⟨Group264.side20262,Group264.side20262_sound⟩
def t20263 : Card gx false := ⟨Group264.side20263,Group264.side20263_sound⟩
def t20264 : Card gx false := ⟨Group264.side20264,Group264.side20264_sound⟩
def t20265 : Card gx false := ⟨Group264.side20265,Group264.side20265_sound⟩
def t20266 : Card gx false := ⟨Group264.side20266,Group264.side20266_sound⟩
def t20267 : Card gx false := ⟨Group264.side20267,Group264.side20267_sound⟩
def t20268 : Card gx false := ⟨Group264.side20268,Group264.side20268_sound⟩
def t20269 : Card gx false := ⟨Group264.side20269,Group264.side20269_sound⟩
def t20270 : Card gx false := ⟨Group264.side20270,Group264.side20270_sound⟩
def t20271 : Card gx false := ⟨Group264.side20271,Group264.side20271_sound⟩
def t20272 : Card gx false := ⟨Group264.side20272,Group264.side20272_sound⟩
def t20273 : Card gx false := ⟨Group264.side20273,Group264.side20273_sound⟩
def t20274 : Card gx false := ⟨Group264.side20274,Group264.side20274_sound⟩
def t20275 : Card gx false := ⟨Group264.side20275,Group264.side20275_sound⟩
def t20276 : Card gx false := ⟨Group264.side20276,Group264.side20276_sound⟩
def t20277 : Card gx false := ⟨Group264.side20277,Group264.side20277_sound⟩
def t20278 : Card gx false := ⟨Group264.side20278,Group264.side20278_sound⟩
def t20279 : Card gx false := ⟨Group264.side20279,Group264.side20279_sound⟩
def t20280 : Card gx false := ⟨Group264.side20280,Group264.side20280_sound⟩
def t20281 : Card gx false := ⟨Group264.side20281,Group264.side20281_sound⟩
def t20282 : Card gx false := ⟨Group264.side20282,Group264.side20282_sound⟩
def t20283 : Card gx false := ⟨Group264.side20283,Group264.side20283_sound⟩
def t20284 : Card gx false := ⟨Group264.side20284,Group264.side20284_sound⟩
def t20285 : Card gx false := ⟨Group264.side20285,Group264.side20285_sound⟩
def t20286 : Card gx false := ⟨Group264.side20286,Group264.side20286_sound⟩
def t20287 : Card gx false := ⟨Group264.side20287,Group264.side20287_sound⟩
def t20288 : Card gx false := ⟨Group264.side20288,Group264.side20288_sound⟩
def t20289 : Card gx false := ⟨Group264.side20289,Group264.side20289_sound⟩
def t20290 : Card gx false := ⟨Group264.side20290,Group264.side20290_sound⟩
def t20291 : Card gx false := ⟨Group264.side20291,Group264.side20291_sound⟩
def t20292 : Card gx false := ⟨Group264.side20292,Group264.side20292_sound⟩
def t20293 : Card gx false := ⟨Group264.side20293,Group264.side20293_sound⟩
def t20294 : Card gx false := ⟨Group264.side20294,Group264.side20294_sound⟩
def t20295 : Card gx false := ⟨Group264.side20295,Group264.side20295_sound⟩
def t20296 : Card gx false := ⟨Group265.side20296,Group265.side20296_sound⟩
def t20297 : Card gx false := ⟨Group265.side20297,Group265.side20297_sound⟩
def t20298 : Card gx false := ⟨Group265.side20298,Group265.side20298_sound⟩
def t20299 : Card gx false := ⟨Group265.side20299,Group265.side20299_sound⟩
def t20300 : Card gx false := ⟨Group265.side20300,Group265.side20300_sound⟩
def t20301 : Card gx false := ⟨Group265.side20301,Group265.side20301_sound⟩
def t20302 : Card gx false := ⟨Group265.side20302,Group265.side20302_sound⟩
def t20303 : Card gx false := ⟨Group265.side20303,Group265.side20303_sound⟩
def t20304 : Card gx false := ⟨Group265.side20304,Group265.side20304_sound⟩
def t20305 : Card gx false := ⟨Group265.side20305,Group265.side20305_sound⟩
def t20306 : Card gx false := ⟨Group265.side20306,Group265.side20306_sound⟩
def t20307 : Card gx false := ⟨Group265.side20307,Group265.side20307_sound⟩
def t20308 : Card gx false := ⟨Group265.side20308,Group265.side20308_sound⟩
def t20309 : Card gx false := ⟨Group265.side20309,Group265.side20309_sound⟩
def t20310 : Card gx false := ⟨Group265.side20310,Group265.side20310_sound⟩
def t20311 : Card gx false := ⟨Group265.side20311,Group265.side20311_sound⟩
def t20312 : Card gx false := ⟨Group265.side20312,Group265.side20312_sound⟩
def t20313 : Card gx false := ⟨Group265.side20313,Group265.side20313_sound⟩
def t20314 : Card gx false := ⟨Group265.side20314,Group265.side20314_sound⟩
def t20315 : Card gx false := ⟨Group265.side20315,Group265.side20315_sound⟩
def t20316 : Card gx false := ⟨Group265.side20316,Group265.side20316_sound⟩
def t20317 : Card gx false := ⟨Group265.side20317,Group265.side20317_sound⟩
def t20318 : Card gx false := ⟨Group265.side20318,Group265.side20318_sound⟩
def t20319 : Card gx false := ⟨Group265.side20319,Group265.side20319_sound⟩
def t20320 : Card gx false := ⟨Group265.side20320,Group265.side20320_sound⟩
def t20321 : Card gx false := ⟨Group265.side20321,Group265.side20321_sound⟩
def t20322 : Card gx false := ⟨Group265.side20322,Group265.side20322_sound⟩
def t20323 : Card gx false := ⟨Group265.side20323,Group265.side20323_sound⟩
def t20324 : Card gx false := ⟨Group265.side20324,Group265.side20324_sound⟩
def t20325 : Card gx false := ⟨Group265.side20325,Group265.side20325_sound⟩
def t20326 : Card gx false := ⟨Group265.side20326,Group265.side20326_sound⟩
def t20327 : Card gx false := ⟨Group265.side20327,Group265.side20327_sound⟩
def t20328 : Card gx false := ⟨Group265.side20328,Group265.side20328_sound⟩
def t20329 : Card gx false := ⟨Group265.side20329,Group265.side20329_sound⟩
def t20330 : Card gx false := ⟨Group265.side20330,Group265.side20330_sound⟩
def t20331 : Card gx false := ⟨Group265.side20331,Group265.side20331_sound⟩
def t20332 : Card gx false := ⟨Group265.side20332,Group265.side20332_sound⟩
def t20333 : Card gx false := ⟨Group265.side20333,Group265.side20333_sound⟩
def t20334 : Card gx false := ⟨Group265.side20334,Group265.side20334_sound⟩
def t20335 : Card gx false := ⟨Group265.side20335,Group265.side20335_sound⟩
def t20336 : Card gx false := ⟨Group265.side20336,Group265.side20336_sound⟩
def t20337 : Card gx false := ⟨Group265.side20337,Group265.side20337_sound⟩
def t20338 : Card gx false := ⟨Group265.side20338,Group265.side20338_sound⟩
def t20339 : Card gx false := ⟨Group265.side20339,Group265.side20339_sound⟩
def t20340 : Card gx false := ⟨Group265.side20340,Group265.side20340_sound⟩
def t20341 : Card gx false := ⟨Group265.side20341,Group265.side20341_sound⟩
def t20342 : Card gx false := ⟨Group265.side20342,Group265.side20342_sound⟩
def t18617 : Card gy true := ⟨Group242.side18617,Group242.side18617_sound⟩
def t20343 : Card gx false := ⟨Group265.side20343,Group265.side20343_sound⟩
def t20344 : Card gx false := ⟨Group265.side20344,Group265.side20344_sound⟩
def t20345 : Card gx false := ⟨Group265.side20345,Group265.side20345_sound⟩
def t18616 : Card gy true := ⟨Group242.side18616,Group242.side18616_sound⟩
def t20346 : Card gx false := ⟨Group265.side20346,Group265.side20346_sound⟩
def t20347 : Card gx false := ⟨Group265.side20347,Group265.side20347_sound⟩
def t20348 : Card gx false := ⟨Group265.side20348,Group265.side20348_sound⟩
def t20349 : Card gx false := ⟨Group265.side20349,Group265.side20349_sound⟩
def t20350 : Card gx false := ⟨Group265.side20350,Group265.side20350_sound⟩
def t20351 : Card gx false := ⟨Group265.side20351,Group265.side20351_sound⟩
def t20352 : Card gx false := ⟨Group265.side20352,Group265.side20352_sound⟩
def t20353 : Card gx false := ⟨Group265.side20353,Group265.side20353_sound⟩
def t18554 : Card gy true := ⟨Group241.side18554,Group241.side18554_sound⟩
def t18555 : Card gy true := ⟨Group241.side18555,Group241.side18555_sound⟩
def t18556 : Card gy true := ⟨Group241.side18556,Group241.side18556_sound⟩
def t18557 : Card gy true := ⟨Group241.side18557,Group241.side18557_sound⟩
def t18787 : Card gy true := ⟨Group245.side18787,Group245.side18787_sound⟩
def t18788 : Card gy true := ⟨Group245.side18788,Group245.side18788_sound⟩
def t18789 : Card gy true := ⟨Group245.side18789,Group245.side18789_sound⟩
def t18790 : Card gy true := ⟨Group245.side18790,Group245.side18790_sound⟩
def t20354 : Card gx false := ⟨Group265.side20354,Group265.side20354_sound⟩
def t20355 : Card gx false := ⟨Group265.side20355,Group265.side20355_sound⟩
def t20356 : Card gx false := ⟨Group265.side20356,Group265.side20356_sound⟩
def t20357 : Card gx false := ⟨Group265.side20357,Group265.side20357_sound⟩
def t18772 : Card gy true := ⟨Group244.side18772,Group244.side18772_sound⟩
def t18773 : Card gy true := ⟨Group244.side18773,Group244.side18773_sound⟩
def t20358 : Card gx false := ⟨Group265.side20358,Group265.side20358_sound⟩
def t18770 : Card gy true := ⟨Group244.side18770,Group244.side18770_sound⟩
def t18771 : Card gy true := ⟨Group244.side18771,Group244.side18771_sound⟩
def t18774 : Card gy true := ⟨Group244.side18774,Group244.side18774_sound⟩
def t18775 : Card gy true := ⟨Group244.side18775,Group244.side18775_sound⟩
def t18776 : Card gy true := ⟨Group245.side18776,Group245.side18776_sound⟩
def t18777 : Card gy true := ⟨Group245.side18777,Group245.side18777_sound⟩
def t20359 : Card gx false := ⟨Group265.side20359,Group265.side20359_sound⟩
def t20360 : Card gx false := ⟨Group265.side20360,Group265.side20360_sound⟩
def t18778 : Card gy true := ⟨Group245.side18778,Group245.side18778_sound⟩
def t18779 : Card gy true := ⟨Group245.side18779,Group245.side18779_sound⟩
def t20361 : Card gx false := ⟨Group265.side20361,Group265.side20361_sound⟩
def t20362 : Card gx false := ⟨Group265.side20362,Group265.side20362_sound⟩
def t20363 : Card gx false := ⟨Group265.side20363,Group265.side20363_sound⟩
def t20364 : Card gx false := ⟨Group265.side20364,Group265.side20364_sound⟩
def t20365 : Card gx false := ⟨Group266.side20365,Group266.side20365_sound⟩
def t20366 : Card gx false := ⟨Group266.side20366,Group266.side20366_sound⟩
def t20367 : Card gx false := ⟨Group266.side20367,Group266.side20367_sound⟩
def t20368 : Card gx false := ⟨Group266.side20368,Group266.side20368_sound⟩
def t20369 : Card gx false := ⟨Group266.side20369,Group266.side20369_sound⟩
def t20370 : Card gx false := ⟨Group266.side20370,Group266.side20370_sound⟩
def t20371 : Card gx false := ⟨Group266.side20371,Group266.side20371_sound⟩
def t20372 : Card gx false := ⟨Group266.side20372,Group266.side20372_sound⟩
def t20373 : Card gx false := ⟨Group266.side20373,Group266.side20373_sound⟩
def t20374 : Card gx false := ⟨Group266.side20374,Group266.side20374_sound⟩
def t20375 : Card gx false := ⟨Group266.side20375,Group266.side20375_sound⟩
def t20376 : Card gx false := ⟨Group266.side20376,Group266.side20376_sound⟩
def t20377 : Card gx false := ⟨Group266.side20377,Group266.side20377_sound⟩
def t20378 : Card gx false := ⟨Group266.side20378,Group266.side20378_sound⟩
def t20379 : Card gx false := ⟨Group266.side20379,Group266.side20379_sound⟩
def t20380 : Card gx false := ⟨Group266.side20380,Group266.side20380_sound⟩
def t20381 : Card gx false := ⟨Group266.side20381,Group266.side20381_sound⟩
def t20382 : Card gx false := ⟨Group266.side20382,Group266.side20382_sound⟩
def t20383 : Card gx false := ⟨Group266.side20383,Group266.side20383_sound⟩
def t20384 : Card gx false := ⟨Group266.side20384,Group266.side20384_sound⟩
def t20385 : Card gx false := ⟨Group266.side20385,Group266.side20385_sound⟩
def t20386 : Card gx false := ⟨Group266.side20386,Group266.side20386_sound⟩
def t20387 : Card gx false := ⟨Group266.side20387,Group266.side20387_sound⟩
def t20388 : Card gx false := ⟨Group266.side20388,Group266.side20388_sound⟩
def t20389 : Card gx false := ⟨Group266.side20389,Group266.side20389_sound⟩
def t20390 : Card gx false := ⟨Group266.side20390,Group266.side20390_sound⟩
def t20391 : Card gx false := ⟨Group266.side20391,Group266.side20391_sound⟩
def t20392 : Card gx false := ⟨Group266.side20392,Group266.side20392_sound⟩
def t20393 : Card gx false := ⟨Group266.side20393,Group266.side20393_sound⟩
def t20394 : Card gx false := ⟨Group266.side20394,Group266.side20394_sound⟩
def t20395 : Card gx false := ⟨Group266.side20395,Group266.side20395_sound⟩
def t20396 : Card gx false := ⟨Group266.side20396,Group266.side20396_sound⟩
def t20397 : Card gx false := ⟨Group266.side20397,Group266.side20397_sound⟩
def t20398 : Card gx false := ⟨Group266.side20398,Group266.side20398_sound⟩
def t20399 : Card gx false := ⟨Group266.side20399,Group266.side20399_sound⟩
def t20400 : Card gx false := ⟨Group266.side20400,Group266.side20400_sound⟩
def t20401 : Card gx false := ⟨Group266.side20401,Group266.side20401_sound⟩
def t20402 : Card gx false := ⟨Group266.side20402,Group266.side20402_sound⟩
def t20403 : Card gx false := ⟨Group266.side20403,Group266.side20403_sound⟩
def t20404 : Card gx false := ⟨Group266.side20404,Group266.side20404_sound⟩
def t20405 : Card gx false := ⟨Group266.side20405,Group266.side20405_sound⟩
def t20406 : Card gx false := ⟨Group266.side20406,Group266.side20406_sound⟩
def t20407 : Card gx false := ⟨Group266.side20407,Group266.side20407_sound⟩
def t20408 : Card gx false := ⟨Group266.side20408,Group266.side20408_sound⟩
def t20409 : Card gx false := ⟨Group266.side20409,Group266.side20409_sound⟩
def t18834 : Card gy true := ⟨Group245.side18834,Group245.side18834_sound⟩
def t20410 : Card gx false := ⟨Group266.side20410,Group266.side20410_sound⟩
def t20411 : Card gx false := ⟨Group266.side20411,Group266.side20411_sound⟩
def t18840 : Card gy true := ⟨Group245.side18840,Group245.side18840_sound⟩
def t20412 : Card gx false := ⟨Group266.side20412,Group266.side20412_sound⟩
def t20413 : Card gx false := ⟨Group266.side20413,Group266.side20413_sound⟩
def t20414 : Card gx false := ⟨Group266.side20414,Group266.side20414_sound⟩
def t20415 : Card gx false := ⟨Group266.side20415,Group266.side20415_sound⟩
def t20416 : Card gx false := ⟨Group266.side20416,Group266.side20416_sound⟩
def t20417 : Card gx false := ⟨Group266.side20417,Group266.side20417_sound⟩
def t20418 : Card gx false := ⟨Group266.side20418,Group266.side20418_sound⟩
def t20419 : Card gx false := ⟨Group266.side20419,Group266.side20419_sound⟩
def t20420 : Card gx false := ⟨Group266.side20420,Group266.side20420_sound⟩
def t20421 : Card gx false := ⟨Group266.side20421,Group266.side20421_sound⟩
def t20422 : Card gx false := ⟨Group266.side20422,Group266.side20422_sound⟩
def t20423 : Card gx false := ⟨Group266.side20423,Group266.side20423_sound⟩
def t20424 : Card gx false := ⟨Group266.side20424,Group266.side20424_sound⟩
def t20425 : Card gx false := ⟨Group266.side20425,Group266.side20425_sound⟩
def t20426 : Card gx false := ⟨Group266.side20426,Group266.side20426_sound⟩
def t20427 : Card gx false := ⟨Group266.side20427,Group266.side20427_sound⟩
def t20428 : Card gx false := ⟨Group266.side20428,Group266.side20428_sound⟩
def t20429 : Card gx false := ⟨Group266.side20429,Group266.side20429_sound⟩
def t18854 : Card gy true := ⟨Group245.side18854,Group245.side18854_sound⟩
def t18855 : Card gy true := ⟨Group245.side18855,Group245.side18855_sound⟩
def t20430 : Card gx false := ⟨Group266.side20430,Group266.side20430_sound⟩
def t20431 : Card gx false := ⟨Group266.side20431,Group266.side20431_sound⟩
def t20432 : Card gx false := ⟨Group266.side20432,Group266.side20432_sound⟩
def t20433 : Card gx false := ⟨Group266.side20433,Group266.side20433_sound⟩
def t20434 : Card gx false := ⟨Group266.side20434,Group266.side20434_sound⟩
def t20435 : Card gx false := ⟨Group266.side20435,Group266.side20435_sound⟩
def t20436 : Card gx false := ⟨Group266.side20436,Group266.side20436_sound⟩
def t20437 : Card gx false := ⟨Group266.side20437,Group266.side20437_sound⟩
def t20438 : Card gx false := ⟨Group266.side20438,Group266.side20438_sound⟩
def t20439 : Card gx false := ⟨Group266.side20439,Group266.side20439_sound⟩
def t20440 : Card gx false := ⟨Group266.side20440,Group266.side20440_sound⟩
def t20441 : Card gx false := ⟨Group266.side20441,Group266.side20441_sound⟩
def t20442 : Card gx false := ⟨Group266.side20442,Group266.side20442_sound⟩
def t20443 : Card gx false := ⟨Group266.side20443,Group266.side20443_sound⟩
def t20444 : Card gx false := ⟨Group266.side20444,Group266.side20444_sound⟩
def t20445 : Card gx false := ⟨Group266.side20445,Group266.side20445_sound⟩
def t20446 : Card gx false := ⟨Group266.side20446,Group266.side20446_sound⟩
def t20447 : Card gx false := ⟨Group266.side20447,Group266.side20447_sound⟩
def t20448 : Card gx false := ⟨Group266.side20448,Group266.side20448_sound⟩
def t20449 : Card gx false := ⟨Group266.side20449,Group266.side20449_sound⟩
def t20450 : Card gx false := ⟨Group266.side20450,Group266.side20450_sound⟩
def t20451 : Card gx false := ⟨Group266.side20451,Group266.side20451_sound⟩
def t20452 : Card gx false := ⟨Group266.side20452,Group266.side20452_sound⟩
def t20453 : Card gx false := ⟨Group266.side20453,Group266.side20453_sound⟩
def t20454 : Card gx false := ⟨Group266.side20454,Group266.side20454_sound⟩
def t20455 : Card gx false := ⟨Group266.side20455,Group266.side20455_sound⟩
def t20456 : Card gx false := ⟨Group266.side20456,Group266.side20456_sound⟩
def t20457 : Card gx false := ⟨Group266.side20457,Group266.side20457_sound⟩
def t20458 : Card gx false := ⟨Group266.side20458,Group266.side20458_sound⟩
def t20459 : Card gx false := ⟨Group266.side20459,Group266.side20459_sound⟩
def t20460 : Card gx false := ⟨Group266.side20460,Group266.side20460_sound⟩
def t20461 : Card gx false := ⟨Group266.side20461,Group266.side20461_sound⟩
def t20462 : Card gx false := ⟨Group266.side20462,Group266.side20462_sound⟩
def t20463 : Card gx false := ⟨Group266.side20463,Group266.side20463_sound⟩
def t20464 : Card gx false := ⟨Group266.side20464,Group266.side20464_sound⟩
def t20465 : Card gx false := ⟨Group266.side20465,Group266.side20465_sound⟩
def t20466 : Card gx false := ⟨Group266.side20466,Group266.side20466_sound⟩
def t20467 : Card gx false := ⟨Group266.side20467,Group266.side20467_sound⟩
def t18908 : Card gy true := ⟨Group246.side18908,Group246.side18908_sound⟩
def t18909 : Card gy true := ⟨Group246.side18909,Group246.side18909_sound⟩
def t20468 : Card gy true := ⟨Group266.side20468,Group266.side20468_sound⟩
def t20469 : Card gy true := ⟨Group266.side20469,Group266.side20469_sound⟩
def t20470 : Card gx false := ⟨Group267.side20470,Group267.side20470_sound⟩
def t20471 : Card gx false := ⟨Group267.side20471,Group267.side20471_sound⟩
def t20472 : Card gx false := ⟨Group267.side20472,Group267.side20472_sound⟩
def t20473 : Card gx false := ⟨Group267.side20473,Group267.side20473_sound⟩
def t20474 : Card gx false := ⟨Group267.side20474,Group267.side20474_sound⟩
def t18873 : Card gy true := ⟨Group245.side18873,Group245.side18873_sound⟩
def t18874 : Card gy true := ⟨Group245.side18874,Group245.side18874_sound⟩
def t18875 : Card gy true := ⟨Group245.side18875,Group245.side18875_sound⟩
def t20475 : Card gx false := ⟨Group267.side20475,Group267.side20475_sound⟩
def t18876 : Card gy true := ⟨Group245.side18876,Group245.side18876_sound⟩
def t20476 : Card gx false := ⟨Group267.side20476,Group267.side20476_sound⟩
def t18877 : Card gy true := ⟨Group245.side18877,Group245.side18877_sound⟩
def t20477 : Card gx false := ⟨Group267.side20477,Group267.side20477_sound⟩
def t20478 : Card gx false := ⟨Group267.side20478,Group267.side20478_sound⟩
def t20479 : Card gx false := ⟨Group267.side20479,Group267.side20479_sound⟩
def t20480 : Card gx false := ⟨Group267.side20480,Group267.side20480_sound⟩
def t20481 : Card gx false := ⟨Group267.side20481,Group267.side20481_sound⟩
def t20482 : Card gx false := ⟨Group267.side20482,Group267.side20482_sound⟩
def t18230 : Card gy true := ⟨Group236.side18230,Group236.side18230_sound⟩
def t18232 : Card gy true := ⟨Group237.side18232,Group237.side18232_sound⟩
def t20483 : Card gx false := ⟨Group267.side20483,Group267.side20483_sound⟩
def t20484 : Card gx false := ⟨Group267.side20484,Group267.side20484_sound⟩
def t20485 : Card gx false := ⟨Group267.side20485,Group267.side20485_sound⟩
def t20486 : Card gx false := ⟨Group267.side20486,Group267.side20486_sound⟩
def t20487 : Card gx false := ⟨Group267.side20487,Group267.side20487_sound⟩
def t20488 : Card gx false := ⟨Group267.side20488,Group267.side20488_sound⟩
def t20489 : Card gx false := ⟨Group267.side20489,Group267.side20489_sound⟩
def t20490 : Card gx false := ⟨Group267.side20490,Group267.side20490_sound⟩
def t20491 : Card gx false := ⟨Group267.side20491,Group267.side20491_sound⟩
def t20492 : Card gx false := ⟨Group267.side20492,Group267.side20492_sound⟩
def t20493 : Card gx false := ⟨Group267.side20493,Group267.side20493_sound⟩
def t20494 : Card gx false := ⟨Group267.side20494,Group267.side20494_sound⟩
def t20495 : Card gx false := ⟨Group267.side20495,Group267.side20495_sound⟩
def t20496 : Card gx false := ⟨Group267.side20496,Group267.side20496_sound⟩
def t20497 : Card gx false := ⟨Group267.side20497,Group267.side20497_sound⟩
def t20498 : Card gx false := ⟨Group267.side20498,Group267.side20498_sound⟩
def t20499 : Card gx false := ⟨Group267.side20499,Group267.side20499_sound⟩
def t20500 : Card gx false := ⟨Group267.side20500,Group267.side20500_sound⟩
def t20501 : Card gy true := ⟨Group267.side20501,Group267.side20501_sound⟩
def t20502 : Card gy true := ⟨Group267.side20502,Group267.side20502_sound⟩
def t20503 : Card gx false := ⟨Group267.side20503,Group267.side20503_sound⟩
def t20504 : Card gx false := ⟨Group267.side20504,Group267.side20504_sound⟩
def t20505 : Card gx false := ⟨Group267.side20505,Group267.side20505_sound⟩
def t20506 : Card gx false := ⟨Group267.side20506,Group267.side20506_sound⟩
def t20507 : Card gx false := ⟨Group267.side20507,Group267.side20507_sound⟩
def t20508 : Card gx false := ⟨Group267.side20508,Group267.side20508_sound⟩
def t20509 : Card gx false := ⟨Group267.side20509,Group267.side20509_sound⟩
def t20510 : Card gx false := ⟨Group267.side20510,Group267.side20510_sound⟩
def t20511 : Card gx false := ⟨Group267.side20511,Group267.side20511_sound⟩
def t20512 : Card gx false := ⟨Group267.side20512,Group267.side20512_sound⟩
def t20513 : Card gx false := ⟨Group267.side20513,Group267.side20513_sound⟩
def t20514 : Card gx false := ⟨Group267.side20514,Group267.side20514_sound⟩
def t20515 : Card gx false := ⟨Group267.side20515,Group267.side20515_sound⟩
def t20516 : Card gx false := ⟨Group267.side20516,Group267.side20516_sound⟩
def t20517 : Card gx false := ⟨Group267.side20517,Group267.side20517_sound⟩
def t20518 : Card gx false := ⟨Group267.side20518,Group267.side20518_sound⟩
def t20519 : Card gx false := ⟨Group267.side20519,Group267.side20519_sound⟩
def t20520 : Card gx false := ⟨Group267.side20520,Group267.side20520_sound⟩
def t20521 : Card gx false := ⟨Group267.side20521,Group267.side20521_sound⟩
def t20522 : Card gx false := ⟨Group267.side20522,Group267.side20522_sound⟩
def t20523 : Card gx false := ⟨Group267.side20523,Group267.side20523_sound⟩
def t20524 : Card gx false := ⟨Group267.side20524,Group267.side20524_sound⟩
def t20525 : Card gx false := ⟨Group267.side20525,Group267.side20525_sound⟩
def t20526 : Card gx false := ⟨Group267.side20526,Group267.side20526_sound⟩
def t20527 : Card gx false := ⟨Group267.side20527,Group267.side20527_sound⟩
def t20528 : Card gx false := ⟨Group267.side20528,Group267.side20528_sound⟩
def t20529 : Card gx false := ⟨Group267.side20529,Group267.side20529_sound⟩
def t20530 : Card gx false := ⟨Group267.side20530,Group267.side20530_sound⟩
def t20531 : Card gx false := ⟨Group267.side20531,Group267.side20531_sound⟩
def t20532 : Card gx false := ⟨Group267.side20532,Group267.side20532_sound⟩
def t20533 : Card gx false := ⟨Group267.side20533,Group267.side20533_sound⟩
def t20534 : Card gx false := ⟨Group267.side20534,Group267.side20534_sound⟩
def t20535 : Card gx false := ⟨Group267.side20535,Group267.side20535_sound⟩
def t20536 : Card gx false := ⟨Group268.side20536,Group268.side20536_sound⟩
def t20537 : Card gx false := ⟨Group268.side20537,Group268.side20537_sound⟩
def t20538 : Card gx false := ⟨Group268.side20538,Group268.side20538_sound⟩
def t20539 : Card gx false := ⟨Group268.side20539,Group268.side20539_sound⟩
def t20540 : Card gx false := ⟨Group268.side20540,Group268.side20540_sound⟩
def t20541 : Card gx false := ⟨Group268.side20541,Group268.side20541_sound⟩
def t20542 : Card gx false := ⟨Group268.side20542,Group268.side20542_sound⟩
def t20543 : Card gx false := ⟨Group268.side20543,Group268.side20543_sound⟩
def t18915 : Card gy true := ⟨Group246.side18915,Group246.side18915_sound⟩
def t20544 : Card gx false := ⟨Group268.side20544,Group268.side20544_sound⟩
def t20545 : Card gx false := ⟨Group268.side20545,Group268.side20545_sound⟩
def t18218 : Card gy true := ⟨Group236.side18218,Group236.side18218_sound⟩
def t18219 : Card gy true := ⟨Group236.side18219,Group236.side18219_sound⟩
def t20546 : Card gx false := ⟨Group268.side20546,Group268.side20546_sound⟩
def t20547 : Card gx false := ⟨Group268.side20547,Group268.side20547_sound⟩
def t18222 : Card gy true := ⟨Group236.side18222,Group236.side18222_sound⟩
def t18223 : Card gy true := ⟨Group236.side18223,Group236.side18223_sound⟩
def t18220 : Card gy true := ⟨Group236.side18220,Group236.side18220_sound⟩
def t18221 : Card gy true := ⟨Group236.side18221,Group236.side18221_sound⟩
def t20548 : Card gx false := ⟨Group268.side20548,Group268.side20548_sound⟩
def t20549 : Card gx false := ⟨Group268.side20549,Group268.side20549_sound⟩
def t18300 : Card gy true := ⟨Group238.side18300,Group238.side18300_sound⟩
def t20550 : Card gx false := ⟨Group268.side20550,Group268.side20550_sound⟩
def t20551 : Card gx false := ⟨Group268.side20551,Group268.side20551_sound⟩
def t20552 : Card gx false := ⟨Group268.side20552,Group268.side20552_sound⟩
def t20553 : Card gx false := ⟨Group268.side20553,Group268.side20553_sound⟩
def t20554 : Card gx false := ⟨Group268.side20554,Group268.side20554_sound⟩
def t20555 : Card gx false := ⟨Group268.side20555,Group268.side20555_sound⟩
def t19020 : Card gy true := ⟨Group248.side19020,Group248.side19020_sound⟩
def t19021 : Card gy true := ⟨Group248.side19021,Group248.side19021_sound⟩
def t20556 : Card gx false := ⟨Group268.side20556,Group268.side20556_sound⟩
def t20557 : Card gx false := ⟨Group268.side20557,Group268.side20557_sound⟩
def t20558 : Card gx false := ⟨Group268.side20558,Group268.side20558_sound⟩
def t20559 : Card gx false := ⟨Group268.side20559,Group268.side20559_sound⟩
def t20560 : Card gx false := ⟨Group268.side20560,Group268.side20560_sound⟩
def t20561 : Card gx false := ⟨Group268.side20561,Group268.side20561_sound⟩
def t20562 : Card gx false := ⟨Group268.side20562,Group268.side20562_sound⟩
def t20563 : Card gx false := ⟨Group268.side20563,Group268.side20563_sound⟩
def t19035 : Card gy true := ⟨Group248.side19035,Group248.side19035_sound⟩
def t19036 : Card gy true := ⟨Group248.side19036,Group248.side19036_sound⟩
def t20564 : Card gx false := ⟨Group268.side20564,Group268.side20564_sound⟩
def t20565 : Card gx false := ⟨Group268.side20565,Group268.side20565_sound⟩
def t20566 : Card gx false := ⟨Group268.side20566,Group268.side20566_sound⟩
def t20567 : Card gx false := ⟨Group268.side20567,Group268.side20567_sound⟩
def t20568 : Card gx false := ⟨Group268.side20568,Group268.side20568_sound⟩
def t20569 : Card gx false := ⟨Group268.side20569,Group268.side20569_sound⟩
def t19030 : Card gy true := ⟨Group248.side19030,Group248.side19030_sound⟩
def t19031 : Card gy true := ⟨Group248.side19031,Group248.side19031_sound⟩
def t20570 : Card gx false := ⟨Group268.side20570,Group268.side20570_sound⟩
def t20571 : Card gx false := ⟨Group268.side20571,Group268.side20571_sound⟩
def t20572 : Card gx false := ⟨Group268.side20572,Group268.side20572_sound⟩
def t20573 : Card gx false := ⟨Group268.side20573,Group268.side20573_sound⟩
def t20574 : Card gx false := ⟨Group268.side20574,Group268.side20574_sound⟩
def t20575 : Card gy true := ⟨Group268.side20575,Group268.side20575_sound⟩
def t20576 : Card gy true := ⟨Group268.side20576,Group268.side20576_sound⟩
def t20577 : Card gy true := ⟨Group268.side20577,Group268.side20577_sound⟩
def t20578 : Card gy true := ⟨Group268.side20578,Group268.side20578_sound⟩
def t20579 : Card gy true := ⟨Group268.side20579,Group268.side20579_sound⟩
def t20580 : Card gy true := ⟨Group268.side20580,Group268.side20580_sound⟩
def t20581 : Card gx false := ⟨Group268.side20581,Group268.side20581_sound⟩
def t20582 : Card gx false := ⟨Group268.side20582,Group268.side20582_sound⟩
def t20583 : Card gx false := ⟨Group268.side20583,Group268.side20583_sound⟩
def t20584 : Card gx false := ⟨Group268.side20584,Group268.side20584_sound⟩
def t20585 : Card gx false := ⟨Group268.side20585,Group268.side20585_sound⟩
def t20586 : Card gx false := ⟨Group268.side20586,Group268.side20586_sound⟩
def t20587 : Card gx false := ⟨Group268.side20587,Group268.side20587_sound⟩
def t20588 : Card gx false := ⟨Group268.side20588,Group268.side20588_sound⟩
def t20589 : Card gx false := ⟨Group268.side20589,Group268.side20589_sound⟩
def t20590 : Card gx false := ⟨Group268.side20590,Group268.side20590_sound⟩
def t20591 : Card gx false := ⟨Group268.side20591,Group268.side20591_sound⟩
def t20592 : Card gx false := ⟨Group268.side20592,Group268.side20592_sound⟩
def t20593 : Card gx false := ⟨Group268.side20593,Group268.side20593_sound⟩
def t20594 : Card gx false := ⟨Group269.side20594,Group269.side20594_sound⟩
def t20595 : Card gx false := ⟨Group269.side20595,Group269.side20595_sound⟩
def t20596 : Card gx false := ⟨Group269.side20596,Group269.side20596_sound⟩
def t20597 : Card gx false := ⟨Group269.side20597,Group269.side20597_sound⟩
def t19135 : Card gy true := ⟨Group250.side19135,Group250.side19135_sound⟩
def t19136 : Card gy true := ⟨Group250.side19136,Group250.side19136_sound⟩
def t20598 : Card gx false := ⟨Group269.side20598,Group269.side20598_sound⟩
def t18272 : Card gy true := ⟨Group237.side18272,Group237.side18272_sound⟩
def t18273 : Card gy true := ⟨Group237.side18273,Group237.side18273_sound⟩
def t19133 : Card gy true := ⟨Group250.side19133,Group250.side19133_sound⟩
def t19134 : Card gy true := ⟨Group250.side19134,Group250.side19134_sound⟩
def t20599 : Card gx false := ⟨Group269.side20599,Group269.side20599_sound⟩
def t18918 : Card gy true := ⟨Group246.side18918,Group246.side18918_sound⟩
def t18919 : Card gy true := ⟨Group246.side18919,Group246.side18919_sound⟩
def t20600 : Card gy true := ⟨Group269.side20600,Group269.side20600_sound⟩
def t20601 : Card gy true := ⟨Group269.side20601,Group269.side20601_sound⟩
def t20602 : Card gy true := ⟨Group269.side20602,Group269.side20602_sound⟩
def t20603 : Card gy true := ⟨Group269.side20603,Group269.side20603_sound⟩
def t20604 : Card gx false := ⟨Group269.side20604,Group269.side20604_sound⟩
def t20605 : Card gx false := ⟨Group269.side20605,Group269.side20605_sound⟩
def t20606 : Card gx false := ⟨Group269.side20606,Group269.side20606_sound⟩
def t20607 : Card gx false := ⟨Group269.side20607,Group269.side20607_sound⟩
def t20608 : Card gx false := ⟨Group269.side20608,Group269.side20608_sound⟩
def t20609 : Card gx false := ⟨Group269.side20609,Group269.side20609_sound⟩
def t20610 : Card gx false := ⟨Group269.side20610,Group269.side20610_sound⟩
def t20611 : Card gx false := ⟨Group269.side20611,Group269.side20611_sound⟩
def t20612 : Card gx false := ⟨Group269.side20612,Group269.side20612_sound⟩
def t20613 : Card gx false := ⟨Group269.side20613,Group269.side20613_sound⟩
def t20614 : Card gx false := ⟨Group269.side20614,Group269.side20614_sound⟩
def t20615 : Card gx false := ⟨Group269.side20615,Group269.side20615_sound⟩
def t20616 : Card gx false := ⟨Group269.side20616,Group269.side20616_sound⟩
def t20617 : Card gx false := ⟨Group269.side20617,Group269.side20617_sound⟩
def t20618 : Card gx false := ⟨Group269.side20618,Group269.side20618_sound⟩
def t20619 : Card gx false := ⟨Group269.side20619,Group269.side20619_sound⟩
def t20620 : Card gx false := ⟨Group269.side20620,Group269.side20620_sound⟩
def t20621 : Card gx false := ⟨Group269.side20621,Group269.side20621_sound⟩
def t20622 : Card gx false := ⟨Group269.side20622,Group269.side20622_sound⟩
def t20623 : Card gx false := ⟨Group269.side20623,Group269.side20623_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t19794 t18156)
(.left false 125000000000000000000000000
(.stop 63 t19795 t18158)
(.stop 95 t19796 t18158)))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t19797 t18156)
(.stop 95 t19798 t18156))
(.left false 375000000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19797 t18162)
(.stop 95 t19797 t18163))
(.right false 257250000000000000000000000
(.stop 95 t19798 t18162)
(.stop 95 t19798 t18163)))))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t19795 t18164)
(.stop 95 t19796 t18164))
(.left false 125000000000000000000000000
(.stop 95 t19795 t18165)
(.right true 105000000000000000000000000
(.stop 95 t19796 t18173)
(.stop 95 t19796 t18172))))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19797 t18169)
(.left true 105000000000000000000000000
(.stop 95 t19800 t18167)
(.stop 95 t19799 t18167)))
(.right true 105000000000000000000000000
(.stop 95 t19798 t18169)
(.left true 105000000000000000000000000
(.stop 95 t19802 t18167)
(.stop 95 t19801 t18167))))
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19797 t18173)
(.left true 105000000000000000000000000
(.stop 95 t19800 t18172)
(.stop 95 t19799 t18172)))
(.right true 105000000000000000000000000
(.stop 95 t19798 t18173)
(.left true 105000000000000000000000000
(.stop 95 t19802 t18172)
(.stop 95 t19801 t18172)))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.stop 127 t19803 t18156)
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19805 t18162)
(.stop 95 t19804 t18162))
(.left true 105000000000000000000000000
(.stop 95 t19805 t18163)
(.right true 105000000000000000000000000
(.stop 95 t19804 t18179)
(.stop 95 t19804 t18178)))))
(.right false 171500000000000000000000000
(.stop 95 t19806 t18156)
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19808 t18162)
(.stop 95 t19807 t18162))
(.left true 105000000000000000000000000
(.stop 95 t19808 t18163)
(.right true 105000000000000000000000000
(.stop 95 t19807 t18179)
(.stop 95 t19807 t18178))))))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19805 t18169)
(.stop 127 t19804 t18169))
(.left true 105000000000000000000000000
(.stop 127 t19805 t18167)
(.right false 428750000000000000000000000
(.stop 95 t19804 t18185)
(.stop 127 t19804 t18187))))
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19805 t18173)
(.stop 127 t19804 t18173))
(.left true 105000000000000000000000000
(.stop 127 t19805 t18172)
(.left false 625000000000000000000000000
(.stop 95 t19809 t18172)
(.stop 95 t19810 t18172)))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19808 t18169)
(.stop 127 t19807 t18169))
(.left true 105000000000000000000000000
(.stop 127 t19808 t18167)
(.right false 428750000000000000000000000
(.stop 95 t19807 t18185)
(.stop 95 t19807 t18187))))
(.right true 105000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19808 t18173)
(.stop 127 t19807 t18173))
(.left true 105000000000000000000000000
(.stop 127 t19808 t18172)
(.right true 131250000000000000000000000
(.stop 127 t19807 t18192)
(.stop 127 t19807 t18191))))))))

theorem tree11_ok : Route.test 92 359 62518463294930 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t19795 t18193)
(.stop 95 t19796 t18193))
(.left false 125000000000000000000000000
(.stop 95 t19795 t18194)
(.right true 163750000000000000000000000
(.stop 63 t19796 t18195)
(.stop 95 t19796 t18835))))
(.right false 257250000000000000000000000
(.left false 125000000000000000000000000
(.stop 127 t19795 t18837)
(.right true 163750000000000000000000000
(.stop 95 t19796 t18198)
(.left false 187500000000000000000000000
(.stop 95 t19811 t18199)
(.right false 214375000000000000000000000
(.stop 95 t19812 t18201)
(.stop 95 t19812 t18202)))))
(.left false 125000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19795 t18204)
(.left false 62500000000000000000000000
(.stop 95 t19813 t18206)
(.stop 127 t19814 t18206)))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19811 t18204)
(.right false 300125000000000000000000000
(.stop 95 t19811 t18208)
(.stop 127 t19811 t18209)))
(.right true 163750000000000000000000000
(.stop 95 t19812 t18204)
(.left true 105000000000000000000000000
(.stop 159 t19816 t18206)
(.right false 300125000000000000000000000
(.stop 127 t19815 t18208)
(.stop 127 t19815 t18209))))))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19797 t18193)
(.right true 163750000000000000000000000
(.stop 95 t19797 t18195)
(.right false 128625000000000000000000000
(.stop 95 t19797 t18196)
(.stop 127 t19797 t18197))))
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19798 t18212)
(.stop 95 t19798 t18214))
(.right true 163750000000000000000000000
(.stop 95 t19798 t18195)
(.right false 128625000000000000000000000
(.stop 127 t19798 t18196)
(.left true 105000000000000000000000000
(.stop 95 t19802 t18197)
(.stop 127 t19801 t18197))))))
(.right false 257250000000000000000000000
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19800 t18198)
(.right false 214375000000000000000000000
(.stop 95 t19800 t18201)
(.stop 127 t19800 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19799 t18224)
(.stop 127 t19799 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19799 t18225)
(.left false 312500000000000000000000000
(.stop 127 t19817 t18202)
(.stop 127 t19818 t18202)))))
(.left true 105000000000000000000000000
(.right false 214375000000000000000000000
(.stop 191 t19802 t19819)
(.right true 163750000000000000000000000
(.stop 95 t19802 t18225)
(.stop 127 t19802 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19801 t18224)
(.stop 159 t19801 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19801 t18225)
(.right true 193437500000000000000000000
(.stop 95 t19801 t18226)
(.stop 127 t19801 t18227))))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19800 t18204)
(.left true 61250000000000000000000000
(.stop 127 t19821 t18206)
(.right false 300125000000000000000000000
(.stop 127 t19820 t18208)
(.stop 127 t19820 t18209))))
(.right true 163750000000000000000000000
(.stop 95 t19799 t18204)
(.left false 312500000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t19817 t18208)
(.stop 159 t19817 t18209))
(.right false 300125000000000000000000000
(.stop 159 t19818 t18208)
(.stop 159 t19818 t18209)))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19802 t18204)
(.left true 61250000000000000000000000
(.stop 127 t19823 t18206)
(.right false 300125000000000000000000000
(.stop 127 t19822 t18208)
(.stop 127 t19822 t18209))))
(.right true 163750000000000000000000000
(.stop 95 t19801 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19801 t18238)
(.stop 159 t19801 t18239))
(.right true 193437500000000000000000000
(.stop 95 t19801 t18236)
(.stop 255 t19801 t18237)))))))))
(.right false 514500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t19813 t18240)
(.right true 163750000000000000000000000
(.stop 95 t19814 t18241)
(.stop 127 t19814 t18242)))
(.left false 62500000000000000000000000
(.stop 127 t19813 t18243)
(.right true 163750000000000000000000000
(.stop 95 t19814 t18244)
(.stop 127 t19814 t18245))))
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19811 t18241)
(.left true 105000000000000000000000000
(.stop 127 t19825 t18242)
(.stop 159 t19824 t18242)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19816 t18241)
(.right false 385875000000000000000000000
(.stop 127 t19816 t18248)
(.stop 127 t19816 t18249)))
(.right true 163750000000000000000000000
(.stop 95 t19815 t18241)
(.right false 385875000000000000000000000
(.stop 127 t19815 t18248)
(.stop 159 t19815 t18249)))))
(.left false 187500000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19825 t18244)
(.stop 127 t19825 t18245))
(.right true 163750000000000000000000000
(.stop 95 t19824 t18244)
(.stop 159 t19824 t18245)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19816 t18244)
(.left true 61250000000000000000000000
(.stop 127 t19827 t18245)
(.stop 127 t19826 t18245)))
(.right true 163750000000000000000000000
(.stop 95 t19815 t18244)
(.right true 193437500000000000000000000
(.stop 95 t19815 t18250)
(.stop 159 t19815 t18251)))))))
(.left false 375000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19821 t18241)
(.stop 159 t19821 t18242))
(.right true 163750000000000000000000000
(.stop 95 t19820 t18241)
(.left false 312500000000000000000000000
(.stop 159 t19828 t18242)
(.stop 159 t19829 t18242))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19817 t18241)
(.right true 193437500000000000000000000
(.stop 95 t19817 t18252)
(.stop 159 t19817 t18322)))
(.right true 163750000000000000000000000
(.stop 95 t19818 t18241)
(.right true 193437500000000000000000000
(.stop 95 t19818 t18252)
(.right false 385875000000000000000000000
(.stop 127 t19818 t18253)
(.stop 159 t19818 t18254))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19821 t18244)
(.stop 159 t19821 t18245))
(.right true 163750000000000000000000000
(.stop 95 t19820 t18244)
(.left false 312500000000000000000000000
(.stop 159 t19828 t18245)
(.stop 159 t19829 t18245))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19817 t18244)
(.right true 193437500000000000000000000
(.stop 95 t19817 t18250)
(.stop 159 t19817 t18251)))
(.right true 163750000000000000000000000
(.stop 95 t19818 t18244)
(.right true 193437500000000000000000000
(.stop 95 t19818 t18250)
(.stop 191 t19818 t18251))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19823 t18241)
(.stop 127 t19823 t18242))
(.right true 163750000000000000000000000
(.stop 95 t19822 t18241)
(.right false 385875000000000000000000000
(.stop 159 t19822 t18248)
(.stop 159 t19822 t18249))))
(.right true 163750000000000000000000000
(.stop 95 t19801 t18241)
(.right true 193437500000000000000000000
(.stop 127 t19801 t18252)
(.right false 385875000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t19830 t18253)
(.stop 159 t19831 t18253))
(.left false 437500000000000000000000000
(.stop 159 t19830 t18254)
(.stop 159 t19831 t18254))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19823 t18244)
(.stop 159 t19823 t18245))
(.right true 163750000000000000000000000
(.stop 95 t19822 t18244)
(.right true 193437500000000000000000000
(.stop 95 t19822 t18250)
(.stop 159 t19822 t18251))))
(.right true 163750000000000000000000000
(.stop 95 t19801 t18244)
(.left true 131250000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19835 t18250)
(.stop 159 t19835 t18251))
(.right true 193437500000000000000000000
(.stop 95 t19836 t18250)
(.stop 159 t19836 t18251)))
(.right true 193437500000000000000000000
(.stop 127 t19832 t18250)
(.left false 437500000000000000000000000
(.stop 191 t19833 t18251)
(.stop 191 t19834 t18251)))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 600250000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t19813 t18262)
(.right true 163750000000000000000000000
(.stop 95 t19814 t18264)
(.stop 127 t19814 t18265)))
(.left false 62500000000000000000000000
(.stop 127 t19813 t18263)
(.stop 159 t19814 t18263)))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19825 t18264)
(.stop 159 t19825 t18265))
(.right true 163750000000000000000000000
(.stop 95 t19824 t18264)
(.stop 159 t19824 t18265)))
(.left true 105000000000000000000000000
(.stop 159 t19825 t18263)
(.stop 159 t19824 t18263)))
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19816 t18264)
(.left true 61250000000000000000000000
(.stop 127 t19827 t18265)
(.stop 127 t19826 t18265)))
(.right true 163750000000000000000000000
(.stop 95 t19815 t18264)
(.stop 191 t19815 t18265)))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t19827 t18263)
(.stop 159 t19826 t18263))
(.stop 255 t19815 t18263)))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19821 t18264)
(.stop 159 t19821 t18265))
(.left false 312500000000000000000000000
(.stop 191 t19828 t18262)
(.stop 255 t19829 t18262)))
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19821 t18268)
(.stop 159 t19821 t18269))
(.left false 312500000000000000000000000
(.stop 159 t19828 t18263)
(.stop 159 t19829 t18263))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19817 t18264)
(.right true 193437500000000000000000000
(.stop 95 t19817 t18323)
(.stop 159 t19817 t18324)))
(.right true 163750000000000000000000000
(.stop 95 t19817 t18268)
(.stop 159 t19817 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19818 t18264)
(.left true 131250000000000000000000000
(.stop 191 t19838 t18265)
(.stop 191 t19837 t18265)))
(.right true 163750000000000000000000000
(.stop 95 t19818 t18268)
(.stop 191 t19818 t18269)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19823 t18264)
(.stop 159 t19823 t18265))
(.right true 163750000000000000000000000
(.stop 95 t19823 t18268)
(.stop 127 t19823 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19822 t18264)
(.left false 437500000000000000000000000
(.stop 159 t19840 t18265)
(.stop 159 t19841 t18265)))
(.right true 163750000000000000000000000
(.stop 95 t19822 t18268)
(.stop 159 t19822 t18269))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19801 t18264)
(.left true 131250000000000000000000000
(.left false 437500000000000000000000000
(.stop 191 t19835 t18265)
(.stop 191 t19836 t18265))
(.left false 437500000000000000000000000
(.stop 191 t19833 t18265)
(.stop 255 t19834 t18265))))
(.left true 131250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19839 t18268)
(.stop 255 t19839 t18269))
(.right true 163750000000000000000000000
(.stop 95 t19832 t18268)
(.left false 437500000000000000000000000
(.stop 159 t19833 t18269)
(.stop 159 t19834 t18269))))))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.left false 625000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19842 t18193)
(.stop 127 t19809 t18193))
(.left true 105000000000000000000000000
(.stop 95 t19843 t18193)
(.stop 127 t19810 t18193)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19844 t18195)
(.left true 105000000000000000000000000
(.stop 95 t19842 t18835)
(.right false 128625000000000000000000000
(.stop 95 t19809 t18196)
(.stop 127 t19809 t18197))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19843 t18195)
(.stop 127 t19843 t18835))
(.right true 163750000000000000000000000
(.stop 95 t19810 t18195)
(.right false 128625000000000000000000000
(.stop 95 t19810 t18196)
(.stop 127 t19810 t18197))))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19842 t18224)
(.stop 95 t19842 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19842 t18225)
(.stop 127 t19842 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19843 t18224)
(.stop 127 t19843 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19843 t18225)
(.stop 159 t19843 t18202))))
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19809 t18224)
(.stop 159 t19809 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19809 t18225)
(.right true 193437500000000000000000000
(.stop 95 t19809 t18226)
(.stop 127 t19809 t18227))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19810 t18224)
(.stop 255 t19810 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19810 t18225)
(.right true 193437500000000000000000000
(.stop 95 t19810 t18226)
(.stop 127 t19810 t18227))))))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19846 t18204)
(.stop 127 t19846 t18206))
(.right true 163750000000000000000000000
(.stop 95 t19845 t18204)
(.right false 300125000000000000000000000
(.stop 127 t19845 t18208)
(.stop 127 t19845 t18209))))
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19848 t18204)
(.stop 127 t19848 t18206))
(.right true 163750000000000000000000000
(.stop 95 t19847 t18204)
(.right false 300125000000000000000000000
(.stop 127 t19847 t18208)
(.stop 127 t19847 t18209)))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19809 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19809 t18238)
(.stop 159 t19809 t18239))
(.right true 193437500000000000000000000
(.stop 95 t19809 t18236)
(.stop 255 t19809 t18237))))
(.right true 163750000000000000000000000
(.stop 95 t19810 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19810 t18238)
(.stop 159 t19810 t18239))
(.right true 193437500000000000000000000
(.stop 95 t19810 t18236)
(.stop 191 t19810 t18237))))))))
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.left false 875000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19850 t18193)
(.right true 163750000000000000000000000
(.stop 95 t19849 t18212)
(.stop 95 t19849 t18214)))
(.left true 105000000000000000000000000
(.stop 95 t19852 t18193)
(.right true 163750000000000000000000000
(.stop 95 t19851 t18212)
(.stop 95 t19851 t18214))))
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19850 t18195)
(.stop 127 t19850 t18835))
(.right true 163750000000000000000000000
(.stop 95 t19852 t18195)
(.stop 127 t19852 t18835)))
(.left false 875000000000000000000000000
(.right false 128625000000000000000000000
(.stop 159 t19849 t19853)
(.right true 163750000000000000000000000
(.stop 95 t19849 t18301)
(.stop 127 t19849 t18197)))
(.right false 128625000000000000000000000
(.stop 159 t19851 t19853)
(.right true 163750000000000000000000000
(.stop 95 t19851 t18301)
(.stop 127 t19851 t18197))))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19850 t18224)
(.stop 127 t19850 t18201))
(.left true 61250000000000000000000000
(.stop 95 t19855 t18308)
(.stop 159 t19854 t18308)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19852 t18224)
(.stop 127 t19852 t18201))
(.left true 61250000000000000000000000
(.stop 95 t19857 t18308)
(.stop 159 t19856 t18308))))
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19849 t18224)
(.stop 159 t19849 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19851 t18224)
(.stop 159 t19851 t18201)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19849 t18225)
(.right true 193437500000000000000000000
(.stop 95 t19849 t18226)
(.stop 127 t19849 t18227)))
(.right true 163750000000000000000000000
(.stop 95 t19851 t18225)
(.right true 193437500000000000000000000
(.stop 95 t19851 t18226)
(.stop 127 t19851 t18227))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19855 t18204)
(.stop 127 t19855 t18206))
(.right true 163750000000000000000000000
(.stop 95 t19857 t18204)
(.stop 127 t19857 t18206)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19854 t18204)
(.right false 300125000000000000000000000
(.stop 127 t19854 t18208)
(.stop 127 t19854 t18209)))
(.right true 163750000000000000000000000
(.stop 95 t19856 t18204)
(.right false 300125000000000000000000000
(.stop 127 t19856 t18208)
(.stop 127 t19856 t18209)))))
(.right true 163750000000000000000000000
(.stop 127 t19807 t18204)
(.left false 875000000000000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19849 t18238)
(.stop 159 t19849 t18239))
(.right true 193437500000000000000000000
(.stop 95 t19849 t18236)
(.stop 191 t19849 t18237)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19851 t18238)
(.stop 127 t19851 t18239))
(.right true 193437500000000000000000000
(.stop 95 t19851 t18236)
(.stop 159 t19851 t18237)))))))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.right false 428750000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19846 t18241)
(.stop 127 t19846 t18242))
(.right true 163750000000000000000000000
(.stop 95 t19848 t18241)
(.stop 127 t19848 t18242)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19845 t18241)
(.right false 385875000000000000000000000
(.stop 159 t19845 t18248)
(.stop 159 t19845 t18249)))
(.right true 163750000000000000000000000
(.stop 95 t19847 t18241)
(.right true 193437500000000000000000000
(.stop 95 t19847 t18252)
(.stop 159 t19847 t18322)))))
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19846 t18244)
(.stop 159 t19846 t18245))
(.right true 163750000000000000000000000
(.stop 95 t19848 t18244)
(.stop 159 t19848 t18245)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19845 t18244)
(.right true 193437500000000000000000000
(.stop 95 t19845 t18250)
(.stop 159 t19845 t18251)))
(.right true 163750000000000000000000000
(.stop 95 t19847 t18244)
(.stop 319 t19847 t18245)))))
(.right false 428750000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19809 t18241)
(.right true 193437500000000000000000000
(.stop 127 t19809 t18252)
(.right false 385875000000000000000000000
(.left true 131250000000000000000000000
(.stop 159 t19859 t18253)
(.stop 191 t19858 t18253))
(.left true 131250000000000000000000000
(.stop 159 t19859 t18254)
(.stop 191 t19858 t18254)))))
(.right true 163750000000000000000000000
(.stop 95 t19810 t18241)
(.right true 193437500000000000000000000
(.stop 127 t19810 t18252)
(.right false 385875000000000000000000000
(.left true 131250000000000000000000000
(.stop 159 t19861 t18253)
(.stop 191 t19860 t18253))
(.left true 131250000000000000000000000
(.stop 159 t19861 t18254)
(.stop 191 t19860 t18254))))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19809 t18244)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19859 t18250)
(.stop 255 t19859 t18251))
(.right true 193437500000000000000000000
(.stop 127 t19858 t18250)
(.right false 471625000000000000000000000
(.stop 191 t19858 t18320)
(.stop 191 t19858 t18321)))))
(.right true 163750000000000000000000000
(.stop 95 t19810 t18244)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19861 t18250)
(.stop 255 t19861 t18251))
(.right true 193437500000000000000000000
(.stop 127 t19860 t18250)
(.right false 471625000000000000000000000
(.stop 191 t19860 t18320)
(.stop 159 t19860 t18321))))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19855 t18241)
(.stop 127 t19855 t18242))
(.right true 163750000000000000000000000
(.stop 95 t19857 t18241)
(.stop 159 t19857 t18242)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19854 t18241)
(.right true 193437500000000000000000000
(.stop 95 t19854 t18252)
(.stop 159 t19854 t18322)))
(.right true 163750000000000000000000000
(.stop 95 t19856 t18241)
(.right true 193437500000000000000000000
(.stop 95 t19856 t18252)
(.stop 127 t19856 t18322)))))
(.right true 163750000000000000000000000
(.stop 127 t19807 t18241)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19849 t18252)
(.right false 385875000000000000000000000
(.stop 191 t19849 t18253)
(.left true 131250000000000000000000000
(.stop 159 t19863 t18254)
(.stop 159 t19862 t18254))))
(.right true 193437500000000000000000000
(.stop 127 t19851 t18252)
(.right false 385875000000000000000000000
(.stop 191 t19851 t18253)
(.left true 131250000000000000000000000
(.stop 159 t19865 t18254)
(.stop 159 t19864 t18254)))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19855 t18244)
(.stop 159 t19855 t18245))
(.right true 163750000000000000000000000
(.stop 95 t19857 t18244)
(.stop 159 t19857 t18245)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19854 t18244)
(.stop 255 t19854 t18245))
(.right true 163750000000000000000000000
(.stop 95 t19856 t18244)
(.stop 191 t19856 t18245))))
(.right true 163750000000000000000000000
(.stop 127 t19807 t18244)
(.left false 875000000000000000000000000
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19863 t18250)
(.stop 255 t19863 t18251))
(.right true 193437500000000000000000000
(.stop 127 t19862 t18250)
(.stop 255 t19862 t18251)))
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19865 t18250)
(.stop 191 t19865 t18251))
(.right true 193437500000000000000000000
(.stop 127 t19864 t18250)
(.stop 255 t19864 t18251))))))))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19846 t18264)
(.stop 159 t19846 t18265))
(.right true 163750000000000000000000000
(.stop 95 t19848 t18264)
(.stop 159 t19848 t18265)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19846 t18268)
(.stop 159 t19846 t18269))
(.right true 163750000000000000000000000
(.stop 95 t19848 t18268)
(.stop 159 t19848 t18269))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19845 t18264)
(.stop 191 t19845 t18265))
(.stop 191 t19845 t18263))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19847 t18264)
(.stop 191 t19847 t18265))
(.stop 191 t19847 t18263))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19809 t18264)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19859 t18323)
(.stop 191 t19859 t18324))
(.right true 193437500000000000000000000
(.stop 127 t19858 t18323)
(.stop 191 t19858 t18324))))
(.left true 131250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19859 t18268)
(.stop 191 t19859 t18269))
(.right true 163750000000000000000000000
(.stop 95 t19858 t18268)
(.stop 191 t19858 t18269))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19810 t18264)
(.left true 131250000000000000000000000
(.stop 359 t19861 t18265)
(.right true 193437500000000000000000000
(.stop 127 t19860 t18323)
(.stop 191 t19860 t18324))))
(.left true 131250000000000000000000000
(.stop 359 t19861 t18263)
(.right true 163750000000000000000000000
(.stop 95 t19860 t18268)
(.stop 191 t19860 t18269))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19855 t18264)
(.stop 159 t19855 t18265))
(.right true 163750000000000000000000000
(.stop 95 t19857 t18264)
(.stop 159 t19857 t18265)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19855 t18268)
(.stop 159 t19855 t18269))
(.right true 163750000000000000000000000
(.stop 95 t19857 t18268)
(.stop 159 t19857 t18269))))
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19854 t18264)
(.stop 191 t19854 t18265))
(.right true 163750000000000000000000000
(.stop 95 t19856 t18264)
(.stop 159 t19856 t18265)))
(.left false 875000000000000000000000000
(.stop 191 t19854 t18263)
(.stop 191 t19856 t18263))))
(.right false 600250000000000000000000000
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19863 t18264)
(.stop 255 t19863 t18265))
(.right true 163750000000000000000000000
(.stop 95 t19865 t18264)
(.stop 255 t19865 t18265)))
(.right true 163750000000000000000000000
(.stop 127 t19866 t18264)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19862 t18323)
(.stop 191 t19862 t18324))
(.right true 193437500000000000000000000
(.stop 127 t19864 t18323)
(.stop 191 t19864 t18324)))))
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 319 t19863 t18263)
(.stop 255 t19865 t18263))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19862 t18268)
(.stop 191 t19862 t18269))
(.right true 163750000000000000000000000
(.stop 95 t19864 t18268)
(.stop 191 t19864 t18269))))))))))

theorem tree10_ok : Route.test 92 359 62518463294930 tree10 x1 y0 = true := by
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
(.stop 63 t19867 t18156)
(.stop 63 t19868 t18156))
(.left true 215937500000000000000000000
(.stop 95 t19867 t18158)
(.left true 310859375000000000000000000
(.stop 95 t19869 t18158)
(.stop 63 t19870 t18158))))
(.left true 215937500000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t19871 t18156)
(.right false 257250000000000000000000000
(.stop 95 t19871 t18162)
(.stop 95 t19871 t18163)))
(.right false 171500000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t19872 t18156)
(.stop 63 t19873 t18156))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19872 t18162)
(.stop 95 t19872 t18163))
(.left false 187500000000000000000000000
(.stop 63 t19874 t18158)
(.stop 95 t19875 t18158))))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 127 t19867 t18164)
(.left true 310859375000000000000000000
(.stop 95 t19869 t18164)
(.stop 95 t19870 t18164)))
(.left true 215937500000000000000000000
(.stop 127 t19867 t18165)
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t19876 t18165)
(.stop 95 t19877 t18165))
(.left false 62500000000000000000000000
(.stop 63 t19878 t18165)
(.stop 95 t19879 t18165)))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t19880 t18164)
(.right true 105000000000000000000000000
(.stop 95 t19881 t18169)
(.stop 95 t19881 t18167)))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t19882 t18164)
(.right true 105000000000000000000000000
(.stop 95 t19883 t18169)
(.stop 95 t19883 t18167)))
(.left false 187500000000000000000000000
(.stop 95 t19874 t18164)
(.right false 428750000000000000000000000
(.stop 95 t19875 t19884)
(.stop 95 t19875 t19885)))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t19880 t18165)
(.right true 105000000000000000000000000
(.stop 95 t19881 t18173)
(.stop 95 t19881 t18172)))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t19882 t18165)
(.right true 105000000000000000000000000
(.stop 95 t19883 t18173)
(.stop 95 t19883 t18172)))
(.left false 187500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19886 t18165)
(.stop 95 t19887 t18165))
(.right true 105000000000000000000000000
(.stop 95 t19875 t18173)
(.left true 372558593750000000000000000
(.stop 95 t19888 t18172)
(.stop 95 t19889 t18172)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t19890 t18340)
(.stop 47 t19891 t18340))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t19892 t18156)
(.left false 187500000000000000000000000
(.stop 63 t19893 t18158)
(.stop 63 t19894 t18158)))
(.stop 63 t19895 t18340)))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t19890 t18164)
(.stop 47 t19891 t18164))
(.left true 614609375000000000000000000
(.stop 95 t19890 t18165)
(.stop 63 t19891 t18165)))
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t19893 t18164)
(.stop 95 t19894 t18164))
(.left false 187500000000000000000000000
(.stop 95 t19893 t18165)
(.left true 524433593750000000000000000
(.stop 95 t19896 t18165)
(.stop 63 t19897 t18165))))
(.right false 514500000000000000000000000
(.stop 63 t19895 t18164)
(.left false 187500000000000000000000000
(.stop 63 t19898 t18165)
(.stop 63 t19899 t18165))))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t19900 t18340)
(.left true 1070234375000000000000000000
(.stop 47 t19901 t18340)
(.stop 31 t19902 t18340)))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t19903 t18348)
(.stop 31 t19904 t18348))
(.left true 1070234375000000000000000000
(.stop 47 t19901 t18348)
(.stop 31 t19902 t18348))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19905 t18156)
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t19906 t18156)
(.stop 95 t19907 t18156))
(.left false 312500000000000000000000000
(.stop 63 t19908 t18156)
(.stop 95 t19909 t18156))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19905 t18162)
(.right true 105000000000000000000000000
(.stop 95 t19905 t18179)
(.stop 95 t19905 t18178)))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t19906 t18162)
(.stop 95 t19907 t18162))
(.left false 312500000000000000000000000
(.stop 95 t19906 t18163)
(.stop 95 t19907 t18163)))
(.left false 312500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19908 t18162)
(.stop 95 t19908 t18163))
(.right false 257250000000000000000000000
(.stop 95 t19909 t18162)
(.left true 372558593750000000000000000
(.stop 95 t19910 t18163)
(.stop 95 t19911 t18163)))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19912 t18156)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19913 t18181)
(.stop 95 t19913 t18182))
(.left false 437500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19914 t18181)
(.stop 95 t19914 t18182))
(.right false 85750000000000000000000000
(.stop 95 t19915 t18181)
(.left true 372558593750000000000000000
(.stop 95 t19916 t18182)
(.stop 95 t19917 t18182))))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19912 t18162)
(.right true 105000000000000000000000000
(.stop 95 t19912 t18179)
(.stop 95 t19912 t18178)))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19913 t18362)
(.stop 127 t19913 t18361))
(.right true 105000000000000000000000000
(.stop 127 t19913 t18179)
(.left false 437500000000000000000000000
(.stop 95 t19918 t18178)
(.stop 127 t19919 t18178))))
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19920 t18162)
(.stop 95 t19921 t18162))
(.left true 372558593750000000000000000
(.stop 95 t19916 t18162)
(.stop 191 t19917 t18162)))
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19914 t18179)
(.left true 372558593750000000000000000
(.stop 95 t19920 t18178)
(.stop 95 t19921 t18178)))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19916 t18179)
(.stop 95 t19917 t18179))
(.left true 372558593750000000000000000
(.stop 95 t19916 t18178)
(.stop 127 t19917 t18178)))))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19905 t18169)
(.left false 312500000000000000000000000
(.stop 127 t19922 t18167)
(.stop 127 t19923 t18167)))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19906 t18169)
(.right false 428750000000000000000000000
(.stop 95 t19906 t18185)
(.stop 95 t19906 t18187)))
(.right true 105000000000000000000000000
(.stop 127 t19907 t18169)
(.right false 428750000000000000000000000
(.stop 95 t19907 t18185)
(.stop 127 t19907 t18187))))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19908 t18169)
(.right false 428750000000000000000000000
(.stop 95 t19908 t18185)
(.stop 127 t19908 t18187)))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19910 t18169)
(.stop 95 t19911 t18169))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19910 t18185)
(.stop 95 t19911 t18185))
(.left true 372558593750000000000000000
(.stop 95 t19910 t18187)
(.stop 95 t19911 t18187)))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19905 t18173)
(.left false 312500000000000000000000000
(.stop 127 t19922 t18172)
(.stop 127 t19923 t18172)))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19906 t18173)
(.stop 127 t19906 t18172))
(.right true 105000000000000000000000000
(.stop 127 t19907 t18173)
(.left true 258652343750000000000000000
(.stop 95 t19924 t18172)
(.stop 127 t19925 t18172))))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19908 t18173)
(.left true 372558593750000000000000000
(.stop 95 t19926 t18172)
(.stop 127 t19927 t18172)))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19910 t18173)
(.stop 95 t19911 t18173))
(.left true 372558593750000000000000000
(.stop 159 t19910 t18172)
(.right false 600250000000000000000000000
(.stop 127 t19911 t18383)
(.stop 127 t19911 t18384))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19912 t18169)
(.right false 428750000000000000000000000
(.stop 127 t19912 t18185)
(.stop 127 t19912 t18187)))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19913 t18372)
(.left false 437500000000000000000000000
(.stop 95 t19918 t18371)
(.stop 127 t19919 t18371)))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t19918 t18185)
(.stop 127 t19919 t18185))
(.left false 437500000000000000000000000
(.stop 127 t19918 t18187)
(.stop 127 t19919 t18187))))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19920 t18169)
(.right false 428750000000000000000000000
(.stop 95 t19921 t18504)
(.stop 95 t19921 t18505)))
(.right true 61250000000000000000000000
(.stop 127 t19915 t18372)
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19916 t18375)
(.stop 95 t19917 t18375))
(.left true 372558593750000000000000000
(.stop 95 t19916 t18376)
(.stop 127 t19917 t18376)))))
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19920 t18185)
(.stop 127 t19921 t18185))
(.left true 372558593750000000000000000
(.stop 127 t19920 t18187)
(.stop 159 t19921 t18187)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19916 t18185)
(.stop 191 t19917 t18185))
(.left true 372558593750000000000000000
(.stop 127 t19916 t18187)
(.left true 406967773437500000000000000
(.stop 127 t19928 t18187)
(.stop 159 t19929 t18187))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19912 t18173)
(.left false 437500000000000000000000000
(.stop 127 t19930 t18172)
(.stop 127 t19931 t18172)))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19913 t18190)
(.stop 159 t19913 t18189))
(.left false 437500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t19932 t18172)
(.stop 127 t19933 t18172))
(.left true 258652343750000000000000000
(.stop 127 t19934 t18172)
(.stop 127 t19935 t18172))))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19920 t18173)
(.right true 61250000000000000000000000
(.stop 95 t19921 t18190)
(.stop 127 t19921 t18189)))
(.right true 61250000000000000000000000
(.stop 127 t19915 t18190)
(.left true 372558593750000000000000000
(.stop 127 t19916 t18189)
(.stop 159 t19917 t18189))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t19920 t18383)
(.stop 127 t19920 t18384))
(.right false 600250000000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t19936 t18383)
(.stop 159 t19937 t18383))
(.left false 406250000000000000000000000
(.stop 127 t19936 t18384)
(.stop 159 t19937 t18384))))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t19916 t18383)
(.stop 159 t19916 t18384))
(.right false 600250000000000000000000000
(.left true 406967773437500000000000000
(.stop 127 t19928 t18383)
(.stop 191 t19929 t18383))
(.right true 131250000000000000000000000
(.stop 191 t19917 t18463)
(.left true 406967773437500000000000000
(.stop 127 t19928 t18461)
(.stop 159 t19929 t18461))))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t19938 t18156)
(.stop 63 t19939 t18156))
(.left false 312500000000000000000000000
(.stop 95 t19938 t18158)
(.left true 524433593750000000000000000
(.stop 127 t19940 t18158)
(.stop 63 t19941 t18158))))
(.right false 171500000000000000000000000
(.stop 63 t19942 t18156)
(.left false 312500000000000000000000000
(.stop 47 t19943 t18158)
(.stop 63 t19944 t18158))))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t19945 t18156)
(.left true 524433593750000000000000000
(.stop 95 t19946 t18156)
(.stop 95 t19947 t18156)))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19948 t18162)
(.stop 63 t19949 t18162))
(.left true 524433593750000000000000000
(.stop 95 t19948 t18163)
(.stop 95 t19949 t18163)))
(.right false 257250000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19946 t18162)
(.stop 95 t19947 t18162))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19946 t18179)
(.stop 127 t19946 t18178))
(.right true 105000000000000000000000000
(.stop 95 t19947 t18179)
(.stop 95 t19947 t18178))))))
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t19950 t18156)
(.stop 95 t19951 t18156))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t19952 t18158)
(.stop 47 t19953 t18158))
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19954 t18162)
(.stop 95 t19954 t18163))
(.stop 63 t19955 t18158))))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19956 t18164)
(.stop 95 t19957 t18164))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19940 t19884)
(.stop 127 t19940 t19885))
(.right false 428750000000000000000000000
(.stop 95 t19941 t19884)
(.stop 95 t19941 t19885))))
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19956 t18173)
(.stop 95 t19956 t18172))
(.right false 600250000000000000000000000
(.stop 63 t19957 t19958)
(.stop 95 t19957 t19959)))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19940 t18173)
(.right false 600250000000000000000000000
(.stop 95 t19940 t18383)
(.stop 127 t19940 t18384)))
(.right true 105000000000000000000000000
(.stop 95 t19941 t18173)
(.right false 600250000000000000000000000
(.stop 95 t19941 t18383)
(.stop 95 t19941 t18384))))))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t19943 t18164)
(.left true 714277343750000000000000000
(.stop 63 t19960 t18164)
(.stop 47 t19961 t18164)))
(.left false 312500000000000000000000000
(.stop 95 t19943 t18165)
(.left true 714277343750000000000000000
(.stop 95 t19960 t18165)
(.stop 63 t19961 t18165)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t19948 t18169)
(.right false 428750000000000000000000000
(.stop 95 t19948 t18185)
(.stop 127 t19948 t18187)))
(.right false 428750000000000000000000000
(.stop 127 t19949 t19884)
(.right true 105000000000000000000000000
(.stop 95 t19949 t18505)
(.stop 127 t19949 t18187))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t19946 t18504)
(.stop 191 t19946 t18505))
(.right false 428750000000000000000000000
(.stop 95 t19947 t18504)
(.stop 127 t19947 t18505)))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t19962 t18185)
(.stop 127 t19963 t18185))
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 127 t19964 t18187)
(.stop 159 t19965 t18187))
(.left false 468750000000000000000000000
(.stop 127 t19966 t18187)
(.stop 159 t19967 t18187))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t19968 t18185)
(.stop 95 t19969 t18185))
(.left true 568334960937500000000000000
(.stop 191 t19968 t18187)
(.stop 127 t19969 t18187))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t19952 t19884)
(.stop 95 t19952 t19885))
(.stop 63 t19953 t18164))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19954 t19884)
(.right true 105000000000000000000000000
(.stop 95 t19954 t18505)
(.stop 95 t19954 t18187)))
(.stop 63 t19955 t18164))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19948 t18190)
(.stop 127 t19948 t18189))
(.right false 600250000000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t19970 t18383)
(.stop 159 t19971 t18383))
(.left false 406250000000000000000000000
(.stop 127 t19970 t18384)
(.left true 482905273437500000000000000
(.stop 127 t19972 t18384)
(.stop 127 t19973 t18384)))))
(.right true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19949 t19976)
(.stop 95 t19949 t19977))
(.right false 600250000000000000000000000
(.left false 406250000000000000000000000
(.stop 95 t19974 t18383)
(.stop 127 t19975 t18383))
(.left false 406250000000000000000000000
(.stop 95 t19974 t18384)
(.stop 159 t19975 t18384)))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19946 t18190)
(.right false 600250000000000000000000000
(.stop 127 t19946 t18464)
(.stop 127 t19946 t18465)))
(.right true 61250000000000000000000000
(.stop 95 t19947 t18190)
(.right false 600250000000000000000000000
(.stop 127 t19947 t18464)
(.stop 127 t19947 t18465))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 159 t19964 t18383)
(.stop 191 t19965 t18383))
(.left false 468750000000000000000000000
(.stop 127 t19966 t18383)
(.stop 191 t19967 t18383)))
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 159 t19964 t18384)
(.right true 131250000000000000000000000
(.stop 159 t19965 t18463)
(.stop 191 t19965 t18461)))
(.left false 468750000000000000000000000
(.stop 191 t19966 t18384)
(.right true 131250000000000000000000000
(.stop 159 t19967 t18463)
(.stop 191 t19967 t18461)))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 127 t19978 t18383)
(.stop 159 t19979 t18383))
(.left false 468750000000000000000000000
(.stop 95 t19980 t18383)
(.stop 127 t19981 t18383)))
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 159 t19978 t18384)
(.right true 131250000000000000000000000
(.stop 127 t19979 t18463)
(.stop 191 t19979 t18461)))
(.left false 468750000000000000000000000
(.stop 127 t19980 t18384)
(.stop 159 t19981 t18384)))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19952 t18173)
(.right false 600250000000000000000000000
(.stop 95 t19952 t18383)
(.stop 95 t19952 t18384)))
(.stop 63 t19953 t18165))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t19954 t18173)
(.right false 600250000000000000000000000
(.stop 159 t19954 t18383)
(.left true 663256835937500000000000000
(.stop 127 t19982 t18384)
(.stop 95 t19983 t18384))))
(.stop 95 t19955 t18165)))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t19984 t18340)
(.stop 31 t19985 t18340))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19984 t18164)
(.stop 47 t19984 t18165))
(.stop 31 t19985 t18348)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t19986 t18340)
(.stop 47 t19987 t18340))
(.stop 47 t19988 t18340))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 95 t19989 t18164)
(.left false 437500000000000000000000000
(.stop 47 t19986 t18165)
(.stop 63 t19987 t18165)))
(.stop 47 t19988 t18348)))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t19990 t18340)
(.stop 47 t19990 t18348))
(.stop 23 t19991 t18412))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t19992 t18412)
(.right false 343000000000000000000000000
(.stop 31 t19993 t18340)
(.stop 31 t19993 t18348)))
(.stop 31 t19994 t18412)))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t19995 t18412)
(.stop 15 t19996 t18412))
(.left true 3860937500000000000000000000
(.stop 23 t19997 t18412)
(.stop 15 t19998 t18412)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19999 t18156)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20000 t18181)
(.stop 95 t20000 t18182))
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t20001 t18181)
(.left true 372558593750000000000000000
(.stop 95 t20002 t18181)
(.stop 95 t20003 t18181)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18182)
(.stop 95 t20005 t18182))
(.left true 372558593750000000000000000
(.stop 95 t20002 t18182)
(.right false 128625000000000000000000000
(.stop 95 t20003 t18479)
(.stop 127 t20003 t18480)))))))
(.left true 215937500000000000000000000
(.stop 95 t20006 t18156)
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20007 t18181)
(.stop 127 t20007 t18182))
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18181)
(.stop 95 t20009 t18181))
(.left true 372558593750000000000000000
(.stop 95 t20010 t18181)
(.stop 127 t20011 t18181)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18182)
(.right true 105000000000000000000000000
(.stop 127 t20009 t18435)
(.stop 127 t20009 t18434)))
(.left true 372558593750000000000000000
(.stop 95 t20010 t18182)
(.right true 105000000000000000000000000
(.stop 127 t20011 t18435)
(.stop 159 t20011 t18434))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19999 t18162)
(.right true 105000000000000000000000000
(.stop 95 t19999 t18179)
(.stop 95 t19999 t18178)))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20000 t18362)
(.stop 127 t20000 t18361))
(.left false 562500000000000000000000000
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18362)
(.stop 95 t20005 t18362))
(.left true 372558593750000000000000000
(.stop 95 t20004 t18361)
(.stop 127 t20005 t18361)))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20002 t18362)
(.stop 127 t20003 t18362))
(.left true 372558593750000000000000000
(.stop 95 t20002 t18361)
(.stop 191 t20003 t18361)))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20000 t18179)
(.left false 562500000000000000000000000
(.stop 127 t20012 t18178)
(.stop 127 t20013 t18178)))
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18179)
(.stop 127 t20005 t18179))
(.left true 372558593750000000000000000
(.stop 95 t20002 t18179)
(.right true 61250000000000000000000000
(.stop 95 t20003 t18443)
(.stop 127 t20003 t18442))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20004 t18178)
(.stop 191 t20005 t18178))
(.left true 372558593750000000000000000
(.stop 127 t20002 t18178)
(.right false 300125000000000000000000000
(.stop 127 t20003 t18450)
(.stop 159 t20003 t18451))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t20006 t18162)
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20007 t18362)
(.stop 127 t20007 t18361))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18362)
(.right true 61250000000000000000000000
(.stop 95 t20009 t18447)
(.stop 127 t20009 t18446)))
(.left true 372558593750000000000000000
(.stop 95 t20010 t18362)
(.right true 61250000000000000000000000
(.stop 127 t20011 t18447)
(.stop 127 t20011 t18446))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20008 t18361)
(.right false 214375000000000000000000000
(.stop 127 t20009 t18444)
(.stop 127 t20009 t18445)))
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20010 t18444)
(.stop 127 t20011 t18444))
(.left true 372558593750000000000000000
(.stop 95 t20010 t18445)
(.stop 127 t20011 t18445)))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t20006 t18179)
(.stop 95 t20006 t18178))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20007 t18179)
(.stop 159 t20007 t18178))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18443)
(.stop 127 t20009 t18443))
(.left true 372558593750000000000000000
(.stop 95 t20008 t18442)
(.stop 127 t20009 t18442)))
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20010 t18443)
(.stop 127 t20011 t18443))
(.left true 372558593750000000000000000
(.stop 95 t20010 t18442)
(.stop 127 t20011 t18442))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20008 t18178)
(.right false 300125000000000000000000000
(.stop 127 t20009 t18450)
(.stop 159 t20009 t18451)))
(.left true 372558593750000000000000000
(.stop 127 t20010 t18178)
(.right false 300125000000000000000000000
(.stop 159 t20011 t18450)
(.stop 159 t20011 t18451))))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19999 t18169)
(.right false 428750000000000000000000000
(.stop 127 t19999 t18185)
(.stop 127 t19999 t18187)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20000 t18372)
(.right false 428750000000000000000000000
(.stop 127 t20000 t18375)
(.stop 127 t20000 t18376)))
(.right true 61250000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18372)
(.stop 127 t20005 t18372))
(.left true 372558593750000000000000000
(.stop 95 t20002 t18372)
(.stop 127 t20003 t18372)))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18375)
(.stop 127 t20005 t18375))
(.left true 372558593750000000000000000
(.stop 95 t20004 t18376)
(.stop 127 t20005 t18376)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20002 t18375)
(.stop 127 t20003 t18375))
(.left true 372558593750000000000000000
(.stop 95 t20002 t18376)
(.stop 127 t20003 t18376))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t20012 t18185)
(.stop 127 t20013 t18185))
(.left false 562500000000000000000000000
(.stop 127 t20012 t18187)
(.stop 159 t20013 t18187)))
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20004 t18185)
(.left true 406967773437500000000000000
(.stop 127 t20014 t18185)
(.stop 159 t20015 t18185)))
(.left true 372558593750000000000000000
(.stop 127 t20002 t18185)
(.right true 131250000000000000000000000
(.stop 191 t20003 t18455)
(.stop 255 t20003 t18454))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20004 t18187)
(.right true 131250000000000000000000000
(.stop 191 t20005 t18453)
(.stop 319 t20005 t18452)))
(.left true 372558593750000000000000000
(.stop 159 t20002 t18187)
(.right true 131250000000000000000000000
(.stop 191 t20003 t18453)
(.left true 406967773437500000000000000
(.stop 127 t20016 t18452)
(.stop 191 t20017 t18452)))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t20006 t18169)
(.right false 428750000000000000000000000
(.stop 127 t20006 t18185)
(.stop 127 t20006 t18187)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20007 t18372)
(.stop 191 t20007 t18371))
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18372)
(.stop 159 t20009 t18372))
(.left true 372558593750000000000000000
(.stop 127 t20010 t18372)
(.right false 428750000000000000000000000
(.stop 127 t20011 t18456)
(.stop 127 t20011 t18457))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20008 t18375)
(.stop 127 t20009 t18375))
(.left true 372558593750000000000000000
(.stop 127 t20010 t18375)
(.stop 127 t20011 t18375)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20008 t18376)
(.stop 127 t20009 t18376))
(.left true 372558593750000000000000000
(.stop 127 t20010 t18376)
(.stop 159 t20011 t18376))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t20007 t18455)
(.stop 159 t20007 t18454))
(.right true 131250000000000000000000000
(.stop 159 t20007 t18453)
(.stop 159 t20007 t18452)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t20008 t18185)
(.stop 127 t20010 t18185))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20009 t18455)
(.stop 255 t20009 t18454))
(.right true 131250000000000000000000000
(.stop 191 t20011 t18455)
(.stop 191 t20011 t18454))))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t20008 t18187)
(.stop 159 t20010 t18187))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20009 t18453)
(.stop 255 t20009 t18452))
(.right true 131250000000000000000000000
(.stop 191 t20011 t18453)
(.stop 255 t20011 t18452)))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19999 t18173)
(.right true 131250000000000000000000000
(.stop 127 t19999 t18192)
(.stop 159 t19999 t18191)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20000 t18190)
(.stop 159 t20000 t18189))
(.right true 61250000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18190)
(.stop 95 t20005 t18190))
(.left true 372558593750000000000000000
(.stop 95 t20002 t18190)
(.stop 127 t20003 t18190)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20004 t18189)
(.right false 600250000000000000000000000
(.stop 127 t20005 t18464)
(.stop 127 t20005 t18465)))
(.left true 372558593750000000000000000
(.stop 127 t20002 t18189)
(.right false 600250000000000000000000000
(.stop 127 t20003 t18464)
(.stop 127 t20003 t18465))))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t20012 t18192)
(.stop 159 t20013 t18192))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t20018 t18191)
(.stop 127 t20019 t18191))
(.stop 191 t20013 t18191)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t20004 t18383)
(.stop 159 t20004 t18384))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t20005 t18462)
(.left true 406967773437500000000000000
(.stop 159 t20014 t18460)
(.stop 191 t20015 t18460)))
(.right true 131250000000000000000000000
(.stop 255 t20005 t18463)
(.left true 406967773437500000000000000
(.stop 159 t20014 t18461)
(.stop 191 t20015 t18461)))))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20002 t18192)
(.stop 255 t20002 t18191))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t20003 t18462)
(.left true 406967773437500000000000000
(.stop 159 t20016 t18460)
(.stop 191 t20017 t18460)))
(.right true 131250000000000000000000000
(.stop 255 t20003 t18463)
(.left true 406967773437500000000000000
(.stop 159 t20016 t18461)
(.stop 255 t20017 t18461)))))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t20006 t18173)
(.right true 131250000000000000000000000
(.stop 127 t20006 t18192)
(.stop 127 t20006 t18191)))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20007 t18190)
(.stop 159 t20007 t18189))
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18190)
(.stop 127 t20009 t18190))
(.left true 372558593750000000000000000
(.stop 95 t20010 t18190)
(.stop 191 t20011 t18190)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20008 t18189)
(.right false 600250000000000000000000000
(.stop 127 t20009 t18464)
(.stop 159 t20009 t18465)))
(.left true 372558593750000000000000000
(.stop 127 t20010 t18189)
(.right false 600250000000000000000000000
(.stop 159 t20011 t18464)
(.stop 159 t20011 t18465))))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 319 t20007 t18192)
(.right false 600250000000000000000000000
(.stop 159 t20007 t18460)
(.stop 159 t20007 t18461)))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t20008 t18192)
(.stop 159 t20010 t18192))
(.left false 687500000000000000000000000
(.stop 255 t20008 t18191)
(.stop 191 t20010 t18191)))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t20009 t18462)
(.stop 255 t20009 t18463))
(.right false 600250000000000000000000000
(.stop 319 t20009 t18460)
(.stop 319 t20009 t18461)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t20011 t18462)
(.stop 191 t20011 t18463))
(.right false 600250000000000000000000000
(.stop 255 t20011 t18460)
(.stop 255 t20011 t18461)))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20020 t18181)
(.stop 127 t20020 t18182))
(.right false 85750000000000000000000000
(.stop 95 t20021 t18181)
(.stop 95 t20021 t18182)))
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t20022 t18181)
(.stop 95 t20023 t18181))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.stop 127 t20022 t18479)
(.right true 105000000000000000000000000
(.stop 127 t20022 t18439)
(.stop 127 t20022 t18437)))
(.left true 568334960937500000000000000
(.right false 128625000000000000000000000
(.stop 95 t20024 t18479)
(.stop 127 t20024 t18480))
(.stop 127 t20025 t18182)))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20020 t18362)
(.right false 214375000000000000000000000
(.stop 95 t20020 t18444)
(.stop 127 t20020 t18445)))
(.right true 105000000000000000000000000
(.stop 95 t20021 t18362)
(.stop 159 t20021 t18361)))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20022 t18447)
(.left true 482905273437500000000000000
(.stop 127 t20026 t18446)
(.stop 127 t20027 t18446)))
(.right false 214375000000000000000000000
(.stop 159 t20022 t18444)
(.left true 482905273437500000000000000
(.stop 127 t20026 t18445)
(.stop 127 t20027 t18445))))
(.right true 105000000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20024 t18362)
(.stop 127 t20025 t18362))
(.right false 214375000000000000000000000
(.stop 159 t20023 t18444)
(.left true 568334960937500000000000000
(.stop 127 t20024 t18445)
(.stop 127 t20025 t18445))))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20020 t18443)
(.stop 127 t20020 t18442))
(.left true 482905273437500000000000000
(.stop 159 t20028 t18178)
(.stop 255 t20029 t18178)))
(.right true 105000000000000000000000000
(.stop 191 t20021 t18179)
(.left true 568334960937500000000000000
(.stop 159 t20030 t18178)
(.stop 127 t20031 t18178))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20022 t18443)
(.left true 482905273437500000000000000
(.stop 127 t20026 t18442)
(.stop 127 t20027 t18442)))
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20026 t18450)
(.stop 159 t20027 t18450))
(.left true 482905273437500000000000000
(.stop 159 t20026 t18451)
(.left false 593750000000000000000000000
(.stop 127 t20032 t18451)
(.stop 159 t20033 t18451)))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20023 t18443)
(.left true 568334960937500000000000000
(.stop 127 t20024 t18442)
(.stop 127 t20025 t18442)))
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t20034 t18178)
(.right false 300125000000000000000000000
(.stop 127 t20035 t18450)
(.stop 127 t20035 t18451)))
(.left false 593750000000000000000000000
(.stop 127 t20036 t18178)
(.stop 191 t20037 t18178))))))))
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t20038 t18156)
(.stop 63 t20039 t18156))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20040 t18181)
(.stop 95 t20040 t18182))
(.stop 63 t20041 t18156)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t20038 t18162)
(.right true 105000000000000000000000000
(.stop 95 t20038 t18179)
(.stop 95 t20038 t18178)))
(.stop 63 t20039 t18158))
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20040 t18362)
(.left true 663256835937500000000000000
(.stop 95 t20042 t18361)
(.stop 95 t20043 t18361)))
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20042 t18179)
(.stop 95 t20043 t18179))
(.left true 663256835937500000000000000
(.stop 159 t20042 t18178)
(.stop 95 t20043 t18178))))
(.right false 257250000000000000000000000
(.stop 63 t20041 t18162)
(.stop 95 t20041 t18163))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 687500000000000000000000000
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18181)
(.stop 127 t20045 t18181))
(.left true 568334960937500000000000000
(.stop 127 t20046 t18181)
(.stop 127 t20047 t18181)))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18479)
(.stop 127 t20045 t18479))
(.right true 105000000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18439)
(.stop 127 t20045 t18439))
(.left true 482905273437500000000000000
(.stop 127 t20044 t18437)
(.stop 127 t20045 t18437))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20046 t18479)
(.stop 127 t20047 t18479))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20048 t18480)
(.stop 127 t20049 t18480))
(.left false 656250000000000000000000000
(.stop 95 t20050 t18480)
(.stop 127 t20051 t18480))))))
(.right false 85750000000000000000000000
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20052 t18482)
(.stop 127 t20053 t18482))
(.left true 482905273437500000000000000
(.stop 95 t20052 t18484)
(.left false 718750000000000000000000000
(.stop 95 t20054 t18484)
(.stop 127 t20055 t18484))))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18181)
(.right false 42875000000000000000000000
(.stop 127 t20057 t18482)
(.stop 127 t20057 t18484)))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18181)
(.right false 42875000000000000000000000
(.stop 95 t20059 t18482)
(.stop 127 t20059 t18484)))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18438)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18438)
(.stop 127 t20055 t18438)))
(.left true 482905273437500000000000000
(.stop 127 t20052 t18439)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18439)
(.stop 127 t20055 t18439))))
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18436)
(.stop 159 t20053 t18436))
(.left true 482905273437500000000000000
(.stop 127 t20052 t18437)
(.stop 191 t20053 t18437))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18479)
(.right true 105000000000000000000000000
(.stop 127 t20057 t18438)
(.stop 127 t20057 t18436)))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18479)
(.right true 105000000000000000000000000
(.stop 127 t20059 t18438)
(.stop 127 t20059 t18436))))
(.right true 105000000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18439)
(.stop 159 t20057 t18439))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18439)
(.stop 159 t20059 t18439)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18437)
(.stop 127 t20057 t18437))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18437)
(.stop 127 t20059 t18437))))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t20060 t18181)
(.stop 95 t20061 t18181))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 95 t20062 t18182)
(.stop 127 t20063 t18182))
(.stop 95 t20061 t18182)))
(.stop 95 t20064 t18156))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 95 t20065 t18181)
(.stop 127 t20066 t18181))
(.stop 95 t20067 t18181))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t20065 t18479)
(.stop 127 t20065 t18480))
(.right false 128625000000000000000000000
(.stop 127 t20066 t18479)
(.right true 105000000000000000000000000
(.stop 127 t20066 t18439)
(.stop 127 t20066 t18437))))
(.left false 718750000000000000000000000
(.stop 95 t20068 t18182)
(.stop 127 t20069 t18182))))
(.right false 85750000000000000000000000
(.stop 95 t20070 t18181)
(.stop 127 t20070 t18182)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20044 t18447)
(.stop 127 t20045 t18447))
(.left true 482905273437500000000000000
(.stop 127 t20044 t18446)
(.left false 656250000000000000000000000
(.stop 127 t20071 t18446)
(.stop 127 t20072 t18446))))
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18444)
(.stop 159 t20045 t18444))
(.left true 482905273437500000000000000
(.stop 127 t20044 t18445)
(.stop 159 t20045 t18445))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20046 t18447)
(.stop 127 t20047 t18447))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20048 t18446)
(.stop 127 t20049 t18446))
(.left false 656250000000000000000000000
(.stop 95 t20050 t18446)
(.stop 127 t20051 t18446))))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t20046 t18444)
(.stop 191 t20047 t18444))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20048 t18445)
(.stop 127 t20049 t18445))
(.left false 656250000000000000000000000
(.stop 127 t20050 t18445)
(.stop 127 t20051 t18445))))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18447)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18447)
(.stop 127 t20055 t18447)))
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18496)
(.stop 159 t20053 t18496))
(.left true 482905273437500000000000000
(.stop 127 t20052 t18497)
(.stop 159 t20053 t18497))))
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18444)
(.stop 255 t20053 t18444))
(.left true 482905273437500000000000000
(.stop 159 t20052 t18445)
(.left false 718750000000000000000000000
(.stop 159 t20054 t18445)
(.stop 159 t20055 t18445)))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18447)
(.stop 159 t20057 t18447))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18447)
(.stop 127 t20059 t18447)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 255 t20056 t18446)
(.right false 214375000000000000000000000
(.stop 127 t20057 t18496)
(.stop 127 t20057 t18497)))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18446)
(.right false 214375000000000000000000000
(.stop 127 t20059 t18496)
(.stop 127 t20059 t18497)))))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18444)
(.stop 159 t20057 t18444))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18444)
(.stop 159 t20059 t18444)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t20056 t18445)
(.stop 191 t20057 t18445))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18445)
(.stop 159 t20059 t18445)))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18443)
(.stop 127 t20045 t18443))
(.left true 482905273437500000000000000
(.stop 127 t20044 t18442)
(.left false 656250000000000000000000000
(.stop 127 t20071 t18442)
(.stop 127 t20072 t18442))))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20046 t18443)
(.stop 127 t20047 t18443))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20048 t18442)
(.stop 159 t20049 t18442))
(.left false 656250000000000000000000000
(.stop 127 t20050 t18442)
(.stop 127 t20051 t18442)))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18443)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18443)
(.stop 127 t20055 t18443)))
(.left true 482905273437500000000000000
(.stop 159 t20052 t18442)
(.left false 718750000000000000000000000
(.stop 159 t20054 t18442)
(.stop 159 t20055 t18442))))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18443)
(.stop 159 t20057 t18443))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18443)
(.stop 127 t20059 t18443)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t20056 t18442)
(.right false 300125000000000000000000000
(.stop 159 t20057 t18626)
(.stop 159 t20057 t18627)))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18442)
(.right false 300125000000000000000000000
(.stop 127 t20059 t18626)
(.stop 159 t20059 t18627)))))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20044 t18450)
(.stop 319 t20045 t18450))
(.left true 482905273437500000000000000
(.stop 159 t20044 t18451)
(.left false 656250000000000000000000000
(.stop 159 t20071 t18451)
(.stop 159 t20072 t18451))))
(.left true 568334960937500000000000000
(.right false 300125000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t20048 t18450)
(.stop 159 t20049 t18450))
(.left false 656250000000000000000000000
(.stop 159 t20048 t18451)
(.stop 255 t20049 t18451)))
(.left false 656250000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20050 t18450)
(.stop 159 t20050 t18451))
(.right false 300125000000000000000000000
(.stop 159 t20051 t18450)
(.stop 191 t20051 t18451)))))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20052 t18450)
(.left false 718750000000000000000000000
(.stop 159 t20054 t18450)
(.stop 159 t20055 t18450)))
(.left true 482905273437500000000000000
(.stop 191 t20052 t18451)
(.left false 718750000000000000000000000
(.stop 191 t20054 t18451)
(.stop 191 t20055 t18451))))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t20056 t18450)
(.stop 255 t20057 t18450))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18450)
(.stop 191 t20059 t18450)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 319 t20056 t18451)
(.right true 131250000000000000000000000
(.stop 191 t20057 t18624)
(.stop 191 t20057 t18623)))
(.left false 718750000000000000000000000
(.stop 255 t20058 t18451)
(.stop 255 t20059 t18451))))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 95 t20062 t18362)
(.stop 127 t20063 t18362))
(.stop 95 t20061 t18362))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t20060 t18444)
(.stop 159 t20060 t18445))
(.stop 95 t20061 t18361)))
(.stop 95 t20064 t18162))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20065 t18447)
(.stop 127 t20065 t18446))
(.right true 61250000000000000000000000
(.stop 127 t20066 t18447)
(.stop 159 t20066 t18446)))
(.left false 718750000000000000000000000
(.stop 95 t20068 t18362)
(.stop 127 t20069 t18362)))
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t18444)
(.stop 127 t20066 t18444))
(.stop 127 t20067 t18444))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t18445)
(.stop 159 t20066 t18445))
(.stop 127 t20067 t18445))))
(.right true 105000000000000000000000000
(.stop 127 t20070 t18362)
(.stop 127 t20070 t18361))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.right true 61250000000000000000000000
(.stop 95 t20060 t18443)
(.stop 159 t20060 t18442))
(.stop 127 t20061 t18179))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t20062 t18178)
(.right false 300125000000000000000000000
(.stop 127 t20063 t18450)
(.stop 127 t20063 t18451)))
(.stop 127 t20061 t18178)))
(.right true 105000000000000000000000000
(.stop 95 t20064 t18179)
(.stop 95 t20064 t18178)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 95 t20065 t18443)
(.stop 127 t20066 t18443))
(.stop 127 t20067 t18443))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t18442)
(.stop 159 t20066 t18442))
(.stop 127 t20067 t18442)))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20065 t18450)
(.stop 159 t20065 t18451))
(.right false 300125000000000000000000000
(.stop 159 t20066 t18450)
(.stop 191 t20066 t18451)))
(.left false 718750000000000000000000000
(.stop 127 t20068 t18178)
(.stop 159 t20069 t18178))))
(.right true 105000000000000000000000000
(.stop 159 t20070 t18179)
(.stop 159 t20070 t18178))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20020 t18456)
(.stop 159 t20020 t18375))
(.right true 61250000000000000000000000
(.stop 95 t20020 t18457)
(.stop 255 t20020 t18376)))
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20021 t18456)
(.stop 127 t20021 t18375))
(.right true 61250000000000000000000000
(.stop 95 t20021 t18457)
(.stop 191 t20021 t18376))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t20022 t18456)
(.stop 127 t20022 t18457))
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20026 t18375)
(.stop 159 t20027 t18375))
(.left true 482905273437500000000000000
(.stop 127 t20026 t18376)
(.stop 159 t20027 t18376))))
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20023 t18456)
(.left true 568334960937500000000000000
(.stop 159 t20024 t18375)
(.stop 159 t20025 t18375)))
(.right true 61250000000000000000000000
(.stop 127 t20023 t18457)
(.left true 568334960937500000000000000
(.stop 191 t20024 t18376)
(.stop 159 t20025 t18376))))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 127 t20073 t18185)
(.stop 159 t20074 t18185))
(.left false 531250000000000000000000000
(.stop 127 t20075 t18185)
(.stop 191 t20076 t18185)))
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 191 t20073 t18187)
(.stop 255 t20074 t18187))
(.left false 531250000000000000000000000
(.stop 191 t20075 t18187)
(.right true 131250000000000000000000000
(.stop 159 t20076 t18453)
(.stop 255 t20076 t18452)))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 127 t20077 t18185)
(.stop 159 t20078 t18185))
(.left false 531250000000000000000000000
(.stop 95 t20079 t18185)
(.stop 127 t20080 t18185)))
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 159 t20077 t18187)
(.right true 131250000000000000000000000
(.stop 159 t20078 t18453)
(.stop 191 t20078 t18452)))
(.left false 531250000000000000000000000
(.stop 127 t20079 t18187)
(.stop 191 t20080 t18187)))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.right true 131250000000000000000000000
(.stop 191 t20026 t18455)
(.stop 255 t20026 t18454))
(.left false 593750000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20032 t20081)
(.stop 191 t20032 t20082))
(.right true 131250000000000000000000000
(.stop 191 t20033 t18455)
(.stop 255 t20033 t18454))))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20026 t18453)
(.left false 593750000000000000000000000
(.stop 191 t20032 t18453)
(.stop 255 t20033 t18453)))
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 191 t20083 t18452)
(.stop 191 t20084 t18452))
(.left false 593750000000000000000000000
(.stop 255 t20032 t18452)
(.stop 359 t20033 t18452)))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t20034 t20081)
(.stop 159 t20034 t20082))
(.right false 385875000000000000000000000
(.stop 159 t20035 t20081)
(.stop 255 t20035 t20082)))
(.left false 593750000000000000000000000
(.stop 191 t20036 t18185)
(.right false 385875000000000000000000000
(.stop 159 t20037 t20081)
(.stop 191 t20037 t20082))))
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20034 t18453)
(.stop 255 t20034 t18452))
(.right true 131250000000000000000000000
(.stop 255 t20035 t18453)
(.right false 471625000000000000000000000
(.stop 191 t20035 t20085)
(.stop 255 t20035 t20086))))
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20036 t18453)
(.stop 255 t20036 t18452))
(.right true 131250000000000000000000000
(.stop 191 t20037 t18453)
(.right false 471625000000000000000000000
(.stop 191 t20037 t20085)
(.stop 191 t20037 t20086)))))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t20038 t18504)
(.stop 127 t20038 t18505))
(.right false 428750000000000000000000000
(.stop 191 t20038 t18185)
(.left true 663256835937500000000000000
(.stop 159 t20087 t18187)
(.stop 95 t20088 t18187))))
(.right false 428750000000000000000000000
(.stop 63 t20039 t19884)
(.stop 95 t20039 t19885)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20040 t18456)
(.stop 159 t20040 t18375))
(.right true 61250000000000000000000000
(.stop 95 t20040 t18457)
(.left true 663256835937500000000000000
(.stop 127 t20042 t18376)
(.stop 95 t20043 t18376))))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 127 t20089 t18185)
(.stop 159 t20090 t18185))
(.stop 127 t20043 t18185))
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t20089 t18187)
(.stop 191 t20090 t18187))
(.stop 127 t20043 t18187))))
(.right true 105000000000000000000000000
(.stop 95 t20041 t18169)
(.right false 428750000000000000000000000
(.stop 95 t20041 t18185)
(.stop 95 t20041 t18187))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20020 t18190)
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20028 t18464)
(.stop 127 t20029 t18464))
(.left true 482905273437500000000000000
(.stop 127 t20028 t18465)
(.stop 159 t20029 t18465))))
(.right true 61250000000000000000000000
(.stop 127 t20021 t18190)
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20030 t18464)
(.stop 127 t20031 t18464))
(.left true 568334960937500000000000000
(.stop 127 t20030 t18465)
(.stop 127 t20031 t18465)))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t20022 t18512)
(.stop 127 t20022 t18513))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20026 t18464)
(.stop 191 t20027 t18464))
(.left true 482905273437500000000000000
(.stop 159 t20026 t18465)
(.stop 255 t20027 t18465))))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20024 t18190)
(.stop 127 t20025 t18190))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 127 t20034 t18464)
(.stop 127 t20035 t18464))
(.left false 593750000000000000000000000
(.stop 127 t20036 t18464)
(.stop 127 t20037 t18464)))
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 127 t20034 t18465)
(.stop 159 t20035 t18465))
(.left false 593750000000000000000000000
(.stop 127 t20036 t18465)
(.stop 127 t20037 t18465)))))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.right true 131250000000000000000000000
(.stop 255 t20028 t18462)
(.left false 531250000000000000000000000
(.stop 191 t20073 t18460)
(.stop 191 t20074 t18460)))
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20075 t18462)
(.stop 255 t20075 t18460))
(.right true 131250000000000000000000000
(.stop 191 t20076 t18462)
(.stop 319 t20076 t18460))))
(.left true 482905273437500000000000000
(.right true 131250000000000000000000000
(.stop 255 t20028 t18463)
(.left false 531250000000000000000000000
(.stop 191 t20073 t18461)
(.stop 255 t20074 t18461)))
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20075 t18463)
(.right false 643125000000000000000000000
(.stop 191 t20075 t20091)
(.stop 255 t20075 t20092)))
(.right true 131250000000000000000000000
(.stop 255 t20076 t18463)
(.right false 643125000000000000000000000
(.stop 255 t20076 t20091)
(.stop 255 t20076 t20092))))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20077 t18462)
(.stop 191 t20077 t18460))
(.right true 131250000000000000000000000
(.stop 191 t20078 t18462)
(.stop 255 t20078 t18460)))
(.left false 531250000000000000000000000
(.stop 191 t20079 t18383)
(.right true 131250000000000000000000000
(.stop 159 t20080 t18462)
(.stop 255 t20080 t18460))))
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20077 t18463)
(.stop 319 t20077 t18461))
(.right true 131250000000000000000000000
(.stop 255 t20078 t18463)
(.right false 643125000000000000000000000
(.stop 255 t20078 t20091)
(.stop 255 t20078 t20092))))
(.left false 531250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20079 t18463)
(.stop 191 t20079 t18461))
(.right true 131250000000000000000000000
(.stop 191 t20080 t18463)
(.right false 643125000000000000000000000
(.stop 191 t20080 t20091)
(.stop 255 t20080 t20092)))))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 319 t20026 t18462)
(.left false 593750000000000000000000000
(.stop 255 t20032 t18462)
(.stop 255 t20033 t18462)))
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t20083 t18460)
(.stop 255 t20084 t18460))
(.left false 593750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20032 t20093)
(.stop 255 t20032 t20094))
(.right false 557375000000000000000000000
(.stop 255 t20033 t20093)
(.stop 255 t20033 t20094)))))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 191 t20083 t18463)
(.stop 191 t20084 t18463))
(.left false 593750000000000000000000000
(.stop 319 t20032 t18463)
(.right true 120312500000000000000000000
(.stop 159 t20033 t18769)
(.stop 255 t20033 t18768))))
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t20083 t18461)
(.stop 255 t20084 t18461))
(.left false 593750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t20032 t20091)
(.stop 319 t20032 t20092))
(.right false 643125000000000000000000000
(.stop 319 t20033 t20091)
(.stop 319 t20033 t20092))))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t20034 t18462)
(.right false 557375000000000000000000000
(.stop 191 t20035 t20095)
(.stop 255 t20035 t20096)))
(.left false 593750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20034 t20093)
(.stop 255 t20034 t20094))
(.right false 557375000000000000000000000
(.stop 255 t20035 t20093)
(.stop 319 t20035 t20094))))
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20036 t18462)
(.right false 557375000000000000000000000
(.stop 191 t20036 t20093)
(.stop 255 t20036 t20094)))
(.right true 131250000000000000000000000
(.stop 359 t20037 t18462)
(.right false 557375000000000000000000000
(.stop 255 t20037 t20093)
(.stop 255 t20037 t20094)))))
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.left false 593750000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t20034 t18769)
(.stop 255 t20034 t18768))
(.right true 120312500000000000000000000
(.stop 159 t20035 t18769)
(.stop 255 t20035 t18768)))
(.left false 593750000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t20034 t20091)
(.left true 546087646484375000000000000
(.stop 255 t20097 t20092)
(.stop 255 t20098 t20092)))
(.right false 643125000000000000000000000
(.left true 546087646484375000000000000
(.stop 255 t20099 t20091)
(.stop 255 t20100 t20091))
(.left true 546087646484375000000000000
(.stop 255 t20099 t20092)
(.stop 255 t20100 t20092)))))
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t20036 t20101)
(.stop 191 t20036 t20102))
(.right false 643125000000000000000000000
(.stop 255 t20036 t20091)
(.stop 319 t20036 t20092)))
(.right true 131250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t20037 t18769)
(.stop 255 t20037 t18768))
(.right false 643125000000000000000000000
(.stop 319 t20037 t20091)
(.left true 591175537109375000000000000
(.stop 255 t20103 t20092)
(.stop 191 t20104 t20092))))))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20038 t18190)
(.right false 600250000000000000000000000
(.stop 127 t20038 t18464)
(.stop 127 t20038 t18465)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 531250000000000000000000000
(.stop 127 t20105 t18383)
(.stop 159 t20106 t18383))
(.stop 95 t20088 t18383))
(.left true 663256835937500000000000000
(.left false 531250000000000000000000000
(.stop 127 t20105 t18384)
(.stop 159 t20106 t18384))
(.stop 127 t20088 t18384))))
(.right true 105000000000000000000000000
(.stop 95 t20039 t18173)
(.stop 127 t20039 t18172)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20040 t18190)
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20042 t18464)
(.stop 95 t20043 t18464))
(.left true 663256835937500000000000000
(.stop 159 t20042 t18465)
(.stop 95 t20043 t18465))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 191 t20089 t18383)
(.right true 131250000000000000000000000
(.stop 159 t20090 t18462)
(.stop 191 t20090 t18460)))
(.stop 159 t20043 t18383))
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20089 t18463)
(.stop 191 t20089 t18461))
(.right true 131250000000000000000000000
(.stop 191 t20090 t18463)
(.stop 255 t20090 t18461)))
(.left false 593750000000000000000000000
(.stop 127 t20107 t18384)
(.stop 159 t20108 t18384)))))
(.right true 105000000000000000000000000
(.stop 127 t20041 t18173)
(.right false 600250000000000000000000000
(.stop 127 t20041 t18383)
(.stop 127 t20041 t18384)))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18456)
(.stop 127 t20045 t18456))
(.left true 482905273437500000000000000
(.stop 127 t20044 t18457)
(.stop 127 t20045 t18457)))
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18375)
(.left false 656250000000000000000000000
(.stop 127 t20071 t18375)
(.stop 159 t20072 t18375)))
(.left true 482905273437500000000000000
(.stop 159 t20044 t18376)
(.left false 656250000000000000000000000
(.stop 159 t20071 t18376)
(.stop 159 t20072 t18376)))))
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20046 t18456)
(.stop 127 t20047 t18456))
(.left true 568334960937500000000000000
(.stop 159 t20046 t18457)
(.stop 127 t20047 t18457)))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20048 t18375)
(.stop 159 t20049 t18375))
(.left false 656250000000000000000000000
(.stop 127 t20050 t18375)
(.stop 159 t20051 t18375)))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t20048 t18376)
(.stop 159 t20049 t18376))
(.left false 656250000000000000000000000
(.stop 127 t20050 t18376)
(.stop 159 t20051 t18376))))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18456)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18456)
(.stop 127 t20055 t18456)))
(.left true 482905273437500000000000000
(.stop 127 t20052 t18457)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18457)
(.stop 127 t20055 t18457))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18456)
(.stop 159 t20057 t18456))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18456)
(.stop 127 t20059 t18456)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18457)
(.stop 159 t20057 t18457))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18457)
(.stop 127 t20059 t18457)))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20052 t18375)
(.left false 718750000000000000000000000
(.stop 159 t20054 t18375)
(.stop 159 t20055 t18375)))
(.left true 482905273437500000000000000
(.stop 159 t20052 t18376)
(.left false 718750000000000000000000000
(.stop 159 t20054 t18376)
(.stop 159 t20055 t18376))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t20056 t18375)
(.right true 85312500000000000000000000
(.stop 159 t20057 t20116)
(.stop 159 t20057 t20115)))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18375)
(.right false 385875000000000000000000000
(.stop 159 t20059 t20117)
(.stop 159 t20059 t20118))))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t20056 t18376)
(.right true 85312500000000000000000000
(.stop 127 t20057 t18786)
(.stop 159 t20057 t18785)))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18376)
(.stop 191 t20059 t18376)))))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20044 t18455)
(.left false 656250000000000000000000000
(.stop 191 t20071 t18455)
(.stop 255 t20072 t18455)))
(.left true 482905273437500000000000000
(.stop 319 t20044 t18454)
(.left false 656250000000000000000000000
(.stop 319 t20071 t18454)
(.stop 319 t20072 t18454))))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t20048 t18455)
(.right false 385875000000000000000000000
(.stop 191 t20048 t18764)
(.stop 191 t20048 t18765)))
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20049 t20109)
(.stop 191 t20049 t20110))
(.right false 385875000000000000000000000
(.stop 191 t20049 t18764)
(.stop 255 t20049 t18765))))
(.left false 656250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20050 t20081)
(.right true 131250000000000000000000000
(.stop 159 t20050 t20110)
(.stop 191 t20050 t18765)))
(.right true 131250000000000000000000000
(.stop 255 t20051 t18455)
(.right false 385875000000000000000000000
(.stop 191 t20051 t18764)
(.stop 191 t20051 t18765))))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20052 t18455)
(.left false 718750000000000000000000000
(.stop 255 t20054 t18455)
(.stop 255 t20055 t18455)))
(.left true 482905273437500000000000000
(.stop 255 t20052 t18454)
(.right false 385875000000000000000000000
(.stop 255 t20053 t18764)
(.stop 319 t20053 t18765))))
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20056 t20109)
(.stop 191 t20056 t20110))
(.right false 385875000000000000000000000
(.stop 191 t20057 t20109)
(.stop 191 t20057 t20110)))
(.left false 718750000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20056 t18764)
(.stop 255 t20056 t18765))
(.right false 385875000000000000000000000
(.stop 191 t20057 t18764)
(.stop 255 t20057 t18765))))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20058 t20109)
(.stop 191 t20058 t20110))
(.right false 385875000000000000000000000
(.stop 191 t20058 t18764)
(.stop 255 t20058 t18765)))
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20059 t20109)
(.stop 191 t20059 t20110))
(.right false 385875000000000000000000000
(.stop 191 t20059 t18764)
(.stop 191 t20059 t18765)))))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20044 t18453)
(.left false 656250000000000000000000000
(.stop 255 t20071 t18453)
(.stop 255 t20072 t18453)))
(.left true 482905273437500000000000000
(.stop 319 t20044 t18452)
(.left false 656250000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t20071 t20085)
(.stop 255 t20071 t20086))
(.stop 319 t20072 t18452))))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20052 t18453)
(.left false 718750000000000000000000000
(.stop 255 t20054 t18453)
(.stop 255 t20055 t18453)))
(.left true 482905273437500000000000000
(.stop 255 t20052 t18452)
(.left false 718750000000000000000000000
(.stop 255 t20054 t18452)
(.stop 255 t20055 t18452)))))
(.left false 687500000000000000000000000
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.left false 656250000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t20048 t20111)
(.stop 191 t20048 t20112))
(.right false 471625000000000000000000000
(.stop 191 t20049 t20111)
(.stop 255 t20049 t20112)))
(.left false 656250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20048 t20085)
(.stop 255 t20048 t20086))
(.right false 471625000000000000000000000
(.stop 255 t20049 t20085)
(.stop 255 t20049 t20086))))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t20050 t18453)
(.right false 471625000000000000000000000
(.stop 191 t20050 t20085)
(.stop 255 t20050 t20086)))
(.right true 131250000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t20051 t20111)
(.stop 191 t20051 t20112))
(.right false 471625000000000000000000000
(.stop 255 t20051 t20085)
(.stop 255 t20051 t20086)))))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t20056 t20111)
(.stop 255 t20056 t20112))
(.right true 120312500000000000000000000
(.stop 191 t20057 t20114)
(.stop 255 t20057 t20113)))
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t20058 t20111)
(.stop 191 t20058 t20112))
(.right false 471625000000000000000000000
(.stop 191 t20059 t20111)
(.stop 191 t20059 t20112))))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20056 t20085)
(.stop 255 t20056 t20086))
(.right false 471625000000000000000000000
(.stop 255 t20057 t20085)
(.stop 255 t20057 t20086)))
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20058 t20085)
(.stop 255 t20058 t20086))
(.right false 471625000000000000000000000
(.stop 255 t20059 t20085)
(.stop 255 t20059 t20086)))))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20060 t18456)
(.stop 95 t20061 t18456))
(.left true 663256835937500000000000000
(.stop 191 t20060 t18375)
(.stop 127 t20061 t18375)))
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20060 t18457)
(.stop 95 t20061 t18457))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20062 t18376)
(.stop 127 t20063 t18376))
(.stop 127 t20061 t18376))))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 255 t20062 t18185)
(.right false 385875000000000000000000000
(.stop 159 t20063 t20081)
(.stop 191 t20063 t20082)))
(.stop 191 t20061 t18185))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20062 t18453)
(.stop 191 t20062 t18452))
(.right true 131250000000000000000000000
(.stop 191 t20063 t18453)
(.stop 255 t20063 t18452)))
(.left false 656250000000000000000000000
(.stop 127 t20119 t18187)
(.stop 159 t20120 t18187)))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t20064 t18504)
(.stop 127 t20064 t18505))
(.right false 428750000000000000000000000
(.stop 127 t20064 t18185)
(.stop 159 t20064 t18187))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t18456)
(.stop 127 t20066 t18456))
(.stop 127 t20067 t18456))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t18457)
(.stop 127 t20066 t18457))
(.stop 127 t20067 t18457)))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t18375)
(.stop 159 t20066 t18375))
(.stop 159 t20067 t18375))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t20065 t18376)
(.stop 159 t20066 t18376))
(.stop 159 t20067 t18376))))
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20070 t18456)
(.stop 127 t20070 t18375))
(.right true 61250000000000000000000000
(.stop 95 t20070 t18457)
(.stop 127 t20070 t18376))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20065 t18455)
(.stop 255 t20065 t18454))
(.right true 131250000000000000000000000
(.stop 255 t20066 t18455)
(.stop 319 t20066 t18454)))
(.left false 718750000000000000000000000
(.stop 159 t20068 t18185)
(.stop 191 t20069 t18185)))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t20065 t18453)
(.stop 255 t20066 t18453))
(.left false 718750000000000000000000000
(.stop 255 t20065 t18452)
(.stop 319 t20066 t18452)))
(.left false 718750000000000000000000000
(.stop 191 t20068 t18187)
(.stop 191 t20069 t18187))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20121 t18185)
(.stop 95 t20122 t18185))
(.left true 767670898437500000000000000
(.stop 127 t20121 t18187)
(.stop 95 t20122 t18187)))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18512)
(.stop 127 t20045 t18512))
(.left true 482905273437500000000000000
(.stop 127 t20044 t18513)
(.stop 127 t20045 t18513)))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20044 t18464)
(.left false 656250000000000000000000000
(.stop 159 t20071 t18464)
(.stop 159 t20072 t18464)))
(.left true 482905273437500000000000000
(.stop 159 t20044 t18465)
(.left false 656250000000000000000000000
(.stop 159 t20071 t18465)
(.stop 159 t20072 t18465)))))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.stop 159 t20046 t18512)
(.stop 159 t20046 t18513))
(.right false 600250000000000000000000000
(.stop 159 t20047 t18512)
(.stop 159 t20047 t18513)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t20048 t18464)
(.stop 159 t20049 t18464))
(.left false 656250000000000000000000000
(.stop 159 t20050 t18464)
(.stop 159 t20051 t18464)))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t20048 t18465)
(.stop 159 t20049 t18465))
(.left false 656250000000000000000000000
(.stop 159 t20050 t18465)
(.stop 159 t20051 t18465))))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18512)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18512)
(.stop 127 t20055 t18512)))
(.right true 32812500000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18515)
(.stop 127 t20053 t18515))
(.left true 482905273437500000000000000
(.stop 127 t20052 t18514)
(.stop 127 t20053 t18514))))
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18512)
(.stop 159 t20057 t18512))
(.left false 718750000000000000000000000
(.stop 127 t20056 t18513)
(.stop 191 t20057 t18513)))
(.right false 600250000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t20058 t18512)
(.stop 159 t20059 t18512))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18513)
(.stop 159 t20059 t18513)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20052 t18464)
(.left false 718750000000000000000000000
(.stop 159 t20054 t18464)
(.stop 159 t20055 t18464)))
(.left true 482905273437500000000000000
(.stop 159 t20052 t18465)
(.left false 718750000000000000000000000
(.stop 159 t20054 t18465)
(.stop 159 t20055 t18465))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t20056 t18464)
(.stop 255 t20057 t18464))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18464)
(.stop 191 t20059 t18464)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t20056 t18465)
(.stop 191 t20057 t18465))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18465)
(.stop 191 t20059 t18465)))))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20044 t18462)
(.left false 656250000000000000000000000
(.stop 255 t20071 t18462)
(.stop 255 t20072 t18462)))
(.left true 482905273437500000000000000
(.left false 656250000000000000000000000
(.stop 255 t20123 t18460)
(.stop 191 t20124 t18460))
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20071 t20093)
(.stop 255 t20071 t20094))
(.stop 319 t20072 t18460))))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20044 t18463)
(.left false 656250000000000000000000000
(.stop 319 t20071 t18463)
(.stop 255 t20072 t18463)))
(.left true 482905273437500000000000000
(.left false 656250000000000000000000000
(.stop 255 t20123 t18461)
(.stop 255 t20124 t18461))
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t20071 t20091)
(.stop 255 t20071 t20092))
(.stop 319 t20072 t18461)))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20052 t18462)
(.left false 718750000000000000000000000
(.stop 255 t20054 t18462)
(.stop 255 t20055 t18462)))
(.left true 482905273437500000000000000
(.stop 255 t20052 t18463)
(.left false 718750000000000000000000000
(.stop 255 t20054 t18463)
(.stop 255 t20055 t18463))))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20052 t18460)
(.left false 718750000000000000000000000
(.stop 255 t20054 t18460)
(.stop 255 t20055 t18460)))
(.left true 482905273437500000000000000
(.stop 255 t20052 t18461)
(.left false 718750000000000000000000000
(.stop 255 t20054 t18461)
(.stop 255 t20055 t18461))))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20048 t18767)
(.stop 255 t20048 t18766))
(.right true 120312500000000000000000000
(.stop 191 t20049 t18767)
(.stop 255 t20049 t18766)))
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t20050 t20095)
(.stop 191 t20050 t20096))
(.right true 120312500000000000000000000
(.stop 159 t20051 t18767)
(.stop 255 t20051 t18766))))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 319 t20048 t20093)
(.stop 359 t20048 t20094))
(.right false 557375000000000000000000000
(.stop 319 t20049 t20093)
(.stop 359 t20049 t20094)))
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20050 t20093)
(.stop 319 t20050 t20094))
(.right false 557375000000000000000000000
(.stop 255 t20051 t20093)
(.stop 319 t20051 t20094)))))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20048 t18769)
(.stop 255 t20048 t18768))
(.right true 120312500000000000000000000
(.stop 191 t20049 t18769)
(.stop 255 t20049 t18768)))
(.left false 656250000000000000000000000
(.right true 120312500000000000000000000
(.stop 159 t20050 t18769)
(.stop 255 t20050 t18768))
(.right true 120312500000000000000000000
(.stop 191 t20051 t18769)
(.stop 255 t20051 t18768))))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.left true 546087646484375000000000000
(.stop 255 t20125 t20091)
(.stop 255 t20126 t20091))
(.left true 546087646484375000000000000
(.stop 255 t20125 t20092)
(.stop 319 t20126 t20092)))
(.right false 643125000000000000000000000
(.left true 546087646484375000000000000
(.stop 255 t20127 t20091)
(.stop 255 t20128 t20091))
(.left true 546087646484375000000000000
(.stop 255 t20127 t20092)
(.stop 255 t20128 t20092))))
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 359 t20050 t20091)
(.left true 591175537109375000000000000
(.stop 255 t20129 t20092)
(.stop 255 t20130 t20092)))
(.right false 643125000000000000000000000
(.stop 319 t20051 t20091)
(.stop 319 t20051 t20092))))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20056 t18767)
(.stop 255 t20056 t18766))
(.right true 120312500000000000000000000
(.stop 191 t20057 t18767)
(.stop 255 t20057 t18766)))
(.left false 718750000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20058 t18767)
(.stop 255 t20058 t18766))
(.stop 319 t20059 t18462)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20056 t20093)
(.stop 319 t20056 t20094))
(.right false 557375000000000000000000000
(.stop 255 t20057 t20093)
(.stop 255 t20057 t20094)))
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20058 t20093)
(.stop 255 t20058 t20094))
(.right false 557375000000000000000000000
(.stop 255 t20059 t20093)
(.stop 255 t20059 t20094)))))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20056 t18769)
(.stop 255 t20056 t18768))
(.right true 120312500000000000000000000
(.stop 191 t20057 t18769)
(.stop 255 t20057 t18768)))
(.left false 718750000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20058 t18769)
(.stop 255 t20058 t18768))
(.stop 319 t20059 t18463)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t20056 t20091)
(.stop 319 t20056 t20092))
(.right false 643125000000000000000000000
(.stop 255 t20057 t20091)
(.stop 255 t20057 t20092)))
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t20058 t20091)
(.stop 255 t20058 t20092))
(.stop 359 t20059 t18461))))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 95 t20062 t18190)
(.stop 127 t20063 t18190))
(.stop 95 t20061 t18190))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20062 t18464)
(.stop 127 t20063 t18464))
(.stop 127 t20061 t18464))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20062 t18465)
(.stop 159 t20063 t18465))
(.stop 127 t20061 t18465))))
(.right true 61250000000000000000000000
(.stop 95 t20064 t18190)
(.stop 127 t20064 t18189)))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t20065 t18512)
(.stop 127 t20065 t18513))
(.right false 600250000000000000000000000
(.stop 127 t20066 t18512)
(.stop 127 t20066 t18513)))
(.left false 718750000000000000000000000
(.stop 95 t20068 t18190)
(.stop 127 t20069 t18190)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t20065 t18464)
(.stop 159 t20066 t18464))
(.stop 159 t20067 t18464))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t20065 t18465)
(.stop 159 t20066 t18465))
(.stop 159 t20067 t18465))))
(.right true 61250000000000000000000000
(.stop 127 t20070 t18190)
(.right false 600250000000000000000000000
(.stop 127 t20070 t18464)
(.stop 127 t20070 t18465)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20062 t18462)
(.stop 255 t20062 t18460))
(.right true 131250000000000000000000000
(.stop 191 t20063 t18462)
(.stop 319 t20063 t18460)))
(.left false 656250000000000000000000000
(.stop 159 t20119 t18383)
(.stop 159 t20120 t18383)))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t20062 t18463)
(.stop 255 t20063 t18463))
(.left false 656250000000000000000000000
(.stop 319 t20062 t18461)
(.right false 643125000000000000000000000
(.stop 255 t20063 t20091)
(.stop 255 t20063 t20092))))
(.left false 656250000000000000000000000
(.stop 159 t20119 t18384)
(.stop 191 t20120 t18384))))
(.right false 600250000000000000000000000
(.stop 159 t20064 t18383)
(.left true 767670898437500000000000000
(.stop 127 t20131 t18384)
(.stop 95 t20132 t18384))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t20065 t18462)
(.stop 255 t20066 t18462))
(.left false 718750000000000000000000000
(.stop 319 t20065 t18460)
(.stop 319 t20066 t18460)))
(.left false 718750000000000000000000000
(.stop 191 t20068 t18383)
(.right true 131250000000000000000000000
(.stop 159 t20069 t18462)
(.stop 191 t20069 t18460))))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t20065 t18463)
(.stop 255 t20066 t18463))
(.left false 718750000000000000000000000
(.stop 359 t20065 t18461)
(.stop 319 t20066 t18461)))
(.right true 131250000000000000000000000
(.stop 255 t20067 t18463)
(.left false 718750000000000000000000000
(.stop 191 t20068 t18461)
(.stop 191 t20069 t18461)))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20121 t18383)
(.stop 95 t20122 t18383))
(.left true 767670898437500000000000000
(.stop 159 t20121 t18384)
(.stop 95 t20122 t18384))))))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t20133 t18156)
(.stop 63 t20134 t18156))
(.left false 562500000000000000000000000
(.stop 63 t20133 t18158)
(.stop 63 t20134 t18158)))
(.stop 47 t20135 t18340))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t20133 t18164)
(.stop 95 t20134 t18164))
(.left false 562500000000000000000000000
(.stop 63 t20133 t18165)
(.left true 942089843750000000000000000
(.stop 63 t20136 t18165)
(.stop 47 t20137 t18165))))
(.stop 47 t20135 t18348)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t20138 t18156)
(.stop 95 t20139 t18156))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t20140 t18158)
(.stop 47 t20141 t18158))
(.left true 942089843750000000000000000
(.stop 95 t20142 t18158)
(.stop 47 t20143 t18158))))
(.stop 47 t20144 t18340))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20140 t18164)
(.stop 47 t20141 t18164))
(.left true 942089843750000000000000000
(.stop 159 t20142 t18164)
(.stop 47 t20143 t18164)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20140 t18165)
(.stop 47 t20141 t18165))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t20142 t18173)
(.stop 95 t20142 t18172))
(.stop 63 t20143 t18165))))
(.right false 514500000000000000000000000
(.stop 47 t20144 t18164)
(.stop 47 t20144 t18165)))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t20145 t18156)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t20146 t18181)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20147 t18181)
(.stop 127 t20148 t18181))
(.left true 372558593750000000000000000
(.stop 95 t20149 t18181)
(.stop 127 t20150 t18181))))
(.left true 310859375000000000000000000
(.stop 127 t20146 t18182)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20147 t18182)
(.right true 105000000000000000000000000
(.stop 127 t20148 t18435)
(.stop 159 t20148 t18434)))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20149 t18435)
(.stop 127 t20150 t18435))
(.right false 128625000000000000000000000
(.stop 127 t20151 t18436)
(.stop 159 t20151 t18437)))))))
(.left true 215937500000000000000000000
(.stop 95 t20152 t18156)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t20153 t18181)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20154 t18181)
(.stop 95 t20155 t18181))
(.stop 127 t20156 t18181)))
(.left true 310859375000000000000000000
(.stop 95 t20153 t18182)
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20154 t18435)
(.stop 127 t20155 t18435))
(.right false 128625000000000000000000000
(.stop 127 t20157 t18436)
(.stop 127 t20157 t18437)))
(.right true 105000000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20158 t18435)
(.stop 127 t20159 t18435))
(.right false 128625000000000000000000000
(.stop 127 t20156 t18436)
(.stop 127 t20156 t18437))))))))
(.left false 875000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t20145 t18162)
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20146 t18362)
(.stop 127 t20146 t18361))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18362)
(.right true 61250000000000000000000000
(.stop 127 t20148 t18447)
(.stop 127 t20148 t18446)))
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20149 t18447)
(.stop 127 t20150 t18447))
(.left true 372558593750000000000000000
(.stop 95 t20149 t18446)
(.stop 127 t20150 t18446))))
(.left false 812500000000000000000000000
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20147 t18444)
(.stop 127 t20148 t18444))
(.left true 372558593750000000000000000
(.stop 95 t20147 t18445)
(.stop 127 t20148 t18445)))
(.right false 214375000000000000000000000
(.stop 159 t20151 t18444)
(.stop 255 t20151 t18445))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t20145 t18179)
(.stop 95 t20145 t18178))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t20146 t18179)
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20147 t18443)
(.stop 127 t20148 t18443))
(.left true 372558593750000000000000000
(.stop 95 t20149 t18443)
(.stop 127 t20150 t18443)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20147 t18442)
(.stop 127 t20148 t18442))
(.left true 372558593750000000000000000
(.stop 95 t20149 t18442)
(.stop 127 t20150 t18442)))))
(.left true 310859375000000000000000000
(.stop 127 t20146 t18178)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18178)
(.right false 300125000000000000000000000
(.stop 159 t20148 t18450)
(.stop 159 t20148 t18451)))
(.left true 372558593750000000000000000
(.stop 127 t20149 t18178)
(.right false 300125000000000000000000000
(.stop 127 t20150 t18450)
(.stop 159 t20150 t18451))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t20152 t18162)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t20153 t18362)
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20154 t18447)
(.stop 127 t20155 t18447))
(.left true 372558593750000000000000000
(.stop 95 t20154 t18446)
(.stop 127 t20155 t18446)))
(.right true 61250000000000000000000000
(.stop 127 t20156 t18447)
(.stop 159 t20156 t18446))))
(.left true 310859375000000000000000000
(.stop 127 t20153 t18361)
(.left false 937500000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t20157 t18444)
(.stop 159 t20157 t18445))
(.right false 214375000000000000000000000
(.stop 127 t20156 t18444)
(.stop 127 t20156 t18445))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t20152 t18179)
(.stop 95 t20152 t18178))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t20153 t18179)
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20154 t18443)
(.stop 127 t20155 t18443))
(.stop 127 t20156 t18443))
(.left false 937500000000000000000000000
(.stop 191 t20157 t18442)
(.stop 159 t20156 t18442))))
(.left true 310859375000000000000000000
(.stop 127 t20153 t18178)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20154 t18178)
(.stop 159 t20155 t18178))
(.left true 372558593750000000000000000
(.stop 127 t20158 t18178)
(.stop 159 t20159 t18178)))))))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 159 t20145 t18169)
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20146 t18372)
(.stop 159 t20146 t18371))
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18372)
(.right false 428750000000000000000000000
(.stop 127 t20148 t18456)
(.stop 127 t20148 t18457)))
(.left true 372558593750000000000000000
(.stop 127 t20149 t18372)
(.right false 428750000000000000000000000
(.stop 127 t20150 t18456)
(.stop 127 t20150 t18457))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18375)
(.stop 159 t20148 t18375))
(.left true 372558593750000000000000000
(.stop 127 t20149 t18375)
(.stop 127 t20150 t18375)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18376)
(.stop 159 t20148 t18376))
(.left true 372558593750000000000000000
(.stop 127 t20149 t18376)
(.stop 127 t20150 t18376)))))))
(.left true 215937500000000000000000000
(.stop 159 t20152 t18169)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t20153 t18372)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20154 t18372)
(.right false 428750000000000000000000000
(.stop 127 t20155 t18456)
(.stop 127 t20155 t18457)))
(.left true 372558593750000000000000000
(.stop 95 t20158 t18372)
(.stop 159 t20159 t18372))))
(.left true 310859375000000000000000000
(.stop 127 t20153 t18371)
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t20157 t18375)
(.stop 159 t20156 t18375))
(.left false 937500000000000000000000000
(.stop 159 t20157 t18376)
(.stop 159 t20156 t18376)))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t20145 t18185)
(.stop 95 t20152 t18185))
(.left false 875000000000000000000000000
(.stop 127 t20145 t18187)
(.stop 95 t20152 t18187)))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 159 t20146 t18185)
(.right true 131250000000000000000000000
(.stop 127 t20146 t18453)
(.stop 127 t20146 t18452)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20160 t18455)
(.stop 159 t20160 t18454))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20148 t18455)
(.stop 159 t20148 t18454))
(.right true 131250000000000000000000000
(.stop 159 t20150 t18455)
(.stop 159 t20150 t18454))))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20160 t18453)
(.stop 159 t20160 t18452))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20148 t18453)
(.stop 159 t20148 t18452))
(.right true 131250000000000000000000000
(.stop 159 t20150 t18453)
(.stop 159 t20150 t18452))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t20153 t18185)
(.stop 127 t20153 t18187))
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t20157 t18455)
(.stop 159 t20156 t18455))
(.left false 937500000000000000000000000
(.stop 191 t20157 t18454)
(.stop 159 t20156 t18454)))
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t20157 t18453)
(.stop 159 t20156 t18453))
(.left true 372558593750000000000000000
(.stop 127 t20161 t18452)
(.stop 191 t20162 t18452))))))))
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 159 t20145 t18173)
(.left true 310859375000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20146 t18190)
(.stop 127 t20146 t18189))
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18190)
(.right true 32812500000000000000000000
(.stop 127 t20148 t18467)
(.stop 127 t20148 t18466)))
(.left true 372558593750000000000000000
(.stop 127 t20149 t18190)
(.right true 32812500000000000000000000
(.stop 127 t20150 t18467)
(.stop 127 t20150 t18466))))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18189)
(.right false 600250000000000000000000000
(.stop 159 t20148 t18464)
(.stop 159 t20148 t18465)))
(.left true 372558593750000000000000000
(.stop 127 t20149 t18189)
(.stop 191 t20150 t18189))))))
(.left true 215937500000000000000000000
(.stop 127 t20152 t18173)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t20153 t18190)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20154 t18190)
(.stop 159 t20155 t18190))
(.left true 372558593750000000000000000
(.stop 95 t20158 t18190)
(.stop 127 t20159 t18190))))
(.left true 310859375000000000000000000
(.stop 127 t20153 t18189)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20154 t18189)
(.stop 159 t20155 t18189))
(.stop 255 t20156 t18189))))))
(.left true 215937500000000000000000000
(.left false 875000000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t20145 t18192)
(.stop 127 t20145 t18191))
(.stop 127 t20152 t18172))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20146 t18192)
(.stop 191 t20146 t18191))
(.right true 131250000000000000000000000
(.left true 372558593750000000000000000
(.stop 255 t20160 t18192)
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t20148 t18462)
(.stop 159 t20148 t18463))
(.stop 255 t20150 t18192)))
(.left true 372558593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t20160 t18460)
(.stop 159 t20160 t18461))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t20148 t18460)
(.stop 191 t20148 t18461))
(.right false 600250000000000000000000000
(.stop 159 t20150 t18460)
(.stop 159 t20150 t18461))))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20153 t18192)
(.stop 159 t20153 t18191))
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20154 t18192)
(.stop 191 t20155 t18192))
(.stop 359 t20156 t18192))
(.left true 372558593750000000000000000
(.stop 159 t20161 t18191)
(.right false 600250000000000000000000000
(.stop 191 t20162 t18460)
(.stop 191 t20162 t18461))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t20163 t18482)
(.left true 482905273437500000000000000
(.stop 95 t20164 t18482)
(.stop 127 t20165 t18482)))
(.left false 781250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20166 t18484)
(.stop 127 t20167 t18484))
(.left true 482905273437500000000000000
(.stop 95 t20164 t18484)
(.stop 127 t20165 t18484))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right false 42875000000000000000000000
(.stop 127 t20168 t18482)
(.right true 105000000000000000000000000
(.stop 127 t20168 t18575)
(.stop 127 t20168 t18574)))
(.right false 42875000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20169 t18482)
(.stop 127 t20170 t18482))
(.right true 105000000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20169 t18575)
(.stop 127 t20170 t18575))
(.left true 546087646484375000000000000
(.stop 127 t20169 t18574)
(.stop 127 t20170 t18574)))))
(.left false 781250000000000000000000000
(.right false 42875000000000000000000000
(.stop 127 t20171 t18482)
(.left true 591175537109375000000000000
(.stop 127 t20172 t18484)
(.stop 127 t20173 t18484)))
(.right false 42875000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20174 t18482)
(.stop 127 t20175 t18482))
(.left true 591175537109375000000000000
(.right true 105000000000000000000000000
(.stop 127 t20174 t18575)
(.stop 127 t20174 t18574))
(.left false 796875000000000000000000000
(.stop 127 t20176 t18484)
(.stop 127 t20177 t18484)))))))
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20178 t18482)
(.stop 127 t20179 t18482))
(.left true 482905273437500000000000000
(.stop 95 t20180 t18482)
(.stop 127 t20181 t18482)))
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20178 t18484)
(.stop 127 t20179 t18484))
(.left true 482905273437500000000000000
(.stop 95 t20180 t18484)
(.stop 127 t20181 t18484))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 42875000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18482)
(.stop 127 t20183 t18482))
(.right true 105000000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18575)
(.stop 159 t20183 t18575))
(.left true 546087646484375000000000000
(.stop 127 t20182 t18574)
(.stop 159 t20183 t18574))))
(.right false 42875000000000000000000000
(.left true 591175537109375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t18482)
(.stop 127 t20185 t18482))
(.left false 828125000000000000000000000
(.stop 127 t20186 t18482)
(.stop 127 t20187 t18482)))
(.left true 591175537109375000000000000
(.right true 105000000000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t18575)
(.stop 127 t20185 t18575))
(.left false 828125000000000000000000000
(.stop 127 t20184 t18574)
(.stop 127 t20185 t18574)))
(.left false 828125000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20186 t18575)
(.stop 127 t20186 t18574))
(.right true 105000000000000000000000000
(.stop 127 t20187 t18575)
(.stop 127 t20187 t18574))))))
(.left true 568334960937500000000000000
(.right false 42875000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18482)
(.stop 159 t20189 t18482))
(.right true 105000000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18575)
(.left false 859375000000000000000000000
(.stop 127 t20191 t18575)
(.stop 127 t20192 t18575)))
(.right false 64312500000000000000000000
(.stop 159 t20190 t18648)
(.stop 127 t20190 t18649))))
(.right false 42875000000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 127 t20193 t18482)
(.stop 159 t20194 t18482))
(.left false 859375000000000000000000000
(.stop 127 t20195 t18482)
(.stop 159 t20196 t18482)))
(.left true 591175537109375000000000000
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.stop 159 t20193 t18575)
(.right false 64312500000000000000000000
(.stop 127 t20194 t18650)
(.stop 127 t20194 t18651)))
(.left false 859375000000000000000000000
(.stop 127 t20193 t18574)
(.stop 127 t20194 t18574)))
(.right true 105000000000000000000000000
(.left false 859375000000000000000000000
(.stop 159 t20195 t18575)
(.right false 64312500000000000000000000
(.stop 127 t20196 t18650)
(.stop 127 t20196 t18651)))
(.left false 859375000000000000000000000
(.stop 127 t20195 t18574)
(.stop 127 t20196 t18574)))))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18438)
(.left false 781250000000000000000000000
(.stop 127 t20167 t18438)
(.stop 127 t20165 t18438)))
(.left true 482905273437500000000000000
(.stop 127 t20197 t18439)
(.left false 781250000000000000000000000
(.stop 127 t20167 t18439)
(.stop 159 t20165 t18439))))
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18436)
(.left false 781250000000000000000000000
(.stop 127 t20167 t18436)
(.stop 127 t20165 t18436)))
(.left true 482905273437500000000000000
(.stop 127 t20197 t18437)
(.stop 255 t20198 t18437))))
(.right true 105000000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20168 t18594)
(.stop 127 t20168 t18593))
(.right true 61250000000000000000000000
(.stop 127 t20168 t18534)
(.stop 127 t20168 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20199 t18594)
(.stop 159 t20199 t18593))
(.right true 61250000000000000000000000
(.stop 159 t20199 t18534)
(.stop 159 t20199 t18533))))
(.left false 781250000000000000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20171 t18594)
(.stop 127 t20171 t18593))
(.right true 61250000000000000000000000
(.stop 127 t20171 t18534)
(.stop 127 t20171 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20202 t18594)
(.stop 159 t20202 t18593))
(.right true 61250000000000000000000000
(.stop 159 t20202 t18534)
(.stop 159 t20202 t18533)))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20168 t18436)
(.right false 107187500000000000000000000
(.stop 127 t20199 t20200)
(.stop 127 t20199 t20201)))
(.left false 781250000000000000000000000
(.stop 159 t20171 t18436)
(.left true 591175537109375000000000000
(.stop 159 t20174 t18436)
(.stop 159 t20175 t18436))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20168 t18437)
(.stop 191 t20199 t18437))
(.left false 781250000000000000000000000
(.stop 159 t20171 t18437)
(.stop 191 t20202 t18437))))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20178 t18438)
(.stop 127 t20179 t18438))
(.left true 482905273437500000000000000
(.stop 95 t20180 t18438)
(.stop 127 t20181 t18438)))
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20178 t18439)
(.right true 61250000000000000000000000
(.stop 127 t20179 t18534)
(.stop 127 t20179 t18533)))
(.left true 482905273437500000000000000
(.stop 127 t20180 t18439)
(.right true 61250000000000000000000000
(.stop 127 t20181 t18534)
(.stop 127 t20181 t18533)))))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20178 t18436)
(.stop 127 t20179 t18436))
(.stop 159 t20203 t18436))
(.left false 843750000000000000000000000
(.stop 319 t20204 t18437)
(.stop 159 t20203 t18437))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18594)
(.stop 127 t20183 t18594))
(.left true 546087646484375000000000000
(.stop 127 t20182 t18593)
(.stop 127 t20183 t18593)))
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18534)
(.stop 159 t20183 t18534))
(.stop 191 t20205 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.stop 191 t20206 t18594)
(.stop 191 t20207 t18594))
(.left true 591175537109375000000000000
(.stop 159 t20206 t18593)
(.stop 159 t20207 t18593)))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t18534)
(.stop 127 t20185 t18534))
(.left false 828125000000000000000000000
(.stop 127 t20186 t18534)
(.stop 127 t20187 t18534)))
(.left true 591175537109375000000000000
(.stop 159 t20206 t18533)
(.stop 159 t20207 t18533)))))
(.left true 568334960937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18594)
(.stop 127 t20189 t18594))
(.left true 546087646484375000000000000
(.stop 127 t20188 t18593)
(.stop 159 t20189 t18593)))
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18534)
(.stop 159 t20189 t18534))
(.stop 255 t20190 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 127 t20193 t18594)
(.stop 127 t20194 t18594))
(.left false 859375000000000000000000000
(.stop 127 t20195 t18594)
(.stop 127 t20196 t18594)))
(.left true 591175537109375000000000000
(.stop 191 t20212 t18593)
(.stop 191 t20213 t18593)))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20193 t18534)
(.stop 159 t20194 t18534))
(.left false 859375000000000000000000000
(.stop 159 t20195 t18534)
(.stop 159 t20196 t18534)))
(.left true 591175537109375000000000000
(.stop 159 t20212 t18533)
(.stop 159 t20213 t18533))))))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 107187500000000000000000000
(.stop 127 t20205 t20200)
(.stop 127 t20205 t20201))
(.left true 591175537109375000000000000
(.stop 191 t20206 t18436)
(.stop 159 t20207 t18436)))
(.left true 568334960937500000000000000
(.right false 107187500000000000000000000
(.stop 127 t20190 t20200)
(.stop 127 t20190 t20201))
(.right false 107187500000000000000000000
(.stop 159 t20208 t20200)
(.stop 159 t20208 t20201))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20205 t18437)
(.right false 150062500000000000000000000
(.stop 159 t20209 t20210)
(.stop 159 t20209 t20211)))
(.left true 568334960937500000000000000
(.stop 191 t20190 t18437)
(.right false 150062500000000000000000000
(.stop 159 t20208 t20210)
(.stop 159 t20208 t20211)))))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 781250000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t20214 t18482)
(.stop 127 t20214 t18484))
(.stop 95 t20215 t18181))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t20216 t18482)
(.left true 638636474609375000000000000
(.stop 127 t20217 t18484)
(.stop 127 t20218 t18484)))
(.stop 127 t20219 t18181)))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.left false 781250000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20214 t18438)
(.stop 127 t20214 t18436))
(.right true 105000000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t20217 t18438)
(.stop 127 t20218 t18438))
(.stop 159 t20216 t18436)))
(.left false 781250000000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t20214 t18439)
(.stop 127 t20214 t18437))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20216 t18534)
(.stop 159 t20216 t18533))
(.stop 159 t20216 t18437))))
(.left false 781250000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t20215 t18479)
(.stop 127 t20215 t18480))
(.right false 128625000000000000000000000
(.stop 127 t20219 t18479)
(.stop 159 t20219 t18480)))))
(.right false 85750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t20220 t18181)
(.stop 95 t20221 t18181))
(.left false 781250000000000000000000000
(.stop 95 t20220 t18182)
(.stop 159 t20221 t18182))))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20222 t18482)
(.stop 127 t20223 t18482))
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t18484)
(.stop 159 t20225 t18484))
(.stop 127 t20223 t18484)))
(.right false 42875000000000000000000000
(.stop 127 t20226 t18482)
(.stop 127 t20226 t18484)))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 127 t20227 t18482)
(.stop 127 t20228 t18482))
(.stop 127 t20229 t18482))
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20227 t18575)
(.stop 127 t20227 t18574))
(.right true 105000000000000000000000000
(.stop 159 t20228 t18575)
(.stop 127 t20228 t18574)))
(.left false 859375000000000000000000000
(.stop 127 t20230 t18484)
(.stop 159 t20231 t18484))))
(.right false 42875000000000000000000000
(.stop 127 t20232 t18482)
(.stop 159 t20232 t18484))))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t20222 t18594)
(.stop 127 t20223 t18594))
(.left true 638636474609375000000000000
(.stop 159 t20222 t18593)
(.stop 127 t20223 t18593)))
(.left true 638636474609375000000000000
(.stop 159 t20222 t18436)
(.stop 127 t20223 t18436)))
(.stop 159 t20226 t18479))
(.left true 663256835937500000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 127 t20227 t18594)
(.stop 127 t20228 t18594))
(.stop 127 t20229 t18594))
(.left true 638636474609375000000000000
(.stop 159 t20233 t18593)
(.stop 127 t20229 t18593)))
(.left true 638636474609375000000000000
(.stop 159 t20233 t18436)
(.stop 127 t20229 t18436)))
(.right true 105000000000000000000000000
(.stop 159 t20232 t18438)
(.stop 127 t20232 t18436))))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20222 t18534)
(.stop 127 t20223 t18534))
(.left true 638636474609375000000000000
(.stop 159 t20222 t18533)
(.stop 127 t20223 t18533)))
(.left true 638636474609375000000000000
(.stop 159 t20222 t18437)
(.stop 127 t20223 t18437)))
(.right true 105000000000000000000000000
(.stop 159 t20226 t18439)
(.stop 127 t20226 t18437)))
(.left true 663256835937500000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 127 t20227 t18534)
(.stop 159 t20228 t18534))
(.stop 159 t20229 t18534))
(.left true 638636474609375000000000000
(.stop 159 t20233 t18533)
(.stop 127 t20229 t18533)))
(.left true 638636474609375000000000000
(.stop 159 t20233 t18437)
(.stop 127 t20229 t18437)))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20232 t18534)
(.stop 127 t20232 t18533))
(.stop 127 t20232 t18437))))))
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20234 t18181)
(.left true 767670898437500000000000000
(.stop 95 t20235 t18181)
(.stop 95 t20236 t18181)))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20237 t18182)
(.stop 95 t20238 t18182))
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t20235 t18479)
(.stop 127 t20235 t18480))
(.stop 95 t20236 t18182)))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18447)
(.left false 781250000000000000000000000
(.stop 127 t20167 t18447)
(.stop 159 t20165 t18447)))
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18496)
(.stop 159 t20198 t18496))
(.left true 482905273437500000000000000
(.stop 127 t20197 t18497)
(.stop 159 t20198 t18497))))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t20168 t18610)
(.stop 127 t20168 t18611))
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20199 t18621)
(.stop 127 t20199 t18620))
(.right true 32812500000000000000000000
(.stop 127 t20199 t18619)
(.stop 127 t20199 t18618))))
(.left false 781250000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t20171 t18610)
(.stop 127 t20171 t18611))
(.right false 214375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t20174 t18610)
(.stop 127 t20175 t18610))
(.right true 32812500000000000000000000
(.stop 127 t20202 t18619)
(.stop 127 t20202 t18618)))))
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t20168 t18496)
(.stop 159 t20199 t18496))
(.left false 781250000000000000000000000
(.stop 159 t20168 t18497)
(.stop 159 t20199 t18497)))
(.left false 781250000000000000000000000
(.right false 214375000000000000000000000
(.stop 159 t20171 t18496)
(.stop 159 t20171 t18497))
(.right false 214375000000000000000000000
(.stop 159 t20202 t18496)
(.stop 159 t20202 t18497))))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18444)
(.left false 781250000000000000000000000
(.stop 159 t20167 t18444)
(.stop 159 t20165 t18444)))
(.left true 482905273437500000000000000
(.stop 159 t20197 t18445)
(.left false 781250000000000000000000000
(.stop 159 t20167 t18445)
(.stop 159 t20165 t18445))))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20168 t18444)
(.stop 191 t20199 t18444))
(.left false 781250000000000000000000000
(.stop 159 t20171 t18444)
(.stop 191 t20202 t18444)))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20168 t18445)
(.stop 255 t20199 t18445))
(.left false 781250000000000000000000000
(.stop 191 t20171 t18445)
(.stop 255 t20202 t18445))))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20178 t18447)
(.right false 214375000000000000000000000
(.stop 127 t20179 t18610)
(.stop 127 t20179 t18611)))
(.left true 482905273437500000000000000
(.stop 127 t20180 t18447)
(.right false 214375000000000000000000000
(.stop 127 t20181 t18610)
(.stop 127 t20181 t18611))))
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t20204 t18496)
(.stop 159 t20203 t18496))
(.left false 843750000000000000000000000
(.stop 191 t20204 t18497)
(.stop 159 t20203 t18497))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t20205 t18621)
(.stop 159 t20205 t18620))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18619)
(.stop 127 t20183 t18619))
(.stop 159 t20205 t18618)))
(.right false 214375000000000000000000000
(.left true 591175537109375000000000000
(.right true 32812500000000000000000000
(.stop 127 t20206 t18621)
(.stop 127 t20206 t18620))
(.left false 828125000000000000000000000
(.stop 127 t20186 t18610)
(.stop 159 t20187 t18610)))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t20206 t18619)
(.stop 159 t20207 t18619))
(.stop 159 t20209 t18618))))
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.stop 191 t20190 t18621)
(.stop 159 t20190 t18620))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18619)
(.stop 127 t20189 t18619))
(.stop 159 t20190 t18618)))
(.right false 214375000000000000000000000
(.left true 591175537109375000000000000
(.right true 32812500000000000000000000
(.stop 191 t20212 t18621)
(.stop 127 t20212 t18620))
(.left false 859375000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20195 t18621)
(.stop 127 t20195 t18620))
(.right true 32812500000000000000000000
(.stop 127 t20196 t18621)
(.stop 127 t20196 t18620))))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 127 t20193 t18619)
(.stop 127 t20194 t18619))
(.left false 859375000000000000000000000
(.stop 127 t20195 t18619)
(.stop 127 t20196 t18619)))
(.stop 159 t20208 t18618)))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.stop 191 t20205 t18496)
(.stop 191 t20205 t18497))
(.right false 214375000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t20206 t18496)
(.stop 159 t20207 t18496))
(.stop 191 t20209 t18497)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t20190 t18496)
(.left true 591175537109375000000000000
(.stop 159 t20212 t18496)
(.stop 159 t20213 t18496)))
(.left true 568334960937500000000000000
(.stop 159 t20190 t18497)
(.left true 591175537109375000000000000
(.stop 159 t20212 t18497)
(.stop 159 t20213 t18497)))))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20239 t18444)
(.stop 255 t20240 t18444))
(.left true 482905273437500000000000000
(.stop 127 t20239 t18445)
(.stop 255 t20240 t18445)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20205 t18444)
(.stop 191 t20190 t18444))
(.left false 843750000000000000000000000
(.stop 255 t20209 t18444)
(.stop 255 t20208 t18444)))
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20205 t18445)
(.stop 191 t20190 t18445))
(.left false 843750000000000000000000000
(.stop 255 t20209 t18445)
(.stop 255 t20208 t18445)))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18443)
(.left false 781250000000000000000000000
(.stop 159 t20167 t18443)
(.right true 32812500000000000000000000
(.stop 127 t20165 t18549)
(.stop 127 t20165 t18548))))
(.left true 482905273437500000000000000
(.stop 159 t20197 t18442)
(.left false 781250000000000000000000000
(.stop 191 t20167 t18442)
(.stop 255 t20165 t18442))))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20168 t18549)
(.stop 159 t20168 t18548))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20169 t18549)
(.stop 127 t20170 t18549))
(.right false 300125000000000000000000000
(.stop 127 t20199 t20243)
(.stop 127 t20199 t20244))))
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20171 t18549)
(.stop 127 t20171 t18548))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20174 t18549)
(.stop 127 t20175 t18549))
(.right false 300125000000000000000000000
(.stop 127 t20202 t20243)
(.stop 127 t20202 t20244)))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20168 t18626)
(.stop 159 t20168 t18627))
(.right false 300125000000000000000000000
(.stop 159 t20199 t18626)
(.stop 159 t20199 t18627)))
(.left false 781250000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20171 t18626)
(.stop 159 t20171 t18627))
(.right false 300125000000000000000000000
(.stop 159 t20202 t18626)
(.stop 159 t20202 t18627))))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20178 t18443)
(.right true 32812500000000000000000000
(.stop 127 t20179 t18549)
(.stop 127 t20179 t18548)))
(.left true 482905273437500000000000000
(.stop 127 t20180 t18443)
(.right true 32812500000000000000000000
(.stop 127 t20181 t18549)
(.stop 127 t20181 t18548))))
(.left true 482905273437500000000000000
(.stop 159 t20239 t18442)
(.left false 843750000000000000000000000
(.stop 191 t20179 t18442)
(.stop 159 t20181 t18442))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18549)
(.stop 159 t20183 t18549))
(.right false 300125000000000000000000000
(.stop 127 t20205 t20243)
(.stop 127 t20205 t20244)))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t18549)
(.stop 159 t20185 t18549))
(.left false 828125000000000000000000000
(.stop 127 t20186 t18549)
(.stop 159 t20187 t18549)))
(.right false 300125000000000000000000000
(.stop 159 t20209 t20243)
(.stop 159 t20209 t20244))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18549)
(.left false 859375000000000000000000000
(.stop 127 t20191 t18549)
(.stop 127 t20192 t18549)))
(.right false 300125000000000000000000000
(.stop 159 t20190 t20243)
(.stop 127 t20190 t20244)))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20193 t18549)
(.right false 300125000000000000000000000
(.stop 127 t20194 t18756)
(.stop 127 t20194 t18757)))
(.left false 859375000000000000000000000
(.stop 159 t20195 t18549)
(.right false 300125000000000000000000000
(.stop 127 t20196 t18756)
(.stop 127 t20196 t18757))))
(.right false 300125000000000000000000000
(.stop 159 t20208 t20243)
(.stop 159 t20208 t20244)))))
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t20205 t18626)
(.stop 191 t20205 t18627))
(.right false 300125000000000000000000000
(.stop 159 t20190 t18626)
(.stop 159 t20190 t18627)))
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t20209 t18626)
(.stop 191 t20209 t18627))
(.right false 300125000000000000000000000
(.stop 191 t20208 t18626)
(.stop 191 t20208 t18627)))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20197 t18450)
(.left false 781250000000000000000000000
(.stop 191 t20167 t18450)
(.stop 159 t20165 t18450)))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20197 t18624)
(.stop 191 t20198 t18624))
(.left true 482905273437500000000000000
(.stop 159 t20197 t18623)
(.stop 191 t20198 t18623))))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20168 t18750)
(.stop 191 t20168 t18749))
(.right true 131250000000000000000000000
(.stop 191 t20199 t18750)
(.stop 159 t20199 t18749)))
(.left false 781250000000000000000000000
(.stop 255 t20171 t18450)
(.stop 319 t20202 t18450)))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20168 t18624)
(.stop 191 t20168 t18623))
(.right true 131250000000000000000000000
(.stop 191 t20199 t18624)
(.stop 191 t20199 t18623)))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20171 t18624)
(.stop 191 t20171 t18623))
(.right true 131250000000000000000000000
(.stop 191 t20202 t18624)
(.stop 191 t20202 t18623))))))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20239 t18450)
(.left false 843750000000000000000000000
(.stop 159 t20179 t18450)
(.stop 159 t20181 t18450)))
(.right true 131250000000000000000000000
(.stop 319 t20241 t18624)
(.stop 255 t20241 t18623)))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 319 t20205 t18450)
(.stop 191 t20190 t18450))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20209 t18750)
(.stop 159 t20209 t18749))
(.stop 359 t20208 t18450)))
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t20205 t18624)
(.stop 159 t20190 t18624))
(.stop 255 t20242 t18623))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20209 t18624)
(.stop 191 t20209 t18623))
(.right true 131250000000000000000000000
(.stop 159 t20208 t18624)
(.stop 159 t20208 t18623)))))))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.right true 61250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t18447)
(.right false 214375000000000000000000000
(.stop 159 t20216 t18610)
(.left true 638636474609375000000000000
(.stop 127 t20217 t18611)
(.stop 127 t20218 t18611))))
(.left false 781250000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t20214 t18496)
(.stop 127 t20214 t18497))
(.right false 214375000000000000000000000
(.stop 159 t20216 t18496)
(.stop 159 t20216 t18497))))
(.left false 781250000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20215 t18447)
(.stop 127 t20215 t18446))
(.right true 61250000000000000000000000
(.stop 127 t20219 t18447)
(.stop 159 t20219 t18446))))
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t18444)
(.stop 191 t20216 t18444))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18444)
(.stop 127 t20219 t18444)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t18445)
(.stop 191 t20216 t18445))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18445)
(.stop 127 t20219 t18445)))))
(.right true 105000000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t20220 t18362)
(.stop 127 t20221 t18362))
(.left true 767670898437500000000000000
(.stop 127 t20245 t18361)
(.stop 95 t20246 t18361))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t18610)
(.stop 127 t20225 t18610))
(.stop 127 t20223 t18610))
(.left true 638636474609375000000000000
(.right true 32812500000000000000000000
(.stop 127 t20222 t18619)
(.stop 127 t20222 t18618))
(.stop 127 t20223 t18611)))
(.stop 159 t20226 t18447))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20227 t18610)
(.right true 32812500000000000000000000
(.stop 127 t20228 t18621)
(.stop 127 t20228 t18620)))
(.left false 859375000000000000000000000
(.stop 127 t20230 t18610)
(.stop 127 t20231 t18610)))
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 127 t20227 t18619)
(.stop 127 t20228 t18619))
(.stop 127 t20229 t18619))
(.stop 159 t20248 t18618)))
(.right false 214375000000000000000000000
(.stop 127 t20232 t18610)
(.stop 159 t20232 t18611))))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20222 t18496)
(.stop 127 t20223 t18496))
(.stop 191 t20247 t18497))
(.right false 214375000000000000000000000
(.stop 127 t20226 t18496)
(.stop 127 t20226 t18497)))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20233 t18496)
(.stop 127 t20229 t18496))
(.stop 255 t20248 t18497))
(.right false 214375000000000000000000000
(.stop 127 t20232 t18496)
(.stop 127 t20232 t18497)))))
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t20247 t18444)
(.stop 127 t20226 t18444))
(.left true 663256835937500000000000000
(.stop 255 t20248 t18444)
(.stop 127 t20232 t18444)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20247 t18445)
(.stop 191 t20248 t18445))
(.left false 843750000000000000000000000
(.stop 127 t20226 t18445)
(.stop 159 t20232 t18445)))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20237 t18362)
(.stop 95 t20238 t18362))
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t20235 t18447)
(.stop 127 t20235 t18446))
(.stop 95 t20236 t18362)))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20237 t18361)
(.stop 95 t20238 t18361))
(.right false 214375000000000000000000000
(.stop 127 t20249 t18444)
(.stop 127 t20249 t18445))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t18443)
(.right true 32812500000000000000000000
(.stop 127 t20216 t18549)
(.stop 159 t20216 t18548)))
(.left false 781250000000000000000000000
(.stop 95 t20215 t18443)
(.stop 127 t20219 t18443)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20214 t18626)
(.stop 159 t20214 t18627))
(.right false 300125000000000000000000000
(.stop 159 t20216 t18626)
(.stop 159 t20216 t18627)))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18442)
(.stop 159 t20219 t18442))))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t20214 t18450)
(.stop 255 t20216 t18450))
(.left false 781250000000000000000000000
(.stop 255 t20214 t18451)
(.right true 131250000000000000000000000
(.stop 159 t20216 t18624)
(.stop 159 t20216 t18623))))
(.left false 781250000000000000000000000
(.stop 191 t20215 t18178)
(.right false 300125000000000000000000000
(.stop 127 t20219 t18450)
(.stop 159 t20219 t18451)))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t20245 t18443)
(.stop 127 t20245 t18442))
(.stop 95 t20246 t18179))
(.left true 767670898437500000000000000
(.stop 159 t20245 t18178)
(.stop 95 t20246 t18178))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t18549)
(.stop 127 t20225 t18549))
(.stop 127 t20223 t18549))
(.right false 300125000000000000000000000
(.stop 159 t20247 t20243)
(.stop 159 t20247 t20244)))
(.stop 159 t20226 t18443))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20227 t18549)
(.stop 159 t20228 t18549))
(.stop 159 t20229 t18549))
(.right false 300125000000000000000000000
(.stop 159 t20248 t20243)
(.stop 159 t20248 t20244)))
(.right true 32812500000000000000000000
(.stop 127 t20232 t18549)
(.stop 127 t20232 t18548))))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 191 t20247 t18626)
(.stop 159 t20247 t18627))
(.stop 159 t20226 t18442))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 191 t20248 t18626)
(.stop 191 t20248 t18627))
(.stop 191 t20232 t18442))))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.left false 843750000000000000000000000
(.stop 319 t20247 t18450)
(.stop 255 t20248 t18450))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20247 t18624)
(.stop 159 t20247 t18623))
(.stop 319 t20248 t18451)))
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20226 t18450)
(.stop 159 t20226 t18451))
(.right false 300125000000000000000000000
(.stop 159 t20232 t18450)
(.stop 159 t20232 t18451)))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20234 t18443)
(.stop 159 t20249 t18443))
(.left false 843750000000000000000000000
(.stop 127 t20234 t18442)
(.stop 159 t20249 t18442)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t20237 t18178)
(.stop 127 t20235 t18178))
(.stop 127 t20250 t18178))))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t20251 t18482)
(.stop 127 t20252 t18482))
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20253 t18484)
(.stop 127 t20254 t18484))
(.left true 482905273437500000000000000
(.stop 95 t20255 t18484)
(.stop 127 t20256 t18484))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 42875000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18482)
(.stop 159 t20258 t18482))
(.right true 105000000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18575)
(.left false 890625000000000000000000000
(.stop 127 t20260 t18575)
(.stop 127 t20261 t18575)))
(.right false 64312500000000000000000000
(.stop 127 t20259 t18648)
(.stop 127 t20259 t18649))))
(.right false 42875000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t20262 t18482)
(.stop 159 t20263 t18482))
(.left false 890625000000000000000000000
(.stop 159 t20264 t18482)
(.stop 159 t20265 t18482)))
(.right true 105000000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t20262 t18650)
(.stop 127 t20262 t18651))
(.right false 64312500000000000000000000
(.stop 127 t20263 t18650)
(.stop 127 t20263 t18651)))
(.left false 890625000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t20264 t18650)
(.stop 127 t20264 t18651))
(.right false 64312500000000000000000000
(.stop 127 t20265 t18650)
(.stop 127 t20265 t18651))))
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 127 t20262 t18574)
(.stop 127 t20263 t18574))
(.left false 890625000000000000000000000
(.stop 127 t20264 t18574)
(.stop 127 t20265 t18574))))))
(.right false 42875000000000000000000000
(.left true 568334960937500000000000000
(.left true 546087646484375000000000000
(.stop 127 t20266 t18482)
(.stop 127 t20267 t18482))
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 127 t20268 t18482)
(.stop 127 t20269 t18482))
(.left false 921875000000000000000000000
(.stop 159 t20270 t18482)
(.stop 127 t20271 t18482))))
(.left true 568334960937500000000000000
(.right true 105000000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20266 t18575)
(.stop 159 t20267 t18575))
(.stop 127 t20272 t18574))
(.right true 105000000000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20268 t18575)
(.stop 127 t20269 t18575))
(.left false 921875000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t20270 t18650)
(.stop 127 t20270 t18651))
(.stop 159 t20271 t18575)))
(.left true 591175537109375000000000000
(.stop 159 t20273 t18574)
(.left false 921875000000000000000000000
(.stop 127 t20270 t18574)
(.stop 127 t20271 t18574))))))))
(.left true 524433593750000000000000000
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t20274 t18482)
(.stop 127 t20275 t18482))
(.left false 968750000000000000000000000
(.stop 127 t20274 t18484)
(.stop 127 t20275 t18484)))
(.left false 968750000000000000000000000
(.right false 42875000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20276 t18482)
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20277 t18482)
(.stop 127 t20278 t18482))
(.stop 127 t20279 t18482)))
(.left true 568334960937500000000000000
(.right true 105000000000000000000000000
(.stop 127 t20276 t18575)
(.stop 127 t20276 t18574))
(.right true 105000000000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20277 t18575)
(.stop 127 t20278 t18575))
(.stop 159 t20279 t18575))
(.left false 953125000000000000000000000
(.stop 127 t20280 t18574)
(.stop 127 t20279 t18574)))))
(.right false 42875000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20281 t18482)
(.left false 984375000000000000000000000
(.stop 127 t20282 t18482)
(.stop 127 t20283 t18482)))
(.left true 568334960937500000000000000
(.stop 127 t20281 t18484)
(.right true 105000000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20282 t18575)
(.stop 127 t20283 t18575))
(.stop 127 t20284 t18574)))))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20253 t18438)
(.stop 127 t20254 t18438))
(.left true 482905273437500000000000000
(.stop 95 t20255 t18438)
(.stop 127 t20256 t18438)))
(.left false 906250000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t20251 t18534)
(.stop 159 t20251 t18533))
(.right true 61250000000000000000000000
(.stop 127 t20252 t18534)
(.stop 127 t20252 t18533))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20251 t18436)
(.stop 127 t20252 t18436))
(.left false 906250000000000000000000000
(.stop 159 t20251 t18437)
(.stop 127 t20252 t18437))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18594)
(.stop 159 t20258 t18594))
(.stop 191 t20259 t18593))
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18534)
(.stop 191 t20258 t18534))
(.stop 159 t20259 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t20262 t18594)
(.stop 127 t20263 t18594))
(.left false 890625000000000000000000000
(.stop 159 t20264 t18594)
(.stop 159 t20265 t18594)))
(.left true 591175537109375000000000000
(.stop 191 t20287 t18593)
(.left false 890625000000000000000000000
(.stop 127 t20264 t18593)
(.stop 127 t20265 t18593))))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 159 t20262 t18534)
(.stop 159 t20263 t18534))
(.left false 890625000000000000000000000
(.stop 159 t20264 t18534)
(.stop 191 t20265 t18534)))
(.left true 591175537109375000000000000
(.stop 159 t20287 t18533)
(.stop 159 t20288 t18533)))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.stop 159 t20272 t18594)
(.stop 127 t20272 t18593))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 127 t20268 t18594)
(.stop 127 t20269 t18594))
(.left false 921875000000000000000000000
(.stop 159 t20270 t18594)
(.stop 127 t20271 t18594)))
(.left true 591175537109375000000000000
(.stop 159 t20273 t18593)
(.stop 159 t20289 t18593))))
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20266 t18534)
(.stop 159 t20267 t18534))
(.stop 127 t20272 t18533))
(.right true 61250000000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20268 t18534)
(.stop 127 t20269 t18534))
(.left false 921875000000000000000000000
(.stop 159 t20270 t18534)
(.stop 159 t20271 t18534)))
(.left true 591175537109375000000000000
(.stop 159 t20273 t18533)
(.stop 159 t20289 t18533))))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20259 t18436)
(.right false 107187500000000000000000000
(.stop 159 t20285 t20200)
(.stop 159 t20285 t20201)))
(.left true 568334960937500000000000000
(.stop 127 t20272 t18436)
(.right false 107187500000000000000000000
(.stop 127 t20286 t20200)
(.stop 127 t20286 t20201))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20259 t18437)
(.right false 150062500000000000000000000
(.stop 159 t20285 t20210)
(.stop 159 t20285 t20211)))
(.left true 568334960937500000000000000
(.stop 127 t20272 t18437)
(.stop 159 t20286 t18437))))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t20274 t18438)
(.stop 127 t20275 t18438))
(.left false 968750000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20274 t18534)
(.stop 127 t20274 t18533))
(.stop 159 t20275 t18439)))
(.right false 128625000000000000000000000
(.stop 159 t20290 t18436)
(.stop 159 t20290 t18437)))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.stop 127 t20276 t18594)
(.stop 127 t20276 t18593))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t20280 t18594)
(.stop 127 t20279 t18594))
(.stop 159 t20291 t18593)))
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.stop 127 t20276 t18534)
(.stop 127 t20276 t18533))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20277 t18534)
(.stop 127 t20278 t18534))
(.stop 159 t20279 t18534))
(.stop 159 t20291 t18533))))
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20281 t18438)
(.right true 61250000000000000000000000
(.stop 159 t20284 t18594)
(.stop 127 t20284 t18593)))
(.left true 568334960937500000000000000
(.right true 61250000000000000000000000
(.stop 127 t20281 t18534)
(.stop 127 t20281 t18533))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20282 t18534)
(.stop 127 t20283 t18534))
(.stop 127 t20284 t18533)))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20276 t18436)
(.stop 159 t20291 t18436))
(.left true 568334960937500000000000000
(.stop 127 t20281 t18436)
(.stop 127 t20284 t18436)))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20276 t18437)
(.stop 127 t20291 t18437))
(.stop 191 t20292 t18437)))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.stop 159 t20293 t18482)
(.stop 159 t20294 t18482))
(.left false 890625000000000000000000000
(.stop 127 t20295 t18482)
(.stop 127 t20296 t18482)))
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.right true 105000000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t20293 t18650)
(.stop 127 t20293 t18651))
(.stop 127 t20293 t18574))
(.right true 105000000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t20294 t18650)
(.stop 127 t20294 t18651))
(.stop 127 t20294 t18574)))
(.left false 890625000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20295 t18575)
(.stop 127 t20295 t18574))
(.right true 105000000000000000000000000
(.stop 127 t20296 t18575)
(.stop 127 t20296 t18574)))))
(.right false 42875000000000000000000000
(.stop 127 t20297 t18482)
(.left true 688470458984375000000000000
(.stop 127 t20298 t18484)
(.stop 127 t20299 t18484))))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20300 t18482)
(.stop 127 t20301 t18482))
(.left false 921875000000000000000000000
(.stop 127 t20302 t18482)
(.stop 127 t20303 t18482)))
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.right true 105000000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t20300 t18650)
(.stop 127 t20300 t18651))
(.stop 127 t20300 t18574))
(.right true 105000000000000000000000000
(.stop 159 t20301 t18575)
(.stop 127 t20301 t18574)))
(.left false 921875000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20302 t18575)
(.stop 127 t20302 t18574))
(.right true 105000000000000000000000000
(.stop 127 t20303 t18575)
(.stop 127 t20303 t18574)))))
(.right false 42875000000000000000000000
(.stop 159 t20304 t18482)
(.left false 921875000000000000000000000
(.stop 159 t20305 t18484)
(.stop 159 t20306 t18484)))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.stop 127 t20293 t18594)
(.stop 159 t20294 t18594))
(.stop 159 t20308 t18594))
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.stop 127 t20293 t18593)
(.stop 127 t20294 t18593))
(.stop 127 t20308 t18593)))
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.stop 159 t20293 t18534)
(.stop 159 t20294 t18534))
(.left false 890625000000000000000000000
(.stop 127 t20295 t18534)
(.stop 127 t20296 t18534)))
(.left true 638636474609375000000000000
(.stop 159 t20307 t18533)
(.stop 127 t20308 t18533))))
(.right false 128625000000000000000000000
(.left true 688470458984375000000000000
(.stop 159 t20298 t18438)
(.stop 127 t20299 t18438))
(.right true 61250000000000000000000000
(.stop 159 t20297 t18534)
(.stop 127 t20297 t18533))))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.stop 127 t20300 t18594)
(.stop 127 t20301 t18594))
(.stop 191 t20310 t18594))
(.left true 638636474609375000000000000
(.stop 159 t20309 t18593)
(.stop 127 t20310 t18593)))
(.right true 61250000000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20300 t18534)
(.stop 159 t20301 t18534))
(.left false 921875000000000000000000000
(.stop 127 t20302 t18534)
(.stop 127 t20303 t18534)))
(.left true 638636474609375000000000000
(.stop 159 t20309 t18533)
(.stop 127 t20310 t18533))))
(.right false 128625000000000000000000000
(.left true 688470458984375000000000000
(.stop 159 t20313 t18438)
(.stop 127 t20314 t18438))
(.right true 61250000000000000000000000
(.stop 159 t20304 t18534)
(.stop 127 t20304 t18533)))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.left true 638636474609375000000000000
(.stop 159 t20307 t18436)
(.stop 127 t20308 t18436))
(.stop 127 t20297 t18436))
(.left true 663256835937500000000000000
(.left true 638636474609375000000000000
(.stop 159 t20309 t18436)
(.stop 127 t20310 t18436))
(.stop 127 t20304 t18436)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 319 t20311 t18437)
(.stop 127 t20297 t18437))
(.left true 663256835937500000000000000
(.stop 159 t20312 t18437)
(.stop 127 t20304 t18437))))))
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20315 t18181)
(.stop 95 t20316 t18181))
(.left true 767670898437500000000000000
(.stop 127 t20317 t18181)
(.stop 95 t20318 t18181)))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t20315 t18479)
(.stop 127 t20315 t18480))
(.stop 95 t20316 t18182))
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t20317 t18479)
(.stop 159 t20317 t18480))
(.stop 95 t20318 t18182)))))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t20319 t18482)
(.stop 127 t20320 t18482))
(.stop 127 t20321 t18482))
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.right true 105000000000000000000000000
(.stop 127 t20319 t18575)
(.stop 127 t20319 t18574))
(.stop 159 t20320 t18484))
(.left true 638636474609375000000000000
(.stop 159 t20322 t18484)
(.stop 127 t20323 t18484))))
(.right false 42875000000000000000000000
(.stop 159 t20324 t18482)
(.left false 953125000000000000000000000
(.stop 159 t20325 t18484)
(.stop 127 t20326 t18484))))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20327 t18482)
(.stop 127 t20328 t18482))
(.left false 984375000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20327 t18575)
(.stop 127 t20327 t18574))
(.stop 127 t20328 t18484)))
(.right false 42875000000000000000000000
(.stop 127 t20329 t18482)
(.left false 984375000000000000000000000
(.stop 127 t20330 t18484)
(.stop 127 t20331 t18484)))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t20335 t18594)
(.stop 127 t20321 t18594))
(.stop 159 t20332 t18593))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t20319 t18534)
(.stop 127 t20320 t18534))
(.stop 159 t20321 t18534))
(.stop 159 t20332 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t20324 t18594)
(.stop 127 t20324 t18593))
(.right true 61250000000000000000000000
(.stop 191 t20324 t18534)
(.stop 127 t20324 t18533))))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t20333 t18594)
(.stop 127 t20333 t18593))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20327 t18534)
(.stop 127 t20328 t18534))
(.stop 127 t20333 t18533)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20329 t18594)
(.stop 127 t20329 t18593))
(.right true 61250000000000000000000000
(.stop 127 t20329 t18534)
(.stop 127 t20329 t18533)))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t20332 t18436)
(.stop 127 t20324 t18436))
(.left true 663256835937500000000000000
(.stop 127 t20333 t18436)
(.stop 127 t20329 t18436)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20332 t18437)
(.stop 127 t20324 t18437))
(.stop 255 t20334 t18437)))))
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20336 t18181)
(.stop 95 t20337 t18181))
(.left true 767670898437500000000000000
(.stop 127 t20338 t18181)
(.stop 95 t20339 t18181)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t20336 t18479)
(.right true 105000000000000000000000000
(.stop 127 t20336 t18439)
(.stop 95 t20336 t18437)))
(.stop 127 t20337 t18182))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t20338 t18438)
(.stop 127 t20338 t18439))
(.stop 95 t20339 t18435))
(.right false 128625000000000000000000000
(.stop 127 t20340 t18436)
(.stop 127 t20340 t18437))))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20253 t18447)
(.stop 191 t20254 t18447))
(.left true 482905273437500000000000000
(.stop 127 t20255 t18447)
(.stop 159 t20256 t18447)))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t20251 t18496)
(.stop 127 t20252 t18496))
(.left false 906250000000000000000000000
(.stop 159 t20251 t18497)
(.stop 127 t20252 t18497))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18621)
(.stop 127 t20258 t18621))
(.stop 127 t20259 t18620))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18619)
(.stop 127 t20258 t18619))
(.stop 127 t20259 t18618)))
(.right false 214375000000000000000000000
(.left true 591175537109375000000000000
(.right true 32812500000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t20262 t18621)
(.stop 127 t20263 t18621))
(.stop 127 t20287 t18620))
(.right true 32812500000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t20264 t18621)
(.stop 127 t20265 t18621))
(.stop 159 t20288 t18620)))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.stop 127 t20262 t18619)
(.stop 127 t20263 t18619))
(.left false 890625000000000000000000000
(.stop 127 t20264 t18619)
(.stop 127 t20265 t18619)))
(.stop 159 t20285 t18618))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20266 t18617)
(.stop 159 t20267 t18617))
(.right false 214375000000000000000000000
(.stop 127 t20272 t18620)
(.stop 127 t20272 t18618)))
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t20273 t18621)
(.left false 921875000000000000000000000
(.stop 127 t20270 t18621)
(.stop 127 t20271 t18621)))
(.stop 159 t20286 t18620))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t20273 t18619)
(.left false 921875000000000000000000000
(.stop 127 t20270 t18619)
(.stop 127 t20271 t18619)))
(.stop 159 t20286 t18618)))))
(.left false 906250000000000000000000000
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20259 t18496)
(.left true 591175537109375000000000000
(.stop 159 t20287 t18496)
(.stop 159 t20288 t18496)))
(.left true 568334960937500000000000000
(.stop 159 t20259 t18497)
(.stop 191 t20285 t18497)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20272 t18496)
(.stop 159 t20286 t18496))
(.left true 568334960937500000000000000
(.stop 159 t20272 t18497)
(.stop 159 t20286 t18497))))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t20251 t18444)
(.stop 127 t20252 t18444))
(.left true 482905273437500000000000000
(.stop 127 t20341 t18445)
(.stop 159 t20342 t18445)))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20259 t18444)
(.stop 191 t20285 t18444))
(.left true 568334960937500000000000000
(.stop 159 t20272 t18444)
(.stop 159 t20286 t18444)))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20259 t18445)
(.stop 191 t20285 t18445))
(.left true 568334960937500000000000000
(.stop 159 t20272 t18445)
(.stop 159 t20286 t18445))))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20344 t18447)
(.stop 127 t20345 t18447))
(.stop 159 t20275 t18447))
(.right false 214375000000000000000000000
(.stop 159 t20290 t18496)
(.stop 159 t20290 t18497)))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t20276 t18617)
(.stop 127 t20276 t18616))
(.right false 214375000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t20280 t18621)
(.stop 127 t20279 t18621))
(.stop 127 t20291 t18620))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t20280 t18619)
(.stop 127 t20279 t18619))
(.stop 127 t20291 t18618))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t20281 t18617)
(.stop 127 t20281 t18616))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20282 t18617)
(.stop 127 t20283 t18617))
(.stop 159 t20284 t18616))))
(.left false 968750000000000000000000000
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20276 t18496)
(.stop 159 t20291 t18496))
(.left true 568334960937500000000000000
(.stop 127 t20276 t18497)
(.stop 159 t20291 t18497)))
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20281 t18496)
(.stop 127 t20284 t18496))
(.stop 191 t20292 t18497)))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.stop 159 t20290 t18444)
(.stop 159 t20290 t18445))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20276 t18444)
(.stop 159 t20291 t18444))
(.stop 159 t20292 t18444))
(.left false 968750000000000000000000000
(.stop 255 t20343 t18445)
(.stop 159 t20292 t18445))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20253 t18443)
(.right true 32812500000000000000000000
(.stop 127 t20254 t18549)
(.stop 127 t20254 t18548)))
(.left true 482905273437500000000000000
(.stop 127 t20255 t18443)
(.stop 159 t20256 t18443)))
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20253 t18442)
(.stop 159 t20254 t18442))
(.stop 191 t20252 t18442)))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18549)
(.left false 890625000000000000000000000
(.stop 127 t20260 t18549)
(.stop 127 t20261 t18549)))
(.stop 159 t20259 t18548))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20262 t18756)
(.stop 127 t20262 t18757))
(.right false 300125000000000000000000000
(.stop 127 t20263 t18756)
(.stop 127 t20263 t18757)))
(.left false 890625000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20264 t18756)
(.stop 127 t20264 t18757))
(.right false 300125000000000000000000000
(.stop 127 t20265 t18756)
(.stop 127 t20265 t18757))))
(.right false 300125000000000000000000000
(.stop 159 t20285 t20243)
(.stop 159 t20285 t20244))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20266 t18549)
(.stop 159 t20267 t18549))
(.stop 159 t20272 t18548))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20268 t18549)
(.stop 127 t20269 t18549))
(.left false 921875000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20270 t18756)
(.stop 127 t20270 t18757))
(.stop 159 t20271 t18549)))
(.right false 300125000000000000000000000
(.stop 159 t20286 t20243)
(.stop 159 t20286 t20244)))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t20259 t18626)
(.stop 159 t20259 t18627))
(.right false 300125000000000000000000000
(.stop 191 t20285 t18626)
(.stop 191 t20285 t18627)))
(.left true 568334960937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t20272 t18626)
(.stop 159 t20272 t18627))
(.right false 300125000000000000000000000
(.stop 159 t20286 t18626)
(.stop 159 t20286 t18627))))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20344 t18443)
(.stop 127 t20345 t18443))
(.stop 159 t20275 t18443))
(.left false 968750000000000000000000000
(.stop 159 t20274 t18442)
(.stop 127 t20275 t18442)))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 159 t20276 t18549)
(.stop 127 t20276 t18548))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20277 t18549)
(.stop 159 t20278 t18549))
(.stop 159 t20279 t18549))
(.stop 159 t20291 t18548)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t20281 t18549)
(.stop 127 t20281 t18548))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20282 t18549)
(.stop 127 t20283 t18549))
(.stop 127 t20284 t18548))))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20276 t18442)
(.right false 300125000000000000000000000
(.stop 159 t20291 t18626)
(.stop 159 t20291 t18627)))
(.left true 568334960937500000000000000
(.stop 159 t20281 t18442)
(.stop 159 t20284 t18442))))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t20346 t18750)
(.stop 159 t20346 t18749))
(.right true 131250000000000000000000000
(.stop 159 t20346 t18624)
(.stop 159 t20346 t18623)))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t20259 t18450)
(.stop 159 t20272 t18450))
(.left false 906250000000000000000000000
(.stop 191 t20285 t18450)
(.stop 159 t20286 t18450)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t20347 t18624)
(.stop 319 t20348 t18624))
(.left true 568334960937500000000000000
(.stop 159 t20347 t18623)
(.stop 191 t20348 t18623)))))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20290 t18450)
(.stop 191 t20290 t18451))
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20276 t18450)
(.stop 159 t20291 t18450))
(.stop 191 t20292 t18450))
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t20343 t18624)
(.stop 159 t20292 t18624))
(.stop 191 t20349 t18623)))))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20293 t18621)
(.stop 127 t20293 t18620))
(.right true 32812500000000000000000000
(.stop 127 t20294 t18621)
(.stop 127 t20294 t18620)))
(.left false 890625000000000000000000000
(.stop 127 t20295 t18610)
(.stop 159 t20296 t18610)))
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.stop 127 t20293 t18619)
(.stop 127 t20294 t18619))
(.stop 127 t20308 t18619))
(.left true 638636474609375000000000000
(.stop 127 t20307 t18618)
(.stop 127 t20308 t18618))))
(.right false 214375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20298 t18610)
(.stop 127 t20299 t18610))
(.left true 688470458984375000000000000
(.stop 127 t20298 t18611)
(.stop 127 t20299 t18611))))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20300 t18621)
(.stop 127 t20300 t18620))
(.stop 191 t20301 t18610))
(.left false 921875000000000000000000000
(.stop 159 t20302 t18610)
(.stop 159 t20303 t18610)))
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.stop 127 t20300 t18619)
(.stop 127 t20301 t18619))
(.stop 159 t20310 t18619))
(.stop 159 t20312 t18618)))
(.right false 214375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20313 t18610)
(.stop 127 t20314 t18610))
(.left true 688470458984375000000000000
(.stop 159 t20313 t18611)
(.stop 127 t20314 t18611)))))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20307 t18496)
(.stop 159 t20308 t18496))
(.stop 191 t20311 t18497))
(.right false 214375000000000000000000000
(.stop 127 t20297 t18496)
(.stop 127 t20297 t18497)))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 159 t20312 t18496)
(.stop 159 t20312 t18497))
(.right false 214375000000000000000000000
(.stop 127 t20304 t18496)
(.stop 127 t20304 t18497)))))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t20311 t18444)
(.stop 127 t20297 t18444))
(.left true 663256835937500000000000000
(.stop 159 t20312 t18444)
(.stop 127 t20304 t18444)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t20311 t18445)
(.stop 159 t20297 t18445))
(.left true 663256835937500000000000000
(.stop 159 t20312 t18445)
(.stop 159 t20304 t18445)))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t20315 t18447)
(.stop 127 t20315 t18446))
(.stop 95 t20316 t18362))
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t20317 t18447)
(.stop 127 t20317 t18446))
(.stop 95 t20318 t18362)))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20350 t18444)
(.stop 127 t20351 t18444))
(.left false 906250000000000000000000000
(.stop 127 t20350 t18445)
(.stop 127 t20351 t18445)))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20319 t18610)
(.stop 127 t20320 t18610))
(.left true 638636474609375000000000000
(.stop 127 t20322 t18610)
(.stop 127 t20323 t18610)))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t20335 t18619)
(.stop 127 t20321 t18619))
(.stop 127 t20332 t18618)))
(.right false 214375000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t20325 t18610)
(.stop 127 t20326 t18610))
(.left false 953125000000000000000000000
(.stop 159 t20325 t18611)
(.stop 159 t20326 t18611))))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t20327 t18610)
(.stop 127 t20328 t18610))
(.right true 32812500000000000000000000
(.stop 127 t20333 t18619)
(.stop 127 t20333 t18618)))
(.right false 214375000000000000000000000
(.stop 159 t20329 t18610)
(.left false 984375000000000000000000000
(.stop 127 t20330 t18611)
(.stop 127 t20331 t18611)))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 159 t20332 t18496)
(.stop 159 t20332 t18497))
(.right false 214375000000000000000000000
(.stop 127 t20324 t18496)
(.stop 127 t20324 t18497)))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t20333 t18496)
(.stop 127 t20333 t18497))
(.right false 214375000000000000000000000
(.stop 127 t20329 t18496)
(.stop 127 t20329 t18497)))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20332 t18444)
(.stop 127 t20324 t18444))
(.stop 159 t20334 t18444))
(.left false 968750000000000000000000000
(.stop 255 t20352 t18445)
(.stop 159 t20334 t18445))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t20336 t18447)
(.stop 127 t20336 t18446))
(.stop 127 t20337 t18362))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20338 t18447)
(.stop 95 t20339 t18447))
(.left true 767670898437500000000000000
(.stop 127 t20338 t18446)
(.stop 95 t20339 t18446))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t20353 t18444)
(.stop 127 t20340 t18444))
(.left false 968750000000000000000000000
(.stop 127 t20353 t18445)
(.stop 127 t20340 t18445))))))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20293 t18756)
(.stop 127 t20293 t18757))
(.right false 300125000000000000000000000
(.stop 127 t20294 t18756)
(.stop 127 t20294 t18757)))
(.left false 890625000000000000000000000
(.stop 127 t20295 t18549)
(.stop 127 t20296 t18549)))
(.right false 300125000000000000000000000
(.stop 159 t20311 t20243)
(.stop 159 t20311 t20244)))
(.right true 32812500000000000000000000
(.stop 159 t20297 t18549)
(.stop 127 t20297 t18548)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20300 t18756)
(.stop 127 t20300 t18757))
(.stop 159 t20301 t18549))
(.left false 921875000000000000000000000
(.stop 127 t20302 t18549)
(.stop 127 t20303 t18549)))
(.right false 300125000000000000000000000
(.stop 159 t20312 t20243)
(.stop 127 t20312 t20244)))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20313 t18549)
(.stop 127 t20314 t18549))
(.stop 127 t20304 t18548))))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 191 t20311 t18626)
(.stop 159 t20311 t18627))
(.right false 300125000000000000000000000
(.stop 127 t20297 t18626)
(.stop 159 t20297 t18627)))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t20312 t18626)
(.stop 159 t20312 t18627))
(.stop 255 t20304 t18442))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20315 t18443)
(.stop 95 t20316 t18443))
(.left true 767670898437500000000000000
(.stop 127 t20317 t18443)
(.stop 95 t20318 t18443)))
(.left false 906250000000000000000000000
(.stop 159 t20350 t18442)
(.stop 191 t20351 t18442))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t20311 t18450)
(.stop 159 t20297 t18450))
(.left true 663256835937500000000000000
(.stop 159 t20312 t18450)
(.stop 159 t20304 t18450)))
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t20311 t18451)
(.stop 159 t20312 t18451))
(.left false 906250000000000000000000000
(.stop 159 t20297 t18451)
(.stop 159 t20304 t18451))))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20315 t18178)
(.stop 95 t20316 t18178))
(.left true 767670898437500000000000000
(.stop 159 t20317 t18178)
(.stop 127 t20318 t18178)))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t20319 t18549)
(.stop 127 t20320 t18549))
(.stop 159 t20321 t18549))
(.stop 159 t20332 t18548))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t20325 t18549)
(.stop 127 t20326 t18549))
(.stop 127 t20324 t18548)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20327 t18549)
(.stop 127 t20328 t18549))
(.stop 127 t20333 t18548))
(.right true 32812500000000000000000000
(.stop 159 t20329 t18549)
(.stop 127 t20329 t18548))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t20332 t18626)
(.stop 159 t20332 t18627))
(.stop 191 t20324 t18442))
(.left true 663256835937500000000000000
(.stop 159 t20333 t18442)
(.stop 159 t20329 t18442))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20336 t18443)
(.stop 95 t20337 t18443))
(.left true 767670898437500000000000000
(.stop 127 t20338 t18443)
(.stop 95 t20339 t18443)))
(.left false 968750000000000000000000000
(.stop 191 t20353 t18442)
(.stop 159 t20340 t18442))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t20352 t18450)
(.stop 159 t20334 t18450))
(.left false 968750000000000000000000000
(.stop 255 t20352 t18451)
(.stop 159 t20334 t18451)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20336 t18178)
(.stop 127 t20337 t18178))
(.left true 767670898437500000000000000
(.stop 159 t20338 t18178)
(.stop 127 t20339 t18178))))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18456)
(.left false 781250000000000000000000000
(.stop 159 t20167 t18456)
(.right true 32812500000000000000000000
(.stop 127 t20165 t18555)
(.stop 127 t20165 t18554))))
(.left true 482905273437500000000000000
(.stop 159 t20197 t18457)
(.left false 781250000000000000000000000
(.stop 159 t20167 t18457)
(.right true 32812500000000000000000000
(.stop 127 t20165 t18557)
(.stop 127 t20165 t18556)))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20168 t18555)
(.stop 127 t20168 t18554))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20169 t18555)
(.stop 127 t20170 t18555))
(.stop 159 t20199 t18554)))
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20171 t18555)
(.stop 127 t20171 t18554))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20174 t18555)
(.stop 127 t20175 t18555))
(.stop 159 t20202 t18554))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20168 t18557)
(.stop 127 t20168 t18556))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20169 t18557)
(.stop 127 t20170 t18557))
(.stop 159 t20199 t18556)))
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20171 t18557)
(.stop 127 t20171 t18556))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20174 t18557)
(.stop 127 t20175 t18557))
(.stop 159 t20202 t18556))))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20178 t18456)
(.right true 32812500000000000000000000
(.stop 127 t20179 t18555)
(.stop 127 t20179 t18554)))
(.left true 482905273437500000000000000
(.stop 127 t20180 t18456)
(.right true 32812500000000000000000000
(.stop 127 t20181 t18555)
(.stop 127 t20181 t18554))))
(.right true 32812500000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20178 t18557)
(.stop 127 t20179 t18557))
(.left true 482905273437500000000000000
(.stop 127 t20180 t18557)
(.stop 127 t20181 t18557)))
(.left true 482905273437500000000000000
(.stop 127 t20239 t18556)
(.stop 159 t20240 t18556))))
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18555)
(.stop 159 t20183 t18555))
(.stop 159 t20205 t18554))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t18555)
(.stop 159 t20185 t18555))
(.left false 828125000000000000000000000
(.stop 127 t20186 t18555)
(.stop 159 t20187 t18555)))
(.stop 191 t20209 t18554)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18555)
(.left false 859375000000000000000000000
(.stop 127 t20191 t18555)
(.stop 127 t20192 t18555)))
(.stop 159 t20190 t18554))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20193 t18555)
(.right true 16953125000000000000000000
(.stop 127 t20194 t18788)
(.stop 127 t20194 t18787)))
(.left false 859375000000000000000000000
(.stop 159 t20195 t18555)
(.right true 16953125000000000000000000
(.stop 127 t20196 t18788)
(.stop 127 t20196 t18787))))
(.left true 591175537109375000000000000
(.stop 159 t20212 t18554)
(.stop 159 t20213 t18554)))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18557)
(.stop 159 t20183 t18557))
(.stop 159 t20205 t18556))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t18557)
(.stop 159 t20185 t18557))
(.left false 828125000000000000000000000
(.stop 127 t20186 t18557)
(.stop 159 t20187 t18557)))
(.stop 159 t20209 t18556)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18557)
(.left false 859375000000000000000000000
(.stop 127 t20191 t18557)
(.stop 127 t20192 t18557)))
(.stop 159 t20190 t18556))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20193 t18557)
(.right true 16953125000000000000000000
(.stop 127 t20194 t18790)
(.stop 127 t20194 t18789)))
(.left false 859375000000000000000000000
(.stop 159 t20195 t18557)
(.right true 16953125000000000000000000
(.stop 127 t20196 t18790)
(.stop 127 t20196 t18789))))
(.stop 159 t20208 t18556)))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20197 t18375)
(.left false 781250000000000000000000000
(.stop 159 t20167 t18375)
(.stop 191 t20165 t18375)))
(.left true 482905273437500000000000000
(.stop 159 t20197 t18376)
(.left false 781250000000000000000000000
(.stop 159 t20167 t18376)
(.stop 159 t20165 t18376))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20168 t20116)
(.stop 159 t20168 t20115))
(.right true 85312500000000000000000000
(.stop 159 t20199 t20116)
(.stop 159 t20199 t20115)))
(.left false 781250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20171 t20116)
(.stop 159 t20171 t20115))
(.right true 85312500000000000000000000
(.stop 159 t20202 t20116)
(.stop 159 t20202 t20115))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20168 t18786)
(.stop 159 t20168 t18785))
(.right true 85312500000000000000000000
(.stop 159 t20199 t18786)
(.stop 159 t20199 t18785)))
(.left false 781250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20171 t18786)
(.stop 159 t20171 t18785))
(.right true 85312500000000000000000000
(.stop 159 t20202 t18786)
(.stop 159 t20202 t18785))))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20239 t18375)
(.left false 843750000000000000000000000
(.stop 159 t20179 t18375)
(.stop 159 t20181 t18375)))
(.left true 482905273437500000000000000
(.stop 159 t20239 t18376)
(.left false 843750000000000000000000000
(.stop 159 t20179 t18376)
(.stop 159 t20181 t18376))))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20205 t20116)
(.stop 159 t20205 t20115))
(.right true 85312500000000000000000000
(.stop 159 t20190 t20116)
(.stop 159 t20190 t20115)))
(.left false 843750000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20209 t20116)
(.stop 159 t20209 t20115))
(.right true 85312500000000000000000000
(.stop 159 t20208 t20116)
(.stop 159 t20208 t20115))))
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20205 t18786)
(.stop 159 t20205 t18785))
(.stop 255 t20190 t18376))
(.left false 843750000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20209 t18786)
(.stop 159 t20209 t18785))
(.right true 85312500000000000000000000
(.stop 159 t20208 t18786)
(.stop 159 t20208 t18785))))))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20197 t18455)
(.left false 781250000000000000000000000
(.stop 255 t20167 t18455)
(.stop 191 t20165 t18455)))
(.left true 482905273437500000000000000
(.stop 191 t20197 t18454)
(.right false 385875000000000000000000000
(.stop 191 t20198 t18764)
(.stop 255 t20198 t18765))))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20239 t18455)
(.stop 319 t20240 t18455))
(.right false 385875000000000000000000000
(.stop 255 t20241 t18764)
(.stop 255 t20241 t18765))))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20168 t20109)
(.stop 191 t20168 t20110))
(.right false 385875000000000000000000000
(.stop 191 t20199 t20109)
(.stop 191 t20199 t20110)))
(.left false 781250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20171 t20109)
(.stop 191 t20171 t20110))
(.right false 385875000000000000000000000
(.stop 191 t20202 t20109)
(.stop 191 t20202 t20110))))
(.left true 568334960937500000000000000
(.right false 385875000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t20168 t18764)
(.stop 191 t20199 t18764))
(.left false 781250000000000000000000000
(.stop 255 t20168 t18765)
(.stop 191 t20199 t18765)))
(.left false 781250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20171 t18764)
(.stop 255 t20171 t18765))
(.right false 385875000000000000000000000
(.stop 191 t20202 t18764)
(.stop 191 t20202 t18765)))))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 359 t20205 t18455)
(.stop 255 t20190 t18455))
(.left false 843750000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20209 t20109)
(.stop 191 t20209 t20110))
(.stop 319 t20208 t18455)))
(.left true 568334960937500000000000000
(.right false 385875000000000000000000000
(.stop 255 t20242 t18764)
(.stop 255 t20242 t18765))
(.left false 843750000000000000000000000
(.stop 319 t20209 t18454)
(.stop 255 t20208 t18454))))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20197 t18453)
(.left false 781250000000000000000000000
(.stop 191 t20167 t18453)
(.stop 191 t20165 t18453)))
(.left true 482905273437500000000000000
(.stop 191 t20197 t18452)
(.left false 781250000000000000000000000
(.stop 255 t20167 t18452)
(.stop 191 t20165 t18452))))
(.right true 131250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20239 t18453)
(.stop 255 t20240 t18453))
(.left true 482905273437500000000000000
(.stop 159 t20239 t18452)
(.stop 255 t20240 t18452))))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20168 t20114)
(.stop 255 t20168 t20113))
(.stop 319 t20199 t18453))
(.left false 781250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20171 t20114)
(.stop 255 t20171 t20113))
(.right true 120312500000000000000000000
(.stop 191 t20202 t20114)
(.stop 191 t20202 t20113))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 359 t20168 t18452)
(.stop 255 t20199 t18452))
(.left false 781250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20171 t20085)
(.stop 255 t20171 t20086))
(.stop 319 t20202 t18452))))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20205 t18453)
(.stop 191 t20190 t18453))
(.left false 843750000000000000000000000
(.stop 319 t20209 t18453)
(.stop 255 t20208 t18453)))
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20205 t18452)
(.stop 191 t20190 t18452))
(.left false 843750000000000000000000000
(.stop 255 t20209 t18452)
(.stop 255 t20208 t18452))))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t18456)
(.right true 32812500000000000000000000
(.stop 159 t20216 t18555)
(.stop 159 t20216 t18554)))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18456)
(.stop 127 t20219 t18456)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20214 t18457)
(.right true 32812500000000000000000000
(.stop 159 t20216 t18557)
(.stop 127 t20216 t18556)))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18457)
(.stop 127 t20219 t18457))))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20214 t20117)
(.stop 159 t20214 t20118))
(.right false 385875000000000000000000000
(.stop 159 t20216 t20117)
(.stop 159 t20216 t20118)))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18375)
(.stop 159 t20219 t18375)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20214 t18376)
(.right true 85312500000000000000000000
(.stop 159 t20216 t18786)
(.stop 159 t20216 t18785)))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18376)
(.stop 159 t20219 t18376)))))
(.right true 61250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t20220 t18372)
(.left true 767670898437500000000000000
(.stop 127 t20356 t18372)
(.stop 95 t20357 t18372)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20245 t18375)
(.stop 95 t20246 t18375))
(.stop 191 t20355 t18376))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t18555)
(.stop 127 t20225 t18555))
(.stop 127 t20223 t18555))
(.stop 191 t20247 t18554))
(.right true 32812500000000000000000000
(.stop 127 t20226 t18555)
(.stop 127 t20226 t18554)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20227 t18555)
(.stop 159 t20228 t18555))
(.stop 159 t20229 t18555))
(.left true 638636474609375000000000000
(.stop 159 t20233 t18554)
(.stop 127 t20229 t18554)))
(.right true 32812500000000000000000000
(.stop 127 t20232 t18555)
(.stop 127 t20232 t18554))))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t18557)
(.stop 127 t20225 t18557))
(.stop 127 t20223 t18557))
(.stop 159 t20247 t18556))
(.right true 32812500000000000000000000
(.stop 127 t20226 t18557)
(.stop 127 t20226 t18556)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20227 t18557)
(.stop 191 t20228 t18557))
(.stop 159 t20229 t18557))
(.stop 159 t20248 t18556))
(.right true 32812500000000000000000000
(.stop 127 t20232 t18557)
(.stop 127 t20232 t18556)))))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20247 t20116)
(.stop 159 t20247 t20115))
(.right true 85312500000000000000000000
(.stop 159 t20248 t20116)
(.stop 159 t20248 t20115)))
(.left false 843750000000000000000000000
(.stop 159 t20226 t18375)
(.stop 159 t20232 t18375)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20247 t18786)
(.stop 159 t20247 t18785))
(.right true 85312500000000000000000000
(.stop 159 t20248 t18786)
(.stop 159 t20248 t18785)))
(.left false 843750000000000000000000000
(.stop 159 t20226 t18376)
(.stop 159 t20232 t18376)))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20237 t18372)
(.stop 95 t20238 t18372))
(.left true 767670898437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t20235 t18456)
(.stop 127 t20235 t18457))
(.stop 95 t20236 t18372)))
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20234 t18375)
(.stop 159 t20249 t18375))
(.left false 843750000000000000000000000
(.stop 127 t20234 t18376)
(.stop 159 t20249 t18376))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20214 t20109)
(.stop 191 t20214 t20110))
(.right false 385875000000000000000000000
(.stop 191 t20214 t18764)
(.stop 191 t20214 t18765)))
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20216 t20109)
(.stop 191 t20216 t20110))
(.stop 359 t20216 t18454)))
(.left false 781250000000000000000000000
(.stop 255 t20215 t18185)
(.right true 131250000000000000000000000
(.stop 159 t20219 t18455)
(.stop 191 t20219 t18454))))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t20214 t18453)
(.stop 255 t20216 t18453))
(.left false 781250000000000000000000000
(.stop 319 t20214 t18452)
(.stop 255 t20216 t18452)))
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t20215 t18453)
(.stop 159 t20219 t18453))
(.left false 781250000000000000000000000
(.stop 191 t20215 t18452)
(.stop 191 t20219 t18452)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20245 t18185)
(.stop 95 t20246 t18185))
(.left true 767670898437500000000000000
(.stop 191 t20245 t18187)
(.stop 127 t20246 t18187))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 843750000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20247 t20109)
(.stop 191 t20247 t20110))
(.stop 255 t20248 t18455))
(.left false 843750000000000000000000000
(.stop 255 t20247 t18454)
(.stop 255 t20248 t18454)))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20226 t18455)
(.stop 191 t20226 t18454))
(.right true 131250000000000000000000000
(.stop 191 t20232 t18455)
(.stop 191 t20232 t18454))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20247 t18453)
(.stop 191 t20248 t18453))
(.left false 843750000000000000000000000
(.stop 191 t20226 t18453)
(.stop 191 t20232 t18453)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20247 t18452)
(.stop 191 t20248 t18452))
(.left false 843750000000000000000000000
(.stop 191 t20226 t18452)
(.stop 191 t20232 t18452)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t20237 t18185)
(.stop 159 t20235 t18185))
(.stop 127 t20250 t18185))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t20354 t18453)
(.stop 191 t20354 t18452))
(.stop 127 t20250 t18187)))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 32812500000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18467)
(.left false 781250000000000000000000000
(.stop 127 t20167 t18467)
(.stop 159 t20165 t18467)))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18774)
(.stop 127 t20198 t18774))
(.left true 482905273437500000000000000
(.stop 127 t20197 t18514)
(.stop 127 t20198 t18514))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20168 t18775)
(.stop 127 t20168 t18774))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20169 t18775)
(.stop 127 t20170 t18775))
(.stop 127 t20199 t18774)))
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20171 t18775)
(.stop 127 t20171 t18774))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20174 t18775)
(.stop 127 t20175 t18775))
(.stop 127 t20202 t18774))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20168 t18515)
(.stop 127 t20168 t18514))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20169 t18515)
(.stop 127 t20170 t18515))
(.stop 127 t20199 t18514)))
(.left false 781250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20171 t18515)
(.stop 127 t20171 t18514))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20174 t18515)
(.stop 127 t20175 t18515))
(.stop 127 t20202 t18514))))))
(.left true 524433593750000000000000000
(.right true 32812500000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20178 t18467)
(.stop 159 t20179 t18467))
(.left true 482905273437500000000000000
(.stop 127 t20180 t18467)
(.right false 600250000000000000000000000
(.stop 127 t20181 t18775)
(.stop 127 t20181 t18515))))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20239 t18774)
(.stop 159 t20240 t18774))
(.left true 482905273437500000000000000
(.stop 127 t20239 t18514)
(.stop 127 t20240 t18514))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18775)
(.stop 191 t20183 t18775))
(.stop 159 t20205 t18774))
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t18775)
(.left false 859375000000000000000000000
(.stop 127 t20191 t18775)
(.stop 159 t20192 t18775)))
(.stop 127 t20190 t18774)))
(.left false 843750000000000000000000000
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t18775)
(.stop 159 t20185 t18775))
(.left false 828125000000000000000000000
(.stop 127 t20186 t18775)
(.stop 159 t20187 t18775)))
(.stop 159 t20209 t18774))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 191 t20193 t18775)
(.right true 16953125000000000000000000
(.stop 127 t20194 t18777)
(.stop 127 t20194 t18776)))
(.left false 859375000000000000000000000
(.stop 159 t20195 t18775)
(.right true 16953125000000000000000000
(.stop 127 t20196 t18777)
(.stop 127 t20196 t18776))))
(.stop 159 t20208 t18774))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left false 843750000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t18515)
(.left false 828125000000000000000000000
(.stop 127 t20359 t18515)
(.stop 127 t20360 t18515)))
(.left true 546087646484375000000000000
(.stop 127 t20188 t18515)
(.left false 859375000000000000000000000
(.stop 159 t20191 t18515)
(.stop 159 t20192 t18515))))
(.left false 843750000000000000000000000
(.stop 127 t20205 t18514)
(.stop 127 t20190 t18514)))
(.left false 843750000000000000000000000
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t18515)
(.stop 159 t20185 t18515))
(.left false 828125000000000000000000000
(.stop 127 t20186 t18515)
(.stop 159 t20187 t18515)))
(.stop 127 t20209 t18514))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20193 t18779)
(.stop 127 t20193 t18778))
(.right true 16953125000000000000000000
(.stop 127 t20194 t18779)
(.stop 127 t20194 t18778)))
(.left false 859375000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20195 t18779)
(.stop 127 t20195 t18778))
(.right true 16953125000000000000000000
(.stop 127 t20196 t18779)
(.stop 127 t20196 t18778))))
(.stop 159 t20208 t18514)))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20197 t18464)
(.right true 85312500000000000000000000
(.stop 159 t20198 t18773)
(.stop 159 t20198 t18772)))
(.right true 85312500000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18771)
(.stop 159 t20198 t18771))
(.stop 191 t20358 t18770)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20168 t18773)
(.stop 159 t20168 t18772))
(.right true 85312500000000000000000000
(.stop 159 t20199 t18773)
(.stop 159 t20199 t18772)))
(.left false 781250000000000000000000000
(.stop 255 t20171 t18464)
(.right true 85312500000000000000000000
(.stop 159 t20202 t18773)
(.stop 159 t20202 t18772))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20168 t18465)
(.stop 255 t20199 t18465))
(.left false 781250000000000000000000000
(.stop 191 t20171 t18465)
(.stop 255 t20202 t18465)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20241 t18773)
(.stop 159 t20241 t18772))
(.right true 85312500000000000000000000
(.stop 159 t20241 t18771)
(.stop 159 t20241 t18770)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20205 t18464)
(.stop 191 t20190 t18464))
(.left false 843750000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20209 t18773)
(.stop 159 t20209 t18772))
(.right true 85312500000000000000000000
(.stop 159 t20208 t18773)
(.stop 159 t20208 t18772))))
(.left true 568334960937500000000000000
(.right true 85312500000000000000000000
(.stop 159 t20242 t18771)
(.stop 159 t20242 t18770))
(.left false 843750000000000000000000000
(.stop 255 t20209 t18465)
(.stop 191 t20208 t18465)))))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20197 t18462)
(.right true 120312500000000000000000000
(.stop 191 t20198 t18767)
(.stop 191 t20198 t18766)))
(.left true 482905273437500000000000000
(.stop 191 t20197 t18463)
(.stop 319 t20198 t18463)))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20197 t18460)
(.stop 319 t20198 t18460))
(.left true 482905273437500000000000000
(.stop 191 t20197 t18461)
(.stop 319 t20198 t18461))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.right true 120312500000000000000000000
(.stop 191 t20241 t18767)
(.stop 255 t20241 t18766))
(.right true 120312500000000000000000000
(.stop 191 t20241 t18769)
(.stop 191 t20241 t18768)))
(.right false 600250000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20239 t18460)
(.stop 255 t20240 t18460))
(.left true 482905273437500000000000000
(.stop 159 t20239 t18461)
(.stop 255 t20240 t18461)))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 319 t20168 t18462)
(.stop 255 t20199 t18462))
(.left false 781250000000000000000000000
(.stop 319 t20171 t18462)
(.stop 255 t20202 t18462)))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 319 t20168 t18460)
(.stop 255 t20199 t18460))
(.left false 781250000000000000000000000
(.stop 319 t20171 t18460)
(.stop 255 t20202 t18460))))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20168 t18463)
(.stop 255 t20199 t18463))
(.left false 781250000000000000000000000
(.stop 255 t20171 t18463)
(.stop 255 t20202 t18463)))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 319 t20168 t18461)
(.stop 255 t20199 t18461))
(.left false 781250000000000000000000000
(.stop 319 t20171 t18461)
(.stop 255 t20202 t18461)))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.right true 120312500000000000000000000
(.stop 191 t20242 t18767)
(.stop 255 t20242 t18766))
(.left false 843750000000000000000000000
(.stop 255 t20209 t18462)
(.stop 191 t20208 t18462)))
(.left true 568334960937500000000000000
(.right true 120312500000000000000000000
(.stop 191 t20242 t18769)
(.stop 191 t20242 t18768))
(.left false 843750000000000000000000000
(.stop 255 t20209 t18463)
(.stop 191 t20208 t18463))))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 319 t20242 t18460)
(.left false 843750000000000000000000000
(.stop 255 t20209 t18460)
(.stop 255 t20208 t18460)))
(.left true 568334960937500000000000000
(.stop 319 t20242 t18461)
(.left false 843750000000000000000000000
(.stop 255 t20209 t18461)
(.stop 255 t20208 t18461))))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20214 t18775)
(.stop 127 t20214 t18774))
(.right true 32812500000000000000000000
(.stop 127 t20214 t18515)
(.stop 127 t20214 t18514)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t20216 t18775)
(.stop 127 t20216 t18774))
(.right true 32812500000000000000000000
(.stop 159 t20216 t18515)
(.stop 127 t20216 t18514))))
(.left false 781250000000000000000000000
(.stop 159 t20215 t18190)
(.right false 600250000000000000000000000
(.stop 127 t20219 t18512)
(.stop 127 t20219 t18513))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20214 t18464)
(.stop 191 t20216 t18464))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18464)
(.stop 159 t20219 t18464)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20214 t18465)
(.stop 191 t20216 t18465))
(.left false 781250000000000000000000000
(.stop 127 t20215 t18465)
(.stop 159 t20219 t18465)))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20245 t18190)
(.stop 95 t20246 t18190))
(.right false 600250000000000000000000000
(.stop 191 t20355 t18464)
(.stop 191 t20355 t18465))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t18775)
(.stop 127 t20225 t18775))
(.stop 127 t20223 t18775))
(.stop 159 t20247 t18774))
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t18515)
(.stop 127 t20225 t18515))
(.stop 127 t20223 t18515))
(.stop 127 t20247 t18514)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20226 t18775)
(.stop 127 t20226 t18774))
(.right true 32812500000000000000000000
(.stop 127 t20226 t18515)
(.stop 127 t20226 t18514))))
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20227 t18775)
(.right true 16953125000000000000000000
(.stop 127 t20228 t18777)
(.stop 127 t20228 t18776)))
(.stop 191 t20229 t18775))
(.stop 159 t20248 t18774))
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.stop 159 t20227 t18515)
(.right true 16953125000000000000000000
(.stop 127 t20228 t18779)
(.stop 127 t20228 t18778)))
(.left false 859375000000000000000000000
(.stop 127 t20230 t18515)
(.stop 127 t20231 t18515)))
(.stop 127 t20248 t18514)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20232 t18775)
(.stop 127 t20232 t18774))
(.right true 32812500000000000000000000
(.stop 127 t20232 t18515)
(.stop 127 t20232 t18514)))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.right true 85312500000000000000000000
(.stop 127 t20247 t18773)
(.stop 159 t20247 t18772))
(.stop 255 t20248 t18464))
(.left false 843750000000000000000000000
(.stop 159 t20226 t18464)
(.stop 159 t20232 t18464)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t20247 t18465)
(.stop 191 t20248 t18465))
(.left false 843750000000000000000000000
(.stop 159 t20226 t18465)
(.stop 159 t20232 t18465)))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20237 t18190)
(.stop 95 t20238 t18190))
(.left true 767670898437500000000000000
(.stop 191 t20235 t18190)
(.stop 95 t20236 t18190)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20354 t18464)
(.stop 95 t20250 t18464))
(.left true 767670898437500000000000000
(.stop 127 t20354 t18465)
(.stop 127 t20250 t18465))))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20214 t18462)
(.stop 255 t20216 t18462))
(.left false 781250000000000000000000000
(.stop 159 t20215 t18462)
(.stop 159 t20219 t18462)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20214 t18460)
(.stop 255 t20216 t18460))
(.left false 781250000000000000000000000
(.stop 191 t20215 t18460)
(.stop 191 t20219 t18460))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20214 t18463)
(.stop 255 t20216 t18463))
(.left false 781250000000000000000000000
(.stop 159 t20215 t18463)
(.stop 159 t20219 t18463)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20214 t18461)
(.stop 255 t20216 t18461))
(.left false 781250000000000000000000000
(.stop 191 t20215 t18461)
(.stop 191 t20219 t18461)))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20247 t18462)
(.stop 191 t20248 t18462))
(.left false 843750000000000000000000000
(.stop 191 t20226 t18462)
(.stop 159 t20232 t18462)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20247 t18460)
(.stop 191 t20248 t18460))
(.stop 319 t20361 t18460)))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t20247 t18463)
(.stop 191 t20248 t18463))
(.stop 319 t20361 t18463))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20247 t18461)
(.stop 191 t20248 t18461))
(.stop 319 t20361 t18461)))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t20245 t18383)
(.stop 127 t20246 t18383))
(.left true 767670898437500000000000000
(.stop 191 t20245 t18384)
(.stop 127 t20246 t18384)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t20354 t18462)
(.stop 191 t20354 t18460))
(.stop 127 t20250 t18383))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20354 t18463)
(.stop 127 t20250 t18463))
(.left true 767670898437500000000000000
(.stop 191 t20354 t18461)
(.stop 127 t20250 t18461)))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.right true 32812500000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20253 t18555)
(.stop 127 t20254 t18555))
(.stop 127 t20251 t18554))
(.right true 32812500000000000000000000
(.stop 127 t20252 t18555)
(.stop 127 t20252 t18554)))
(.right true 32812500000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20253 t18557)
(.stop 127 t20254 t18557))
(.stop 127 t20252 t18557))
(.left false 906250000000000000000000000
(.stop 127 t20251 t18556)
(.stop 127 t20252 t18556))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18555)
(.left false 890625000000000000000000000
(.stop 127 t20260 t18555)
(.stop 127 t20261 t18555)))
(.stop 159 t20259 t18554))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20262 t18788)
(.stop 127 t20262 t18787))
(.right true 16953125000000000000000000
(.stop 127 t20263 t18788)
(.stop 127 t20263 t18787)))
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20264 t18788)
(.stop 127 t20264 t18787))
(.right true 16953125000000000000000000
(.stop 127 t20265 t18788)
(.stop 127 t20265 t18787))))
(.left true 591175537109375000000000000
(.stop 159 t20287 t18554)
(.stop 159 t20288 t18554))))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20266 t18555)
(.stop 159 t20267 t18555))
(.stop 127 t20272 t18554))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20268 t18555)
(.stop 159 t20269 t18555))
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20270 t18788)
(.stop 127 t20270 t18787))
(.stop 159 t20271 t18555)))
(.stop 159 t20286 t18554))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18557)
(.left false 890625000000000000000000000
(.stop 127 t20260 t18557)
(.stop 127 t20261 t18557)))
(.stop 127 t20259 t18556))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20262 t18790)
(.stop 127 t20262 t18789))
(.right true 16953125000000000000000000
(.stop 127 t20263 t18790)
(.stop 127 t20263 t18789)))
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20264 t18790)
(.stop 127 t20264 t18789))
(.right true 16953125000000000000000000
(.stop 127 t20265 t18790)
(.stop 127 t20265 t18789))))
(.stop 159 t20285 t18556)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20266 t18557)
(.stop 159 t20267 t18557))
(.stop 127 t20272 t18556))
(.right true 32812500000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20268 t18557)
(.stop 159 t20269 t18557))
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20270 t18790)
(.stop 127 t20270 t18789))
(.stop 159 t20271 t18557)))
(.stop 159 t20286 t18556))))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t20274 t18555)
(.stop 127 t20274 t18554))
(.stop 159 t20275 t18456))
(.right true 32812500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t20274 t18557)
(.stop 127 t20275 t18557))
(.stop 127 t20290 t18556)))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 159 t20276 t18555)
(.stop 127 t20276 t18554))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20277 t18555)
(.stop 159 t20278 t18555))
(.stop 159 t20279 t18555))
(.stop 127 t20291 t18554)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t20281 t18555)
(.stop 127 t20281 t18554))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20282 t18555)
(.stop 127 t20283 t18555))
(.stop 127 t20284 t18554))))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 159 t20276 t18557)
(.stop 127 t20276 t18556))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20277 t18557)
(.stop 159 t20278 t18557))
(.stop 159 t20279 t18557))
(.stop 127 t20291 t18556)))
(.left true 568334960937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t20281 t18557)
(.stop 127 t20281 t18556))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20282 t18557)
(.stop 127 t20283 t18557))
(.stop 127 t20284 t18556)))))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20341 t18375)
(.stop 191 t20342 t18375))
(.right true 85312500000000000000000000
(.stop 159 t20346 t18786)
(.stop 159 t20346 t18785)))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20259 t18375)
(.right true 85312500000000000000000000
(.stop 159 t20285 t20116)
(.stop 159 t20285 t20115)))
(.left true 568334960937500000000000000
(.stop 159 t20272 t18375)
(.right true 85312500000000000000000000
(.stop 159 t20286 t20116)
(.stop 159 t20286 t20115))))
(.left true 568334960937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t20259 t18376)
(.stop 159 t20272 t18376))
(.left false 906250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20285 t18786)
(.stop 159 t20285 t18785))
(.stop 191 t20286 t18376)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 191 t20290 t18375)
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20276 t18375)
(.stop 159 t20291 t18375))
(.left true 568334960937500000000000000
(.stop 159 t20281 t18375)
(.stop 159 t20284 t18375))))
(.left true 524433593750000000000000000
(.stop 159 t20290 t18376)
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20276 t18376)
(.stop 159 t20291 t18376))
(.stop 191 t20292 t18376))))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 319 t20346 t18455)
(.stop 255 t20346 t18454))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t20259 t18455)
(.stop 159 t20272 t18455))
(.left false 906250000000000000000000000
(.stop 255 t20285 t18455)
(.stop 191 t20286 t18455)))
(.left true 568334960937500000000000000
(.stop 255 t20347 t18454)
(.left false 906250000000000000000000000
(.stop 191 t20285 t18454)
(.stop 191 t20286 t18454)))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 191 t20290 t18455)
(.stop 159 t20290 t18454))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t20362 t18455)
(.stop 255 t20363 t18455))
(.left true 568334960937500000000000000
(.stop 159 t20362 t18454)
(.stop 191 t20363 t18454)))))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t20346 t18453)
(.stop 255 t20346 t18452))
(.right true 131250000000000000000000000
(.stop 159 t20290 t18453)
(.stop 159 t20290 t18452)))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20347 t18453)
(.left false 906250000000000000000000000
(.stop 191 t20285 t18453)
(.stop 191 t20286 t18453)))
(.left true 568334960937500000000000000
(.stop 255 t20347 t18452)
(.stop 319 t20348 t18452)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20362 t18453)
(.stop 191 t20363 t18453))
(.stop 319 t20349 t18452))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20293 t18788)
(.stop 127 t20293 t18787))
(.right true 16953125000000000000000000
(.stop 127 t20294 t18788)
(.stop 127 t20294 t18787)))
(.left false 890625000000000000000000000
(.stop 127 t20295 t18555)
(.stop 127 t20296 t18555)))
(.left true 638636474609375000000000000
(.stop 159 t20307 t18554)
(.stop 127 t20308 t18554)))
(.right true 32812500000000000000000000
(.stop 159 t20297 t18555)
(.stop 127 t20297 t18554)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20300 t18788)
(.stop 127 t20300 t18787))
(.stop 159 t20301 t18555))
(.left false 921875000000000000000000000
(.stop 127 t20302 t18555)
(.stop 127 t20303 t18555)))
(.stop 159 t20312 t18554))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20313 t18555)
(.stop 127 t20314 t18555))
(.stop 127 t20304 t18554))))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20293 t18790)
(.stop 127 t20293 t18789))
(.right true 16953125000000000000000000
(.stop 127 t20294 t18790)
(.stop 127 t20294 t18789)))
(.left false 890625000000000000000000000
(.stop 127 t20295 t18557)
(.stop 127 t20296 t18557)))
(.stop 159 t20311 t18556))
(.right true 32812500000000000000000000
(.stop 159 t20297 t18557)
(.stop 127 t20297 t18556)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20300 t18790)
(.stop 127 t20300 t18789))
(.stop 159 t20301 t18557))
(.left false 921875000000000000000000000
(.stop 127 t20302 t18557)
(.stop 127 t20303 t18557)))
(.stop 159 t20312 t18556))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20313 t18557)
(.stop 127 t20314 t18557))
(.stop 127 t20304 t18556)))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 85312500000000000000000000
(.stop 159 t20311 t20116)
(.stop 159 t20311 t20115))
(.stop 159 t20297 t18375))
(.left true 663256835937500000000000000
(.stop 255 t20312 t18375)
(.stop 159 t20304 t18375)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20311 t18376)
(.stop 159 t20297 t18376))
(.left true 663256835937500000000000000
(.stop 159 t20312 t18376)
(.stop 159 t20304 t18376)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t20315 t18456)
(.stop 127 t20315 t18457))
(.stop 95 t20316 t18372))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20317 t18456)
(.stop 95 t20318 t18456))
(.left true 767670898437500000000000000
(.stop 127 t20317 t18457)
(.stop 95 t20318 t18457))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t20350 t18375)
(.stop 159 t20351 t18375))
(.left false 906250000000000000000000000
(.stop 159 t20350 t18376)
(.stop 159 t20351 t18376)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t20319 t18555)
(.stop 127 t20320 t18555))
(.stop 159 t20321 t18555))
(.stop 127 t20332 t18554))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t20325 t18555)
(.stop 127 t20326 t18555))
(.stop 127 t20324 t18554)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20327 t18555)
(.stop 127 t20328 t18555))
(.stop 127 t20333 t18554))
(.right true 32812500000000000000000000
(.stop 159 t20329 t18555)
(.stop 127 t20329 t18554))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20319 t18557)
(.stop 127 t20320 t18557))
(.stop 159 t20321 t18557))
(.stop 127 t20332 t18556))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t20325 t18557)
(.stop 127 t20326 t18557))
(.stop 127 t20324 t18556)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20327 t18557)
(.stop 127 t20328 t18557))
(.stop 127 t20333 t18556))
(.right true 32812500000000000000000000
(.stop 159 t20329 t18557)
(.stop 127 t20329 t18556)))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t20332 t18375)
(.stop 159 t20324 t18375))
(.left true 663256835937500000000000000
(.stop 159 t20333 t18375)
(.stop 159 t20329 t18375)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t20332 t18376)
(.stop 159 t20324 t18376))
(.stop 191 t20334 t18376))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20336 t18456)
(.stop 95 t20337 t18456))
(.left true 767670898437500000000000000
(.stop 127 t20336 t18457)
(.stop 95 t20337 t18457)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20338 t18456)
(.stop 95 t20339 t18456))
(.left true 767670898437500000000000000
(.stop 127 t20338 t18457)
(.stop 95 t20339 t18457))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t20353 t18375)
(.stop 159 t20340 t18375))
(.left false 968750000000000000000000000
(.stop 159 t20353 t18376)
(.stop 159 t20340 t18376))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t20311 t18455)
(.stop 191 t20312 t18455))
(.left false 906250000000000000000000000
(.stop 191 t20297 t18455)
(.stop 159 t20304 t18455)))
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t20311 t18454)
(.stop 191 t20312 t18454))
(.left false 906250000000000000000000000
(.stop 159 t20297 t18454)
(.stop 159 t20304 t18454))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t20311 t18453)
(.stop 159 t20312 t18453))
(.left false 906250000000000000000000000
(.stop 159 t20297 t18453)
(.stop 159 t20304 t18453)))
(.left true 663256835937500000000000000
(.stop 319 t20364 t18452)
(.stop 255 t20365 t18452))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t20315 t18185)
(.stop 159 t20317 t18185))
(.stop 127 t20366 t18185))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.stop 191 t20367 t18453)
(.stop 191 t20367 t18452))
(.stop 159 t20366 t18187))))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t20352 t18455)
(.stop 159 t20334 t18455))
(.left true 663256835937500000000000000
(.stop 255 t20368 t18454)
(.stop 191 t20369 t18454)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20336 t18185)
(.stop 127 t20337 t18185))
(.left true 767670898437500000000000000
(.stop 159 t20338 t18185)
(.stop 127 t20339 t18185))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20368 t18453)
(.stop 191 t20369 t18453))
(.stop 319 t20370 t18452))
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t20353 t18453)
(.stop 159 t20340 t18453))
(.stop 255 t20371 t18452)))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 32812500000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20253 t18467)
(.stop 159 t20254 t18467))
(.left true 482905273437500000000000000
(.stop 127 t20255 t18467)
(.stop 127 t20256 t18467)))
(.right false 600250000000000000000000000
(.stop 159 t20346 t18774)
(.stop 159 t20346 t18514)))
(.right true 32812500000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t18775)
(.left false 890625000000000000000000000
(.stop 159 t20260 t18775)
(.stop 127 t20261 t18775)))
(.left true 546087646484375000000000000
(.stop 127 t20257 t18515)
(.right true 16953125000000000000000000
(.stop 127 t20258 t18779)
(.stop 127 t20258 t18778))))
(.right false 600250000000000000000000000
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20262 t18777)
(.stop 127 t20262 t18776))
(.right true 16953125000000000000000000
(.stop 127 t20263 t18777)
(.stop 127 t20263 t18776)))
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20264 t18777)
(.stop 127 t20264 t18776))
(.right true 16953125000000000000000000
(.stop 127 t20265 t18777)
(.stop 127 t20265 t18776))))
(.left true 591175537109375000000000000
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20262 t18779)
(.stop 127 t20262 t18778))
(.right true 16953125000000000000000000
(.stop 127 t20263 t18779)
(.stop 127 t20263 t18778)))
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20264 t18779)
(.stop 127 t20264 t18778))
(.right true 16953125000000000000000000
(.stop 127 t20265 t18779)
(.stop 127 t20265 t18778))))))
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20266 t18775)
(.stop 159 t20267 t18775))
(.left true 546087646484375000000000000
(.stop 127 t20266 t18515)
(.stop 159 t20267 t18515)))
(.right false 600250000000000000000000000
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20268 t18775)
(.stop 159 t20269 t18775))
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20270 t18777)
(.stop 127 t20270 t18776))
(.stop 159 t20271 t18775)))
(.left true 591175537109375000000000000
(.left false 921875000000000000000000000
(.stop 159 t20268 t18515)
(.stop 159 t20269 t18515))
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20270 t18779)
(.stop 127 t20270 t18778))
(.stop 159 t20271 t18515))))))
(.left false 906250000000000000000000000
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20259 t18774)
(.stop 159 t20285 t18774))
(.left true 568334960937500000000000000
(.stop 127 t20259 t18514)
(.stop 127 t20285 t18514)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20272 t18774)
(.stop 127 t20286 t18774))
(.left true 568334960937500000000000000
(.stop 127 t20272 t18514)
(.stop 127 t20286 t18514))))))
(.left true 524433593750000000000000000
(.right true 32812500000000000000000000
(.left false 968750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20344 t18467)
(.stop 127 t20345 t18467))
(.stop 127 t20275 t18467))
(.stop 191 t20290 t18466))
(.right true 32812500000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.stop 159 t20276 t18775)
(.stop 159 t20276 t18515))
(.right false 600250000000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t20372 t18775)
(.left false 953125000000000000000000000
(.stop 159 t20278 t18775)
(.stop 127 t20373 t18775)))
(.left true 591175537109375000000000000
(.stop 159 t20372 t18515)
(.left false 953125000000000000000000000
(.stop 159 t20278 t18515)
(.stop 127 t20373 t18515)))))
(.left true 568334960937500000000000000
(.right false 600250000000000000000000000
(.stop 127 t20281 t18775)
(.stop 127 t20281 t18515))
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t20282 t18775)
(.stop 127 t20283 t18775))
(.left false 984375000000000000000000000
(.stop 159 t20282 t18515)
(.stop 127 t20283 t18515)))))
(.left false 968750000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t20343 t18774)
(.stop 159 t20343 t18514))
(.right false 600250000000000000000000000
(.stop 159 t20292 t18774)
(.stop 127 t20292 t18514))))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 85312500000000000000000000
(.stop 159 t20346 t18773)
(.stop 159 t20346 t18772))
(.stop 255 t20346 t18465))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.right true 85312500000000000000000000
(.stop 159 t20347 t18773)
(.stop 159 t20347 t18772))
(.left false 906250000000000000000000000
(.stop 191 t20285 t18464)
(.stop 159 t20286 t18464)))
(.left true 568334960937500000000000000
(.right true 85312500000000000000000000
(.stop 159 t20347 t18771)
(.stop 159 t20347 t18770))
(.left false 906250000000000000000000000
(.stop 191 t20285 t18465)
(.stop 159 t20286 t18465)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t20290 t18464)
(.stop 159 t20290 t18465))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t20343 t18464)
(.stop 159 t20292 t18464))
(.right true 85312500000000000000000000
(.stop 159 t20349 t18771)
(.stop 159 t20349 t18770))))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t20346 t18462)
(.stop 191 t20346 t18463))
(.right false 600250000000000000000000000
(.stop 159 t20290 t18462)
(.stop 159 t20290 t18463)))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t20346 t18460)
(.stop 255 t20346 t18461))
(.right false 600250000000000000000000000
(.stop 159 t20290 t18460)
(.stop 159 t20290 t18461))))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20347 t18462)
(.stop 319 t20348 t18462))
(.left true 568334960937500000000000000
(.stop 191 t20347 t18463)
(.stop 255 t20348 t18463)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20347 t18460)
(.stop 255 t20348 t18460))
(.left true 568334960937500000000000000
(.stop 255 t20347 t18461)
(.stop 255 t20348 t18461))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 319 t20349 t18462)
(.stop 255 t20349 t18463))
(.right false 600250000000000000000000000
(.stop 255 t20349 t18460)
(.stop 255 t20349 t18461))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20293 t18777)
(.stop 127 t20293 t18776))
(.right true 16953125000000000000000000
(.stop 127 t20294 t18777)
(.stop 127 t20294 t18776)))
(.left false 890625000000000000000000000
(.stop 127 t20295 t18775)
(.stop 127 t20296 t18775)))
(.stop 159 t20311 t18774))
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20293 t18779)
(.stop 127 t20293 t18778))
(.right true 16953125000000000000000000
(.stop 127 t20294 t18779)
(.stop 127 t20294 t18778)))
(.left false 890625000000000000000000000
(.stop 127 t20295 t18515)
(.stop 159 t20296 t18515)))
(.stop 127 t20311 t18514)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20298 t18775)
(.stop 127 t20299 t18775))
(.stop 127 t20297 t18774))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20298 t18515)
(.stop 127 t20299 t18515))
(.stop 127 t20297 t18514))))
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20300 t18777)
(.stop 127 t20300 t18776))
(.stop 159 t20301 t18775))
(.left false 921875000000000000000000000
(.stop 159 t20302 t18775)
(.stop 127 t20303 t18775)))
(.stop 127 t20312 t18774))
(.right true 32812500000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.right true 16953125000000000000000000
(.stop 127 t20300 t18779)
(.stop 127 t20300 t18778))
(.stop 159 t20301 t18515))
(.left false 921875000000000000000000000
(.stop 159 t20302 t18515)
(.stop 159 t20303 t18515)))
(.stop 127 t20312 t18514)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20313 t18775)
(.stop 127 t20314 t18775))
(.stop 127 t20304 t18774))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20313 t18515)
(.stop 127 t20314 t18515))
(.stop 127 t20304 t18514)))))
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t20311 t18464)
(.stop 159 t20297 t18464))
(.left true 663256835937500000000000000
(.stop 159 t20312 t18464)
(.stop 159 t20304 t18464)))
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t20311 t18465)
(.stop 159 t20312 t18465))
(.left false 906250000000000000000000000
(.stop 159 t20297 t18465)
(.stop 159 t20304 t18465)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t20315 t18512)
(.stop 127 t20315 t18513))
(.stop 95 t20316 t18190))
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t20317 t18512)
(.stop 127 t20317 t18513))
(.stop 127 t20318 t18190)))
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t20350 t18464)
(.stop 159 t20351 t18464))
(.left false 906250000000000000000000000
(.stop 159 t20350 t18465)
(.stop 159 t20351 t18465)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20319 t18775)
(.stop 127 t20320 t18775))
(.stop 159 t20321 t18775))
(.stop 127 t20332 t18774))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20319 t18515)
(.stop 127 t20320 t18515))
(.stop 159 t20321 t18515))
(.stop 127 t20332 t18514)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t20325 t18775)
(.stop 127 t20326 t18775))
(.stop 127 t20324 t18774))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t20325 t18515)
(.stop 127 t20326 t18515))
(.stop 127 t20324 t18514))))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20327 t18775)
(.stop 127 t20328 t18775))
(.left false 984375000000000000000000000
(.stop 127 t20327 t18515)
(.stop 127 t20328 t18515)))
(.stop 159 t20333 t18466))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 159 t20329 t18775)
(.stop 127 t20329 t18774))
(.right true 32812500000000000000000000
(.stop 159 t20329 t18515)
(.stop 127 t20329 t18514)))))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t20352 t18464)
(.stop 159 t20334 t18464))
(.left false 968750000000000000000000000
(.stop 191 t20352 t18465)
(.stop 159 t20334 t18465))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t20336 t18512)
(.stop 127 t20336 t18513))
(.stop 127 t20337 t18190))
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t20338 t18512)
(.stop 159 t20338 t18513))
(.stop 127 t20339 t18190)))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t20353 t18464)
(.stop 159 t20340 t18464))
(.left false 968750000000000000000000000
(.stop 159 t20353 t18465)
(.stop 127 t20340 t18465))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20364 t18462)
(.stop 255 t20365 t18462))
(.left true 663256835937500000000000000
(.stop 255 t20364 t18463)
(.stop 255 t20365 t18463)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20364 t18460)
(.stop 255 t20365 t18460))
(.left true 663256835937500000000000000
(.stop 255 t20364 t18461)
(.stop 255 t20365 t18461))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20367 t18462)
(.stop 127 t20366 t18462))
(.left true 767670898437500000000000000
(.stop 191 t20367 t18460)
(.stop 127 t20366 t18460)))
(.right true 131250000000000000000000000
(.stop 359 t20374 t18463)
(.stop 319 t20374 t18461))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 319 t20370 t18462)
(.stop 255 t20370 t18463))
(.right false 600250000000000000000000000
(.stop 255 t20370 t18460)
(.stop 255 t20370 t18461)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t20371 t18462)
(.stop 255 t20371 t18463))
(.right false 600250000000000000000000000
(.stop 255 t20371 t18460)
(.stop 255 t20371 t18461))))))))))
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20375 t18156)
(.stop 47 t20376 t18156))
(.left true 942089843750000000000000000
(.stop 95 t20377 t18156)
(.stop 63 t20378 t18156)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t20375 t18162)
(.stop 95 t20375 t18163))
(.stop 63 t20376 t18158))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t20377 t18162)
(.stop 159 t20377 t18163))
(.stop 63 t20378 t18158))))
(.left false 812500000000000000000000000
(.stop 47 t20379 t18340)
(.stop 63 t20380 t18340)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t20375 t18169)
(.stop 127 t20375 t18167))
(.stop 63 t20376 t18164))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20377 t18372)
(.stop 127 t20377 t18371))
(.right false 428750000000000000000000000
(.stop 95 t20377 t18185)
(.stop 95 t20377 t18187)))
(.stop 95 t20378 t18164)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t20375 t18173)
(.stop 127 t20375 t18172))
(.stop 63 t20376 t18165))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20377 t18190)
(.stop 95 t20377 t18189))
(.stop 127 t20377 t18172))
(.stop 95 t20378 t18165))))
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t20379 t18164)
(.stop 47 t20380 t18164))
(.left false 812500000000000000000000000
(.stop 47 t20379 t18165)
(.stop 63 t20380 t18165)))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20381 t18181)
(.stop 95 t20381 t18182))
(.stop 63 t20382 t18156))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20383 t18181)
(.stop 127 t20383 t18182))
(.stop 63 t20384 t18156)))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t20381 t18362)
(.stop 95 t20381 t18361))
(.stop 63 t20382 t18162))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20381 t18179)
(.stop 95 t20381 t18178))
(.stop 63 t20382 t18163)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t20383 t18362)
(.stop 95 t20383 t18361))
(.stop 63 t20384 t18162))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t20383 t18179)
(.stop 127 t20383 t18178))
(.stop 95 t20384 t18163)))))
(.left false 937500000000000000000000000
(.stop 95 t20385 t18340)
(.right false 171500000000000000000000000
(.stop 63 t20386 t18156)
(.stop 63 t20386 t18158))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20381 t18372)
(.stop 127 t20381 t18371))
(.right false 428750000000000000000000000
(.stop 95 t20381 t18185)
(.stop 127 t20381 t18187)))
(.stop 95 t20382 t18164))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20383 t18372)
(.stop 159 t20383 t18371))
(.stop 95 t20384 t18169))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t20383 t18185)
(.stop 127 t20383 t18187))
(.stop 95 t20384 t18167))))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20381 t18190)
(.stop 127 t20381 t18189))
(.stop 95 t20382 t18173))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t20381 t18383)
(.stop 127 t20381 t18384))
(.stop 95 t20382 t18172)))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20383 t18190)
(.stop 127 t20383 t18189))
(.stop 95 t20384 t18173))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t20383 t18383)
(.stop 127 t20383 t18384))
(.stop 95 t20384 t18172)))))
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t20385 t18164)
(.stop 95 t20386 t18164))
(.left false 937500000000000000000000000
(.stop 63 t20385 t18165)
(.stop 95 t20386 t18165)))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t20387 t18340)
(.stop 47 t20387 t18348))
(.right false 343000000000000000000000000
(.stop 47 t20388 t18340)
(.left true 1677734375000000000000000000
(.stop 31 t20389 t18348)
(.stop 23 t20390 t18348))))
(.left false 625000000000000000000000000
(.stop 23 t20391 t18412)
(.stop 23 t20392 t18412)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t20393 t18412)
(.stop 15 t20394 t18412))
(.left false 625000000000000000000000000
(.stop 15 t20395 t18412)
(.stop 15 t20396 t18412))))
(.left true 2873750000000000000000000000
(.left false 875000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t20397 t18340)
(.stop 23 t20398 t18340))
(.left true 1677734375000000000000000000
(.stop 47 t20397 t18348)
(.stop 23 t20398 t18348)))
(.stop 31 t20399 t18412))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t20400 t18340)
(.stop 31 t20401 t18340))
(.left true 1677734375000000000000000000
(.stop 63 t20400 t18348)
(.stop 31 t20401 t18348)))
(.left true 2437109375000000000000000000
(.stop 23 t20402 t18412)
(.stop 23 t20403 t18412))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t20404 t18412)
(.stop 15 t20405 t18412))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t20406 t18412)
(.stop 15 t20407 t18412))
(.left true 4411484375000000000000000000
(.stop 11 t20408 t18412)
(.stop 11 t20409 t18412))))))))

theorem tree01_ok : Route.test 92 359 62518463294930 tree01 x0 y1 = true := by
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
(.right false 85750000000000000000000000
(.stop 63 t19867 t18193)
(.stop 95 t19867 t18194))
(.left true 310859375000000000000000000
(.stop 95 t19869 t18834)
(.stop 63 t19870 t18834)))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19871 t18193)
(.left false 187500000000000000000000000
(.stop 95 t19880 t18194)
(.stop 95 t19881 t18194)))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19872 t18193)
(.left false 187500000000000000000000000
(.stop 63 t19882 t18194)
(.stop 95 t19883 t18194)))
(.stop 95 t19873 t18834))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t20410 t18837)
(.stop 127 t20411 t18837))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20410 t18204)
(.stop 95 t20410 t18206))
(.right true 163750000000000000000000000
(.stop 95 t20411 t18204)
(.right false 300125000000000000000000000
(.stop 95 t20411 t18208)
(.stop 95 t20411 t18209)))))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19869 t18837)
(.left false 62500000000000000000000000
(.stop 95 t19876 t18840)
(.stop 95 t19877 t18840)))
(.right false 257250000000000000000000000
(.stop 63 t19870 t18837)
(.stop 95 t19870 t18840))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19880 t18198)
(.stop 127 t19880 t18199))
(.right true 163750000000000000000000000
(.stop 95 t19881 t18198)
(.right false 214375000000000000000000000
(.stop 95 t19881 t18201)
(.stop 127 t19881 t18202))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19880 t18204)
(.right false 300125000000000000000000000
(.stop 127 t19880 t18208)
(.stop 159 t19880 t18209)))
(.right true 163750000000000000000000000
(.stop 95 t19881 t18204)
(.right false 300125000000000000000000000
(.stop 159 t19881 t18208)
(.left true 158984375000000000000000000
(.stop 127 t20412 t18209)
(.stop 159 t20413 t18209))))))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t19882 t18837)
(.right true 163750000000000000000000000
(.stop 95 t19883 t18198)
(.stop 95 t19883 t18199)))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19882 t18204)
(.stop 159 t19882 t18206))
(.right true 163750000000000000000000000
(.stop 95 t19883 t18204)
(.left true 258652343750000000000000000
(.stop 159 t20414 t18206)
(.stop 95 t20415 t18206)))))
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t19874 t18837)
(.stop 95 t19875 t18837))
(.left false 187500000000000000000000000
(.stop 95 t19874 t18840)
(.stop 127 t19875 t18840)))))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20410 t18241)
(.left true 158984375000000000000000000
(.stop 127 t20416 t18242)
(.stop 127 t20417 t18242)))
(.right true 163750000000000000000000000
(.stop 95 t20411 t18241)
(.left true 158984375000000000000000000
(.stop 127 t20418 t18242)
(.right false 385875000000000000000000000
(.stop 95 t20419 t18248)
(.stop 127 t20419 t18249)))))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20410 t18244)
(.left true 158984375000000000000000000
(.stop 127 t20416 t18245)
(.stop 127 t20417 t18245)))
(.right true 163750000000000000000000000
(.stop 95 t20411 t18244)
(.left true 158984375000000000000000000
(.stop 159 t20418 t18245)
(.right true 193437500000000000000000000
(.stop 95 t20419 t18250)
(.right false 471625000000000000000000000
(.stop 127 t20419 t18320)
(.stop 127 t20419 t18321)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t19876 t18240)
(.left true 258652343750000000000000000
(.stop 127 t20420 t18240)
(.stop 95 t20421 t18240)))
(.left false 62500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t20422 t18243)
(.stop 95 t20423 t18243))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20420 t18244)
(.stop 127 t20420 t18245))
(.stop 127 t20421 t18243))))
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t19878 t18240)
(.stop 95 t19879 t18240))
(.left false 62500000000000000000000000
(.stop 95 t19878 t18243)
(.left true 372558593750000000000000000
(.stop 95 t20424 t18243)
(.stop 63 t20425 t18243))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19880 t18241)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 127 t20426 t18248)
(.stop 127 t20426 t18249))
(.right false 385875000000000000000000000
(.stop 127 t20427 t18248)
(.left false 156250000000000000000000000
(.stop 127 t20428 t18249)
(.stop 127 t20429 t18249)))))
(.right true 163750000000000000000000000
(.stop 95 t19881 t18241)
(.left true 158984375000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20412 t18248)
(.stop 159 t20412 t18249))
(.right false 385875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20413 t18854)
(.stop 127 t20413 t18253))
(.right true 193437500000000000000000000
(.stop 95 t20413 t18855)
(.stop 191 t20413 t18254))))))
(.left false 187500000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20426 t18244)
(.right true 193437500000000000000000000
(.stop 95 t20426 t18250)
(.stop 127 t20426 t18251)))
(.right true 163750000000000000000000000
(.stop 95 t20427 t18244)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20428 t18250)
(.stop 159 t20428 t18251))
(.right true 193437500000000000000000000
(.stop 95 t20429 t18250)
(.right false 471625000000000000000000000
(.stop 127 t20429 t18320)
(.stop 127 t20429 t18321))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20412 t18244)
(.right true 193437500000000000000000000
(.stop 95 t20412 t18250)
(.stop 159 t20412 t18251)))
(.right true 163750000000000000000000000
(.stop 95 t20413 t18244)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20430 t18250)
(.right false 471625000000000000000000000
(.stop 127 t20430 t18320)
(.stop 159 t20430 t18321)))
(.right true 193437500000000000000000000
(.stop 95 t20431 t18250)
(.right false 471625000000000000000000000
(.stop 159 t20431 t18320)
(.stop 159 t20431 t18321))))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20432 t18241)
(.right false 385875000000000000000000000
(.stop 95 t20432 t18248)
(.stop 127 t20432 t18249)))
(.right true 163750000000000000000000000
(.stop 63 t20433 t18241)
(.stop 95 t20433 t18242)))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20414 t18241)
(.right false 385875000000000000000000000
(.stop 127 t20414 t18248)
(.stop 159 t20414 t18249)))
(.right true 163750000000000000000000000
(.stop 95 t20415 t18241)
(.right false 385875000000000000000000000
(.stop 95 t20415 t18248)
(.stop 127 t20415 t18249)))))
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20432 t18244)
(.left false 156250000000000000000000000
(.stop 127 t20434 t18245)
(.stop 159 t20435 t18245)))
(.right true 163750000000000000000000000
(.stop 95 t20433 t18244)
(.left false 156250000000000000000000000
(.stop 95 t20436 t18245)
(.stop 127 t20437 t18245))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20414 t18244)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20438 t18250)
(.stop 127 t20438 t18251))
(.right true 193437500000000000000000000
(.stop 95 t20439 t18250)
(.stop 159 t20439 t18251))))
(.right true 163750000000000000000000000
(.stop 95 t20415 t18244)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20440 t18250)
(.stop 127 t20440 t18251))
(.right true 193437500000000000000000000
(.stop 95 t20441 t18250)
(.stop 127 t20441 t18251)))))))
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19886 t18240)
(.stop 63 t19887 t18240))
(.left true 372558593750000000000000000
(.stop 127 t19886 t18243)
(.stop 95 t19887 t18243)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19888 t18240)
(.stop 95 t19889 t18240))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19888 t18244)
(.left false 218750000000000000000000000
(.stop 95 t20442 t18245)
(.stop 127 t20443 t18245)))
(.stop 95 t19889 t18243)))))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20410 t18264)
(.left true 158984375000000000000000000
(.stop 127 t20416 t18265)
(.right true 193437500000000000000000000
(.stop 95 t20417 t18323)
(.stop 127 t20417 t18324))))
(.left true 158984375000000000000000000
(.stop 127 t20416 t18263)
(.right true 163750000000000000000000000
(.stop 95 t20417 t18268)
(.left true 182714843750000000000000000
(.stop 127 t20444 t18269)
(.stop 127 t20445 t18269)))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20418 t18264)
(.stop 127 t20418 t18265))
(.right true 163750000000000000000000000
(.stop 95 t20419 t18264)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20446 t18323)
(.stop 127 t20446 t18324))
(.right true 193437500000000000000000000
(.stop 95 t20447 t18323)
(.stop 127 t20447 t18324)))))
(.left true 158984375000000000000000000
(.stop 159 t20418 t18263)
(.right true 163750000000000000000000000
(.stop 95 t20419 t18268)
(.left false 93750000000000000000000000
(.left true 182714843750000000000000000
(.stop 127 t20448 t18269)
(.stop 127 t20449 t18269))
(.left true 182714843750000000000000000
(.stop 127 t20450 t18269)
(.stop 127 t20451 t18269)))))))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20422 t18264)
(.stop 95 t20422 t18265))
(.stop 95 t20423 t18262))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20422 t18268)
(.stop 127 t20422 t18269))
(.right true 163750000000000000000000000
(.stop 63 t20423 t18268)
(.stop 95 t20423 t18269))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20420 t18264)
(.left false 93750000000000000000000000
(.stop 95 t20452 t18265)
(.stop 127 t20453 t18265)))
(.right true 163750000000000000000000000
(.stop 63 t20421 t18264)
(.left false 93750000000000000000000000
(.stop 95 t20454 t18265)
(.stop 95 t20455 t18265))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20420 t18268)
(.left false 93750000000000000000000000
(.stop 127 t20452 t18269)
(.stop 127 t20453 t18269)))
(.right true 163750000000000000000000000
(.stop 95 t20421 t18268)
(.left false 93750000000000000000000000
(.stop 95 t20454 t18269)
(.stop 127 t20455 t18269))))))
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19878 t18262)
(.left true 372558593750000000000000000
(.stop 95 t20456 t18263)
(.stop 63 t20457 t18263)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20424 t18262)
(.stop 63 t20425 t18262))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t20424 t18268)
(.stop 95 t20424 t18269))
(.stop 95 t20425 t18263))))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20426 t18264)
(.left false 156250000000000000000000000
(.stop 127 t20458 t18265)
(.stop 159 t20459 t18265)))
(.right true 163750000000000000000000000
(.stop 95 t20427 t18264)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20428 t18323)
(.stop 159 t20428 t18324))
(.left true 182714843750000000000000000
(.stop 159 t20460 t18265)
(.stop 191 t20461 t18265)))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20426 t18268)
(.stop 159 t20426 t18269))
(.left false 156250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20428 t18268)
(.left true 182714843750000000000000000
(.stop 127 t20462 t18269)
(.stop 159 t20463 t18269)))
(.right true 163750000000000000000000000
(.stop 95 t20429 t18268)
(.left true 182714843750000000000000000
(.stop 127 t20460 t18269)
(.stop 159 t20461 t18269))))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20412 t18264)
(.right true 193437500000000000000000000
(.stop 95 t20412 t18323)
(.stop 159 t20412 t18324)))
(.right true 163750000000000000000000000
(.stop 95 t20413 t18264)
(.left false 218750000000000000000000000
(.left true 182714843750000000000000000
(.stop 159 t20464 t18265)
(.right true 193437500000000000000000000
(.stop 95 t20465 t18323)
(.stop 159 t20465 t18324)))
(.left true 182714843750000000000000000
(.stop 191 t20466 t18265)
(.right true 193437500000000000000000000
(.stop 95 t20467 t18323)
(.stop 159 t20467 t18324))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20412 t18268)
(.stop 191 t20412 t18269))
(.right true 163750000000000000000000000
(.stop 95 t20413 t18268)
(.left false 218750000000000000000000000
(.left true 182714843750000000000000000
(.stop 159 t20464 t18269)
(.stop 191 t20465 t18269))
(.left true 182714843750000000000000000
(.stop 159 t20466 t18269)
(.stop 255 t20467 t18269)))))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20432 t18264)
(.left false 156250000000000000000000000
(.stop 159 t20434 t18265)
(.right true 193437500000000000000000000
(.stop 95 t20435 t18323)
(.stop 127 t20435 t18324))))
(.right true 163750000000000000000000000
(.stop 95 t20433 t18264)
(.left false 156250000000000000000000000
(.stop 127 t20436 t18265)
(.right true 193437500000000000000000000
(.stop 95 t20437 t18323)
(.stop 127 t20437 t18324)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20432 t18268)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20434 t18908)
(.stop 127 t20434 t18909))
(.right true 193437500000000000000000000
(.stop 95 t20435 t18908)
(.stop 127 t20435 t18909))))
(.right true 163750000000000000000000000
(.stop 95 t20433 t18268)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20436 t18908)
(.stop 127 t20436 t18909))
(.right true 193437500000000000000000000
(.stop 95 t20437 t18908)
(.stop 127 t20437 t18909))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20414 t18264)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20438 t18323)
(.stop 159 t20438 t18324))
(.right true 193437500000000000000000000
(.stop 95 t20439 t18323)
(.stop 191 t20439 t18324))))
(.right true 163750000000000000000000000
(.stop 95 t20415 t18264)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20440 t18323)
(.stop 127 t20440 t18324))
(.right true 193437500000000000000000000
(.stop 95 t20441 t18323)
(.stop 159 t20441 t18324)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20414 t18268)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20438 t18908)
(.stop 159 t20438 t18909))
(.right true 193437500000000000000000000
(.stop 95 t20439 t18908)
(.stop 191 t20439 t18909))))
(.right true 163750000000000000000000000
(.stop 95 t20415 t18268)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20440 t18908)
(.stop 159 t20440 t18909))
(.right true 193437500000000000000000000
(.stop 95 t20441 t18908)
(.right false 643125000000000000000000000
(.stop 127 t20441 t20468)
(.stop 159 t20441 t20469))))))))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19886 t18264)
(.left false 156250000000000000000000000
(.stop 95 t20470 t18265)
(.stop 95 t20471 t18265)))
(.stop 95 t19887 t18262))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19886 t18268)
(.left false 156250000000000000000000000
(.stop 95 t20470 t18269)
(.right true 193437500000000000000000000
(.stop 95 t20471 t18908)
(.stop 127 t20471 t18909))))
(.stop 95 t19887 t18263)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19888 t18264)
(.left false 218750000000000000000000000
(.stop 127 t20442 t18265)
(.right true 193437500000000000000000000
(.stop 95 t20443 t18323)
(.stop 127 t20443 t18324))))
(.stop 127 t19889 t18262))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19888 t18268)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20442 t18908)
(.stop 127 t20442 t18909))
(.right true 193437500000000000000000000
(.stop 95 t20443 t18908)
(.right false 643125000000000000000000000
(.stop 127 t20443 t20468)
(.stop 127 t20443 t20469)))))
(.left false 218750000000000000000000000
(.stop 95 t20472 t18263)
(.stop 127 t20473 t18263))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t20474 t18834)
(.left true 614609375000000000000000000
(.stop 63 t19890 t18873)
(.stop 47 t19891 t18873)))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t19892 t18834)
(.left false 187500000000000000000000000
(.stop 63 t19893 t18873)
(.stop 95 t19894 t18873)))
(.right false 171500000000000000000000000
(.stop 47 t19895 t18834)
(.stop 63 t19895 t18873))))
(.left false 125000000000000000000000000
(.stop 47 t19900 t18874)
(.left true 1070234375000000000000000000
(.stop 47 t19901 t18874)
(.stop 31 t19902 t18874))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 95 t19890 t18875)
(.stop 47 t19891 t18875))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t19893 t18875)
(.right false 428750000000000000000000000
(.stop 63 t19894 t18240)
(.stop 95 t19894 t18243)))
(.stop 95 t19895 t18875)))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t20475 t18876)
(.stop 95 t20476 t18876))
(.stop 63 t19891 t18876))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.stop 63 t19893 t18262)
(.stop 95 t19893 t18263))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t19896 t18262)
(.stop 95 t19896 t18263))
(.stop 95 t19897 t18876)))
(.left false 187500000000000000000000000
(.stop 63 t19898 t18876)
(.stop 63 t19899 t18876)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19900 t18875)
(.stop 63 t19900 t18876))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19901 t18875)
(.stop 47 t19901 t18876))
(.stop 47 t19902 t18877))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t19922 t18193)
(.stop 95 t19923 t18193))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19922 t18195)
(.stop 95 t19922 t18835))
(.right true 163750000000000000000000000
(.stop 95 t19923 t18195)
(.stop 159 t19923 t18835))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t19906 t18193)
(.stop 95 t19907 t18193))
(.left false 312500000000000000000000000
(.stop 95 t19906 t18194)
(.right true 163750000000000000000000000
(.stop 95 t19907 t18195)
(.stop 95 t19907 t18835))))
(.left false 312500000000000000000000000
(.stop 95 t19908 t18834)
(.right false 85750000000000000000000000
(.stop 63 t19909 t18193)
(.stop 95 t19909 t18194)))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19922 t18224)
(.stop 95 t19922 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19922 t18225)
(.stop 127 t19922 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19923 t18224)
(.stop 127 t19923 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19923 t18225)
(.right true 193437500000000000000000000
(.stop 95 t19923 t18226)
(.stop 127 t19923 t18227)))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19922 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19922 t18238)
(.stop 127 t19922 t18239))
(.left true 158984375000000000000000000
(.stop 159 t20477 t18209)
(.right true 193437500000000000000000000
(.stop 95 t20478 t18236)
(.stop 127 t20478 t18237)))))
(.right true 163750000000000000000000000
(.stop 95 t19923 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19923 t18238)
(.stop 159 t19923 t18239))
(.right true 193437500000000000000000000
(.stop 95 t19923 t18236)
(.left true 158984375000000000000000000
(.stop 127 t20479 t18237)
(.stop 159 t20480 t18237)))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19906 t18198)
(.right false 214375000000000000000000000
(.stop 95 t19906 t18201)
(.stop 127 t19906 t18202)))
(.right true 163750000000000000000000000
(.stop 95 t19907 t18198)
(.right false 214375000000000000000000000
(.stop 127 t19907 t18201)
(.left true 258652343750000000000000000
(.stop 127 t19924 t18202)
(.stop 95 t19925 t18202)))))
(.left false 312500000000000000000000000
(.stop 95 t19908 t18837)
(.left true 372558593750000000000000000
(.stop 127 t19910 t18837)
(.stop 95 t19911 t18837))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19906 t18204)
(.left true 258652343750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20481 t18208)
(.stop 127 t20481 t18209))
(.right false 300125000000000000000000000
(.stop 95 t20482 t18208)
(.stop 127 t20482 t18209))))
(.right true 163750000000000000000000000
(.stop 95 t19907 t18204)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t19924 t18208)
(.stop 127 t19925 t18208))
(.left true 258652343750000000000000000
(.stop 191 t19924 t18209)
(.stop 159 t19925 t18209)))))
(.left false 312500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19926 t18840)
(.stop 95 t19927 t18840))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19910 t18204)
(.stop 159 t19910 t18206))
(.stop 95 t19911 t18840)))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19912 t18212)
(.stop 159 t19912 t18214))
(.right true 163750000000000000000000000
(.stop 95 t19912 t18195)
(.right false 128625000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t19930 t18196)
(.stop 95 t19931 t18196))
(.left false 437500000000000000000000000
(.stop 127 t19930 t18197)
(.stop 127 t19931 t18197)))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t19918 t18193)
(.stop 127 t19919 t18193))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19918 t18195)
(.right false 128625000000000000000000000
(.stop 95 t19918 t18196)
(.stop 95 t19918 t18197)))
(.right true 163750000000000000000000000
(.stop 95 t19919 t18195)
(.right false 128625000000000000000000000
(.stop 95 t19919 t18196)
(.stop 127 t19919 t18197)))))
(.right false 85750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t19914 t18193)
(.stop 127 t19915 t18193))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19920 t18194)
(.stop 95 t19921 t18194))
(.right true 163750000000000000000000000
(.stop 127 t19915 t18195)
(.left true 372558593750000000000000000
(.stop 95 t19916 t18835)
(.stop 95 t19917 t18835)))))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19912 t18224)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19930 t18230)
(.stop 127 t19930 t18232))
(.right true 193437500000000000000000000
(.stop 95 t19931 t18230)
(.stop 127 t19931 t18232))))
(.right true 163750000000000000000000000
(.stop 95 t19912 t18225)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19930 t18226)
(.stop 159 t19930 t18227))
(.right true 193437500000000000000000000
(.stop 95 t19931 t18226)
(.stop 159 t19931 t18227)))))
(.right true 163750000000000000000000000
(.stop 127 t19912 t18204)
(.right false 300125000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19930 t18238)
(.left true 158984375000000000000000000
(.stop 127 t20483 t18239)
(.stop 159 t20484 t18239)))
(.right true 193437500000000000000000000
(.stop 95 t19931 t18238)
(.left true 158984375000000000000000000
(.stop 127 t20485 t18239)
(.stop 159 t20486 t18239))))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19930 t18236)
(.left true 158984375000000000000000000
(.stop 127 t20483 t18237)
(.stop 191 t20484 t18237)))
(.right true 193437500000000000000000000
(.stop 127 t19931 t18236)
(.left true 158984375000000000000000000
(.stop 159 t20485 t18237)
(.stop 191 t20486 t18237)))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19918 t18224)
(.stop 159 t19918 t18201))
(.right true 163750000000000000000000000
(.stop 95 t19919 t18224)
(.right true 193437500000000000000000000
(.stop 95 t19919 t18230)
(.stop 127 t19919 t18232))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19918 t18225)
(.left true 258652343750000000000000000
(.stop 127 t19932 t18202)
(.stop 127 t19933 t18202)))
(.right true 163750000000000000000000000
(.stop 95 t19919 t18225)
(.right true 193437500000000000000000000
(.stop 95 t19919 t18226)
(.stop 159 t19919 t18227)))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19920 t18198)
(.stop 159 t19920 t18199))
(.stop 95 t19921 t18837))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19916 t18198)
(.stop 95 t19917 t18198))
(.left true 372558593750000000000000000
(.right false 214375000000000000000000000
(.stop 95 t19916 t18201)
(.stop 127 t19916 t18202))
(.stop 95 t19917 t18199)))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19918 t18204)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.stop 319 t19932 t18208)
(.stop 159 t19933 t18208))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19932 t18236)
(.stop 159 t19932 t18237))
(.right true 193437500000000000000000000
(.stop 95 t19933 t18236)
(.stop 127 t19933 t18237)))))
(.right true 163750000000000000000000000
(.stop 127 t19919 t18204)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19934 t18238)
(.stop 127 t19934 t18239))
(.right true 193437500000000000000000000
(.stop 95 t19935 t18238)
(.stop 127 t19935 t18239)))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19934 t18236)
(.stop 159 t19934 t18237))
(.right true 193437500000000000000000000
(.stop 95 t19935 t18236)
(.stop 159 t19935 t18237))))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19920 t18204)
(.right false 300125000000000000000000000
(.stop 127 t19920 t18208)
(.stop 159 t19920 t18209)))
(.right true 163750000000000000000000000
(.stop 95 t19921 t18204)
(.stop 127 t19921 t18206)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19916 t18204)
(.right false 300125000000000000000000000
(.stop 159 t19916 t18208)
(.stop 191 t19916 t18209)))
(.right true 163750000000000000000000000
(.stop 127 t19917 t18204)
(.stop 191 t19917 t18206)))))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19922 t18241)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20477 t18252)
(.stop 191 t20477 t18322))
(.right true 193437500000000000000000000
(.stop 95 t20478 t18252)
(.right false 385875000000000000000000000
(.stop 159 t20478 t18253)
(.stop 255 t20478 t18254)))))
(.right true 163750000000000000000000000
(.stop 95 t19923 t18241)
(.right true 193437500000000000000000000
(.stop 127 t19923 t18252)
(.left true 158984375000000000000000000
(.stop 319 t20479 t18322)
(.right false 385875000000000000000000000
(.stop 191 t20480 t18253)
(.stop 319 t20480 t18254))))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19922 t18244)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20477 t18250)
(.stop 191 t20477 t18251))
(.right true 193437500000000000000000000
(.stop 127 t20478 t18250)
(.left true 182714843750000000000000000
(.stop 255 t20487 t18251)
(.right false 471625000000000000000000000
(.stop 159 t20488 t18320)
(.stop 159 t20488 t18321))))))
(.right true 163750000000000000000000000
(.stop 127 t19923 t18244)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20479 t18250)
(.stop 255 t20479 t18251))
(.right true 193437500000000000000000000
(.stop 127 t20480 t18250)
(.right false 471625000000000000000000000
(.left true 182714843750000000000000000
(.stop 159 t20489 t18320)
(.stop 191 t20490 t18320))
(.left true 182714843750000000000000000
(.stop 159 t20489 t18321)
(.stop 191 t20490 t18321))))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19906 t18241)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20481 t18248)
(.right true 193437500000000000000000000
(.stop 95 t20481 t18855)
(.stop 127 t20481 t18254)))
(.right false 385875000000000000000000000
(.stop 159 t20482 t18248)
(.right true 193437500000000000000000000
(.stop 95 t20482 t18855)
(.stop 127 t20482 t18254)))))
(.right true 163750000000000000000000000
(.stop 127 t19907 t18241)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19924 t18252)
(.right false 385875000000000000000000000
(.stop 159 t19924 t18253)
(.stop 159 t19924 t18254)))
(.right false 385875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19925 t18854)
(.stop 127 t19925 t18253))
(.right true 193437500000000000000000000
(.stop 95 t19925 t18855)
(.stop 159 t19925 t18254))))))
(.left false 312500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20481 t18244)
(.right true 193437500000000000000000000
(.stop 95 t20481 t18250)
(.right false 471625000000000000000000000
(.stop 159 t20481 t18320)
(.stop 255 t20481 t18321))))
(.right true 163750000000000000000000000
(.stop 95 t20482 t18244)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20491 t18250)
(.stop 159 t20491 t18251))
(.right true 193437500000000000000000000
(.stop 95 t20492 t18250)
(.stop 159 t20492 t18251)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19924 t18244)
(.right true 193437500000000000000000000
(.stop 127 t19924 t18250)
(.right false 471625000000000000000000000
(.stop 191 t19924 t18320)
(.stop 255 t19924 t18321))))
(.right true 163750000000000000000000000
(.stop 95 t19925 t18244)
(.right true 193437500000000000000000000
(.stop 127 t19925 t18250)
(.right false 471625000000000000000000000
(.stop 159 t19925 t18320)
(.stop 191 t19925 t18321)))))))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19926 t18241)
(.right false 385875000000000000000000000
(.stop 95 t19926 t18248)
(.stop 127 t19926 t18249)))
(.stop 95 t19927 t18240))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19926 t18244)
(.left false 281250000000000000000000000
(.stop 159 t20493 t18245)
(.right true 193437500000000000000000000
(.stop 95 t20494 t18250)
(.stop 127 t20494 t18251))))
(.stop 159 t19927 t18243)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19910 t18241)
(.right false 385875000000000000000000000
(.stop 127 t19910 t18248)
(.stop 191 t19910 t18249)))
(.stop 159 t19911 t18240))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19910 t18244)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20495 t18250)
(.stop 159 t20495 t18251))
(.right true 193437500000000000000000000
(.stop 95 t20496 t18250)
(.stop 159 t20496 t18251))))
(.right true 163750000000000000000000000
(.stop 95 t19911 t18244)
(.stop 319 t19911 t18245)))))))
(.left true 215937500000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20477 t18264)
(.right true 193437500000000000000000000
(.stop 95 t20477 t18323)
(.stop 159 t20477 t18324)))
(.right true 163750000000000000000000000
(.stop 95 t20478 t18264)
(.left true 182714843750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20487 t18323)
(.stop 191 t20487 t18324))
(.right true 193437500000000000000000000
(.stop 95 t20488 t18323)
(.left false 281250000000000000000000000
(.stop 159 t20497 t18324)
(.stop 191 t20498 t18324))))))
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20477 t18268)
(.stop 191 t20477 t18269))
(.right true 163750000000000000000000000
(.stop 95 t20478 t18268)
(.left true 182714843750000000000000000
(.stop 255 t20487 t18269)
(.left false 281250000000000000000000000
(.stop 255 t20497 t18269)
(.stop 191 t20498 t18269))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19923 t18264)
(.left true 158984375000000000000000000
(.stop 255 t20479 t18265)
(.right true 193437500000000000000000000
(.stop 127 t20480 t18323)
(.left true 182714843750000000000000000
(.stop 191 t20489 t18324)
(.stop 319 t20490 t18324)))))
(.left true 158984375000000000000000000
(.stop 255 t20479 t18263)
(.right true 163750000000000000000000000
(.stop 95 t20480 t18268)
(.left true 182714843750000000000000000
(.stop 191 t20489 t18269)
(.right true 193437500000000000000000000
(.stop 127 t20490 t18908)
(.stop 191 t20490 t18909)))))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20481 t18264)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20499 t18323)
(.stop 255 t20499 t18324))
(.right true 193437500000000000000000000
(.stop 95 t20500 t18323)
(.stop 255 t20500 t18324))))
(.right true 163750000000000000000000000
(.stop 95 t20482 t18264)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20491 t18323)
(.stop 255 t20491 t18324))
(.right true 193437500000000000000000000
(.stop 95 t20492 t18323)
(.right false 557375000000000000000000000
(.stop 127 t20492 t20501)
(.stop 159 t20492 t20502))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20481 t18268)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20499 t18908)
(.stop 255 t20499 t18909))
(.right true 193437500000000000000000000
(.stop 95 t20500 t18908)
(.stop 255 t20500 t18909))))
(.right true 163750000000000000000000000
(.stop 95 t20482 t18268)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20491 t18908)
(.right false 643125000000000000000000000
(.stop 159 t20491 t20468)
(.stop 159 t20491 t20469)))
(.right true 193437500000000000000000000
(.stop 95 t20492 t18908)
(.right false 643125000000000000000000000
(.stop 159 t20492 t20468)
(.stop 191 t20492 t20469)))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19924 t18264)
(.right true 193437500000000000000000000
(.stop 127 t19924 t18323)
(.left false 343750000000000000000000000
(.stop 255 t20503 t18324)
(.stop 255 t20504 t18324))))
(.right true 163750000000000000000000000
(.stop 95 t19925 t18264)
(.right true 193437500000000000000000000
(.stop 127 t19925 t18323)
(.left false 343750000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t20505 t20501)
(.stop 159 t20505 t20502))
(.right false 557375000000000000000000000
(.stop 159 t20506 t20501)
(.stop 191 t20506 t20502))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19924 t18268)
(.right true 193437500000000000000000000
(.stop 127 t19924 t18908)
(.left false 343750000000000000000000000
(.stop 255 t20503 t18909)
(.stop 191 t20504 t18909))))
(.right true 163750000000000000000000000
(.stop 127 t19925 t18268)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20505 t18908)
(.right false 643125000000000000000000000
(.stop 191 t20505 t20468)
(.stop 191 t20505 t20469)))
(.right true 193437500000000000000000000
(.stop 127 t20506 t18908)
(.right false 643125000000000000000000000
(.stop 191 t20506 t20468)
(.stop 191 t20506 t20469))))))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19926 t18264)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20493 t18323)
(.stop 159 t20493 t18324))
(.right true 193437500000000000000000000
(.stop 95 t20494 t18323)
(.stop 191 t20494 t18324))))
(.right true 163750000000000000000000000
(.stop 95 t19927 t18264)
(.left false 281250000000000000000000000
(.stop 95 t20507 t18265)
(.stop 127 t20508 t18265))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19926 t18268)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20493 t18908)
(.left true 340522460937500000000000000
(.stop 127 t20509 t18909)
(.stop 127 t20510 t18909)))
(.right true 193437500000000000000000000
(.stop 95 t20494 t18908)
(.left true 340522460937500000000000000
(.stop 159 t20511 t18909)
(.stop 127 t20512 t18909)))))
(.left false 281250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20507 t18268)
(.stop 127 t20507 t18269))
(.right true 163750000000000000000000000
(.stop 95 t20508 t18268)
(.stop 191 t20508 t18269)))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19910 t18264)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20495 t18323)
(.right false 557375000000000000000000000
(.stop 127 t20495 t20501)
(.stop 159 t20495 t20502)))
(.right true 193437500000000000000000000
(.stop 127 t20496 t18323)
(.stop 255 t20496 t18324))))
(.right true 163750000000000000000000000
(.stop 127 t19911 t18264)
(.left false 343750000000000000000000000
(.stop 127 t20513 t18265)
(.stop 159 t20514 t18265))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19910 t18268)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20495 t18908)
(.left true 340522460937500000000000000
(.stop 159 t20515 t18909)
(.stop 159 t20516 t18909)))
(.right true 193437500000000000000000000
(.stop 127 t20496 t18908)
(.stop 255 t20496 t18909))))
(.right true 163750000000000000000000000
(.stop 127 t19911 t18268)
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.stop 127 t20517 t18269)
(.stop 95 t20518 t18269))
(.left true 406967773437500000000000000
(.stop 159 t20519 t18269)
(.stop 127 t20520 t18269))))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19912 t18241)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19930 t18252)
(.right false 385875000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t20483 t18253)
(.stop 255 t20484 t18253))
(.left true 158984375000000000000000000
(.stop 159 t20483 t18254)
(.stop 319 t20484 t18254))))
(.right true 193437500000000000000000000
(.stop 159 t19931 t18252)
(.right false 385875000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t20485 t18253)
(.stop 255 t20486 t18253))
(.left true 158984375000000000000000000
(.stop 159 t20485 t18254)
(.stop 255 t20486 t18254))))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19930 t18244)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20483 t18250)
(.stop 255 t20483 t18251))
(.right true 193437500000000000000000000
(.stop 127 t20484 t18250)
(.right false 471625000000000000000000000
(.stop 319 t20484 t18320)
(.stop 255 t20484 t18321)))))
(.right true 163750000000000000000000000
(.stop 127 t19931 t18244)
(.right true 193437500000000000000000000
(.stop 159 t19931 t18250)
(.left true 158984375000000000000000000
(.stop 255 t20485 t18251)
(.right false 471625000000000000000000000
(.stop 255 t20486 t18320)
(.stop 191 t20486 t18321)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19918 t18241)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19932 t18252)
(.right false 385875000000000000000000000
(.stop 159 t19932 t18253)
(.stop 191 t19932 t18254)))
(.right true 193437500000000000000000000
(.stop 127 t19933 t18252)
(.right false 385875000000000000000000000
(.stop 159 t19933 t18253)
(.stop 159 t19933 t18254)))))
(.right true 163750000000000000000000000
(.stop 159 t19919 t18241)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19934 t18252)
(.right false 385875000000000000000000000
(.stop 159 t19934 t18253)
(.stop 191 t19934 t18254)))
(.right true 193437500000000000000000000
(.stop 127 t19935 t18252)
(.right false 385875000000000000000000000
(.stop 159 t19935 t18253)
(.stop 159 t19935 t18254))))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19918 t18244)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19932 t18250)
(.right false 471625000000000000000000000
(.stop 191 t19932 t18320)
(.stop 255 t19932 t18321)))
(.right true 193437500000000000000000000
(.stop 127 t19933 t18250)
(.right false 471625000000000000000000000
(.stop 191 t19933 t18320)
(.stop 255 t19933 t18321)))))
(.right true 163750000000000000000000000
(.stop 159 t19919 t18244)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19934 t18250)
(.right false 471625000000000000000000000
(.stop 191 t19934 t18320)
(.stop 191 t19934 t18321)))
(.right true 193437500000000000000000000
(.stop 127 t19935 t18250)
(.right false 471625000000000000000000000
(.stop 191 t19935 t18320)
(.stop 191 t19935 t18321)))))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19920 t18241)
(.right true 193437500000000000000000000
(.stop 127 t19920 t18252)
(.right false 385875000000000000000000000
(.stop 127 t19920 t18253)
(.stop 127 t19920 t18254))))
(.right true 163750000000000000000000000
(.stop 127 t19921 t18241)
(.stop 159 t19921 t18242)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19916 t18241)
(.right true 193437500000000000000000000
(.stop 127 t19916 t18252)
(.right false 385875000000000000000000000
(.stop 127 t19916 t18253)
(.stop 159 t19916 t18254))))
(.right true 163750000000000000000000000
(.stop 159 t19917 t18241)
(.right true 193437500000000000000000000
(.stop 127 t19917 t18252)
(.stop 127 t19917 t18322)))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19920 t18244)
(.right true 193437500000000000000000000
(.stop 127 t19920 t18250)
(.right false 471625000000000000000000000
(.stop 159 t19920 t18320)
(.stop 191 t19920 t18321))))
(.right true 163750000000000000000000000
(.stop 159 t19921 t18244)
(.left false 406250000000000000000000000
(.stop 127 t19936 t18245)
(.stop 159 t19937 t18245))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19916 t18244)
(.right true 193437500000000000000000000
(.stop 159 t19916 t18250)
(.right false 471625000000000000000000000
(.stop 159 t19916 t18320)
(.stop 191 t19916 t18321))))
(.right true 163750000000000000000000000
(.stop 255 t19917 t18244)
(.right true 193437500000000000000000000
(.stop 159 t19917 t18250)
(.stop 191 t19917 t18251))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19930 t18264)
(.left true 158984375000000000000000000
(.stop 255 t20483 t18265)
(.right true 193437500000000000000000000
(.stop 127 t20484 t18323)
(.left true 182714843750000000000000000
(.stop 191 t20521 t18324)
(.stop 255 t20522 t18324)))))
(.right true 163750000000000000000000000
(.stop 127 t19931 t18264)
(.left true 158984375000000000000000000
(.stop 255 t20485 t18265)
(.right true 193437500000000000000000000
(.stop 127 t20486 t18323)
(.stop 255 t20486 t18324)))))
(.left false 437500000000000000000000000
(.left true 158984375000000000000000000
(.stop 255 t20483 t18263)
(.right true 163750000000000000000000000
(.stop 127 t20484 t18268)
(.right true 193437500000000000000000000
(.stop 127 t20484 t18908)
(.stop 255 t20484 t18909))))
(.right true 163750000000000000000000000
(.stop 127 t19931 t18268)
(.left true 158984375000000000000000000
(.stop 159 t20485 t18269)
(.right true 193437500000000000000000000
(.stop 127 t20486 t18908)
(.stop 191 t20486 t18909))))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19932 t18264)
(.right true 193437500000000000000000000
(.stop 127 t19932 t18323)
(.right false 557375000000000000000000000
(.stop 191 t19932 t20501)
(.stop 191 t19932 t20502))))
(.right true 163750000000000000000000000
(.stop 127 t19933 t18264)
(.right true 193437500000000000000000000
(.stop 127 t19933 t18323)
(.left false 406250000000000000000000000
(.stop 319 t20523 t18324)
(.stop 255 t20524 t18324)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19932 t18268)
(.right true 193437500000000000000000000
(.stop 127 t19932 t18908)
(.stop 319 t19932 t18909)))
(.right true 163750000000000000000000000
(.stop 127 t19933 t18268)
(.right true 193437500000000000000000000
(.stop 159 t19933 t18908)
(.left false 406250000000000000000000000
(.stop 319 t20523 t18909)
(.stop 255 t20524 t18909))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19934 t18264)
(.right true 193437500000000000000000000
(.stop 127 t19934 t18323)
(.stop 255 t19934 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t19935 t18264)
(.right true 193437500000000000000000000
(.stop 159 t19935 t18323)
(.right false 557375000000000000000000000
(.stop 255 t19935 t20501)
(.stop 255 t19935 t20502)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19934 t18268)
(.right true 193437500000000000000000000
(.stop 127 t19934 t18908)
(.stop 191 t19934 t18909)))
(.right true 163750000000000000000000000
(.stop 127 t19935 t18268)
(.right true 193437500000000000000000000
(.stop 159 t19935 t18908)
(.left true 283569335937500000000000000
(.stop 191 t20525 t18909)
(.stop 191 t20526 t18909)))))))
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19920 t18264)
(.right true 193437500000000000000000000
(.stop 159 t19920 t18323)
(.left false 406250000000000000000000000
(.stop 191 t20527 t18324)
(.stop 191 t20528 t18324))))
(.right true 163750000000000000000000000
(.stop 191 t19921 t18264)
(.left false 406250000000000000000000000
(.stop 255 t19936 t18265)
(.right true 193437500000000000000000000
(.stop 127 t19937 t18323)
(.stop 159 t19937 t18324)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19920 t18268)
(.left false 406250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20527 t18908)
(.stop 255 t20527 t18909))
(.right true 193437500000000000000000000
(.stop 127 t20528 t18908)
(.stop 255 t20528 t18909))))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t19936 t18268)
(.stop 159 t19937 t18268))
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t20529 t18269)
(.stop 127 t20530 t18269))
(.left true 406967773437500000000000000
(.stop 159 t20531 t18269)
(.stop 127 t20532 t18269))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19916 t18264)
(.right true 193437500000000000000000000
(.stop 159 t19916 t18323)
(.left true 340522460937500000000000000
(.stop 255 t20533 t18324)
(.stop 191 t20534 t18324))))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 127 t19928 t18264)
(.stop 159 t19929 t18264))
(.right true 193437500000000000000000000
(.stop 255 t19917 t18323)
(.left true 406967773437500000000000000
(.stop 159 t19928 t18324)
(.stop 127 t19929 t18324)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19916 t18268)
(.right true 193437500000000000000000000
(.stop 191 t19916 t18908)
(.left true 340522460937500000000000000
(.stop 255 t20533 t18909)
(.stop 191 t20534 t18909))))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t19928 t18268)
(.stop 191 t19929 t18268))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 159 t19928 t18908)
(.stop 159 t19928 t18909))
(.stop 255 t19929 t18269)))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t19938 t18834)
(.stop 95 t19939 t18834))
(.stop 63 t19942 t18834))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19938 t18837)
(.stop 95 t19938 t18840))
(.right false 257250000000000000000000000
(.stop 95 t19939 t18837)
(.left true 524433593750000000000000000
(.stop 95 t19940 t18840)
(.stop 63 t19941 t18840))))
(.left false 312500000000000000000000000
(.stop 63 t19943 t18873)
(.stop 63 t19944 t18873))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19945 t18193)
(.stop 95 t19945 t18194))
(.right false 85750000000000000000000000
(.stop 95 t20535 t18193)
(.left true 524433593750000000000000000
(.stop 95 t19946 t18194)
(.stop 95 t19947 t18194))))
(.left false 437500000000000000000000000
(.stop 63 t19950 t18834)
(.left true 714277343750000000000000000
(.stop 63 t19954 t18834)
(.stop 63 t19955 t18834))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19948 t18837)
(.stop 95 t19949 t18837))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19946 t18198)
(.stop 95 t19946 t18199))
(.right true 163750000000000000000000000
(.stop 95 t19947 t18198)
(.stop 95 t19947 t18199))))
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19948 t18840)
(.stop 95 t19949 t18840))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19946 t18204)
(.stop 127 t19946 t18206))
(.right true 163750000000000000000000000
(.stop 127 t19947 t18204)
(.stop 95 t19947 t18206)))))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19950 t18837)
(.stop 95 t19950 t18840))
(.right false 257250000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19954 t18837)
(.stop 63 t19955 t18837))
(.left true 714277343750000000000000000
(.stop 95 t19954 t18840)
(.stop 63 t19955 t18840)))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t19984 t18874)
(.stop 31 t19985 t18874))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t19989 t18834)
(.stop 63 t19989 t18873))
(.stop 47 t19988 t18874))))
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19938 t18240)
(.left true 524433593750000000000000000
(.stop 95 t19956 t18243)
(.stop 63 t19957 t18243)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19940 t18240)
(.stop 95 t19941 t18240))
(.left true 524433593750000000000000000
(.stop 95 t19940 t18243)
(.stop 95 t19941 t18243))))
(.left false 312500000000000000000000000
(.stop 63 t19943 t18875)
(.left true 714277343750000000000000000
(.stop 95 t19960 t18875)
(.stop 47 t19961 t18875))))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19956 t18262)
(.stop 95 t19956 t18263))
(.right false 600250000000000000000000000
(.stop 63 t19957 t18262)
(.stop 95 t19957 t18263)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t19940 t18262)
(.left false 343750000000000000000000000
(.stop 95 t20536 t18263)
(.stop 127 t20537 t18263)))
(.right false 600250000000000000000000000
(.stop 95 t19941 t18262)
(.left false 343750000000000000000000000
(.stop 95 t20538 t18263)
(.stop 95 t20539 t18263)))))
(.left false 312500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t20540 t18876)
(.stop 47 t20541 t18876))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t19960 t18262)
(.stop 95 t19960 t18263))
(.stop 63 t19961 t18876)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19948 t18241)
(.stop 95 t19948 t18242))
(.stop 159 t19949 t18240))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19948 t18244)
(.stop 127 t19948 t18245))
(.right true 163750000000000000000000000
(.stop 127 t19949 t18244)
(.stop 95 t19949 t18245))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t19962 t18241)
(.stop 127 t19963 t18241))
(.stop 159 t19946 t18242))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t19968 t18241)
(.stop 95 t19969 t18241))
(.stop 95 t19947 t18242)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t19962 t18244)
(.stop 255 t19963 t18244))
(.left true 482905273437500000000000000
(.stop 159 t19962 t18245)
(.stop 127 t19963 t18245)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t19968 t18244)
(.stop 127 t19969 t18244))
(.stop 127 t19947 t18245)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t19952 t18240)
(.stop 95 t19952 t18243))
(.stop 63 t19953 t18875))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t19954 t18240)
(.right true 163750000000000000000000000
(.stop 95 t19954 t18244)
(.stop 95 t19954 t18245)))
(.stop 95 t19955 t18875))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t19970 t18264)
(.stop 127 t19971 t18264))
(.stop 191 t19948 t18265))
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t19970 t18268)
(.stop 191 t19971 t18268))
(.left false 406250000000000000000000000
(.stop 127 t19970 t18269)
(.stop 127 t19971 t18269))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left false 406250000000000000000000000
(.stop 95 t19974 t18264)
(.stop 127 t19975 t18264))
(.stop 95 t19949 t18265))
(.left false 406250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19974 t18268)
(.stop 95 t19974 t18269))
(.right true 163750000000000000000000000
(.stop 159 t19975 t18268)
(.stop 95 t19975 t18269)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 127 t19964 t18264)
(.stop 159 t19965 t18264))
(.left false 468750000000000000000000000
(.stop 127 t19966 t18264)
(.stop 191 t19967 t18264)))
(.left true 482905273437500000000000000
(.stop 255 t19962 t18265)
(.stop 191 t19963 t18265)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 159 t19964 t18268)
(.stop 191 t19965 t18268))
(.left false 468750000000000000000000000
(.stop 159 t19966 t18268)
(.stop 255 t19967 t18268)))
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 159 t19964 t18269)
(.stop 159 t19965 t18269))
(.stop 255 t19963 t18269))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 127 t19978 t18264)
(.stop 159 t19979 t18264))
(.stop 191 t19969 t18264))
(.left true 568334960937500000000000000
(.stop 127 t19968 t18265)
(.stop 95 t19969 t18265)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 159 t19978 t18268)
(.stop 191 t19979 t18268))
(.left false 468750000000000000000000000
(.stop 127 t19980 t18268)
(.stop 159 t19981 t18268)))
(.left true 568334960937500000000000000
(.stop 159 t19968 t18269)
(.stop 127 t19969 t18269))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19952 t18262)
(.stop 127 t19952 t18263))
(.stop 63 t19953 t18876))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t19982 t18262)
(.stop 95 t19983 t18262))
(.left true 663256835937500000000000000
(.left false 468750000000000000000000000
(.stop 95 t20542 t18263)
(.stop 159 t20543 t18263))
(.stop 95 t19983 t18263)))
(.stop 127 t19955 t18876))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19984 t18875)
(.stop 47 t19984 t18876))
(.stop 47 t19985 t18877))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t19986 t18875)
(.stop 63 t19987 t18875))
(.left false 437500000000000000000000000
(.stop 47 t19986 t18876)
(.stop 63 t19987 t18876)))
(.stop 47 t19988 t18877)))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t19990 t18874)
(.stop 47 t19990 t18877))
(.stop 31 t19991 t18915))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t19992 t18874)
(.stop 31 t19993 t18874))
(.left false 375000000000000000000000000
(.stop 31 t19992 t18877)
(.stop 31 t19993 t18877)))
(.left false 375000000000000000000000000
(.stop 23 t20544 t18915)
(.stop 23 t20545 t18915))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t19995 t18915)
(.stop 15 t19996 t18915))
(.left true 3860937500000000000000000000
(.stop 23 t19997 t18915)
(.stop 15 t19998 t18915)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19999 t18212)
(.right false 42875000000000000000000000
(.stop 95 t19999 t18218)
(.stop 127 t19999 t18219)))
(.right true 163750000000000000000000000
(.stop 95 t19999 t18195)
(.right false 128625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t20546 t18196)
(.stop 127 t20547 t18196))
(.right true 193437500000000000000000000
(.stop 95 t19999 t18222)
(.left false 562500000000000000000000000
(.stop 95 t20546 t18223)
(.stop 127 t20547 t18223))))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20000 t18212)
(.left false 562500000000000000000000000
(.stop 95 t20012 t18214)
(.stop 127 t20013 t18214)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18193)
(.stop 95 t20005 t18193))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20002 t18212)
(.stop 95 t20003 t18212))
(.left true 372558593750000000000000000
(.stop 95 t20002 t18214)
(.stop 95 t20003 t18214)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20000 t18195)
(.right false 128625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t20012 t18196)
(.stop 127 t20013 t18196))
(.left false 562500000000000000000000000
(.stop 159 t20012 t18197)
(.right true 193437500000000000000000000
(.stop 95 t20013 t18222)
(.stop 127 t20013 t18223)))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18195)
(.stop 95 t20005 t18195))
(.left true 372558593750000000000000000
(.right false 128625000000000000000000000
(.stop 95 t20004 t18196)
(.stop 95 t20004 t18197))
(.stop 95 t20005 t18835)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20002 t18195)
(.stop 127 t20003 t18195))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20002 t18196)
(.stop 95 t20003 t18196))
(.left true 372558593750000000000000000
(.stop 127 t20002 t18197)
(.stop 95 t20003 t18197))))))))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20006 t18212)
(.right false 42875000000000000000000000
(.stop 95 t20006 t18218)
(.stop 127 t20006 t18219)))
(.right true 163750000000000000000000000
(.stop 95 t20006 t18195)
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20006 t18220)
(.stop 127 t20006 t18221))
(.right true 193437500000000000000000000
(.stop 95 t20006 t18222)
(.stop 159 t20006 t18223)))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20007 t18212)
(.left false 687500000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t20548 t18218)
(.stop 127 t20548 t18219))
(.right false 42875000000000000000000000
(.stop 95 t20549 t18218)
(.stop 127 t20549 t18219))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18212)
(.stop 95 t20009 t18212))
(.left true 372558593750000000000000000
(.stop 95 t20008 t18214)
(.stop 95 t20009 t18214)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20010 t18212)
(.stop 127 t20011 t18212))
(.left true 372558593750000000000000000
(.stop 127 t20010 t18214)
(.stop 159 t20011 t18214)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20007 t18195)
(.right false 128625000000000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20548 t18220)
(.stop 95 t20548 t18221))
(.right true 193437500000000000000000000
(.stop 95 t20549 t18220)
(.stop 95 t20549 t18221)))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20548 t18222)
(.stop 127 t20548 t18223))
(.right true 193437500000000000000000000
(.stop 95 t20549 t18222)
(.stop 127 t20549 t18223)))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18195)
(.stop 159 t20009 t18195))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20010 t18300)
(.stop 95 t20011 t18300))
(.left true 372558593750000000000000000
(.stop 95 t20010 t18301)
(.stop 127 t20011 t18301))))
(.left false 687500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20008 t18196)
(.stop 95 t20009 t18196))
(.left true 372558593750000000000000000
(.stop 127 t20008 t18197)
(.stop 127 t20009 t18197)))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20010 t18196)
(.stop 95 t20011 t18196))
(.left true 372558593750000000000000000
(.stop 191 t20010 t18197)
(.stop 127 t20011 t18197)))))))))
(.left false 625000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19999 t18224)
(.right true 193437500000000000000000000
(.stop 95 t19999 t18230)
(.left false 562500000000000000000000000
(.stop 127 t20546 t18232)
(.stop 127 t20547 t18232))))
(.right true 163750000000000000000000000
(.stop 95 t19999 t18225)
(.right true 193437500000000000000000000
(.stop 127 t19999 t18226)
(.left false 562500000000000000000000000
(.stop 191 t20546 t18227)
(.stop 191 t20547 t18227)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20000 t18224)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20012 t18230)
(.stop 127 t20012 t18232))
(.right true 193437500000000000000000000
(.stop 95 t20013 t18230)
(.stop 159 t20013 t18232))))
(.right true 163750000000000000000000000
(.stop 127 t20000 t18225)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20012 t18226)
(.stop 191 t20012 t18227))
(.right true 193437500000000000000000000
(.stop 127 t20013 t18226)
(.left true 258652343750000000000000000
(.stop 127 t20550 t18227)
(.stop 127 t20551 t18227))))))
(.left false 562500000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20004 t18224)
(.stop 95 t20005 t18224))
(.left true 372558593750000000000000000
(.stop 127 t20004 t18201)
(.stop 95 t20005 t18201)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20004 t18225)
(.stop 159 t20004 t18202))
(.right true 163750000000000000000000000
(.stop 127 t20005 t18225)
(.stop 127 t20005 t18202))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20002 t18224)
(.stop 127 t20003 t18224))
(.left true 372558593750000000000000000
(.stop 159 t20002 t18201)
(.stop 127 t20003 t18201)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20002 t18225)
(.stop 127 t20003 t18225))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20002 t18226)
(.stop 127 t20002 t18227))
(.stop 127 t20003 t18202)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19999 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19999 t18238)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t20552 t18239)
(.stop 159 t20553 t18239))
(.left true 158984375000000000000000000
(.stop 127 t20554 t18239)
(.stop 191 t20555 t18239))))
(.right true 193437500000000000000000000
(.stop 127 t19999 t18236)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t20552 t18237)
(.stop 255 t20553 t18237))
(.left true 158984375000000000000000000
(.stop 159 t20554 t18237)
(.stop 255 t20555 t18237))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t20012 t18204)
(.stop 159 t20013 t18204))
(.right false 300125000000000000000000000
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20012 t18238)
(.left true 258652343750000000000000000
(.stop 159 t20018 t18239)
(.stop 127 t20019 t18239)))
(.right true 193437500000000000000000000
(.stop 127 t20013 t18238)
(.left true 258652343750000000000000000
(.stop 159 t20550 t18239)
(.stop 159 t20551 t18239))))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20012 t18236)
(.left true 258652343750000000000000000
(.stop 159 t20018 t18237)
(.stop 159 t20019 t18237)))
(.right true 193437500000000000000000000
(.stop 127 t20013 t18236)
(.left true 258652343750000000000000000
(.stop 191 t20550 t18237)
(.stop 159 t20551 t18237))))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20004 t18204)
(.stop 191 t20005 t18204))
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20004 t18238)
(.stop 127 t20004 t18239))
(.right true 193437500000000000000000000
(.stop 127 t20004 t18236)
(.stop 127 t20004 t18237)))
(.right false 300125000000000000000000000
(.stop 127 t20005 t18208)
(.stop 127 t20005 t18209))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20002 t18204)
(.right false 300125000000000000000000000
(.stop 127 t20003 t19020)
(.stop 159 t20003 t19021)))
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20002 t18238)
(.stop 127 t20002 t18239))
(.right true 193437500000000000000000000
(.stop 127 t20002 t18236)
(.stop 159 t20002 t18237)))
(.right false 300125000000000000000000000
(.stop 127 t20003 t18208)
(.stop 159 t20003 t18209))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20006 t18224)
(.right true 193437500000000000000000000
(.stop 95 t20006 t18230)
(.left false 687500000000000000000000000
(.stop 127 t20556 t18232)
(.stop 127 t20557 t18232))))
(.right true 163750000000000000000000000
(.stop 95 t20006 t18225)
(.right true 193437500000000000000000000
(.stop 127 t20006 t18226)
(.left false 687500000000000000000000000
(.stop 191 t20556 t18227)
(.stop 159 t20557 t18227)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20007 t18224)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20548 t18230)
(.stop 159 t20548 t18232))
(.right true 193437500000000000000000000
(.stop 127 t20549 t18230)
(.stop 191 t20549 t18232))))
(.right true 163750000000000000000000000
(.stop 127 t20007 t18225)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20548 t18226)
(.left true 258652343750000000000000000
(.stop 127 t20558 t18227)
(.stop 127 t20559 t18227)))
(.right true 193437500000000000000000000
(.stop 127 t20549 t18226)
(.left true 258652343750000000000000000
(.stop 127 t20560 t18227)
(.stop 127 t20561 t18227))))))
(.right false 214375000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20008 t18224)
(.stop 127 t20009 t18224))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20008 t18230)
(.stop 127 t20008 t18232))
(.stop 127 t20009 t18201)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20010 t18224)
(.stop 127 t20011 t18224))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20010 t18230)
(.stop 127 t20010 t18232))
(.stop 127 t20011 t18201))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20008 t18225)
(.stop 127 t20009 t18225))
(.left true 372558593750000000000000000
(.stop 127 t20010 t18225)
(.stop 127 t20011 t18225)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20008 t18226)
(.stop 127 t20008 t18227))
(.stop 127 t20009 t18202))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20010 t18226)
(.stop 127 t20010 t18227))
(.stop 159 t20011 t18202)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20006 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20006 t18238)
(.left false 687500000000000000000000000
(.stop 319 t20556 t18239)
(.stop 255 t20557 t18239)))
(.right true 193437500000000000000000000
(.stop 127 t20006 t18236)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t20562 t18237)
(.stop 191 t20563 t18237))
(.stop 255 t20557 t18237)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20007 t19020)
(.stop 159 t20007 t19021))
(.right false 300125000000000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20548 t18238)
(.left true 258652343750000000000000000
(.stop 159 t20558 t18239)
(.stop 159 t20559 t18239)))
(.right true 193437500000000000000000000
(.stop 127 t20549 t18238)
(.left true 258652343750000000000000000
(.stop 159 t20560 t18239)
(.stop 159 t20561 t18239))))
(.right true 193437500000000000000000000
(.stop 191 t20007 t18236)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t20558 t18237)
(.stop 159 t20559 t18237))
(.left true 258652343750000000000000000
(.stop 159 t20560 t18237)
(.stop 159 t20561 t18237))))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20008 t18204)
(.right false 300125000000000000000000000
(.stop 127 t20009 t19020)
(.stop 159 t20009 t19021)))
(.left true 372558593750000000000000000
(.stop 127 t20010 t18204)
(.right false 300125000000000000000000000
(.stop 127 t20011 t19020)
(.stop 159 t20011 t19021))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20008 t18238)
(.stop 159 t20008 t18239))
(.right true 193437500000000000000000000
(.stop 127 t20008 t18236)
(.stop 159 t20008 t18237)))
(.right false 300125000000000000000000000
(.stop 159 t20009 t18208)
(.stop 159 t20009 t18209)))
(.right false 300125000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20010 t18238)
(.stop 159 t20010 t18239))
(.stop 191 t20011 t18208))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20010 t18236)
(.stop 159 t20010 t18237))
(.stop 191 t20011 t18209))))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19999 t18241)
(.right true 193437500000000000000000000
(.stop 191 t19999 t18252)
(.right false 385875000000000000000000000
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t20552 t18253)
(.stop 255 t20553 t18253))
(.left true 158984375000000000000000000
(.stop 159 t20554 t18253)
(.stop 255 t20555 t18253)))
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t20552 t18254)
(.stop 255 t20553 t18254))
(.left true 158984375000000000000000000
(.stop 159 t20554 t18254)
(.stop 191 t20555 t18254))))))
(.right true 163750000000000000000000000
(.stop 127 t19999 t18244)
(.right true 193437500000000000000000000
(.stop 191 t19999 t18250)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 255 t20552 t18251)
(.right false 471625000000000000000000000
(.stop 191 t20553 t18320)
(.stop 191 t20553 t18321)))
(.left true 158984375000000000000000000
(.stop 255 t20554 t18251)
(.right false 471625000000000000000000000
(.stop 191 t20555 t18320)
(.stop 159 t20555 t18321)))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t20012 t18241)
(.stop 159 t20013 t18241))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 255 t20012 t18252)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20018 t18253)
(.stop 191 t20018 t18254))
(.right false 385875000000000000000000000
(.stop 159 t20019 t18253)
(.stop 191 t20019 t18254))))
(.right true 193437500000000000000000000
(.stop 191 t20013 t18252)
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t20550 t18253)
(.stop 159 t20551 t18253))
(.left true 258652343750000000000000000
(.stop 191 t20550 t18254)
(.stop 159 t20551 t18254))))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20004 t18241)
(.right true 193437500000000000000000000
(.stop 159 t20004 t18252)
(.right false 385875000000000000000000000
(.stop 159 t20004 t18253)
(.stop 159 t20004 t18254))))
(.right true 163750000000000000000000000
(.stop 255 t20005 t18241)
(.right true 193437500000000000000000000
(.stop 159 t20005 t18252)
(.stop 159 t20005 t18322))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t20002 t18241)
(.right false 385875000000000000000000000
(.stop 159 t20003 t19035)
(.stop 191 t20003 t19036)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t20002 t18252)
(.right false 385875000000000000000000000
(.stop 159 t20002 t18253)
(.stop 159 t20002 t18254)))
(.right true 193437500000000000000000000
(.stop 191 t20003 t18252)
(.stop 159 t20003 t18322))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t20012 t18244)
(.stop 159 t20013 t18244))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20018 t18250)
(.right false 471625000000000000000000000
(.stop 191 t20018 t18320)
(.stop 159 t20018 t18321)))
(.right true 193437500000000000000000000
(.stop 159 t20019 t18250)
(.right false 471625000000000000000000000
(.stop 191 t20019 t18320)
(.stop 191 t20019 t18321))))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20550 t18250)
(.stop 255 t20550 t18251))
(.right true 193437500000000000000000000
(.stop 127 t20551 t18250)
(.stop 255 t20551 t18251)))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20004 t18244)
(.right true 193437500000000000000000000
(.stop 159 t20004 t18250)
(.stop 319 t20004 t18251)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 127 t20014 t18244)
(.stop 191 t20015 t18244))
(.right true 193437500000000000000000000
(.stop 255 t20005 t18250)
(.stop 159 t20005 t18251))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20002 t18244)
(.right true 193437500000000000000000000
(.stop 159 t20002 t18250)
(.stop 191 t20002 t18251)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t20016 t18244)
(.stop 191 t20017 t18244))
(.right true 193437500000000000000000000
(.stop 255 t20003 t18250)
(.stop 159 t20003 t18251))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20006 t18241)
(.right true 193437500000000000000000000
(.stop 159 t20006 t18252)
(.right false 385875000000000000000000000
(.left false 687500000000000000000000000
(.stop 319 t20556 t18253)
(.stop 255 t20557 t18253))
(.left false 687500000000000000000000000
(.stop 255 t20556 t18254)
(.stop 255 t20557 t18254)))))
(.right true 163750000000000000000000000
(.stop 127 t20006 t18244)
(.right true 193437500000000000000000000
(.stop 159 t20006 t18250)
(.right false 471625000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t20556 t18320)
(.stop 191 t20557 t18320))
(.stop 319 t20006 t18321)))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t20007 t18241)
(.right true 193437500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t20548 t18252)
(.stop 159 t20549 t18252))
(.left false 687500000000000000000000000
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t20558 t18253)
(.stop 159 t20559 t18253))
(.stop 319 t20548 t18254))
(.right false 385875000000000000000000000
(.stop 255 t20549 t18253)
(.stop 255 t20549 t18254)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t20008 t18241)
(.stop 127 t20010 t18241))
(.left false 687500000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20009 t19035)
(.stop 191 t20009 t19036))
(.stop 255 t20011 t18241)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t20008 t18252)
(.right false 385875000000000000000000000
(.stop 159 t20008 t18253)
(.stop 159 t20008 t18254)))
(.right true 193437500000000000000000000
(.stop 191 t20009 t18252)
(.stop 191 t20009 t18322)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t20010 t18252)
(.right false 385875000000000000000000000
(.stop 159 t20010 t18253)
(.stop 159 t20010 t18254)))
(.right true 193437500000000000000000000
(.stop 159 t20011 t18252)
(.stop 191 t20011 t18322))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t20007 t18244)
(.right true 193437500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t20548 t18250)
(.stop 159 t20549 t18250))
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t20558 t18251)
(.stop 191 t20559 t18251))
(.left true 258652343750000000000000000
(.stop 191 t20560 t18251)
(.stop 191 t20561 t18251)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t20564 t18244)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t20008 t18250)
(.stop 191 t20008 t18251))
(.right true 193437500000000000000000000
(.stop 159 t20010 t18250)
(.stop 159 t20010 t18251))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t20009 t18244)
(.right true 193437500000000000000000000
(.stop 191 t20009 t18250)
(.stop 159 t20009 t18251)))
(.right true 163750000000000000000000000
(.stop 255 t20011 t18244)
(.right true 193437500000000000000000000
(.stop 159 t20011 t18250)
(.stop 159 t20011 t18251)))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19999 t18264)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20565 t18323)
(.stop 255 t20565 t18324))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20553 t18323)
(.stop 255 t20553 t18324))
(.right true 193437500000000000000000000
(.stop 127 t20555 t18323)
(.stop 191 t20555 t18324)))))
(.right true 163750000000000000000000000
(.stop 127 t19999 t18268)
(.left true 158984375000000000000000000
(.stop 191 t20565 t18269)
(.left false 562500000000000000000000000
(.stop 255 t20553 t18269)
(.stop 191 t20555 t18269)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20012 t18264)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20018 t18323)
(.stop 191 t20018 t18324))
(.right true 193437500000000000000000000
(.stop 159 t20019 t18323)
(.stop 255 t20019 t18324))))
(.right true 163750000000000000000000000
(.stop 159 t20013 t18264)
(.left true 258652343750000000000000000
(.stop 255 t20550 t18265)
(.right true 193437500000000000000000000
(.stop 127 t20551 t18323)
(.stop 191 t20551 t18324)))))
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20018 t18268)
(.stop 255 t20018 t18269))
(.right true 163750000000000000000000000
(.stop 127 t20019 t18268)
(.right true 193437500000000000000000000
(.stop 159 t20019 t18908)
(.stop 191 t20019 t18909))))
(.right true 163750000000000000000000000
(.stop 159 t20013 t18268)
(.left true 258652343750000000000000000
(.stop 191 t20550 t18269)
(.stop 255 t20551 t18269)))))
(.left false 562500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20004 t18264)
(.right true 193437500000000000000000000
(.stop 159 t20004 t18323)
(.stop 255 t20004 t18324)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t20014 t18264)
(.stop 191 t20015 t18264))
(.right true 193437500000000000000000000
(.stop 319 t20005 t18323)
(.stop 191 t20005 t18324))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20004 t18268)
(.right true 193437500000000000000000000
(.stop 191 t20004 t18908)
(.stop 255 t20004 t18909)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t20014 t18268)
(.stop 255 t20015 t18268))
(.left true 406967773437500000000000000
(.stop 255 t20014 t18269)
(.right true 193437500000000000000000000
(.stop 191 t20015 t18908)
(.stop 159 t20015 t18909))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20002 t18264)
(.right true 193437500000000000000000000
(.stop 159 t20002 t18323)
(.stop 191 t20002 t18324)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t20016 t18264)
(.stop 255 t20017 t18264))
(.right true 193437500000000000000000000
(.stop 255 t20003 t18323)
(.stop 191 t20003 t18324))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20002 t18268)
(.right true 193437500000000000000000000
(.stop 159 t20002 t18908)
(.stop 191 t20002 t18909)))
(.right true 163750000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t20016 t18268)
(.stop 255 t20017 t18268))
(.right true 193437500000000000000000000
(.stop 319 t20003 t18908)
(.stop 191 t20003 t18909))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20006 t18264)
(.right true 193437500000000000000000000
(.stop 159 t20006 t18323)
(.left true 158984375000000000000000000
(.stop 191 t20566 t18324)
(.stop 255 t20567 t18324))))
(.right true 163750000000000000000000000
(.stop 127 t20006 t18268)
(.right true 193437500000000000000000000
(.stop 127 t20006 t18908)
(.stop 191 t20006 t18909))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t20007 t18264)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20568 t18323)
(.stop 255 t20568 t18324))
(.left false 687500000000000000000000000
(.stop 255 t20559 t18265)
(.stop 191 t20561 t18265))))
(.right true 163750000000000000000000000
(.stop 191 t20007 t18268)
(.left true 258652343750000000000000000
(.stop 255 t20568 t18269)
(.left false 687500000000000000000000000
(.stop 191 t20559 t18269)
(.stop 159 t20561 t18269)))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t20564 t18264)
(.left false 687500000000000000000000000
(.stop 255 t20008 t18265)
(.stop 191 t20010 t18265)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t20009 t18264)
(.right true 193437500000000000000000000
(.stop 255 t20009 t18323)
(.stop 159 t20009 t18324)))
(.right true 163750000000000000000000000
(.stop 255 t20011 t18264)
(.stop 359 t20011 t18265))))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20008 t18268)
(.stop 191 t20008 t18269))
(.stop 255 t20010 t18263))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t20009 t18268)
(.right true 193437500000000000000000000
(.stop 255 t20009 t18908)
(.stop 159 t20009 t18909)))
(.right true 163750000000000000000000000
(.stop 255 t20011 t18268)
(.stop 255 t20011 t18269))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t20020 t18193)
(.stop 95 t20021 t18193))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20022 t18212)
(.stop 95 t20022 t18214))
(.right true 163750000000000000000000000
(.stop 95 t20023 t18212)
(.stop 95 t20023 t18214))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20020 t18195)
(.stop 95 t20020 t18835))
(.right true 163750000000000000000000000
(.stop 95 t20021 t18195)
(.stop 95 t20021 t18835)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t20022 t18300)
(.stop 127 t20022 t18301))
(.stop 127 t20022 t18835))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t20023 t18300)
(.stop 127 t20023 t18301))
(.stop 95 t20023 t18835)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t20038 t18193)
(.stop 95 t20038 t18194))
(.stop 63 t20039 t18834))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 127 t20040 t18193)
(.right true 163750000000000000000000000
(.stop 95 t20040 t18195)
(.stop 63 t20040 t18835)))
(.stop 95 t20041 t18834))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t20020 t18224)
(.stop 127 t20020 t18225))
(.stop 127 t20020 t18199))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t20021 t18224)
(.stop 127 t20021 t18225))
(.stop 95 t20021 t18199)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 191 t20022 t18224)
(.left true 482905273437500000000000000
(.stop 127 t20026 t18225)
(.stop 127 t20027 t18225)))
(.right false 214375000000000000000000000
(.stop 95 t20022 t18201)
(.stop 127 t20022 t18202)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 255 t20023 t18224)
(.left true 568334960937500000000000000
(.stop 127 t20024 t18225)
(.stop 127 t20025 t18225)))
(.right false 214375000000000000000000000
(.stop 95 t20023 t18201)
(.stop 95 t20023 t18202)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20020 t19020)
(.stop 319 t20020 t19021))
(.right false 300125000000000000000000000
(.stop 95 t20020 t18208)
(.stop 127 t20020 t18209)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t20030 t18204)
(.stop 127 t20031 t18204))
(.stop 127 t20021 t18206)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20026 t19020)
(.stop 159 t20027 t19020))
(.left true 482905273437500000000000000
(.stop 159 t20026 t19021)
(.stop 255 t20027 t19021)))
(.right false 300125000000000000000000000
(.stop 127 t20022 t18208)
(.stop 159 t20022 t18209)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t20024 t19020)
(.stop 255 t20024 t19021))
(.left false 593750000000000000000000000
(.stop 127 t20036 t18204)
(.stop 191 t20037 t18204)))
(.right false 300125000000000000000000000
(.stop 127 t20023 t18208)
(.stop 127 t20023 t18209))))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20038 t18198)
(.stop 63 t20038 t18199))
(.stop 63 t20039 t18837))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20042 t18198)
(.stop 95 t20043 t18198))
(.stop 95 t20040 t18199))
(.stop 95 t20041 t18837)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20038 t18204)
(.stop 95 t20038 t18206))
(.stop 63 t20039 t18840))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t20042 t18204)
(.stop 95 t20043 t18204))
(.stop 95 t20040 t18206))
(.stop 95 t20041 t18840))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.stop 127 t20569 t19030)
(.left true 482905273437500000000000000
(.stop 95 t20044 t19031)
(.stop 127 t20045 t19031)))
(.stop 95 t20569 t18214))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 95 t20048 t18212)
(.stop 95 t20049 t18212))
(.stop 159 t20047 t18212))
(.stop 95 t20570 t18214)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20052 t19030)
(.stop 127 t20053 t19030))
(.left true 482905273437500000000000000
(.stop 95 t20052 t19031)
(.left false 718750000000000000000000000
(.stop 95 t20054 t19031)
(.stop 127 t20055 t19031))))
(.right false 42875000000000000000000000
(.stop 95 t20571 t18218)
(.stop 95 t20571 t18219)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.right false 42875000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t20056 t19030)
(.stop 127 t20057 t19030))
(.left false 718750000000000000000000000
(.stop 95 t20056 t19031)
(.stop 127 t20057 t19031)))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18212)
(.right false 42875000000000000000000000
(.stop 127 t20059 t19030)
(.stop 127 t20059 t19031))))
(.right false 42875000000000000000000000
(.stop 95 t20572 t18218)
(.stop 95 t20572 t18219)))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20044 t18300)
(.stop 127 t20045 t18300))
(.left true 482905273437500000000000000
(.stop 127 t20044 t18301)
(.stop 127 t20045 t18301)))
(.right false 128625000000000000000000000
(.stop 95 t20569 t18196)
(.stop 127 t20569 t18197)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20046 t18300)
(.stop 127 t20047 t18300))
(.left true 568334960937500000000000000
(.stop 159 t20046 t18301)
(.stop 159 t20047 t18301)))
(.right false 128625000000000000000000000
(.stop 95 t20570 t18196)
(.stop 95 t20570 t18197))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18300)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18300)
(.stop 127 t20055 t18300)))
(.left true 482905273437500000000000000
(.stop 127 t20052 t18301)
(.left false 718750000000000000000000000
(.stop 127 t20054 t18301)
(.stop 127 t20055 t18301))))
(.right false 128625000000000000000000000
(.stop 127 t20571 t18196)
(.stop 127 t20571 t18197)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18300)
(.stop 127 t20057 t18300))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18300)
(.stop 127 t20059 t18300)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20056 t18301)
(.stop 159 t20057 t18301))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18301)
(.stop 159 t20059 t18301))))
(.right false 128625000000000000000000000
(.stop 127 t20572 t18196)
(.stop 127 t20572 t18197))))))
(.left false 687500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t20060 t18212)
(.stop 95 t20061 t18212))
(.stop 95 t20573 t18214))
(.stop 95 t20064 t18193))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.stop 95 t20060 t18300)
(.stop 127 t20060 t18301))
(.stop 95 t20061 t18195))
(.stop 95 t20573 t18835))
(.stop 95 t20064 t18194)))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 95 t20065 t18212)
(.stop 127 t20066 t18212))
(.stop 95 t20067 t18212))
(.stop 95 t20574 t18214))
(.right true 163750000000000000000000000
(.stop 95 t20070 t18212)
(.stop 63 t20070 t18214)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 95 t20065 t18300)
(.stop 127 t20066 t18300))
(.stop 95 t20067 t18300))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 95 t20065 t18301)
(.stop 127 t20066 t18301))
(.stop 127 t20067 t18301)))
(.stop 95 t20574 t18835))
(.right true 163750000000000000000000000
(.stop 95 t20070 t18195)
(.stop 63 t20070 t18835))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18224)
(.stop 159 t20045 t18224))
(.stop 127 t20569 t18201))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20044 t18225)
(.stop 191 t20045 t18225))
(.stop 127 t20569 t18202)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20046 t18224)
(.stop 359 t20047 t18224))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20048 t18225)
(.stop 127 t20049 t18225))
(.left false 656250000000000000000000000
(.stop 127 t20050 t18225)
(.stop 127 t20051 t18225))))
(.right false 214375000000000000000000000
(.stop 127 t20570 t18201)
(.stop 127 t20570 t18202))))
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18224)
(.stop 191 t20053 t18224))
(.stop 159 t20571 t18201))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20052 t18225)
(.stop 191 t20053 t18225))
(.stop 159 t20571 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t20056 t18224)
(.stop 159 t20057 t18224))
(.left false 718750000000000000000000000
(.stop 127 t20058 t18224)
(.stop 159 t20059 t18224)))
(.stop 127 t20572 t18201))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t20056 t18225)
(.stop 159 t20057 t18225))
(.left false 718750000000000000000000000
(.stop 159 t20058 t18225)
(.stop 159 t20059 t18225)))
(.stop 159 t20572 t18202)))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20044 t19020)
(.stop 191 t20045 t19020))
(.left true 482905273437500000000000000
(.stop 159 t20044 t19021)
(.stop 255 t20045 t19021)))
(.right false 300125000000000000000000000
(.stop 159 t20569 t18208)
(.stop 191 t20569 t18209)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t20048 t19020)
(.stop 159 t20049 t19020))
(.left false 656250000000000000000000000
(.stop 127 t20050 t19020)
(.stop 159 t20051 t19020)))
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t20048 t19021)
(.stop 191 t20049 t19021))
(.left false 656250000000000000000000000
(.stop 159 t20050 t19021)
(.stop 159 t20051 t19021))))
(.right false 300125000000000000000000000
(.stop 127 t20570 t18208)
(.stop 159 t20570 t18209))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20052 t19020)
(.stop 255 t20053 t19020))
(.left true 482905273437500000000000000
(.stop 159 t20052 t19021)
(.stop 319 t20053 t19021)))
(.right false 300125000000000000000000000
(.stop 191 t20571 t18208)
(.right true 193437500000000000000000000
(.stop 127 t20571 t18236)
(.stop 127 t20571 t18237))))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t20056 t19020)
(.stop 191 t20057 t19020))
(.left false 718750000000000000000000000
(.stop 159 t20058 t19020)
(.stop 159 t20059 t19020)))
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t20056 t19021)
(.stop 191 t20057 t19021))
(.left false 718750000000000000000000000
(.stop 191 t20058 t19021)
(.stop 191 t20059 t19021))))
(.right false 300125000000000000000000000
(.stop 159 t20572 t18208)
(.stop 191 t20572 t18209))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20060 t18224)
(.stop 95 t20061 t18224))
(.left true 663256835937500000000000000
(.stop 159 t20060 t18225)
(.stop 95 t20061 t18225)))
(.stop 95 t20573 t18199))
(.right true 163750000000000000000000000
(.stop 95 t20064 t18198)
(.stop 63 t20064 t18199)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t18224)
(.stop 127 t20066 t18224))
(.stop 127 t20067 t18224))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t18225)
(.stop 159 t20066 t18225))
(.stop 127 t20067 t18225)))
(.right false 214375000000000000000000000
(.stop 95 t20574 t18201)
(.stop 95 t20574 t18202)))
(.right true 163750000000000000000000000
(.stop 127 t20070 t18198)
(.stop 63 t20070 t18199))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t20062 t18204)
(.stop 359 t20063 t18204))
(.stop 159 t20061 t18204))
(.stop 127 t20573 t18206))
(.right true 163750000000000000000000000
(.stop 95 t20064 t18204)
(.stop 63 t20064 t18206)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t20065 t19020)
(.stop 159 t20066 t19020))
(.left false 718750000000000000000000000
(.stop 159 t20065 t19021)
(.stop 159 t20066 t19021)))
(.left false 718750000000000000000000000
(.stop 127 t20068 t18204)
(.stop 159 t20069 t18204)))
(.stop 255 t20574 t18206))
(.right true 163750000000000000000000000
(.stop 159 t20070 t18204)
(.stop 95 t20070 t18206))))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t20133 t18834)
(.stop 63 t20134 t18834))
(.left false 562500000000000000000000000
(.stop 63 t20133 t18873)
(.stop 95 t20134 t18873)))
(.stop 47 t20135 t18874))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t20138 t18834)
(.left true 942089843750000000000000000
(.stop 63 t20142 t18834)
(.stop 47 t20143 t18834)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20140 t18873)
(.stop 47 t20141 t18873))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t20142 t18837)
(.stop 47 t20143 t18837))
(.left true 942089843750000000000000000
(.stop 63 t20142 t18840)
(.stop 47 t20143 t18840)))))
(.stop 95 t20144 t18874))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20028 t18241)
(.left false 531250000000000000000000000
(.stop 127 t20075 t18241)
(.stop 191 t20076 t18241)))
(.right true 193437500000000000000000000
(.stop 159 t20020 t18252)
(.stop 127 t20020 t18322)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 127 t20077 t18241)
(.stop 159 t20078 t18241))
(.stop 255 t20031 t18241))
(.left true 568334960937500000000000000
(.stop 127 t20030 t18242)
(.stop 95 t20031 t18242))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.right false 385875000000000000000000000
(.stop 159 t20026 t19035)
(.stop 191 t20026 t19036))
(.left false 593750000000000000000000000
(.stop 255 t20032 t18241)
(.right false 385875000000000000000000000
(.stop 159 t20033 t19035)
(.stop 191 t20033 t19036))))
(.right true 193437500000000000000000000
(.stop 255 t20022 t18252)
(.stop 127 t20022 t18322)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 255 t20034 t18241)
(.right false 385875000000000000000000000
(.stop 159 t20035 t19035)
(.stop 191 t20035 t19036)))
(.left false 593750000000000000000000000
(.stop 191 t20036 t18241)
(.right false 385875000000000000000000000
(.stop 159 t20037 t19035)
(.stop 159 t20037 t19036))))
(.right true 193437500000000000000000000
(.stop 159 t20023 t18252)
(.stop 95 t20023 t18322)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 159 t20073 t18244)
(.stop 191 t20074 t18244))
(.left false 531250000000000000000000000
(.stop 191 t20075 t18244)
(.stop 255 t20076 t18244)))
(.right true 193437500000000000000000000
(.stop 255 t20020 t18250)
(.stop 127 t20020 t18251)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 159 t20077 t18244)
(.stop 255 t20078 t18244))
(.left false 531250000000000000000000000
(.stop 127 t20079 t18244)
(.stop 191 t20080 t18244)))
(.left true 568334960937500000000000000
(.stop 159 t20030 t18245)
(.stop 95 t20031 t18245))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 191 t20083 t18244)
(.stop 255 t20084 t18244))
(.left false 593750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t20032 t20575)
(.stop 191 t20032 t20576))
(.right false 471625000000000000000000000
(.stop 191 t20033 t20575)
(.stop 255 t20033 t20576))))
(.right true 193437500000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20026 t18250)
(.stop 159 t20027 t18250))
(.stop 127 t20022 t18251)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t20034 t20575)
(.stop 191 t20034 t20576))
(.right false 471625000000000000000000000
(.stop 255 t20035 t20575)
(.stop 255 t20035 t20576)))
(.left false 593750000000000000000000000
(.stop 319 t20036 t18244)
(.right false 471625000000000000000000000
(.stop 191 t20037 t20575)
(.stop 255 t20037 t20576))))
(.left true 568334960937500000000000000
(.stop 255 t20024 t18245)
(.stop 159 t20025 t18245))))))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t20038 t18241)
(.stop 95 t20038 t18242))
(.stop 95 t20039 t18240))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t20087 t18244)
(.stop 95 t20088 t18244))
(.stop 95 t20038 t18245))
(.stop 95 t20039 t18243)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 127 t20089 t18241)
(.stop 159 t20090 t18241))
(.stop 127 t20043 t18241))
(.stop 95 t20040 t18242))
(.stop 95 t20041 t18240))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t20089 t18244)
(.stop 191 t20090 t18244))
(.stop 127 t20043 t18244))
(.stop 127 t20040 t18245))
(.stop 127 t20041 t18243)))))
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 191 t20073 t18264)
(.stop 255 t20074 t18264))
(.left false 531250000000000000000000000
(.stop 255 t20075 t18264)
(.right false 557375000000000000000000000
(.stop 191 t20076 t20577)
(.stop 255 t20076 t20578))))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 159 t20028 t18323)
(.stop 127 t20028 t18324))
(.stop 319 t20029 t18265)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 191 t20073 t18268)
(.stop 255 t20074 t18268))
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t20075 t20579)
(.stop 255 t20075 t20580))
(.right false 643125000000000000000000000
(.stop 255 t20076 t20579)
(.stop 319 t20076 t20580))))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 191 t20028 t18908)
(.stop 127 t20028 t18909))
(.left false 531250000000000000000000000
(.stop 159 t20075 t18269)
(.stop 191 t20076 t18269)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 255 t20077 t18264)
(.right false 557375000000000000000000000
(.stop 191 t20078 t20577)
(.stop 191 t20078 t20578)))
(.left false 531250000000000000000000000
(.stop 159 t20079 t18264)
(.stop 319 t20080 t18264)))
(.left true 568334960937500000000000000
(.stop 191 t20030 t18265)
(.stop 127 t20031 t18265)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t20077 t20579)
(.stop 191 t20077 t20580))
(.right false 643125000000000000000000000
(.stop 255 t20078 t20579)
(.stop 319 t20078 t20580)))
(.left false 531250000000000000000000000
(.stop 255 t20079 t18268)
(.right false 643125000000000000000000000
(.stop 191 t20080 t20579)
(.stop 255 t20080 t20580))))
(.left true 568334960937500000000000000
(.stop 319 t20030 t18269)
(.stop 159 t20031 t18269)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t20083 t18264)
(.stop 255 t20084 t18264))
(.left false 593750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20032 t20577)
(.stop 255 t20032 t20578))
(.right false 557375000000000000000000000
(.stop 255 t20033 t20577)
(.stop 255 t20033 t20578))))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 191 t20026 t18323)
(.stop 127 t20026 t18324))
(.right true 193437500000000000000000000
(.stop 191 t20027 t18323)
(.stop 127 t20027 t18324))))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 593750000000000000000000000
(.stop 255 t20083 t18268)
(.stop 255 t20084 t18268))
(.left false 593750000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t20032 t20579)
(.stop 319 t20032 t20580))
(.right false 643125000000000000000000000
(.stop 319 t20033 t20579)
(.stop 319 t20033 t20580))))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 255 t20026 t18908)
(.stop 159 t20026 t18909))
(.right true 193437500000000000000000000
(.stop 255 t20027 t18908)
(.stop 127 t20027 t18909)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20034 t20577)
(.stop 255 t20034 t20578))
(.right false 557375000000000000000000000
(.stop 255 t20035 t20577)
(.stop 319 t20035 t20578)))
(.left false 593750000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t20036 t20577)
(.stop 255 t20036 t20578))
(.right false 557375000000000000000000000
(.stop 255 t20037 t20577)
(.stop 255 t20037 t20578))))
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 159 t20024 t18323)
(.stop 95 t20024 t18324))
(.stop 159 t20025 t18265)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t20034 t20579)
(.left true 546087646484375000000000000
(.stop 255 t20097 t20580)
(.stop 255 t20098 t20580)))
(.right false 643125000000000000000000000
(.left true 546087646484375000000000000
(.stop 255 t20099 t20579)
(.stop 255 t20100 t20579))
(.left true 546087646484375000000000000
(.stop 319 t20099 t20580)
(.stop 319 t20100 t20580))))
(.left false 593750000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t20036 t20579)
(.left true 591175537109375000000000000
(.stop 255 t20581 t20580)
(.stop 191 t20582 t20580)))
(.right false 643125000000000000000000000
(.stop 359 t20037 t20579)
(.left true 591175537109375000000000000
(.stop 255 t20103 t20580)
(.stop 255 t20104 t20580)))))
(.left true 568334960937500000000000000
(.left false 593750000000000000000000000
(.stop 191 t20034 t18269)
(.stop 191 t20035 t18269))
(.stop 191 t20025 t18269))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20087 t18264)
(.stop 95 t20088 t18264))
(.stop 95 t20038 t18265))
(.left true 663256835937500000000000000
(.right true 163750000000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t20105 t18268)
(.stop 159 t20106 t18268))
(.stop 95 t20087 t18269))
(.stop 255 t20088 t18263)))
(.right false 600250000000000000000000000
(.stop 95 t20039 t18262)
(.stop 95 t20039 t18263)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t20089 t18264)
(.stop 255 t20090 t18264))
(.stop 159 t20043 t18264))
(.stop 159 t20040 t18265))
(.left true 663256835937500000000000000
(.right true 163750000000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t20089 t18268)
(.stop 319 t20090 t18268))
(.stop 127 t20042 t18269))
(.right true 163750000000000000000000000
(.stop 191 t20043 t18268)
(.stop 95 t20043 t18269))))
(.right false 600250000000000000000000000
(.stop 159 t20041 t18262)
(.stop 255 t20041 t18263))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.right false 385875000000000000000000000
(.stop 191 t20044 t19035)
(.stop 191 t20044 t19036))
(.right false 385875000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t20071 t19035)
(.stop 191 t20072 t19035))
(.left false 656250000000000000000000000
(.stop 191 t20071 t19036)
(.stop 191 t20072 t19036))))
(.right true 193437500000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20569 t18854)
(.stop 159 t20569 t18855))
(.stop 127 t20569 t18322)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20048 t19035)
(.stop 255 t20048 t19036))
(.right false 385875000000000000000000000
(.stop 255 t20049 t19035)
(.stop 255 t20049 t19036)))
(.left false 656250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20050 t19035)
(.stop 191 t20050 t19036))
(.right false 385875000000000000000000000
(.stop 191 t20051 t19035)
(.stop 255 t20051 t19036))))
(.right true 193437500000000000000000000
(.stop 255 t20570 t18252)
(.stop 95 t20570 t18322))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 385875000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20052 t19035)
(.stop 319 t20053 t19035))
(.left true 482905273437500000000000000
(.stop 191 t20052 t19036)
(.stop 359 t20053 t19036)))
(.right true 193437500000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20571 t18854)
(.stop 159 t20571 t18855))
(.stop 127 t20571 t18322)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.right false 385875000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t20056 t19035)
(.stop 255 t20057 t19035))
(.left false 718750000000000000000000000
(.stop 255 t20056 t19036)
(.stop 255 t20057 t19036)))
(.left false 718750000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20058 t19035)
(.stop 255 t20058 t19036))
(.right false 385875000000000000000000000
(.stop 191 t20059 t19035)
(.stop 255 t20059 t19036))))
(.right true 193437500000000000000000000
(.stop 255 t20572 t18252)
(.stop 127 t20572 t18322)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 656250000000000000000000000
(.stop 255 t20123 t18244)
(.stop 191 t20124 t18244))
(.left false 656250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20071 t20575)
(.stop 255 t20071 t20576))
(.right false 471625000000000000000000000
(.stop 255 t20072 t20575)
(.stop 255 t20072 t20576))))
(.right true 193437500000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20044 t18250)
(.stop 191 t20045 t18250))
(.stop 127 t20569 t18251)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20052 t18244)
(.left false 718750000000000000000000000
(.stop 319 t20054 t18244)
(.stop 255 t20055 t18244)))
(.right true 193437500000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20052 t18250)
(.stop 191 t20053 t18250))
(.stop 127 t20571 t18251))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20048 t20575)
(.stop 255 t20048 t20576))
(.right false 471625000000000000000000000
(.stop 255 t20049 t20575)
(.stop 319 t20049 t20576)))
(.left false 656250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20050 t20575)
(.stop 255 t20050 t20576))
(.right false 471625000000000000000000000
(.stop 255 t20051 t20575)
(.stop 255 t20051 t20576))))
(.right true 193437500000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20046 t18250)
(.stop 127 t20047 t18250))
(.stop 127 t20570 t18251)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20056 t20575)
(.stop 255 t20056 t20576))
(.right false 471625000000000000000000000
(.stop 255 t20057 t20575)
(.stop 255 t20057 t20576)))
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20058 t20575)
(.stop 255 t20058 t20576))
(.right false 471625000000000000000000000
(.stop 255 t20059 t20575)
(.stop 255 t20059 t20576))))
(.right true 193437500000000000000000000
(.stop 255 t20572 t18250)
(.stop 127 t20572 t18251))))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 191 t20062 t18241)
(.stop 319 t20063 t18241))
(.stop 191 t20061 t18241))
(.stop 127 t20573 t18242))
(.right true 163750000000000000000000000
(.stop 127 t20064 t18241)
(.stop 63 t20064 t18242)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t20065 t19035)
(.stop 191 t20065 t19036))
(.right false 385875000000000000000000000
(.stop 191 t20066 t19035)
(.stop 191 t20066 t19036)))
(.left false 718750000000000000000000000
(.stop 159 t20068 t18241)
(.stop 159 t20069 t18241)))
(.stop 191 t20574 t18242))
(.right true 163750000000000000000000000
(.stop 191 t20070 t18241)
(.stop 95 t20070 t18242))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 255 t20062 t18244)
(.stop 319 t20063 t18244))
(.stop 255 t20061 t18244))
(.stop 159 t20573 t18245))
(.right true 163750000000000000000000000
(.stop 127 t20064 t18244)
(.stop 95 t20064 t18245)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t20065 t20575)
(.stop 255 t20065 t20576))
(.right false 471625000000000000000000000
(.stop 255 t20066 t20575)
(.stop 255 t20066 t20576)))
(.left false 718750000000000000000000000
(.stop 159 t20068 t18244)
(.stop 191 t20069 t18244)))
(.stop 255 t20574 t18245))
(.right true 163750000000000000000000000
(.stop 255 t20070 t18244)
(.stop 95 t20070 t18245))))))
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 656250000000000000000000000
(.stop 255 t20123 t18264)
(.stop 255 t20124 t18264))
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20071 t20577)
(.stop 255 t20071 t20578))
(.right false 557375000000000000000000000
(.stop 255 t20072 t20577)
(.stop 255 t20072 t20578))))
(.right true 193437500000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20044 t18323)
(.stop 191 t20045 t18323))
(.stop 127 t20569 t18324)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20052 t18264)
(.left false 718750000000000000000000000
(.stop 319 t20054 t18264)
(.stop 255 t20055 t18264)))
(.right true 193437500000000000000000000
(.stop 359 t20571 t18323)
(.stop 127 t20571 t18324))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.left false 656250000000000000000000000
(.stop 255 t20123 t18268)
(.stop 255 t20124 t18268))
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t20071 t20579)
(.stop 319 t20071 t20580))
(.stop 359 t20072 t18268)))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 191 t20044 t18908)
(.stop 127 t20044 t18909))
(.right true 193437500000000000000000000
(.stop 255 t20045 t18908)
(.stop 127 t20045 t18909))))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t20052 t18268)
(.left false 718750000000000000000000000
(.stop 255 t20054 t18268)
(.stop 255 t20055 t18268)))
(.right true 193437500000000000000000000
(.stop 359 t20571 t18908)
(.stop 159 t20571 t18909)))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 319 t20048 t20577)
(.left true 546087646484375000000000000
(.stop 255 t20125 t20578)
(.stop 255 t20126 t20578)))
(.right false 557375000000000000000000000
(.stop 319 t20049 t20577)
(.stop 359 t20049 t20578)))
(.left false 656250000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20050 t20577)
(.stop 319 t20050 t20578))
(.right false 557375000000000000000000000
(.stop 255 t20051 t20577)
(.stop 319 t20051 t20578))))
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t20046 t18323)
(.stop 127 t20046 t18324))
(.stop 255 t20047 t18265)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.left true 546087646484375000000000000
(.stop 255 t20125 t20579)
(.stop 255 t20126 t20579))
(.left true 546087646484375000000000000
(.stop 255 t20125 t20580)
(.stop 319 t20126 t20580)))
(.right false 643125000000000000000000000
(.stop 359 t20049 t20579)
(.left true 546087646484375000000000000
(.stop 255 t20127 t20580)
(.stop 255 t20128 t20580))))
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.left true 591175537109375000000000000
(.stop 255 t20129 t20579)
(.stop 255 t20130 t20579))
(.left true 591175537109375000000000000
(.stop 319 t20129 t20580)
(.stop 255 t20130 t20580)))
(.right false 643125000000000000000000000
(.stop 319 t20051 t20579)
(.stop 319 t20051 t20580))))
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t20046 t18908)
(.stop 127 t20046 t18909))
(.stop 255 t20047 t18269))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 319 t20056 t20577)
(.stop 319 t20056 t20578))
(.right false 557375000000000000000000000
(.stop 255 t20057 t20577)
(.stop 255 t20057 t20578)))
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20058 t20577)
(.stop 255 t20058 t20578))
(.right false 557375000000000000000000000
(.stop 255 t20059 t20577)
(.stop 255 t20059 t20578))))
(.left true 568334960937500000000000000
(.stop 319 t20583 t18265)
(.stop 255 t20584 t18265)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t20056 t20579)
(.stop 319 t20056 t20580))
(.stop 359 t20057 t18268))
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t20058 t20579)
(.stop 319 t20058 t20580))
(.right false 643125000000000000000000000
(.stop 255 t20059 t20579)
(.stop 255 t20059 t20580))))
(.left true 568334960937500000000000000
(.stop 255 t20583 t18269)
(.stop 255 t20584 t18269))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 319 t20062 t18264)
(.right false 557375000000000000000000000
(.stop 191 t20063 t20577)
(.stop 255 t20063 t20578)))
(.stop 255 t20061 t18264))
(.stop 191 t20573 t18265))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t20062 t20579)
(.stop 255 t20062 t20580))
(.right false 643125000000000000000000000
(.stop 255 t20063 t20579)
(.stop 255 t20063 t20580)))
(.stop 319 t20061 t18268))
(.stop 255 t20573 t18269)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20131 t18262)
(.stop 95 t20132 t18262))
(.left true 767670898437500000000000000
(.stop 191 t20131 t18263)
(.stop 95 t20132 t18263))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 557375000000000000000000000
(.stop 255 t20065 t20577)
(.stop 255 t20065 t20578))
(.stop 359 t20066 t18264))
(.left false 718750000000000000000000000
(.stop 159 t20068 t18264)
(.stop 191 t20069 t18264)))
(.stop 255 t20574 t18265))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t20065 t20579)
(.stop 255 t20065 t20580))
(.stop 319 t20066 t18268))
(.left false 718750000000000000000000000
(.stop 191 t20068 t18268)
(.stop 191 t20069 t18268)))
(.stop 319 t20574 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t20070 t18264)
(.stop 95 t20070 t18265))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.stop 159 t20121 t18268)
(.stop 95 t20121 t18269))
(.stop 127 t20122 t18263))))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t20133 t18875)
(.left true 942089843750000000000000000
(.stop 63 t20136 t18875)
(.stop 47 t20137 t18875)))
(.left false 562500000000000000000000000
(.stop 95 t20133 t18876)
(.left true 942089843750000000000000000
(.stop 63 t20136 t18876)
(.stop 47 t20137 t18876))))
(.right false 514500000000000000000000000
(.stop 47 t20135 t18875)
(.stop 47 t20135 t18876)))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20140 t18875)
(.stop 47 t20141 t18875))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t20142 t18240)
(.stop 95 t20142 t18243))
(.stop 63 t20143 t18875)))
(.stop 47 t20144 t18875))
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20140 t18876)
(.stop 47 t20141 t18876))
(.left true 942089843750000000000000000
(.stop 127 t20142 t18876)
(.stop 63 t20143 t18876)))
(.stop 47 t20144 t18876)))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20145 t18212)
(.right false 42875000000000000000000000
(.stop 95 t20145 t18218)
(.stop 127 t20145 t18219)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20146 t18212)
(.left false 812500000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t20585 t18218)
(.stop 127 t20585 t18219))
(.right false 42875000000000000000000000
(.stop 95 t20586 t18218)
(.stop 127 t20586 t18219))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20147 t18212)
(.stop 127 t20148 t18212))
(.left true 372558593750000000000000000
(.stop 159 t20147 t18214)
(.right false 42875000000000000000000000
(.stop 95 t20148 t18218)
(.stop 95 t20148 t18219))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20149 t18212)
(.stop 127 t20150 t18212))
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.stop 95 t20149 t18218)
(.stop 95 t20149 t18219))
(.right false 42875000000000000000000000
(.stop 95 t20150 t18218)
(.stop 95 t20150 t18219)))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20145 t18300)
(.right true 193437500000000000000000000
(.stop 95 t20145 t18220)
(.stop 127 t20145 t18221)))
(.right true 163750000000000000000000000
(.stop 95 t20145 t18301)
(.right true 193437500000000000000000000
(.stop 95 t20145 t18222)
(.stop 159 t20145 t18223))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20146 t18195)
(.right false 128625000000000000000000000
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20585 t18220)
(.stop 127 t20585 t18221))
(.right true 193437500000000000000000000
(.stop 95 t20586 t18220)
(.stop 127 t20586 t18221)))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20585 t18222)
(.stop 127 t20585 t18223))
(.right true 193437500000000000000000000
(.stop 95 t20586 t18222)
(.stop 127 t20586 t18223)))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20147 t18300)
(.stop 127 t20148 t18300))
(.left true 372558593750000000000000000
(.stop 95 t20147 t18301)
(.stop 127 t20148 t18301)))
(.right false 128625000000000000000000000
(.stop 159 t20151 t18300)
(.stop 159 t20151 t18301)))
(.left false 812500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18196)
(.stop 127 t20148 t18196))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20147 t18222)
(.stop 127 t20147 t18223))
(.stop 127 t20148 t18197)))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20149 t18196)
(.stop 127 t20150 t18196))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20149 t18222)
(.stop 127 t20149 t18223))
(.stop 127 t20150 t18197))))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20152 t18212)
(.right false 42875000000000000000000000
(.stop 95 t20152 t18218)
(.stop 127 t20152 t18219)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20153 t18212)
(.left false 937500000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t20587 t18218)
(.stop 127 t20587 t18219))
(.right false 42875000000000000000000000
(.stop 95 t20588 t18218)
(.stop 127 t20588 t18219))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20154 t18212)
(.stop 127 t20155 t18212))
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.stop 95 t20154 t18218)
(.stop 95 t20154 t18219))
(.right false 42875000000000000000000000
(.stop 95 t20155 t18218)
(.stop 95 t20155 t18219))))
(.right true 163750000000000000000000000
(.stop 159 t20156 t18212)
(.right false 42875000000000000000000000
(.stop 127 t20156 t18218)
(.left true 372558593750000000000000000
(.stop 95 t20158 t18219)
(.stop 95 t20159 t18219)))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20152 t18300)
(.right true 193437500000000000000000000
(.stop 95 t20152 t18220)
(.stop 127 t20152 t18221)))
(.right true 163750000000000000000000000
(.stop 95 t20152 t18301)
(.right true 193437500000000000000000000
(.stop 95 t20152 t18222)
(.stop 127 t20152 t18223))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20153 t18195)
(.right false 128625000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20587 t18220)
(.stop 95 t20587 t18221))
(.right true 193437500000000000000000000
(.stop 95 t20588 t18220)
(.stop 95 t20588 t18221)))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20587 t18222)
(.stop 127 t20587 t18223))
(.right true 193437500000000000000000000
(.stop 95 t20588 t18222)
(.stop 127 t20588 t18223)))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t20157 t18300)
(.stop 127 t20157 t18301))
(.right false 128625000000000000000000000
(.stop 127 t20156 t18300)
(.stop 127 t20156 t18301)))
(.left false 937500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20154 t18196)
(.stop 127 t20155 t18196))
(.left true 372558593750000000000000000
(.stop 159 t20154 t18197)
(.stop 127 t20155 t18197)))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20158 t18196)
(.stop 127 t20159 t18196))
(.left true 372558593750000000000000000
(.stop 127 t20158 t18197)
(.stop 127 t20159 t18197)))))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20145 t18224)
(.right true 193437500000000000000000000
(.stop 95 t20145 t18230)
(.left false 812500000000000000000000000
(.stop 127 t20589 t18232)
(.stop 127 t20590 t18232))))
(.right true 163750000000000000000000000
(.stop 95 t20145 t18225)
(.right true 193437500000000000000000000
(.stop 127 t20145 t18226)
(.left false 812500000000000000000000000
(.stop 159 t20589 t18227)
(.stop 159 t20590 t18227)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20146 t18224)
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20585 t18230)
(.stop 159 t20585 t18232))
(.right true 193437500000000000000000000
(.stop 127 t20586 t18230)
(.stop 159 t20586 t18232))))
(.right true 163750000000000000000000000
(.stop 127 t20146 t18225)
(.right true 193437500000000000000000000
(.stop 159 t20146 t18226)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t20591 t18227)
(.stop 127 t20592 t18227))
(.stop 191 t20586 t18227)))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t20593 t18224)
(.stop 159 t20151 t18224))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20147 t18230)
(.stop 127 t20147 t18232))
(.stop 159 t20148 t18201))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20149 t18230)
(.stop 127 t20149 t18232))
(.stop 159 t20150 t18201))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t20593 t18225)
(.stop 159 t20151 t18225))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20147 t18226)
(.stop 127 t20147 t18227))
(.stop 191 t20148 t18202))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20149 t18226)
(.stop 127 t20149 t18227))
(.stop 255 t20150 t18202)))))))
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20152 t18224)
(.right true 193437500000000000000000000
(.stop 95 t20152 t18230)
(.stop 159 t20152 t18232)))
(.right true 163750000000000000000000000
(.stop 95 t20152 t18225)
(.right true 193437500000000000000000000
(.stop 95 t20152 t18226)
(.stop 255 t20152 t18227))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20153 t18224)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20587 t18230)
(.stop 127 t20587 t18232))
(.right true 193437500000000000000000000
(.stop 95 t20588 t18230)
(.stop 127 t20588 t18232))))
(.right true 163750000000000000000000000
(.stop 127 t20153 t18225)
(.right true 193437500000000000000000000
(.stop 127 t20153 t18226)
(.left false 937500000000000000000000000
(.stop 159 t20587 t18227)
(.stop 159 t20588 t18227)))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t20157 t18224)
(.stop 127 t20156 t18224))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20154 t18230)
(.stop 127 t20154 t18232))
(.stop 159 t20155 t18201))
(.left true 372558593750000000000000000
(.stop 191 t20158 t18201)
(.stop 159 t20159 t18201))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t20157 t18225)
(.stop 127 t20156 t18225))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20154 t18226)
(.stop 127 t20154 t18227))
(.stop 191 t20155 t18202))
(.right true 193437500000000000000000000
(.stop 127 t20156 t18226)
(.stop 159 t20156 t18227))))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20145 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20145 t18238)
(.left false 812500000000000000000000000
(.stop 191 t20589 t18239)
(.stop 159 t20590 t18239)))
(.right true 193437500000000000000000000
(.stop 127 t20145 t18236)
(.left false 812500000000000000000000000
(.stop 191 t20589 t18237)
(.stop 191 t20590 t18237)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20146 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t20146 t18238)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t20591 t18239)
(.stop 159 t20592 t18239))
(.stop 191 t20586 t18239)))
(.right true 193437500000000000000000000
(.stop 159 t20146 t18236)
(.left false 812500000000000000000000000
(.stop 255 t20585 t18237)
(.stop 191 t20586 t18237)))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20147 t18204)
(.stop 191 t20148 t18204))
(.left true 372558593750000000000000000
(.stop 127 t20149 t18204)
(.stop 159 t20150 t18204)))
(.right false 300125000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20147 t18238)
(.stop 159 t20147 t18239))
(.stop 255 t20148 t18208))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20149 t18238)
(.stop 127 t20149 t18239))
(.stop 191 t20150 t18208)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20147 t18236)
(.stop 159 t20147 t18237))
(.stop 191 t20148 t18209))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20149 t18236)
(.stop 127 t20149 t18237))
(.stop 159 t20150 t18209)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20152 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20152 t18238)
(.stop 359 t20152 t18239))
(.right true 193437500000000000000000000
(.stop 127 t20152 t18236)
(.stop 255 t20152 t18237))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20153 t18204)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20153 t18238)
(.left false 937500000000000000000000000
(.stop 159 t20587 t18239)
(.stop 159 t20588 t18239)))
(.right true 193437500000000000000000000
(.stop 127 t20153 t18236)
(.left false 937500000000000000000000000
(.stop 159 t20587 t18237)
(.stop 159 t20588 t18237)))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20157 t19020)
(.stop 159 t20157 t19021))
(.stop 191 t20156 t18204))
(.right false 300125000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20154 t18238)
(.stop 127 t20154 t18239))
(.stop 159 t20155 t18208))
(.right true 193437500000000000000000000
(.stop 127 t20156 t18238)
(.stop 159 t20156 t18239)))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 191 t20154 t18209)
(.stop 159 t20155 t18209))
(.right true 193437500000000000000000000
(.stop 127 t20156 t18236)
(.stop 159 t20156 t18237))))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20145 t18241)
(.right true 193437500000000000000000000
(.stop 159 t20145 t18252)
(.right false 385875000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t20589 t18253)
(.stop 191 t20590 t18253))
(.stop 319 t20145 t18254))))
(.right true 163750000000000000000000000
(.stop 127 t20152 t18241)
(.right true 193437500000000000000000000
(.stop 127 t20152 t18252)
(.right false 385875000000000000000000000
(.stop 255 t20152 t18253)
(.stop 255 t20152 t18254)))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20145 t18244)
(.right true 193437500000000000000000000
(.stop 127 t20145 t18250)
(.right false 471625000000000000000000000
(.stop 255 t20145 t18320)
(.stop 191 t20145 t18321))))
(.right true 163750000000000000000000000
(.stop 127 t20152 t18244)
(.right true 193437500000000000000000000
(.stop 127 t20152 t18250)
(.right false 471625000000000000000000000
(.stop 191 t20152 t18320)
(.stop 159 t20152 t18321))))))
(.left false 875000000000000000000000000
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20146 t18241)
(.right true 193437500000000000000000000
(.stop 255 t20146 t18252)
(.right false 385875000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t20585 t18253)
(.stop 159 t20586 t18253))
(.left false 812500000000000000000000000
(.stop 191 t20585 t18254)
(.stop 159 t20586 t18254)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t20160 t18241)
(.left false 812500000000000000000000000
(.stop 159 t20148 t18241)
(.stop 159 t20150 t18241)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 255 t20160 t18252)
(.left false 812500000000000000000000000
(.stop 255 t20147 t18322)
(.stop 191 t20149 t18322)))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t20148 t18252)
(.stop 159 t20148 t18322))
(.right true 193437500000000000000000000
(.stop 159 t20150 t18252)
(.stop 159 t20150 t18322))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20146 t18244)
(.right true 193437500000000000000000000
(.stop 191 t20146 t18250)
(.left false 812500000000000000000000000
(.stop 255 t20585 t18251)
(.stop 191 t20586 t18251))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t20160 t18244)
(.left false 812500000000000000000000000
(.stop 159 t20148 t18244)
(.stop 159 t20150 t18244)))
(.left true 372558593750000000000000000
(.left false 812500000000000000000000000
(.stop 255 t20147 t18245)
(.stop 191 t20149 t18245))
(.left false 812500000000000000000000000
(.stop 191 t20148 t18245)
(.stop 159 t20150 t18245))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20153 t18241)
(.right true 193437500000000000000000000
(.stop 159 t20153 t18252)
(.right false 385875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t20587 t18253)
(.stop 159 t20588 t18253))
(.stop 255 t20153 t18254))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t20157 t18241)
(.stop 159 t20156 t18241))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 191 t20157 t18252)
(.left true 372558593750000000000000000
(.stop 159 t20154 t18322)
(.stop 159 t20155 t18322)))
(.right true 193437500000000000000000000
(.stop 159 t20156 t18252)
(.left true 372558593750000000000000000
(.stop 159 t20158 t18322)
(.stop 127 t20159 t18322))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20153 t18244)
(.right true 193437500000000000000000000
(.stop 159 t20153 t18250)
(.left false 937500000000000000000000000
(.stop 191 t20587 t18251)
(.stop 159 t20588 t18251))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20161 t18244)
(.stop 191 t20162 t18244))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t20161 t18250)
(.stop 191 t20161 t18251))
(.left false 937500000000000000000000000
(.stop 159 t20155 t18245)
(.stop 159 t20159 t18245))))))))
(.left true 215937500000000000000000000
(.left false 875000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20145 t18264)
(.right true 193437500000000000000000000
(.stop 127 t20145 t18323)
(.stop 255 t20145 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t20145 t18268)
(.stop 255 t20145 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20152 t18264)
(.right true 193437500000000000000000000
(.stop 127 t20152 t18323)
(.stop 191 t20152 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t20152 t18268)
(.stop 191 t20152 t18269))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20146 t18264)
(.right true 193437500000000000000000000
(.stop 159 t20146 t18323)
(.stop 255 t20146 t18324)))
(.right true 163750000000000000000000000
(.stop 159 t20146 t18268)
(.left true 258652343750000000000000000
(.stop 159 t20594 t18269)
(.stop 191 t20595 t18269))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20160 t18264)
(.left false 812500000000000000000000000
(.stop 159 t20147 t18265)
(.stop 159 t20149 t18265)))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t20148 t18264)
(.stop 159 t20150 t18264))
(.left false 812500000000000000000000000
(.stop 159 t20148 t18265)
(.stop 159 t20150 t18265))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20160 t18268)
(.stop 255 t20160 t18269))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t20148 t18268)
(.stop 159 t20150 t18268))
(.left false 812500000000000000000000000
(.stop 159 t20148 t18269)
(.stop 159 t20150 t18269))))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20153 t18264)
(.right true 193437500000000000000000000
(.stop 127 t20153 t18323)
(.stop 191 t20153 t18324)))
(.right true 163750000000000000000000000
(.stop 127 t20153 t18268)
(.stop 191 t20153 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20161 t18264)
(.stop 159 t20162 t18264))
(.left true 372558593750000000000000000
(.stop 191 t20161 t18265)
(.stop 191 t20162 t18265)))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t20161 t18268)
(.stop 159 t20162 t18268))
(.left true 372558593750000000000000000
(.stop 159 t20161 t18269)
(.stop 159 t20162 t18269)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 781250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20166 t19030)
(.stop 127 t20167 t19030))
(.left true 482905273437500000000000000
(.stop 95 t20164 t19030)
(.stop 127 t20165 t19030)))
(.left false 781250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20166 t19031)
(.stop 127 t20167 t19031))
(.left true 482905273437500000000000000
(.stop 95 t20164 t19031)
(.stop 127 t20165 t19031))))
(.right false 42875000000000000000000000
(.stop 127 t20358 t18218)
(.stop 127 t20358 t18219)))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 781250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20168 t19030)
(.stop 127 t20171 t19030))
(.left true 568334960937500000000000000
(.left true 546087646484375000000000000
(.stop 127 t20169 t19030)
(.stop 159 t20170 t19030))
(.left true 591175537109375000000000000
(.left false 796875000000000000000000000
(.stop 127 t20596 t19030)
(.stop 127 t20597 t19030))
(.left false 796875000000000000000000000
(.stop 127 t20176 t19030)
(.stop 127 t20177 t19030)))))
(.left false 781250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20168 t19031)
(.stop 159 t20171 t19031))
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.stop 159 t20199 t19135)
(.stop 159 t20199 t19136))
(.left true 591175537109375000000000000
(.right false 64312500000000000000000000
(.stop 127 t20174 t19135)
(.stop 127 t20174 t19136))
(.right false 64312500000000000000000000
(.stop 127 t20175 t19135)
(.stop 127 t20175 t19136))))))
(.right false 42875000000000000000000000
(.stop 127 t20598 t18218)
(.stop 127 t20598 t18219))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20178 t19030)
(.stop 127 t20179 t19030))
(.left true 482905273437500000000000000
(.stop 95 t20180 t19030)
(.stop 127 t20181 t19030)))
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20178 t19031)
(.stop 127 t20179 t19031))
(.left true 482905273437500000000000000
(.stop 95 t20180 t19031)
(.stop 127 t20181 t19031))))
(.right false 42875000000000000000000000
(.stop 159 t20241 t18218)
(.right true 193437500000000000000000000
(.stop 95 t20241 t18272)
(.stop 95 t20241 t18273))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t19133)
(.stop 127 t20183 t19133))
(.left true 546087646484375000000000000
(.stop 127 t20182 t19134)
(.stop 127 t20183 t19134)))
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t20184 t19133)
(.stop 127 t20185 t19133))
(.left false 828125000000000000000000000
(.stop 127 t20184 t19134)
(.stop 127 t20185 t19134)))
(.left false 828125000000000000000000000
(.stop 127 t20186 t19030)
(.stop 159 t20187 t19030))))
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t19133)
(.stop 127 t20189 t19133))
(.left true 546087646484375000000000000
(.stop 127 t20188 t19134)
(.stop 127 t20189 t19134)))
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t20193 t19133)
(.stop 127 t20194 t19133))
(.left false 859375000000000000000000000
(.stop 127 t20193 t19134)
(.stop 127 t20194 t19134)))
(.left false 859375000000000000000000000
(.right false 21437500000000000000000000
(.stop 127 t20195 t19133)
(.stop 127 t20195 t19134))
(.right false 21437500000000000000000000
(.stop 127 t20196 t19133)
(.stop 127 t20196 t19134))))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20182 t19135)
(.stop 127 t20183 t19135))
(.stop 159 t20205 t19136))
(.right false 64312500000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t20206 t19135)
(.stop 159 t20207 t19135))
(.left true 591175537109375000000000000
(.stop 127 t20206 t19136)
(.stop 127 t20207 t19136))))
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20188 t19135)
(.stop 127 t20189 t19135))
(.stop 159 t20190 t19136))
(.right false 64312500000000000000000000
(.left true 591175537109375000000000000
(.left false 859375000000000000000000000
(.stop 127 t20193 t19135)
(.stop 127 t20194 t19135))
(.left false 859375000000000000000000000
(.stop 127 t20195 t19135)
(.stop 127 t20196 t19135)))
(.left true 591175537109375000000000000
(.stop 159 t20212 t19136)
(.stop 159 t20213 t19136))))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20599 t18918)
(.stop 95 t20599 t18919))
(.right true 193437500000000000000000000
(.stop 95 t20599 t18272)
(.stop 95 t20599 t18273))))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18300)
(.left false 781250000000000000000000000
(.stop 127 t20167 t18300)
(.stop 127 t20165 t18300)))
(.left true 482905273437500000000000000
(.stop 127 t20197 t18301)
(.left false 781250000000000000000000000
(.stop 127 t20167 t18301)
(.stop 127 t20165 t18301))))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20358 t18220)
(.stop 95 t20358 t18221))
(.right true 193437500000000000000000000
(.stop 127 t20358 t18222)
(.stop 95 t20358 t18223))))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right false 107187500000000000000000000
(.stop 127 t20168 t20600)
(.stop 127 t20168 t20601))
(.right false 107187500000000000000000000
(.stop 159 t20199 t20600)
(.stop 127 t20199 t20601)))
(.left false 781250000000000000000000000
(.right false 107187500000000000000000000
(.stop 127 t20171 t20600)
(.stop 127 t20171 t20601))
(.right false 107187500000000000000000000
(.stop 159 t20202 t20600)
(.stop 127 t20202 t20601))))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20168 t18301)
(.stop 255 t20199 t18301))
(.left false 781250000000000000000000000
(.stop 159 t20171 t18301)
(.stop 191 t20202 t18301))))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20598 t18220)
(.stop 95 t20598 t18221))
(.right true 193437500000000000000000000
(.stop 127 t20598 t18222)
(.stop 95 t20598 t18223)))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20178 t18300)
(.stop 127 t20179 t18300))
(.left true 482905273437500000000000000
(.stop 95 t20180 t18300)
(.stop 127 t20181 t18300)))
(.left false 843750000000000000000000000
(.stop 191 t20204 t18301)
(.stop 159 t20203 t18301)))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.right false 107187500000000000000000000
(.stop 159 t20205 t20600)
(.stop 159 t20205 t20601))
(.right false 107187500000000000000000000
(.stop 159 t20209 t20600)
(.stop 159 t20209 t20601)))
(.left true 568334960937500000000000000
(.right false 107187500000000000000000000
(.stop 159 t20190 t20600)
(.stop 127 t20190 t20601))
(.right false 107187500000000000000000000
(.stop 159 t20208 t20600)
(.stop 159 t20208 t20601))))
(.left false 843750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20205 t18301)
(.stop 319 t20209 t18301))
(.left true 568334960937500000000000000
(.stop 159 t20190 t18301)
(.right false 150062500000000000000000000
(.stop 159 t20208 t20602)
(.stop 127 t20208 t20603))))))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20241 t18220)
(.stop 95 t20241 t18221))
(.right true 193437500000000000000000000
(.stop 127 t20241 t18222)
(.stop 95 t20241 t18223)))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20599 t18220)
(.stop 95 t20599 t18221))
(.right true 193437500000000000000000000
(.stop 127 t20599 t18222)
(.stop 95 t20599 t18223)))))))
(.left false 812500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t20214 t19030)
(.stop 127 t20214 t19031))
(.stop 95 t20215 t18212))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.stop 127 t20217 t19030)
(.stop 127 t20218 t19030))
(.left true 638636474609375000000000000
(.stop 127 t20217 t19031)
(.stop 127 t20218 t19031)))
(.stop 127 t20219 t18212)))
(.stop 127 t20604 t18214))
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t20220 t18212)
(.stop 95 t20221 t18212))
(.stop 63 t20355 t18214)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 781250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20214 t18300)
(.stop 95 t20215 t18300))
(.left true 663256835937500000000000000
(.left true 638636474609375000000000000
(.stop 159 t20217 t18300)
(.stop 127 t20218 t18300))
(.stop 127 t20219 t18300)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t18301)
(.stop 191 t20216 t18301))
(.left false 781250000000000000000000000
(.stop 95 t20215 t18301)
(.stop 127 t20219 t18301))))
(.right false 128625000000000000000000000
(.stop 95 t20604 t18196)
(.stop 95 t20604 t18197)))
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t20220 t18195)
(.stop 127 t20221 t18195))
(.stop 95 t20355 t18835))))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t19030)
(.stop 127 t20225 t19030))
(.stop 127 t20223 t19030))
(.left true 638636474609375000000000000
(.left false 828125000000000000000000000
(.stop 127 t20224 t19031)
(.stop 127 t20225 t19031))
(.stop 127 t20223 t19031)))
(.right false 42875000000000000000000000
(.stop 127 t20226 t19030)
(.stop 127 t20226 t19031)))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.left false 859375000000000000000000000
(.right false 21437500000000000000000000
(.stop 127 t20227 t19133)
(.stop 127 t20227 t19134))
(.right false 21437500000000000000000000
(.stop 127 t20228 t19133)
(.stop 127 t20228 t19134)))
(.left false 859375000000000000000000000
(.stop 127 t20230 t19030)
(.stop 127 t20231 t19030)))
(.left true 638636474609375000000000000
(.right false 64312500000000000000000000
(.stop 159 t20233 t19135)
(.stop 127 t20233 t19136))
(.stop 159 t20229 t19031)))
(.right false 42875000000000000000000000
(.stop 127 t20232 t19030)
(.stop 127 t20232 t19031))))
(.right false 42875000000000000000000000
(.stop 95 t20605 t18218)
(.stop 95 t20605 t18219)))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20234 t18212)
(.left true 767670898437500000000000000
(.stop 95 t20235 t18212)
(.stop 95 t20236 t18212)))
(.stop 95 t20606 t18214)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.right false 107187500000000000000000000
(.stop 159 t20247 t20600)
(.stop 159 t20247 t20601))
(.stop 127 t20226 t18300))
(.left true 663256835937500000000000000
(.right false 107187500000000000000000000
(.stop 191 t20248 t20600)
(.stop 159 t20248 t20601))
(.stop 127 t20232 t18300)))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20247 t18301)
(.stop 127 t20226 t18301))
(.left true 663256835937500000000000000
(.stop 255 t20248 t18301)
(.stop 127 t20232 t18301))))
(.right false 128625000000000000000000000
(.stop 127 t20605 t18196)
(.stop 127 t20605 t18197)))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t20237 t18195)
(.stop 95 t20238 t18195))
(.left true 767670898437500000000000000
(.stop 127 t20235 t18195)
(.stop 95 t20236 t18195)))
(.stop 95 t20606 t18835))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18224)
(.stop 255 t20198 t18224))
(.right true 193437500000000000000000000
(.stop 127 t20358 t18230)
(.stop 95 t20358 t18232)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20168 t18224)
(.stop 191 t20199 t18224))
(.left false 781250000000000000000000000
(.stop 159 t20171 t18224)
(.stop 159 t20202 t18224)))
(.stop 191 t20598 t18201)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t18225)
(.stop 191 t20198 t18225))
(.stop 255 t20358 t18202))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20168 t18225)
(.stop 159 t20199 t18225))
(.left false 781250000000000000000000000
(.stop 159 t20171 t18225)
(.stop 159 t20202 t18225)))
(.stop 191 t20598 t18202))))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20239 t18224)
(.stop 159 t20240 t18224))
(.right true 193437500000000000000000000
(.stop 127 t20241 t18230)
(.stop 95 t20241 t18232)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t20205 t18224)
(.stop 159 t20190 t18224))
(.left false 843750000000000000000000000
(.stop 159 t20209 t18224)
(.stop 159 t20208 t18224)))
(.stop 255 t20599 t18201)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t20241 t18225)
(.stop 191 t20241 t18202))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t20205 t18225)
(.stop 159 t20190 t18225))
(.left false 843750000000000000000000000
(.stop 159 t20209 t18225)
(.stop 159 t20208 t18225)))
(.stop 159 t20599 t18202)))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t20197 t19020)
(.stop 191 t20198 t19020))
(.left true 482905273437500000000000000
(.stop 159 t20197 t19021)
(.stop 191 t20198 t19021)))
(.right false 300125000000000000000000000
(.stop 255 t20358 t18208)
(.stop 255 t20358 t18209)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20168 t19020)
(.stop 159 t20199 t19020))
(.left false 781250000000000000000000000
(.stop 191 t20171 t19020)
(.stop 191 t20202 t19020)))
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20168 t19021)
(.stop 191 t20199 t19021))
(.left false 781250000000000000000000000
(.stop 191 t20171 t19021)
(.stop 191 t20202 t19021))))
(.right false 300125000000000000000000000
(.stop 159 t20598 t18208)
(.stop 159 t20598 t18209))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 191 t20241 t19020)
(.stop 191 t20241 t19021))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20242 t19020)
(.left false 843750000000000000000000000
(.stop 159 t20209 t19020)
(.stop 159 t20208 t19020)))
(.left true 568334960937500000000000000
(.stop 255 t20242 t19021)
(.left false 843750000000000000000000000
(.stop 191 t20209 t19021)
(.stop 159 t20208 t19021)))))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20241 t18208)
(.stop 159 t20241 t18209))
(.right false 300125000000000000000000000
(.stop 159 t20599 t18208)
(.stop 159 t20599 t18209))))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t18224)
(.stop 159 t20216 t18224))
(.stop 191 t20607 t18224))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t18225)
(.stop 159 t20216 t18225))
(.stop 191 t20607 t18225)))
(.right false 214375000000000000000000000
(.stop 95 t20604 t18201)
(.stop 127 t20604 t18202)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t20355 t18224)
(.stop 159 t20355 t18225))
(.stop 95 t20355 t18199)))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t20247 t18224)
(.stop 127 t20226 t18224))
(.left true 663256835937500000000000000
(.stop 159 t20248 t18224)
(.stop 127 t20232 t18224)))
(.stop 127 t20605 t18201))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t20247 t18225)
(.stop 159 t20248 t18225))
(.stop 319 t20361 t18225))
(.stop 127 t20605 t18202)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20234 t18224)
(.stop 127 t20249 t18224))
(.stop 191 t20606 t18225))
(.stop 95 t20606 t18199))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 159 t20214 t19020)
(.stop 159 t20216 t19020))
(.stop 191 t20607 t19020))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t20214 t19021)
(.stop 191 t20216 t19021))
(.stop 191 t20607 t19021)))
(.right false 300125000000000000000000000
(.stop 127 t20604 t18208)
(.stop 127 t20604 t18209)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20245 t18204)
(.stop 95 t20246 t18204))
(.stop 95 t20355 t18206)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t20247 t19020)
(.stop 159 t20248 t19020))
(.stop 255 t20361 t19020))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t20247 t19021)
(.stop 159 t20248 t19021))
(.stop 255 t20361 t19021)))
(.right false 300125000000000000000000000
(.stop 127 t20605 t18208)
(.stop 127 t20605 t18209)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t20354 t18204)
(.stop 95 t20250 t18204))
(.stop 95 t20606 t18206)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20253 t19030)
(.stop 127 t20254 t19030))
(.stop 127 t20252 t19030))
(.left false 906250000000000000000000000
(.left true 482905273437500000000000000
(.stop 95 t20253 t19031)
(.stop 127 t20254 t19031))
(.stop 127 t20252 t19031)))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20346 t18918)
(.stop 95 t20346 t18919))
(.right true 193437500000000000000000000
(.stop 95 t20346 t18272)
(.stop 95 t20346 t18273))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.left true 546087646484375000000000000
(.stop 127 t20257 t19133)
(.stop 127 t20258 t19133))
(.left true 546087646484375000000000000
(.stop 127 t20257 t19134)
(.stop 127 t20258 t19134)))
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t20262 t19133)
(.stop 127 t20263 t19133))
(.left false 890625000000000000000000000
(.stop 127 t20262 t19134)
(.stop 127 t20263 t19134)))
(.left false 890625000000000000000000000
(.right false 21437500000000000000000000
(.stop 127 t20264 t19133)
(.stop 127 t20264 t19134))
(.right false 21437500000000000000000000
(.stop 127 t20265 t19133)
(.stop 127 t20265 t19134)))))
(.left true 568334960937500000000000000
(.right false 21437500000000000000000000
(.stop 159 t20272 t19133)
(.stop 127 t20272 t19134))
(.left true 591175537109375000000000000
(.right false 21437500000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t20268 t19133)
(.stop 127 t20269 t19133))
(.stop 159 t20273 t19134))
(.left false 921875000000000000000000000
(.right false 21437500000000000000000000
(.stop 127 t20270 t19133)
(.stop 127 t20270 t19134))
(.right false 21437500000000000000000000
(.stop 127 t20271 t19133)
(.stop 127 t20271 t19134))))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.stop 159 t20259 t19135)
(.stop 127 t20259 t19136))
(.right false 64312500000000000000000000
(.left true 591175537109375000000000000
(.stop 159 t20287 t19135)
(.left false 890625000000000000000000000
(.stop 127 t20264 t19135)
(.stop 127 t20265 t19135)))
(.left true 591175537109375000000000000
(.stop 127 t20287 t19136)
(.stop 127 t20288 t19136))))
(.left true 568334960937500000000000000
(.right false 64312500000000000000000000
(.stop 127 t20272 t19135)
(.stop 127 t20272 t19136))
(.right false 64312500000000000000000000
(.left true 591175537109375000000000000
(.stop 127 t20273 t19135)
(.stop 127 t20289 t19135))
(.stop 159 t20286 t19136)))))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20608 t18918)
(.stop 95 t20608 t18919))
(.right true 193437500000000000000000000
(.stop 95 t20608 t18272)
(.stop 95 t20608 t18273)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t20274 t19030)
(.stop 127 t20275 t19030))
(.left false 968750000000000000000000000
(.stop 127 t20274 t19031)
(.stop 127 t20275 t19031)))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20290 t18918)
(.stop 95 t20290 t18919))
(.right true 193437500000000000000000000
(.stop 95 t20290 t18272)
(.stop 95 t20290 t18273))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20276 t19030)
(.left false 953125000000000000000000000
(.right false 21437500000000000000000000
(.stop 159 t20280 t19133)
(.stop 127 t20280 t19134))
(.right false 21437500000000000000000000
(.stop 127 t20279 t19133)
(.stop 127 t20279 t19134))))
(.left true 568334960937500000000000000
(.stop 127 t20281 t19030)
(.left false 984375000000000000000000000
(.stop 127 t20282 t19030)
(.stop 127 t20283 t19030))))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20276 t19031)
(.right false 64312500000000000000000000
(.stop 127 t20291 t19135)
(.stop 127 t20291 t19136)))
(.left true 568334960937500000000000000
(.stop 127 t20281 t19031)
(.stop 127 t20284 t19031))))
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t20343 t18218)
(.stop 95 t20292 t18218))
(.right true 193437500000000000000000000
(.stop 95 t20349 t18272)
(.stop 95 t20349 t18273))))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t20251 t18300)
(.stop 127 t20252 t18300))
(.left false 906250000000000000000000000
(.stop 127 t20251 t18301)
(.stop 127 t20252 t18301)))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t20259 t18300)
(.right false 107187500000000000000000000
(.stop 159 t20285 t20600)
(.stop 127 t20285 t20601)))
(.left true 568334960937500000000000000
(.stop 127 t20272 t18300)
(.right false 107187500000000000000000000
(.stop 127 t20286 t20600)
(.stop 127 t20286 t20601))))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20259 t18301)
(.stop 159 t20285 t18301))
(.left true 568334960937500000000000000
(.stop 127 t20272 t18301)
(.stop 159 t20286 t18301)))))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20346 t18220)
(.stop 95 t20346 t18221))
(.right true 193437500000000000000000000
(.stop 127 t20346 t18222)
(.stop 95 t20346 t18223)))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t20608 t18220)
(.stop 95 t20608 t18221))
(.right true 193437500000000000000000000
(.stop 127 t20608 t18222)
(.stop 95 t20608 t18223)))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.stop 159 t20290 t18300)
(.stop 127 t20290 t18301))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20276 t18300)
(.stop 127 t20291 t18300))
(.left true 568334960937500000000000000
(.stop 127 t20281 t18300)
(.stop 127 t20284 t18300)))
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20276 t18301)
(.stop 127 t20291 t18301))
(.stop 159 t20292 t18301))))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.stop 159 t20290 t18196)
(.stop 127 t20290 t18197))
(.right false 128625000000000000000000000
(.stop 159 t20349 t18196)
(.stop 127 t20349 t18197))))))
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.left false 890625000000000000000000000
(.right false 21437500000000000000000000
(.stop 127 t20293 t19133)
(.stop 127 t20293 t19134))
(.right false 21437500000000000000000000
(.stop 127 t20294 t19133)
(.stop 127 t20294 t19134)))
(.left false 890625000000000000000000000
(.stop 127 t20295 t19030)
(.stop 127 t20296 t19030)))
(.left true 638636474609375000000000000
(.right false 64312500000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t20293 t19135)
(.stop 127 t20294 t19135))
(.stop 127 t20307 t19136))
(.left false 890625000000000000000000000
(.stop 127 t20295 t19031)
(.stop 127 t20296 t19031))))
(.right false 42875000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t20298 t19030)
(.stop 95 t20299 t19030))
(.stop 127 t20297 t19031)))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left true 638636474609375000000000000
(.left false 921875000000000000000000000
(.right false 21437500000000000000000000
(.stop 127 t20300 t19133)
(.stop 127 t20300 t19134))
(.right false 21437500000000000000000000
(.stop 127 t20301 t19133)
(.stop 127 t20301 t19134)))
(.left false 921875000000000000000000000
(.stop 127 t20302 t19030)
(.stop 127 t20303 t19030)))
(.left true 638636474609375000000000000
(.right false 64312500000000000000000000
(.stop 127 t20309 t19135)
(.stop 127 t20309 t19136))
(.left false 921875000000000000000000000
(.stop 127 t20302 t19031)
(.stop 127 t20303 t19031))))
(.right false 42875000000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t20305 t19030)
(.stop 127 t20306 t19030))
(.stop 159 t20304 t19031))))
(.left false 906250000000000000000000000
(.stop 127 t20609 t18214)
(.stop 127 t20610 t18214)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20315 t18212)
(.stop 95 t20316 t18212))
(.left true 767670898437500000000000000
(.stop 127 t20317 t18212)
(.stop 95 t20318 t18212)))
(.stop 95 t20374 t18214)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 107187500000000000000000000
(.stop 159 t20311 t20600)
(.stop 127 t20311 t20601))
(.stop 127 t20297 t18300))
(.left true 663256835937500000000000000
(.right false 107187500000000000000000000
(.stop 127 t20312 t20600)
(.stop 127 t20312 t20601))
(.stop 127 t20304 t18300)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t20311 t18301)
(.stop 127 t20297 t18301))
(.left true 663256835937500000000000000
(.stop 127 t20312 t18301)
(.stop 127 t20304 t18301))))
(.right false 128625000000000000000000000
(.stop 127 t20611 t18196)
(.stop 127 t20611 t18197)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t20350 t18300)
(.stop 127 t20350 t18301))
(.right false 128625000000000000000000000
(.stop 127 t20351 t18300)
(.stop 127 t20351 t18301)))
(.stop 95 t20374 t18835))))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.left true 638636474609375000000000000
(.stop 159 t20319 t19030)
(.stop 127 t20320 t19030))
(.left true 638636474609375000000000000
(.stop 127 t20322 t19030)
(.stop 127 t20323 t19030)))
(.left false 953125000000000000000000000
(.stop 159 t20335 t19031)
(.stop 127 t20321 t19031)))
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t20325 t19030)
(.stop 127 t20326 t19030))
(.stop 127 t20324 t19031)))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t20327 t19030)
(.stop 127 t20328 t19030))
(.stop 127 t20333 t19031))
(.right false 42875000000000000000000000
(.stop 159 t20329 t19030)
(.stop 127 t20329 t19031))))
(.left false 968750000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t20352 t18218)
(.stop 95 t20352 t18219))
(.right false 42875000000000000000000000
(.stop 95 t20334 t18218)
(.stop 95 t20334 t18219))))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t20336 t18212)
(.stop 95 t20337 t18212))
(.left true 767670898437500000000000000
(.stop 127 t20338 t18212)
(.stop 95 t20339 t18212)))
(.stop 95 t20371 t18214)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20332 t18300)
(.stop 127 t20324 t18300))
(.left true 663256835937500000000000000
(.stop 127 t20333 t18300)
(.stop 127 t20329 t18300)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t20332 t18301)
(.stop 127 t20324 t18301))
(.stop 159 t20334 t18301)))
(.right false 128625000000000000000000000
(.stop 127 t20370 t18196)
(.stop 127 t20370 t18197)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t20353 t18300)
(.stop 127 t20353 t18301))
(.right false 128625000000000000000000000
(.stop 127 t20340 t18300)
(.stop 127 t20340 t18301)))
(.stop 95 t20371 t18835))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.left false 937500000000000000000000000
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20346 t18224)
(.stop 159 t20346 t18201))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t20259 t18224)
(.stop 159 t20285 t18224))
(.stop 191 t20612 t18224))
(.stop 159 t20608 t18201)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20346 t18225)
(.stop 159 t20346 t18202))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t20613 t18225)
(.stop 159 t20612 t18225))
(.stop 127 t20608 t18202))))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20290 t18224)
(.stop 127 t20290 t18201))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t20343 t18224)
(.stop 127 t20292 t18224))
(.stop 127 t20349 t18201)))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t20290 t18225)
(.stop 255 t20349 t18225))
(.left true 524433593750000000000000000
(.stop 127 t20290 t18202)
(.stop 127 t20349 t18202)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t20311 t18224)
(.stop 127 t20297 t18224))
(.stop 255 t20610 t18224))
(.stop 127 t20611 t18201))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t20609 t18225)
(.stop 159 t20610 t18225))
(.stop 127 t20611 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20350 t18224)
(.stop 127 t20351 t18224))
(.stop 95 t20374 t18201))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20350 t18225)
(.stop 127 t20351 t18225))
(.stop 95 t20374 t18202))))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t20352 t18224)
(.stop 127 t20334 t18224))
(.stop 127 t20370 t18201))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t20352 t18225)
(.stop 127 t20334 t18225))
(.stop 127 t20370 t18202)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t20353 t18224)
(.stop 127 t20340 t18224))
(.stop 95 t20371 t18201))
(.right true 163750000000000000000000000
(.stop 255 t20371 t18225)
(.stop 95 t20371 t18202))))))
(.left true 614609375000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t20346 t19020)
(.stop 159 t20346 t19021))
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20347 t19020)
(.stop 191 t20348 t19020))
(.left true 568334960937500000000000000
(.stop 159 t20347 t19021)
(.stop 191 t20348 t19021))))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20346 t18208)
(.stop 127 t20346 t18209))
(.right false 300125000000000000000000000
(.stop 127 t20608 t18208)
(.stop 127 t20608 t18209))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 191 t20290 t18204)
(.right false 300125000000000000000000000
(.stop 191 t20349 t19020)
(.stop 191 t20349 t19021)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t20290 t18208)
(.stop 127 t20290 t18209))
(.right false 300125000000000000000000000
(.stop 127 t20349 t18208)
(.stop 127 t20349 t18209)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t20609 t19020)
(.stop 159 t20610 t19020))
(.left true 663256835937500000000000000
(.stop 191 t20364 t19021)
(.stop 191 t20365 t19021)))
(.right false 300125000000000000000000000
(.stop 127 t20611 t18208)
(.stop 127 t20611 t18209)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t20350 t18204)
(.stop 191 t20351 t18204))
(.stop 95 t20374 t18206)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 191 t20370 t19020)
(.stop 191 t20370 t19021))
(.right false 300125000000000000000000000
(.stop 127 t20370 t18208)
(.stop 127 t20370 t18209)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t20353 t18204)
(.stop 159 t20340 t18204))
(.stop 127 t20371 t18206))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t20375 t18834)
(.stop 47 t20376 t18834))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20377 t18193)
(.stop 95 t20377 t18194))
(.stop 63 t20378 t18834)))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20375 t18837)
(.stop 47 t20376 t18837))
(.left true 942089843750000000000000000
(.stop 95 t20377 t18837)
(.stop 63 t20378 t18837)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20375 t18840)
(.stop 63 t20376 t18840))
(.left true 942089843750000000000000000
(.stop 95 t20377 t18840)
(.stop 63 t20378 t18840)))))
(.right false 171500000000000000000000000
(.stop 63 t20614 t18834)
(.left false 812500000000000000000000000
(.stop 47 t20379 t18873)
(.stop 47 t20380 t18873))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20381 t18193)
(.stop 159 t20381 t18194))
(.stop 63 t20382 t18834))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t20615 t18193)
(.stop 95 t20616 t18193))
(.right true 163750000000000000000000000
(.stop 95 t20383 t18195)
(.stop 63 t20383 t18835)))
(.stop 95 t20384 t18834)))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20381 t18198)
(.stop 63 t20381 t18199))
(.stop 63 t20382 t18837))
(.left true 942089843750000000000000000
(.right false 214375000000000000000000000
(.stop 95 t20383 t19819)
(.stop 95 t20383 t18308))
(.stop 63 t20384 t18837)))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t20381 t18840)
(.stop 63 t20382 t18840))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t20383 t18204)
(.stop 95 t20383 t18206))
(.stop 63 t20384 t18840)))))
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t20385 t18834)
(.stop 63 t20386 t18834))
(.left false 937500000000000000000000000
(.stop 63 t20385 t18873)
(.stop 63 t20386 t18873))))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.right false 385875000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20197 t19035)
(.stop 255 t20198 t19035))
(.left true 482905273437500000000000000
(.stop 159 t20197 t19036)
(.stop 255 t20198 t19036)))
(.right false 385875000000000000000000000
(.stop 191 t20241 t19035)
(.stop 255 t20241 t19036)))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 255 t20358 t18252)
(.stop 127 t20358 t18322))
(.right true 193437500000000000000000000
(.stop 159 t20241 t18252)
(.stop 127 t20241 t18322))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.right false 385875000000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t20168 t19035)
(.stop 191 t20199 t19035))
(.left false 781250000000000000000000000
(.stop 255 t20168 t19036)
(.stop 191 t20199 t19036)))
(.right false 385875000000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t20171 t19035)
(.stop 191 t20202 t19035))
(.left false 781250000000000000000000000
(.stop 255 t20171 t19036)
(.stop 255 t20202 t19036))))
(.right true 193437500000000000000000000
(.stop 191 t20598 t18252)
(.stop 127 t20598 t18322)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.right false 385875000000000000000000000
(.stop 255 t20242 t19035)
(.stop 255 t20242 t19036))
(.right false 385875000000000000000000000
(.stop 359 t20617 t19035)
(.stop 319 t20617 t19036)))
(.right true 193437500000000000000000000
(.stop 159 t20599 t18252)
(.stop 127 t20599 t18322)))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20197 t18244)
(.right false 471625000000000000000000000
(.stop 255 t20198 t20575)
(.stop 255 t20198 t20576)))
(.right true 193437500000000000000000000
(.stop 255 t20358 t18250)
(.stop 127 t20358 t18251)))
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t20239 t18244)
(.stop 255 t20240 t18244))
(.right true 193437500000000000000000000
(.stop 159 t20241 t18250)
(.stop 127 t20241 t18251))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20168 t20575)
(.stop 255 t20168 t20576))
(.stop 319 t20199 t18244))
(.left false 781250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20171 t20575)
(.stop 255 t20171 t20576))
(.stop 359 t20202 t18244)))
(.right true 193437500000000000000000000
(.stop 191 t20598 t18250)
(.stop 127 t20598 t18251)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20205 t18244)
(.stop 191 t20190 t18244))
(.left false 843750000000000000000000000
(.stop 255 t20209 t18244)
(.stop 255 t20208 t18244)))
(.right true 193437500000000000000000000
(.stop 159 t20599 t18250)
(.stop 127 t20599 t18251))))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t20214 t19035)
(.stop 191 t20214 t19036))
(.right false 385875000000000000000000000
(.stop 191 t20216 t19035)
(.stop 191 t20216 t19036)))
(.left false 781250000000000000000000000
(.stop 191 t20215 t18241)
(.stop 191 t20219 t18241)))
(.right true 193437500000000000000000000
(.stop 127 t20604 t18252)
(.stop 95 t20604 t18322)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20245 t18241)
(.stop 95 t20246 t18241))
(.stop 95 t20355 t18242)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 319 t20247 t18241)
(.stop 255 t20248 t18241))
(.left false 843750000000000000000000000
(.stop 255 t20226 t18241)
(.stop 191 t20232 t18241)))
(.right true 193437500000000000000000000
(.stop 159 t20605 t18252)
(.stop 95 t20605 t18322)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t20354 t18241)
(.stop 127 t20250 t18241))
(.stop 95 t20606 t18242))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.right false 471625000000000000000000000
(.stop 255 t20214 t20575)
(.stop 255 t20214 t20576))
(.stop 319 t20216 t18244))
(.left false 781250000000000000000000000
(.stop 191 t20215 t18244)
(.stop 191 t20219 t18244)))
(.left true 663256835937500000000000000
(.stop 159 t20618 t18245)
(.stop 127 t20607 t18245)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20245 t18244)
(.stop 95 t20246 t18244))
(.stop 95 t20355 t18245)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20247 t18244)
(.stop 191 t20248 t18244))
(.left false 843750000000000000000000000
(.stop 191 t20226 t18244)
(.stop 191 t20232 t18244)))
(.stop 255 t20605 t18245))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t20354 t18244)
(.stop 127 t20250 t18244))
(.stop 95 t20606 t18245))))))
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t20346 t18241)
(.right true 193437500000000000000000000
(.stop 159 t20346 t18252)
(.stop 127 t20346 t18322)))
(.right true 163750000000000000000000000
(.right false 385875000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t20347 t19035)
(.stop 191 t20348 t19035))
(.left true 568334960937500000000000000
(.stop 159 t20347 t19036)
(.stop 191 t20348 t19036)))
(.right true 193437500000000000000000000
(.stop 159 t20608 t18252)
(.stop 127 t20608 t18322))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t20290 t18241)
(.right false 385875000000000000000000000
(.stop 191 t20349 t19035)
(.stop 191 t20349 t19036)))
(.left true 524433593750000000000000000
(.stop 159 t20290 t18242)
(.stop 191 t20349 t18242))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t20346 t18244)
(.stop 159 t20290 t18244))
(.left false 937500000000000000000000000
(.stop 191 t20346 t18245)
(.stop 159 t20290 t18245)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20347 t18244)
(.stop 319 t20348 t18244))
(.stop 255 t20608 t18245))
(.right true 163750000000000000000000000
(.stop 319 t20349 t18244)
(.stop 159 t20349 t18245)))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 385875000000000000000000000
(.stop 191 t20364 t19035)
(.stop 191 t20364 t19036))
(.left false 906250000000000000000000000
(.stop 191 t20297 t18241)
(.stop 159 t20304 t18241)))
(.right true 193437500000000000000000000
(.stop 127 t20611 t18252)
(.stop 95 t20611 t18322)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t20367 t18241)
(.stop 127 t20366 t18241))
(.stop 95 t20374 t18242)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20368 t18241)
(.stop 255 t20369 t18241))
(.stop 159 t20370 t18242))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t20353 t18241)
(.stop 159 t20340 t18241))
(.stop 127 t20371 t18242))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 319 t20364 t18244)
(.stop 255 t20365 t18244))
(.stop 159 t20611 t18245))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t20367 t18244)
(.stop 127 t20366 t18244))
(.stop 127 t20374 t18245)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t20370 t18244)
(.stop 127 t20370 t18245))
(.right true 163750000000000000000000000
(.stop 255 t20371 t18244)
(.stop 127 t20371 t18245)))))))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20197 t18264)
(.stop 319 t20198 t18264))
(.right true 193437500000000000000000000
(.stop 255 t20358 t18323)
(.stop 127 t20358 t18324)))
(.right true 163750000000000000000000000
(.stop 319 t20241 t18264)
(.stop 319 t20241 t18265)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 482905273437500000000000000
(.stop 191 t20197 t18268)
(.stop 319 t20198 t18268))
(.right true 193437500000000000000000000
(.stop 255 t20358 t18908)
(.stop 127 t20358 t18909)))
(.right true 163750000000000000000000000
(.stop 319 t20241 t18268)
(.stop 255 t20241 t18269))))
(.right false 600250000000000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 319 t20168 t18264)
(.stop 255 t20199 t18264))
(.left false 781250000000000000000000000
(.stop 359 t20171 t18264)
(.stop 255 t20202 t18264)))
(.right true 193437500000000000000000000
(.stop 191 t20598 t18323)
(.stop 127 t20598 t18324)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 319 t20242 t18264)
(.left false 843750000000000000000000000
(.stop 255 t20209 t18264)
(.stop 255 t20208 t18264)))
(.right true 193437500000000000000000000
(.stop 191 t20599 t18323)
(.stop 127 t20599 t18324))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20168 t18268)
(.stop 255 t20199 t18268))
(.left false 781250000000000000000000000
(.stop 319 t20171 t18268)
(.stop 255 t20202 t18268)))
(.left true 568334960937500000000000000
(.stop 255 t20619 t18269)
(.stop 191 t20620 t18269)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20242 t18268)
(.stop 359 t20617 t18268))
(.stop 255 t20599 t18269)))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 319 t20214 t18264)
(.stop 255 t20216 t18264))
(.left false 781250000000000000000000000
(.stop 191 t20215 t18264)
(.stop 191 t20219 t18264)))
(.stop 255 t20604 t18265))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t20214 t18268)
(.stop 255 t20216 t18268))
(.left false 781250000000000000000000000
(.stop 191 t20215 t18268)
(.stop 191 t20219 t18268)))
(.stop 255 t20604 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t20247 t18264)
(.stop 191 t20248 t18264))
(.stop 319 t20361 t18264))
(.stop 255 t20605 t18265))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 319 t20621 t18268)
(.stop 255 t20361 t18268))
(.stop 191 t20605 t18269))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20245 t18264)
(.stop 127 t20246 t18264))
(.stop 95 t20355 t18265))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t20245 t18268)
(.stop 127 t20246 t18268))
(.stop 95 t20355 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t20354 t18264)
(.stop 127 t20250 t18264))
(.stop 95 t20606 t18265))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t20354 t18268)
(.stop 127 t20250 t18268))
(.stop 127 t20606 t18269))))))
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t20346 t18264)
(.stop 159 t20346 t18265))
(.right true 163750000000000000000000000
(.stop 159 t20290 t18264)
(.stop 127 t20290 t18265)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 255 t20347 t18264)
(.stop 255 t20348 t18264))
(.stop 191 t20608 t18265))
(.right true 163750000000000000000000000
(.stop 255 t20349 t18264)
(.stop 159 t20349 t18265))))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t20346 t18268)
(.stop 159 t20346 t18269))
(.right true 163750000000000000000000000
(.stop 159 t20290 t18268)
(.stop 127 t20290 t18269)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t20347 t18268)
(.stop 255 t20348 t18268))
(.stop 191 t20608 t18269))
(.right true 163750000000000000000000000
(.stop 255 t20349 t18268)
(.stop 159 t20349 t18269)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20364 t18264)
(.stop 255 t20365 t18264))
(.stop 159 t20611 t18265))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t20364 t18268)
(.stop 255 t20365 t18268))
(.stop 159 t20611 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t20374 t18264)
(.stop 127 t20374 t18265))
(.right true 163750000000000000000000000
(.stop 255 t20374 t18268)
(.stop 127 t20374 t18269))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t20370 t18264)
(.stop 127 t20370 t18265))
(.right true 163750000000000000000000000
(.stop 255 t20370 t18268)
(.stop 127 t20370 t18269)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t20371 t18264)
(.stop 127 t20371 t18265))
(.right true 163750000000000000000000000
(.stop 191 t20371 t18268)
(.stop 95 t20371 t18269))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t20375 t18240)
(.stop 95 t20375 t18243))
(.stop 63 t20376 t18875))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t20377 t18240)
(.stop 63 t20378 t18240))
(.left true 942089843750000000000000000
(.stop 127 t20377 t18243)
(.stop 63 t20378 t18243))))
(.stop 95 t20614 t18875))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t20375 t18262)
(.stop 95 t20375 t18263))
(.stop 63 t20376 t18876))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t20377 t18262)
(.stop 127 t20377 t18263))
(.stop 63 t20378 t18876)))
(.stop 95 t20614 t18876)))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t20381 t18240)
(.stop 63 t20382 t18240))
(.left true 942089843750000000000000000
(.stop 127 t20381 t18243)
(.stop 63 t20382 t18243)))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.stop 191 t20383 t18240)
(.stop 63 t20384 t18240))
(.left true 942089843750000000000000000
(.stop 159 t20383 t18243)
(.stop 63 t20384 t18243))))
(.left false 937500000000000000000000000
(.stop 63 t20385 t18875)
(.stop 63 t20386 t18875)))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t20381 t18262)
(.stop 127 t20381 t18263))
(.stop 95 t20382 t18876))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t20383 t18262)
(.stop 159 t20383 t18263))
(.stop 95 t20384 t18876)))
(.left false 937500000000000000000000000
(.stop 63 t20385 t18876)
(.stop 63 t20386 t18876)))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t20387 t18874)
(.stop 47 t20387 t18877))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t20389 t18874)
(.stop 23 t20390 t18874))
(.left true 1677734375000000000000000000
(.stop 31 t20389 t18877)
(.stop 23 t20390 t18877))))
(.left false 625000000000000000000000000
(.stop 23 t20391 t18915)
(.stop 23 t20392 t18915)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t20393 t18915)
(.stop 15 t20394 t18915))
(.left false 625000000000000000000000000
(.stop 15 t20395 t18915)
(.stop 15 t20396 t18915))))
(.left true 2873750000000000000000000000
(.left false 875000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t20397 t18874)
(.stop 23 t20398 t18874))
(.left true 1677734375000000000000000000
(.stop 47 t20397 t18877)
(.stop 23 t20398 t18877)))
(.left true 2437109375000000000000000000
(.stop 23 t20622 t18915)
(.stop 23 t20623 t18915)))
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t20400 t18874)
(.stop 31 t20401 t18874))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t20400 t18875)
(.stop 47 t20400 t18876))
(.stop 31 t20401 t18877)))
(.left true 2437109375000000000000000000
(.stop 23 t20402 t18915)
(.stop 23 t20403 t18915))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t20404 t18915)
(.stop 15 t20405 t18915))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t20406 t18915)
(.stop 15 t20407 t18915))
(.left true 4411484375000000000000000000
(.stop 15 t20408 t18915)
(.stop 11 t20409 t18915))))))))

theorem tree00_ok : Route.test 92 359 62518463294930 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R039
