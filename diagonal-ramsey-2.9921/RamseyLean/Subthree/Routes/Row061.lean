import Subthree.CheckedTree
import Subthree.Sides.Part352
import Subthree.Sides.Part353
import Subthree.Sides.Part354
import Subthree.Sides.Part355
import Subthree.Sides.Part356
import Subthree.Sides.Part357
import Subthree.Sides.Part358
import Subthree.Sides.Part377
import Subthree.Sides.Part378
import Subthree.Sides.Part379
import Subthree.Sides.Part380

/-! All 3533 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R061
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,12,11,0,87662159,61686766290721⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,0⟩
def gy : Grid := ⟨220,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,285000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨285000000000000000000000000,0,0,285000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,285000000000000000000000000,0,340000000000000000000000000,0,825000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨285000000000000000000000000,0,0,285000000000000000000000000,0,825000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t28856 : Card gx false := ⟨Group352.side28856,Group352.side28856_sound⟩
def t31176 : Card gy true := ⟨Group377.side31176,Group377.side31176_sound⟩
def t28857 : Card gx false := ⟨Group352.side28857,Group352.side28857_sound⟩
def t31177 : Card gy true := ⟨Group377.side31177,Group377.side31177_sound⟩
def t28858 : Card gx false := ⟨Group352.side28858,Group352.side28858_sound⟩
def t31178 : Card gy true := ⟨Group377.side31178,Group377.side31178_sound⟩
def t28859 : Card gx false := ⟨Group352.side28859,Group352.side28859_sound⟩
def t28860 : Card gx false := ⟨Group352.side28860,Group352.side28860_sound⟩
def t31179 : Card gy true := ⟨Group377.side31179,Group377.side31179_sound⟩
def t28863 : Card gx false := ⟨Group352.side28863,Group352.side28863_sound⟩
def t31180 : Card gy true := ⟨Group377.side31180,Group377.side31180_sound⟩
def t28864 : Card gx false := ⟨Group352.side28864,Group352.side28864_sound⟩
def t28861 : Card gx false := ⟨Group352.side28861,Group352.side28861_sound⟩
def t28862 : Card gx false := ⟨Group352.side28862,Group352.side28862_sound⟩
def t31181 : Card gy true := ⟨Group377.side31181,Group377.side31181_sound⟩
def t31182 : Card gy true := ⟨Group377.side31182,Group377.side31182_sound⟩
def t31183 : Card gy true := ⟨Group377.side31183,Group377.side31183_sound⟩
def t31184 : Card gy true := ⟨Group377.side31184,Group377.side31184_sound⟩
def t31185 : Card gy true := ⟨Group377.side31185,Group377.side31185_sound⟩
def t31186 : Card gy true := ⟨Group377.side31186,Group377.side31186_sound⟩
def t31187 : Card gy true := ⟨Group377.side31187,Group377.side31187_sound⟩
def t31188 : Card gy true := ⟨Group377.side31188,Group377.side31188_sound⟩
def t31189 : Card gy true := ⟨Group377.side31189,Group377.side31189_sound⟩
def t28865 : Card gx false := ⟨Group352.side28865,Group352.side28865_sound⟩
def t28866 : Card gx false := ⟨Group352.side28866,Group352.side28866_sound⟩
def t28867 : Card gx false := ⟨Group352.side28867,Group352.side28867_sound⟩
def t28868 : Card gx false := ⟨Group352.side28868,Group352.side28868_sound⟩
def t28869 : Card gx false := ⟨Group352.side28869,Group352.side28869_sound⟩
def t28870 : Card gx false := ⟨Group352.side28870,Group352.side28870_sound⟩
def t28873 : Card gx false := ⟨Group352.side28873,Group352.side28873_sound⟩
def t28874 : Card gx false := ⟨Group352.side28874,Group352.side28874_sound⟩
def t31190 : Card gy true := ⟨Group377.side31190,Group377.side31190_sound⟩
def t31191 : Card gy true := ⟨Group377.side31191,Group377.side31191_sound⟩
def t31192 : Card gy true := ⟨Group377.side31192,Group377.side31192_sound⟩
def t28906 : Card gx false := ⟨Group352.side28906,Group352.side28906_sound⟩
def t28907 : Card gx false := ⟨Group352.side28907,Group352.side28907_sound⟩
def t31193 : Card gy true := ⟨Group377.side31193,Group377.side31193_sound⟩
def t31194 : Card gy true := ⟨Group377.side31194,Group377.side31194_sound⟩
def t28871 : Card gx false := ⟨Group352.side28871,Group352.side28871_sound⟩
def t28872 : Card gx false := ⟨Group352.side28872,Group352.side28872_sound⟩
def t31195 : Card gy true := ⟨Group377.side31195,Group377.side31195_sound⟩
def t31196 : Card gy true := ⟨Group377.side31196,Group377.side31196_sound⟩
def t28875 : Card gx false := ⟨Group352.side28875,Group352.side28875_sound⟩
def t28876 : Card gx false := ⟨Group352.side28876,Group352.side28876_sound⟩
def t28877 : Card gx false := ⟨Group352.side28877,Group352.side28877_sound⟩
def t28878 : Card gx false := ⟨Group352.side28878,Group352.side28878_sound⟩
def t28879 : Card gx false := ⟨Group352.side28879,Group352.side28879_sound⟩
def t31197 : Card gy true := ⟨Group377.side31197,Group377.side31197_sound⟩
def t31198 : Card gy true := ⟨Group377.side31198,Group377.side31198_sound⟩
def t31199 : Card gy true := ⟨Group377.side31199,Group377.side31199_sound⟩
def t31200 : Card gy true := ⟨Group377.side31200,Group377.side31200_sound⟩
def t31201 : Card gy true := ⟨Group377.side31201,Group377.side31201_sound⟩
def t31202 : Card gy true := ⟨Group377.side31202,Group377.side31202_sound⟩
def t28880 : Card gx false := ⟨Group352.side28880,Group352.side28880_sound⟩
def t28881 : Card gx false := ⟨Group352.side28881,Group352.side28881_sound⟩
def t28882 : Card gx false := ⟨Group352.side28882,Group352.side28882_sound⟩
def t28883 : Card gx false := ⟨Group352.side28883,Group352.side28883_sound⟩
def t28886 : Card gx false := ⟨Group352.side28886,Group352.side28886_sound⟩
def t28887 : Card gx false := ⟨Group352.side28887,Group352.side28887_sound⟩
def t28888 : Card gx false := ⟨Group352.side28888,Group352.side28888_sound⟩
def t28889 : Card gx false := ⟨Group352.side28889,Group352.side28889_sound⟩
def t31203 : Card gy true := ⟨Group377.side31203,Group377.side31203_sound⟩
def t31204 : Card gy true := ⟨Group377.side31204,Group377.side31204_sound⟩
def t28896 : Card gx false := ⟨Group352.side28896,Group352.side28896_sound⟩
def t31205 : Card gy true := ⟨Group377.side31205,Group377.side31205_sound⟩
def t28897 : Card gx false := ⟨Group352.side28897,Group352.side28897_sound⟩
def t31206 : Card gy true := ⟨Group377.side31206,Group377.side31206_sound⟩
def t31207 : Card gy true := ⟨Group377.side31207,Group377.side31207_sound⟩
def t31208 : Card gy true := ⟨Group378.side31208,Group378.side31208_sound⟩
def t28890 : Card gx false := ⟨Group352.side28890,Group352.side28890_sound⟩
def t28891 : Card gx false := ⟨Group352.side28891,Group352.side28891_sound⟩
def t31209 : Card gy true := ⟨Group378.side31209,Group378.side31209_sound⟩
def t31210 : Card gy true := ⟨Group378.side31210,Group378.side31210_sound⟩
def t31211 : Card gy true := ⟨Group378.side31211,Group378.side31211_sound⟩
def t28892 : Card gx false := ⟨Group352.side28892,Group352.side28892_sound⟩
def t28893 : Card gx false := ⟨Group352.side28893,Group352.side28893_sound⟩
def t28894 : Card gx false := ⟨Group352.side28894,Group352.side28894_sound⟩
def t28895 : Card gx false := ⟨Group352.side28895,Group352.side28895_sound⟩
def t31212 : Card gy true := ⟨Group378.side31212,Group378.side31212_sound⟩
def t31213 : Card gy true := ⟨Group378.side31213,Group378.side31213_sound⟩
def t28899 : Card gx false := ⟨Group352.side28899,Group352.side28899_sound⟩
def t28900 : Card gx false := ⟨Group352.side28900,Group352.side28900_sound⟩
def t28901 : Card gx false := ⟨Group352.side28901,Group352.side28901_sound⟩
def t28902 : Card gx false := ⟨Group352.side28902,Group352.side28902_sound⟩
def t28903 : Card gx false := ⟨Group352.side28903,Group352.side28903_sound⟩
def t31214 : Card gy true := ⟨Group378.side31214,Group378.side31214_sound⟩
def t31215 : Card gy true := ⟨Group378.side31215,Group378.side31215_sound⟩
def t31216 : Card gy true := ⟨Group378.side31216,Group378.side31216_sound⟩
def t31217 : Card gy true := ⟨Group378.side31217,Group378.side31217_sound⟩
def t31218 : Card gy true := ⟨Group378.side31218,Group378.side31218_sound⟩
def t31219 : Card gy true := ⟨Group378.side31219,Group378.side31219_sound⟩
def t31220 : Card gy true := ⟨Group378.side31220,Group378.side31220_sound⟩
def t31221 : Card gy true := ⟨Group378.side31221,Group378.side31221_sound⟩
def t31222 : Card gy true := ⟨Group378.side31222,Group378.side31222_sound⟩
def t31223 : Card gy true := ⟨Group378.side31223,Group378.side31223_sound⟩
def t31224 : Card gy true := ⟨Group378.side31224,Group378.side31224_sound⟩
def t28908 : Card gx false := ⟨Group352.side28908,Group352.side28908_sound⟩
def t28909 : Card gx false := ⟨Group352.side28909,Group352.side28909_sound⟩
def t31225 : Card gy true := ⟨Group378.side31225,Group378.side31225_sound⟩
def t31226 : Card gy true := ⟨Group378.side31226,Group378.side31226_sound⟩
def t28910 : Card gx false := ⟨Group352.side28910,Group352.side28910_sound⟩
def t28911 : Card gx false := ⟨Group352.side28911,Group352.side28911_sound⟩
def t31227 : Card gy true := ⟨Group378.side31227,Group378.side31227_sound⟩
def t31228 : Card gy true := ⟨Group378.side31228,Group378.side31228_sound⟩
def t28916 : Card gx false := ⟨Group352.side28916,Group352.side28916_sound⟩
def t28917 : Card gx false := ⟨Group352.side28917,Group352.side28917_sound⟩
def t28920 : Card gx false := ⟨Group352.side28920,Group352.side28920_sound⟩
def t28921 : Card gx false := ⟨Group352.side28921,Group352.side28921_sound⟩
def t28904 : Card gx false := ⟨Group352.side28904,Group352.side28904_sound⟩
def t31229 : Card gy true := ⟨Group378.side31229,Group378.side31229_sound⟩
def t28905 : Card gx false := ⟨Group352.side28905,Group352.side28905_sound⟩
def t31230 : Card gy true := ⟨Group378.side31230,Group378.side31230_sound⟩
def t31231 : Card gy true := ⟨Group378.side31231,Group378.side31231_sound⟩
def t31232 : Card gy true := ⟨Group378.side31232,Group378.side31232_sound⟩
def t31233 : Card gy true := ⟨Group378.side31233,Group378.side31233_sound⟩
def t28922 : Card gx false := ⟨Group353.side28922,Group353.side28922_sound⟩
def t31234 : Card gy true := ⟨Group378.side31234,Group378.side31234_sound⟩
def t28923 : Card gx false := ⟨Group353.side28923,Group353.side28923_sound⟩
def t28942 : Card gx false := ⟨Group353.side28942,Group353.side28942_sound⟩
def t28943 : Card gx false := ⟨Group353.side28943,Group353.side28943_sound⟩
def t28938 : Card gx false := ⟨Group353.side28938,Group353.side28938_sound⟩
def t28939 : Card gx false := ⟨Group353.side28939,Group353.side28939_sound⟩
def t28912 : Card gx false := ⟨Group352.side28912,Group352.side28912_sound⟩
def t28913 : Card gx false := ⟨Group352.side28913,Group352.side28913_sound⟩
def t28914 : Card gx false := ⟨Group352.side28914,Group352.side28914_sound⟩
def t28915 : Card gx false := ⟨Group352.side28915,Group352.side28915_sound⟩
def t28918 : Card gx false := ⟨Group352.side28918,Group352.side28918_sound⟩
def t28919 : Card gx false := ⟨Group352.side28919,Group352.side28919_sound⟩
def t28984 : Card gx false := ⟨Group353.side28984,Group353.side28984_sound⟩
def t28985 : Card gx false := ⟨Group353.side28985,Group353.side28985_sound⟩
def t31235 : Card gy true := ⟨Group378.side31235,Group378.side31235_sound⟩
def t31236 : Card gy true := ⟨Group378.side31236,Group378.side31236_sound⟩
def t28988 : Card gx false := ⟨Group353.side28988,Group353.side28988_sound⟩
def t28989 : Card gx false := ⟨Group353.side28989,Group353.side28989_sound⟩
def t28990 : Card gx false := ⟨Group353.side28990,Group353.side28990_sound⟩
def t28991 : Card gx false := ⟨Group353.side28991,Group353.side28991_sound⟩
def t28992 : Card gx false := ⟨Group353.side28992,Group353.side28992_sound⟩
def t28993 : Card gx false := ⟨Group353.side28993,Group353.side28993_sound⟩
def t28998 : Card gx false := ⟨Group353.side28998,Group353.side28998_sound⟩
def t29002 : Card gx false := ⟨Group353.side29002,Group353.side29002_sound⟩
def t29003 : Card gx false := ⟨Group353.side29003,Group353.side29003_sound⟩
def t31237 : Card gy true := ⟨Group378.side31237,Group378.side31237_sound⟩
def t31238 : Card gy true := ⟨Group378.side31238,Group378.side31238_sound⟩
def t29006 : Card gx false := ⟨Group353.side29006,Group353.side29006_sound⟩
def t29007 : Card gx false := ⟨Group353.side29007,Group353.side29007_sound⟩
def t29012 : Card gx false := ⟨Group354.side29012,Group354.side29012_sound⟩
def t29013 : Card gx false := ⟨Group354.side29013,Group354.side29013_sound⟩
def t29010 : Card gx false := ⟨Group354.side29010,Group354.side29010_sound⟩
def t29011 : Card gx false := ⟨Group354.side29011,Group354.side29011_sound⟩
def t29018 : Card gx false := ⟨Group354.side29018,Group354.side29018_sound⟩
def t29019 : Card gx false := ⟨Group354.side29019,Group354.side29019_sound⟩
def t29016 : Card gx false := ⟨Group354.side29016,Group354.side29016_sound⟩
def t29017 : Card gx false := ⟨Group354.side29017,Group354.side29017_sound⟩
def t28994 : Card gx false := ⟨Group353.side28994,Group353.side28994_sound⟩
def t28995 : Card gx false := ⟨Group353.side28995,Group353.side28995_sound⟩
def t28996 : Card gx false := ⟨Group353.side28996,Group353.side28996_sound⟩
def t28997 : Card gx false := ⟨Group353.side28997,Group353.side28997_sound⟩
def t29024 : Card gx false := ⟨Group354.side29024,Group354.side29024_sound⟩
def t29025 : Card gx false := ⟨Group354.side29025,Group354.side29025_sound⟩
def t29028 : Card gx false := ⟨Group354.side29028,Group354.side29028_sound⟩
def t29029 : Card gx false := ⟨Group354.side29029,Group354.side29029_sound⟩
def t29032 : Card gx false := ⟨Group354.side29032,Group354.side29032_sound⟩
def t29033 : Card gx false := ⟨Group354.side29033,Group354.side29033_sound⟩
def t29034 : Card gx false := ⟨Group354.side29034,Group354.side29034_sound⟩
def t29035 : Card gx false := ⟨Group354.side29035,Group354.side29035_sound⟩
def t29042 : Card gx false := ⟨Group354.side29042,Group354.side29042_sound⟩
def t29043 : Card gx false := ⟨Group354.side29043,Group354.side29043_sound⟩
def t29044 : Card gx false := ⟨Group354.side29044,Group354.side29044_sound⟩
def t29045 : Card gx false := ⟨Group354.side29045,Group354.side29045_sound⟩
def t29046 : Card gx false := ⟨Group354.side29046,Group354.side29046_sound⟩
def t29047 : Card gx false := ⟨Group354.side29047,Group354.side29047_sound⟩
def t29048 : Card gx false := ⟨Group354.side29048,Group354.side29048_sound⟩
def t29049 : Card gx false := ⟨Group354.side29049,Group354.side29049_sound⟩
def t29050 : Card gx false := ⟨Group354.side29050,Group354.side29050_sound⟩
def t29051 : Card gx false := ⟨Group354.side29051,Group354.side29051_sound⟩
def t29052 : Card gx false := ⟨Group354.side29052,Group354.side29052_sound⟩
def t29053 : Card gx false := ⟨Group354.side29053,Group354.side29053_sound⟩
def t29054 : Card gx false := ⟨Group354.side29054,Group354.side29054_sound⟩
def t29055 : Card gx false := ⟨Group354.side29055,Group354.side29055_sound⟩
def t31239 : Card gy true := ⟨Group378.side31239,Group378.side31239_sound⟩
def t29056 : Card gx false := ⟨Group354.side29056,Group354.side29056_sound⟩
def t29094 : Card gx false := ⟨Group354.side29094,Group354.side29094_sound⟩
def t31240 : Card gy true := ⟨Group378.side31240,Group378.side31240_sound⟩
def t29095 : Card gx false := ⟨Group354.side29095,Group354.side29095_sound⟩
def t29058 : Card gx false := ⟨Group354.side29058,Group354.side29058_sound⟩
def t29059 : Card gx false := ⟨Group354.side29059,Group354.side29059_sound⟩
def t29060 : Card gx false := ⟨Group354.side29060,Group354.side29060_sound⟩
def t29096 : Card gx false := ⟨Group354.side29096,Group354.side29096_sound⟩
def t29097 : Card gx false := ⟨Group354.side29097,Group354.side29097_sound⟩
def t29061 : Card gx false := ⟨Group354.side29061,Group354.side29061_sound⟩
def t29062 : Card gx false := ⟨Group354.side29062,Group354.side29062_sound⟩
def t29098 : Card gx false := ⟨Group354.side29098,Group354.side29098_sound⟩
def t29099 : Card gx false := ⟨Group354.side29099,Group354.side29099_sound⟩
def t29063 : Card gx false := ⟨Group354.side29063,Group354.side29063_sound⟩
def t29064 : Card gx false := ⟨Group354.side29064,Group354.side29064_sound⟩
def t29065 : Card gx false := ⟨Group354.side29065,Group354.side29065_sound⟩
def t29066 : Card gx false := ⟨Group354.side29066,Group354.side29066_sound⟩
def t29067 : Card gx false := ⟨Group354.side29067,Group354.side29067_sound⟩
def t29068 : Card gx false := ⟨Group354.side29068,Group354.side29068_sound⟩
def t29071 : Card gx false := ⟨Group354.side29071,Group354.side29071_sound⟩
def t29072 : Card gx false := ⟨Group354.side29072,Group354.side29072_sound⟩
def t29069 : Card gx false := ⟨Group354.side29069,Group354.side29069_sound⟩
def t29070 : Card gx false := ⟨Group354.side29070,Group354.side29070_sound⟩
def t29073 : Card gx false := ⟨Group354.side29073,Group354.side29073_sound⟩
def t29074 : Card gx false := ⟨Group354.side29074,Group354.side29074_sound⟩
def t29075 : Card gx false := ⟨Group354.side29075,Group354.side29075_sound⟩
def t29076 : Card gx false := ⟨Group354.side29076,Group354.side29076_sound⟩
def t29077 : Card gx false := ⟨Group354.side29077,Group354.side29077_sound⟩
def t29113 : Card gx false := ⟨Group355.side29113,Group355.side29113_sound⟩
def t29114 : Card gx false := ⟨Group355.side29114,Group355.side29114_sound⟩
def t29078 : Card gx false := ⟨Group354.side29078,Group354.side29078_sound⟩
def t29117 : Card gx false := ⟨Group355.side29117,Group355.side29117_sound⟩
def t29118 : Card gx false := ⟨Group355.side29118,Group355.side29118_sound⟩
def t29080 : Card gx false := ⟨Group354.side29080,Group354.side29080_sound⟩
def t29081 : Card gx false := ⟨Group354.side29081,Group354.side29081_sound⟩
def t31241 : Card gy true := ⟨Group378.side31241,Group378.side31241_sound⟩
def t29082 : Card gx false := ⟨Group354.side29082,Group354.side29082_sound⟩
def t29083 : Card gx false := ⟨Group354.side29083,Group354.side29083_sound⟩
def t29086 : Card gx false := ⟨Group354.side29086,Group354.side29086_sound⟩
def t29087 : Card gx false := ⟨Group354.side29087,Group354.side29087_sound⟩
def t29084 : Card gx false := ⟨Group354.side29084,Group354.side29084_sound⟩
def t29085 : Card gx false := ⟨Group354.side29085,Group354.side29085_sound⟩
def t29266 : Card gx false := ⟨Group356.side29266,Group356.side29266_sound⟩
def t29267 : Card gx false := ⟨Group356.side29267,Group356.side29267_sound⟩
def t31242 : Card gy true := ⟨Group378.side31242,Group378.side31242_sound⟩
def t31243 : Card gy true := ⟨Group378.side31243,Group378.side31243_sound⟩
def t29088 : Card gx false := ⟨Group354.side29088,Group354.side29088_sound⟩
def t31244 : Card gy true := ⟨Group378.side31244,Group378.side31244_sound⟩
def t29089 : Card gx false := ⟨Group354.side29089,Group354.side29089_sound⟩
def t29090 : Card gx false := ⟨Group354.side29090,Group354.side29090_sound⟩
def t29091 : Card gx false := ⟨Group354.side29091,Group354.side29091_sound⟩
def t31245 : Card gy true := ⟨Group378.side31245,Group378.side31245_sound⟩
def t31246 : Card gy true := ⟨Group378.side31246,Group378.side31246_sound⟩
def t31247 : Card gy true := ⟨Group378.side31247,Group378.side31247_sound⟩
def t29092 : Card gx false := ⟨Group354.side29092,Group354.side29092_sound⟩
def t29093 : Card gx false := ⟨Group354.side29093,Group354.side29093_sound⟩
def t31248 : Card gy true := ⟨Group378.side31248,Group378.side31248_sound⟩
def t31249 : Card gy true := ⟨Group378.side31249,Group378.side31249_sound⟩
def t31250 : Card gy true := ⟨Group378.side31250,Group378.side31250_sound⟩
def t29348 : Card gx false := ⟨Group357.side29348,Group357.side29348_sound⟩
def t29349 : Card gx false := ⟨Group357.side29349,Group357.side29349_sound⟩
def t29107 : Card gx false := ⟨Group355.side29107,Group355.side29107_sound⟩
def t29108 : Card gx false := ⟨Group355.side29108,Group355.side29108_sound⟩
def t29109 : Card gx false := ⟨Group355.side29109,Group355.side29109_sound⟩
def t29110 : Card gx false := ⟨Group355.side29110,Group355.side29110_sound⟩
def t31251 : Card gy true := ⟨Group378.side31251,Group378.side31251_sound⟩
def t31252 : Card gy true := ⟨Group378.side31252,Group378.side31252_sound⟩
def t29322 : Card gx false := ⟨Group357.side29322,Group357.side29322_sound⟩
def t29323 : Card gx false := ⟨Group357.side29323,Group357.side29323_sound⟩
def t31253 : Card gy true := ⟨Group378.side31253,Group378.side31253_sound⟩
def t31254 : Card gy true := ⟨Group378.side31254,Group378.side31254_sound⟩
def t29340 : Card gx false := ⟨Group357.side29340,Group357.side29340_sound⟩
def t29341 : Card gx false := ⟨Group357.side29341,Group357.side29341_sound⟩
def t31255 : Card gx false := ⟨Group378.side31255,Group378.side31255_sound⟩
def t31256 : Card gx false := ⟨Group378.side31256,Group378.side31256_sound⟩
def t29101 : Card gx false := ⟨Group354.side29101,Group354.side29101_sound⟩
def t29102 : Card gx false := ⟨Group354.side29102,Group354.side29102_sound⟩
def t31257 : Card gy true := ⟨Group378.side31257,Group378.side31257_sound⟩
def t31258 : Card gy true := ⟨Group378.side31258,Group378.side31258_sound⟩
def t29103 : Card gx false := ⟨Group354.side29103,Group354.side29103_sound⟩
def t29104 : Card gx false := ⟨Group354.side29104,Group354.side29104_sound⟩
def t29328 : Card gx false := ⟨Group357.side29328,Group357.side29328_sound⟩
def t29329 : Card gx false := ⟨Group357.side29329,Group357.side29329_sound⟩
def t29105 : Card gx false := ⟨Group355.side29105,Group355.side29105_sound⟩
def t29106 : Card gx false := ⟨Group355.side29106,Group355.side29106_sound⟩
def t29111 : Card gx false := ⟨Group355.side29111,Group355.side29111_sound⟩
def t29112 : Card gx false := ⟨Group355.side29112,Group355.side29112_sound⟩
def t29115 : Card gx false := ⟨Group355.side29115,Group355.side29115_sound⟩
def t29116 : Card gx false := ⟨Group355.side29116,Group355.side29116_sound⟩
def t31259 : Card gx false := ⟨Group378.side31259,Group378.side31259_sound⟩
def t31260 : Card gx false := ⟨Group378.side31260,Group378.side31260_sound⟩
def t31261 : Card gx false := ⟨Group378.side31261,Group378.side31261_sound⟩
def t31262 : Card gx false := ⟨Group378.side31262,Group378.side31262_sound⟩
def t29079 : Card gx false := ⟨Group354.side29079,Group354.side29079_sound⟩
def t29119 : Card gx false := ⟨Group355.side29119,Group355.side29119_sound⟩
def t29120 : Card gx false := ⟨Group355.side29120,Group355.side29120_sound⟩
def t31263 : Card gy true := ⟨Group378.side31263,Group378.side31263_sound⟩
def t29121 : Card gx false := ⟨Group355.side29121,Group355.side29121_sound⟩
def t29122 : Card gx false := ⟨Group355.side29122,Group355.side29122_sound⟩
def t29123 : Card gx false := ⟨Group355.side29123,Group355.side29123_sound⟩
def t29124 : Card gx false := ⟨Group355.side29124,Group355.side29124_sound⟩
def t29125 : Card gx false := ⟨Group355.side29125,Group355.side29125_sound⟩
def t31264 : Card gy true := ⟨Group378.side31264,Group378.side31264_sound⟩
def t29126 : Card gx false := ⟨Group355.side29126,Group355.side29126_sound⟩
def t29127 : Card gx false := ⟨Group355.side29127,Group355.side29127_sound⟩
def t29128 : Card gx false := ⟨Group355.side29128,Group355.side29128_sound⟩
def t29129 : Card gx false := ⟨Group355.side29129,Group355.side29129_sound⟩
def t29143 : Card gx false := ⟨Group355.side29143,Group355.side29143_sound⟩
def t29144 : Card gx false := ⟨Group355.side29144,Group355.side29144_sound⟩
def t29130 : Card gx false := ⟨Group355.side29130,Group355.side29130_sound⟩
def t29131 : Card gx false := ⟨Group355.side29131,Group355.side29131_sound⟩
def t29139 : Card gx false := ⟨Group355.side29139,Group355.side29139_sound⟩
def t29140 : Card gx false := ⟨Group355.side29140,Group355.side29140_sound⟩
def t29141 : Card gx false := ⟨Group355.side29141,Group355.side29141_sound⟩
def t29142 : Card gx false := ⟨Group355.side29142,Group355.side29142_sound⟩
def t29132 : Card gx false := ⟨Group355.side29132,Group355.side29132_sound⟩
def t31265 : Card gy true := ⟨Group378.side31265,Group378.side31265_sound⟩
def t31266 : Card gy true := ⟨Group378.side31266,Group378.side31266_sound⟩
def t29135 : Card gx false := ⟨Group355.side29135,Group355.side29135_sound⟩
def t29136 : Card gx false := ⟨Group355.side29136,Group355.side29136_sound⟩
def t29137 : Card gx false := ⟨Group355.side29137,Group355.side29137_sound⟩
def t29138 : Card gx false := ⟨Group355.side29138,Group355.side29138_sound⟩
def t31267 : Card gy true := ⟨Group378.side31267,Group378.side31267_sound⟩
def t31268 : Card gy true := ⟨Group378.side31268,Group378.side31268_sound⟩
def t31269 : Card gy true := ⟨Group378.side31269,Group378.side31269_sound⟩
def t31270 : Card gx false := ⟨Group378.side31270,Group378.side31270_sound⟩
def t31271 : Card gx false := ⟨Group378.side31271,Group378.side31271_sound⟩
def t29159 : Card gx false := ⟨Group355.side29159,Group355.side29159_sound⟩
def t29160 : Card gx false := ⟨Group355.side29160,Group355.side29160_sound⟩
def t31272 : Card gy true := ⟨Group378.side31272,Group378.side31272_sound⟩
def t31273 : Card gy true := ⟨Group378.side31273,Group378.side31273_sound⟩
def t29161 : Card gx false := ⟨Group355.side29161,Group355.side29161_sound⟩
def t29162 : Card gx false := ⟨Group355.side29162,Group355.side29162_sound⟩
def t29147 : Card gx false := ⟨Group355.side29147,Group355.side29147_sound⟩
def t29148 : Card gx false := ⟨Group355.side29148,Group355.side29148_sound⟩
def t29146 : Card gx false := ⟨Group355.side29146,Group355.side29146_sound⟩
def t29150 : Card gx false := ⟨Group355.side29150,Group355.side29150_sound⟩
def t29151 : Card gx false := ⟨Group355.side29151,Group355.side29151_sound⟩
def t29176 : Card gx false := ⟨Group355.side29176,Group355.side29176_sound⟩
def t29177 : Card gx false := ⟨Group355.side29177,Group355.side29177_sound⟩
def t29168 : Card gx false := ⟨Group355.side29168,Group355.side29168_sound⟩
def t29169 : Card gx false := ⟨Group355.side29169,Group355.side29169_sound⟩
def t29153 : Card gx false := ⟨Group355.side29153,Group355.side29153_sound⟩
def t29154 : Card gx false := ⟨Group355.side29154,Group355.side29154_sound⟩
def t29155 : Card gx false := ⟨Group355.side29155,Group355.side29155_sound⟩
def t29156 : Card gx false := ⟨Group355.side29156,Group355.side29156_sound⟩
def t31274 : Card gy true := ⟨Group378.side31274,Group378.side31274_sound⟩
def t31275 : Card gy true := ⟨Group378.side31275,Group378.side31275_sound⟩
def t29157 : Card gx false := ⟨Group355.side29157,Group355.side29157_sound⟩
def t29158 : Card gx false := ⟨Group355.side29158,Group355.side29158_sound⟩
def t31276 : Card gx false := ⟨Group378.side31276,Group378.side31276_sound⟩
def t31277 : Card gx false := ⟨Group378.side31277,Group378.side31277_sound⟩
def t29164 : Card gx false := ⟨Group355.side29164,Group355.side29164_sound⟩
def t29165 : Card gx false := ⟨Group355.side29165,Group355.side29165_sound⟩
def t31278 : Card gx false := ⟨Group378.side31278,Group378.side31278_sound⟩
def t31279 : Card gx false := ⟨Group378.side31279,Group378.side31279_sound⟩
def t31280 : Card gx false := ⟨Group378.side31280,Group378.side31280_sound⟩
def t31281 : Card gx false := ⟨Group378.side31281,Group378.side31281_sound⟩
def t31282 : Card gy true := ⟨Group378.side31282,Group378.side31282_sound⟩
def t31283 : Card gy true := ⟨Group378.side31283,Group378.side31283_sound⟩
def t29172 : Card gx false := ⟨Group355.side29172,Group355.side29172_sound⟩
def t29173 : Card gx false := ⟨Group355.side29173,Group355.side29173_sound⟩
def t29166 : Card gx false := ⟨Group355.side29166,Group355.side29166_sound⟩
def t29167 : Card gx false := ⟨Group355.side29167,Group355.side29167_sound⟩
def t29174 : Card gx false := ⟨Group355.side29174,Group355.side29174_sound⟩
def t29175 : Card gx false := ⟨Group355.side29175,Group355.side29175_sound⟩
def t29170 : Card gx false := ⟨Group355.side29170,Group355.side29170_sound⟩
def t29171 : Card gx false := ⟨Group355.side29171,Group355.side29171_sound⟩
def t31284 : Card gy true := ⟨Group378.side31284,Group378.side31284_sound⟩
def t31285 : Card gx false := ⟨Group378.side31285,Group378.side31285_sound⟩
def t31286 : Card gx false := ⟨Group378.side31286,Group378.side31286_sound⟩
def t29359 : Card gx false := ⟨Group357.side29359,Group357.side29359_sound⟩
def t29360 : Card gx false := ⟨Group357.side29360,Group357.side29360_sound⟩
def t29178 : Card gx false := ⟨Group355.side29178,Group355.side29178_sound⟩
def t29181 : Card gx false := ⟨Group355.side29181,Group355.side29181_sound⟩
def t29182 : Card gx false := ⟨Group355.side29182,Group355.side29182_sound⟩
def t31287 : Card gy true := ⟨Group378.side31287,Group378.side31287_sound⟩
def t31288 : Card gy true := ⟨Group378.side31288,Group378.side31288_sound⟩
def t31289 : Card gx false := ⟨Group378.side31289,Group378.side31289_sound⟩
def t31290 : Card gx false := ⟨Group378.side31290,Group378.side31290_sound⟩
def t31291 : Card gx false := ⟨Group378.side31291,Group378.side31291_sound⟩
def t31292 : Card gx false := ⟨Group378.side31292,Group378.side31292_sound⟩
def t31293 : Card gy true := ⟨Group378.side31293,Group378.side31293_sound⟩
def t31294 : Card gy true := ⟨Group378.side31294,Group378.side31294_sound⟩
def t31295 : Card gy true := ⟨Group378.side31295,Group378.side31295_sound⟩
def t29183 : Card gx false := ⟨Group355.side29183,Group355.side29183_sound⟩
def t29361 : Card gx false := ⟨Group357.side29361,Group357.side29361_sound⟩
def t29362 : Card gx false := ⟨Group357.side29362,Group357.side29362_sound⟩
def t29188 : Card gx false := ⟨Group355.side29188,Group355.side29188_sound⟩
def t29375 : Card gx false := ⟨Group358.side29375,Group358.side29375_sound⟩
def t29376 : Card gx false := ⟨Group358.side29376,Group358.side29376_sound⟩
def t29373 : Card gx false := ⟨Group357.side29373,Group357.side29373_sound⟩
def t29374 : Card gx false := ⟨Group357.side29374,Group357.side29374_sound⟩
def t31296 : Card gx false := ⟨Group379.side31296,Group379.side31296_sound⟩
def t31297 : Card gx false := ⟨Group379.side31297,Group379.side31297_sound⟩
def t31298 : Card gx false := ⟨Group379.side31298,Group379.side31298_sound⟩
def t31299 : Card gx false := ⟨Group379.side31299,Group379.side31299_sound⟩
def t31300 : Card gy true := ⟨Group379.side31300,Group379.side31300_sound⟩
def t31301 : Card gy true := ⟨Group379.side31301,Group379.side31301_sound⟩
def t31302 : Card gx false := ⟨Group379.side31302,Group379.side31302_sound⟩
def t31303 : Card gx false := ⟨Group379.side31303,Group379.side31303_sound⟩
def t31304 : Card gx false := ⟨Group379.side31304,Group379.side31304_sound⟩
def t31305 : Card gx false := ⟨Group379.side31305,Group379.side31305_sound⟩
def t31306 : Card gx false := ⟨Group379.side31306,Group379.side31306_sound⟩
def t31307 : Card gx false := ⟨Group379.side31307,Group379.side31307_sound⟩
def t31308 : Card gx false := ⟨Group379.side31308,Group379.side31308_sound⟩
def t31309 : Card gy true := ⟨Group379.side31309,Group379.side31309_sound⟩
def t31310 : Card gy true := ⟨Group379.side31310,Group379.side31310_sound⟩
def t31311 : Card gx false := ⟨Group379.side31311,Group379.side31311_sound⟩
def t31312 : Card gx false := ⟨Group379.side31312,Group379.side31312_sound⟩
def t31313 : Card gx false := ⟨Group379.side31313,Group379.side31313_sound⟩
def t31314 : Card gx false := ⟨Group379.side31314,Group379.side31314_sound⟩
def t31315 : Card gy true := ⟨Group379.side31315,Group379.side31315_sound⟩
def t31316 : Card gx false := ⟨Group379.side31316,Group379.side31316_sound⟩
def t31317 : Card gy true := ⟨Group379.side31317,Group379.side31317_sound⟩
def t31318 : Card gx false := ⟨Group379.side31318,Group379.side31318_sound⟩
def t31319 : Card gx false := ⟨Group379.side31319,Group379.side31319_sound⟩
def t31320 : Card gx false := ⟨Group379.side31320,Group379.side31320_sound⟩
def t31321 : Card gx false := ⟨Group379.side31321,Group379.side31321_sound⟩
def t31322 : Card gx false := ⟨Group379.side31322,Group379.side31322_sound⟩
def t31323 : Card gy true := ⟨Group379.side31323,Group379.side31323_sound⟩
def t31324 : Card gy true := ⟨Group379.side31324,Group379.side31324_sound⟩
def t31325 : Card gy true := ⟨Group379.side31325,Group379.side31325_sound⟩
def t31326 : Card gx false := ⟨Group379.side31326,Group379.side31326_sound⟩
def t29187 : Card gx false := ⟨Group355.side29187,Group355.side29187_sound⟩
def t29189 : Card gx false := ⟨Group355.side29189,Group355.side29189_sound⟩
def t29193 : Card gx false := ⟨Group356.side29193,Group356.side29193_sound⟩
def t31327 : Card gy true := ⟨Group379.side31327,Group379.side31327_sound⟩
def t31328 : Card gy true := ⟨Group379.side31328,Group379.side31328_sound⟩
def t31329 : Card gy true := ⟨Group379.side31329,Group379.side31329_sound⟩
def t31330 : Card gy true := ⟨Group379.side31330,Group379.side31330_sound⟩
def t31331 : Card gy true := ⟨Group379.side31331,Group379.side31331_sound⟩
def t31332 : Card gy true := ⟨Group379.side31332,Group379.side31332_sound⟩
def t31333 : Card gx false := ⟨Group379.side31333,Group379.side31333_sound⟩
def t31334 : Card gy true := ⟨Group379.side31334,Group379.side31334_sound⟩
def t31335 : Card gy true := ⟨Group379.side31335,Group379.side31335_sound⟩
def t31336 : Card gy true := ⟨Group379.side31336,Group379.side31336_sound⟩
def t31337 : Card gy true := ⟨Group379.side31337,Group379.side31337_sound⟩
def t31338 : Card gy true := ⟨Group379.side31338,Group379.side31338_sound⟩
def t31339 : Card gy true := ⟨Group379.side31339,Group379.side31339_sound⟩
def t31340 : Card gx false := ⟨Group379.side31340,Group379.side31340_sound⟩
def t31341 : Card gx false := ⟨Group379.side31341,Group379.side31341_sound⟩
def t31342 : Card gy true := ⟨Group379.side31342,Group379.side31342_sound⟩
def t31343 : Card gy true := ⟨Group379.side31343,Group379.side31343_sound⟩
def t31344 : Card gy true := ⟨Group379.side31344,Group379.side31344_sound⟩
def t31345 : Card gy true := ⟨Group379.side31345,Group379.side31345_sound⟩
def t29194 : Card gx false := ⟨Group356.side29194,Group356.side29194_sound⟩
def t31346 : Card gx false := ⟨Group379.side31346,Group379.side31346_sound⟩
def t31347 : Card gy true := ⟨Group379.side31347,Group379.side31347_sound⟩
def t31348 : Card gy true := ⟨Group379.side31348,Group379.side31348_sound⟩
def t29191 : Card gx false := ⟨Group355.side29191,Group355.side29191_sound⟩
def t31349 : Card gy true := ⟨Group379.side31349,Group379.side31349_sound⟩
def t31350 : Card gy true := ⟨Group379.side31350,Group379.side31350_sound⟩
def t31351 : Card gy true := ⟨Group379.side31351,Group379.side31351_sound⟩
def t31352 : Card gy true := ⟨Group379.side31352,Group379.side31352_sound⟩
def t31353 : Card gy true := ⟨Group379.side31353,Group379.side31353_sound⟩
def t31354 : Card gy true := ⟨Group379.side31354,Group379.side31354_sound⟩
def t31355 : Card gy true := ⟨Group379.side31355,Group379.side31355_sound⟩
def t31356 : Card gy true := ⟨Group379.side31356,Group379.side31356_sound⟩
def t29192 : Card gx false := ⟨Group356.side29192,Group356.side29192_sound⟩
def t31357 : Card gy true := ⟨Group379.side31357,Group379.side31357_sound⟩
def t31358 : Card gy true := ⟨Group379.side31358,Group379.side31358_sound⟩
def t31359 : Card gy true := ⟨Group379.side31359,Group379.side31359_sound⟩
def t31360 : Card gy true := ⟨Group379.side31360,Group379.side31360_sound⟩
def t31361 : Card gy true := ⟨Group379.side31361,Group379.side31361_sound⟩
def t31362 : Card gy true := ⟨Group379.side31362,Group379.side31362_sound⟩
def t31363 : Card gy true := ⟨Group379.side31363,Group379.side31363_sound⟩
def t31364 : Card gy true := ⟨Group379.side31364,Group379.side31364_sound⟩
def t29237 : Card gx false := ⟨Group356.side29237,Group356.side29237_sound⟩
def t29238 : Card gx false := ⟨Group356.side29238,Group356.side29238_sound⟩
def t29203 : Card gx false := ⟨Group356.side29203,Group356.side29203_sound⟩
def t29204 : Card gx false := ⟨Group356.side29204,Group356.side29204_sound⟩
def t31365 : Card gx false := ⟨Group379.side31365,Group379.side31365_sound⟩
def t31366 : Card gx false := ⟨Group379.side31366,Group379.side31366_sound⟩
def t29205 : Card gx false := ⟨Group356.side29205,Group356.side29205_sound⟩
def t29206 : Card gx false := ⟨Group356.side29206,Group356.side29206_sound⟩
def t29201 : Card gx false := ⟨Group356.side29201,Group356.side29201_sound⟩
def t31367 : Card gx false := ⟨Group379.side31367,Group379.side31367_sound⟩
def t31368 : Card gx false := ⟨Group379.side31368,Group379.side31368_sound⟩
def t31369 : Card gx false := ⟨Group379.side31369,Group379.side31369_sound⟩
def t31370 : Card gx false := ⟨Group379.side31370,Group379.side31370_sound⟩
def t31371 : Card gx false := ⟨Group379.side31371,Group379.side31371_sound⟩
def t31372 : Card gx false := ⟨Group379.side31372,Group379.side31372_sound⟩
def t29208 : Card gx false := ⟨Group356.side29208,Group356.side29208_sound⟩
def t31373 : Card gx false := ⟨Group379.side31373,Group379.side31373_sound⟩
def t31374 : Card gx false := ⟨Group379.side31374,Group379.side31374_sound⟩
def t31375 : Card gx false := ⟨Group379.side31375,Group379.side31375_sound⟩
def t31376 : Card gx false := ⟨Group379.side31376,Group379.side31376_sound⟩
def t31377 : Card gx false := ⟨Group379.side31377,Group379.side31377_sound⟩
def t31378 : Card gx false := ⟨Group379.side31378,Group379.side31378_sound⟩
def t31379 : Card gx false := ⟨Group379.side31379,Group379.side31379_sound⟩
def t31380 : Card gy true := ⟨Group379.side31380,Group379.side31380_sound⟩
def t31381 : Card gx false := ⟨Group379.side31381,Group379.side31381_sound⟩
def t31382 : Card gx false := ⟨Group379.side31382,Group379.side31382_sound⟩
def t31383 : Card gx false := ⟨Group379.side31383,Group379.side31383_sound⟩
def t31384 : Card gx false := ⟨Group379.side31384,Group379.side31384_sound⟩
def t31385 : Card gx false := ⟨Group379.side31385,Group379.side31385_sound⟩
def t31386 : Card gx false := ⟨Group379.side31386,Group379.side31386_sound⟩
def t31387 : Card gx false := ⟨Group379.side31387,Group379.side31387_sound⟩
def t31388 : Card gx false := ⟨Group379.side31388,Group379.side31388_sound⟩
def t31389 : Card gx false := ⟨Group379.side31389,Group379.side31389_sound⟩
def t29217 : Card gx false := ⟨Group356.side29217,Group356.side29217_sound⟩
def t29218 : Card gx false := ⟨Group356.side29218,Group356.side29218_sound⟩
def t31390 : Card gx false := ⟨Group379.side31390,Group379.side31390_sound⟩
def t31391 : Card gx false := ⟨Group379.side31391,Group379.side31391_sound⟩
def t29214 : Card gx false := ⟨Group356.side29214,Group356.side29214_sound⟩
def t29213 : Card gx false := ⟨Group356.side29213,Group356.side29213_sound⟩
def t29207 : Card gx false := ⟨Group356.side29207,Group356.side29207_sound⟩
def t31392 : Card gx false := ⟨Group379.side31392,Group379.side31392_sound⟩
def t31393 : Card gx false := ⟨Group379.side31393,Group379.side31393_sound⟩
def t29210 : Card gx false := ⟨Group356.side29210,Group356.side29210_sound⟩
def t31394 : Card gx false := ⟨Group379.side31394,Group379.side31394_sound⟩
def t31395 : Card gx false := ⟨Group379.side31395,Group379.side31395_sound⟩
def t29209 : Card gx false := ⟨Group356.side29209,Group356.side29209_sound⟩
def t29219 : Card gx false := ⟨Group356.side29219,Group356.side29219_sound⟩
def t29221 : Card gx false := ⟨Group356.side29221,Group356.side29221_sound⟩
def t29222 : Card gx false := ⟨Group356.side29222,Group356.side29222_sound⟩
def t29220 : Card gx false := ⟨Group356.side29220,Group356.side29220_sound⟩
def t29223 : Card gx false := ⟨Group356.side29223,Group356.side29223_sound⟩
def t29224 : Card gx false := ⟨Group356.side29224,Group356.side29224_sound⟩
def t29225 : Card gx false := ⟨Group356.side29225,Group356.side29225_sound⟩
def t31396 : Card gx false := ⟨Group379.side31396,Group379.side31396_sound⟩
def t31397 : Card gx false := ⟨Group379.side31397,Group379.side31397_sound⟩
def t31398 : Card gy true := ⟨Group379.side31398,Group379.side31398_sound⟩
def t31399 : Card gy true := ⟨Group379.side31399,Group379.side31399_sound⟩
def t29190 : Card gx false := ⟨Group355.side29190,Group355.side29190_sound⟩
def t29195 : Card gx false := ⟨Group356.side29195,Group356.side29195_sound⟩
def t31400 : Card gy true := ⟨Group379.side31400,Group379.side31400_sound⟩
def t31401 : Card gy true := ⟨Group379.side31401,Group379.side31401_sound⟩
def t31402 : Card gy true := ⟨Group379.side31402,Group379.side31402_sound⟩
def t31403 : Card gy true := ⟨Group380.side31403,Group380.side31403_sound⟩
def t31404 : Card gy true := ⟨Group380.side31404,Group380.side31404_sound⟩
def t31405 : Card gy true := ⟨Group380.side31405,Group380.side31405_sound⟩
def t31406 : Card gy true := ⟨Group380.side31406,Group380.side31406_sound⟩
def t31407 : Card gy true := ⟨Group380.side31407,Group380.side31407_sound⟩
def t31408 : Card gy true := ⟨Group380.side31408,Group380.side31408_sound⟩
def t31409 : Card gy true := ⟨Group380.side31409,Group380.side31409_sound⟩
def t31410 : Card gy true := ⟨Group380.side31410,Group380.side31410_sound⟩
def t31411 : Card gy true := ⟨Group380.side31411,Group380.side31411_sound⟩
def t31412 : Card gy true := ⟨Group380.side31412,Group380.side31412_sound⟩
def t31413 : Card gy true := ⟨Group380.side31413,Group380.side31413_sound⟩
def t29184 : Card gx false := ⟨Group355.side29184,Group355.side29184_sound⟩
def t29226 : Card gx false := ⟨Group356.side29226,Group356.side29226_sound⟩
def t31414 : Card gy true := ⟨Group380.side31414,Group380.side31414_sound⟩
def t31415 : Card gy true := ⟨Group380.side31415,Group380.side31415_sound⟩
def t31416 : Card gy true := ⟨Group380.side31416,Group380.side31416_sound⟩
def t31417 : Card gy true := ⟨Group380.side31417,Group380.side31417_sound⟩
def t31418 : Card gy true := ⟨Group380.side31418,Group380.side31418_sound⟩
def t31419 : Card gy true := ⟨Group380.side31419,Group380.side31419_sound⟩
def t31420 : Card gy true := ⟨Group380.side31420,Group380.side31420_sound⟩
def t31421 : Card gy true := ⟨Group380.side31421,Group380.side31421_sound⟩
def t31422 : Card gy true := ⟨Group380.side31422,Group380.side31422_sound⟩
def t31423 : Card gy true := ⟨Group380.side31423,Group380.side31423_sound⟩
def t31424 : Card gy true := ⟨Group380.side31424,Group380.side31424_sound⟩
def t31425 : Card gy true := ⟨Group380.side31425,Group380.side31425_sound⟩
def t29216 : Card gx false := ⟨Group356.side29216,Group356.side29216_sound⟩
def t29211 : Card gx false := ⟨Group356.side29211,Group356.side29211_sound⟩
def t29202 : Card gx false := ⟨Group356.side29202,Group356.side29202_sound⟩
def t29215 : Card gx false := ⟨Group356.side29215,Group356.side29215_sound⟩
def t29212 : Card gx false := ⟨Group356.side29212,Group356.side29212_sound⟩
def t31426 : Card gy true := ⟨Group380.side31426,Group380.side31426_sound⟩
def t29239 : Card gx false := ⟨Group356.side29239,Group356.side29239_sound⟩
def t29240 : Card gx false := ⟨Group356.side29240,Group356.side29240_sound⟩
def t31427 : Card gx false := ⟨Group380.side31427,Group380.side31427_sound⟩
def t31428 : Card gx false := ⟨Group380.side31428,Group380.side31428_sound⟩
def t29241 : Card gx false := ⟨Group356.side29241,Group356.side29241_sound⟩
def t29242 : Card gx false := ⟨Group356.side29242,Group356.side29242_sound⟩
def t29243 : Card gx false := ⟨Group356.side29243,Group356.side29243_sound⟩
def t29244 : Card gx false := ⟨Group356.side29244,Group356.side29244_sound⟩
def t29245 : Card gx false := ⟨Group356.side29245,Group356.side29245_sound⟩
def t29246 : Card gx false := ⟨Group356.side29246,Group356.side29246_sound⟩
def t29247 : Card gx false := ⟨Group356.side29247,Group356.side29247_sound⟩
def t29248 : Card gx false := ⟨Group356.side29248,Group356.side29248_sound⟩
def t31429 : Card gx false := ⟨Group380.side31429,Group380.side31429_sound⟩
def t31430 : Card gx false := ⟨Group380.side31430,Group380.side31430_sound⟩
def t29249 : Card gx false := ⟨Group356.side29249,Group356.side29249_sound⟩
def t29250 : Card gx false := ⟨Group356.side29250,Group356.side29250_sound⟩
def t29251 : Card gx false := ⟨Group356.side29251,Group356.side29251_sound⟩
def t29252 : Card gx false := ⟨Group356.side29252,Group356.side29252_sound⟩
def t29253 : Card gx false := ⟨Group356.side29253,Group356.side29253_sound⟩
def t29254 : Card gx false := ⟨Group356.side29254,Group356.side29254_sound⟩
def t29255 : Card gx false := ⟨Group356.side29255,Group356.side29255_sound⟩
def t29256 : Card gx false := ⟨Group356.side29256,Group356.side29256_sound⟩
def t29257 : Card gx false := ⟨Group356.side29257,Group356.side29257_sound⟩
def t29258 : Card gx false := ⟨Group356.side29258,Group356.side29258_sound⟩
def t29259 : Card gx false := ⟨Group356.side29259,Group356.side29259_sound⟩
def t29260 : Card gx false := ⟨Group356.side29260,Group356.side29260_sound⟩
def t31431 : Card gy true := ⟨Group380.side31431,Group380.side31431_sound⟩
def t31432 : Card gy true := ⟨Group380.side31432,Group380.side31432_sound⟩
def t29261 : Card gx false := ⟨Group356.side29261,Group356.side29261_sound⟩
def t29262 : Card gx false := ⟨Group356.side29262,Group356.side29262_sound⟩
def t29263 : Card gx false := ⟨Group356.side29263,Group356.side29263_sound⟩
def t29268 : Card gx false := ⟨Group356.side29268,Group356.side29268_sound⟩
def t29269 : Card gx false := ⟨Group356.side29269,Group356.side29269_sound⟩
def t29284 : Card gx false := ⟨Group356.side29284,Group356.side29284_sound⟩
def t29285 : Card gx false := ⟨Group356.side29285,Group356.side29285_sound⟩
def t29264 : Card gx false := ⟨Group356.side29264,Group356.side29264_sound⟩
def t29265 : Card gx false := ⟨Group356.side29265,Group356.side29265_sound⟩
def t29286 : Card gx false := ⟨Group356.side29286,Group356.side29286_sound⟩
def t29287 : Card gx false := ⟨Group356.side29287,Group356.side29287_sound⟩
def t29292 : Card gx false := ⟨Group356.side29292,Group356.side29292_sound⟩
def t29293 : Card gx false := ⟨Group356.side29293,Group356.side29293_sound⟩
def t29294 : Card gx false := ⟨Group356.side29294,Group356.side29294_sound⟩
def t29295 : Card gx false := ⟨Group356.side29295,Group356.side29295_sound⟩
def t29312 : Card gx false := ⟨Group357.side29312,Group357.side29312_sound⟩
def t29313 : Card gx false := ⟨Group357.side29313,Group357.side29313_sound⟩
def t31433 : Card gy true := ⟨Group380.side31433,Group380.side31433_sound⟩
def t31434 : Card gy true := ⟨Group380.side31434,Group380.side31434_sound⟩
def t29057 : Card gx false := ⟨Group354.side29057,Group354.side29057_sound⟩
def t31435 : Card gx false := ⟨Group380.side31435,Group380.side31435_sound⟩
def t31436 : Card gx false := ⟨Group380.side31436,Group380.side31436_sound⟩
def t29324 : Card gx false := ⟨Group357.side29324,Group357.side29324_sound⟩
def t29325 : Card gx false := ⟨Group357.side29325,Group357.side29325_sound⟩
def t29326 : Card gx false := ⟨Group357.side29326,Group357.side29326_sound⟩
def t29327 : Card gx false := ⟨Group357.side29327,Group357.side29327_sound⟩
def t31437 : Card gy true := ⟨Group380.side31437,Group380.side31437_sound⟩
def t31438 : Card gy true := ⟨Group380.side31438,Group380.side31438_sound⟩
def t29145 : Card gx false := ⟨Group355.side29145,Group355.side29145_sound⟩
def t29152 : Card gx false := ⟨Group355.side29152,Group355.side29152_sound⟩
def t31439 : Card gx false := ⟨Group380.side31439,Group380.side31439_sound⟩
def t31440 : Card gx false := ⟨Group380.side31440,Group380.side31440_sound⟩
def t31441 : Card gx false := ⟨Group380.side31441,Group380.side31441_sound⟩
def t31442 : Card gx false := ⟨Group380.side31442,Group380.side31442_sound⟩
def t31443 : Card gy true := ⟨Group380.side31443,Group380.side31443_sound⟩
def t31444 : Card gy true := ⟨Group380.side31444,Group380.side31444_sound⟩
def t31445 : Card gy true := ⟨Group380.side31445,Group380.side31445_sound⟩
def t31446 : Card gy true := ⟨Group380.side31446,Group380.side31446_sound⟩
def t31447 : Card gy true := ⟨Group380.side31447,Group380.side31447_sound⟩
def t31448 : Card gy true := ⟨Group380.side31448,Group380.side31448_sound⟩
def t31449 : Card gy true := ⟨Group380.side31449,Group380.side31449_sound⟩
def t31450 : Card gy true := ⟨Group380.side31450,Group380.side31450_sound⟩
def t31451 : Card gy true := ⟨Group380.side31451,Group380.side31451_sound⟩
def t31452 : Card gy true := ⟨Group380.side31452,Group380.side31452_sound⟩
def t31453 : Card gx false := ⟨Group380.side31453,Group380.side31453_sound⟩
def t31454 : Card gx false := ⟨Group380.side31454,Group380.side31454_sound⟩
def t31455 : Card gy true := ⟨Group380.side31455,Group380.side31455_sound⟩
def t31456 : Card gy true := ⟨Group380.side31456,Group380.side31456_sound⟩
def t31457 : Card gy true := ⟨Group380.side31457,Group380.side31457_sound⟩
def t31458 : Card gy true := ⟨Group380.side31458,Group380.side31458_sound⟩
def t31459 : Card gy true := ⟨Group380.side31459,Group380.side31459_sound⟩
def t31460 : Card gy true := ⟨Group380.side31460,Group380.side31460_sound⟩
def t31461 : Card gy true := ⟨Group380.side31461,Group380.side31461_sound⟩
def t31462 : Card gy true := ⟨Group380.side31462,Group380.side31462_sound⟩
def t31463 : Card gy true := ⟨Group380.side31463,Group380.side31463_sound⟩
def t31464 : Card gy true := ⟨Group380.side31464,Group380.side31464_sound⟩
def t31465 : Card gy true := ⟨Group380.side31465,Group380.side31465_sound⟩
def t31466 : Card gy true := ⟨Group380.side31466,Group380.side31466_sound⟩
def t31467 : Card gy true := ⟨Group380.side31467,Group380.side31467_sound⟩
def t31468 : Card gy true := ⟨Group380.side31468,Group380.side31468_sound⟩
def t31469 : Card gy true := ⟨Group380.side31469,Group380.side31469_sound⟩
def t31470 : Card gy true := ⟨Group380.side31470,Group380.side31470_sound⟩
def t29382 : Card gx false := ⟨Group358.side29382,Group358.side29382_sound⟩
def t29383 : Card gx false := ⟨Group358.side29383,Group358.side29383_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t28856 t31176)
(.right false 309375000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t28857 t31177)
(.stop 63 t28858 t31177))
(.left false 125000000000000000000000000
(.stop 63 t28857 t31178)
(.stop 127 t28858 t31178))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t28859 t31176)
(.right false 103125000000000000000000000
(.stop 63 t28860 t31179)
(.left true 213750000000000000000000000
(.stop 63 t28864 t31180)
(.stop 63 t28863 t31180))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28862 t31177)
(.stop 95 t28861 t31177))
(.right true 213750000000000000000000000
(.stop 95 t28859 t31182)
(.left true 213750000000000000000000000
(.stop 63 t28862 t31181)
(.stop 95 t28861 t31181))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28864 t31177)
(.right true 213750000000000000000000000
(.stop 63 t28863 t31184)
(.stop 95 t28863 t31183)))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28864 t31182)
(.stop 95 t28864 t31181))
(.right true 213750000000000000000000000
(.stop 95 t28863 t31182)
(.stop 127 t28863 t31181)))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28857 t31185)
(.right true 213750000000000000000000000
(.stop 63 t28857 t31187)
(.stop 63 t28857 t31186)))
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28858 t31189)
(.stop 95 t28858 t31188))
(.right true 213750000000000000000000000
(.stop 63 t28858 t31187)
(.left false 187500000000000000000000000
(.stop 95 t28865 t31186)
(.stop 95 t28866 t31186)))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t28859 t31189)
(.left true 213750000000000000000000000
(.stop 63 t28862 t31187)
(.stop 95 t28861 t31187)))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28862 t31188)
(.stop 127 t28861 t31188))
(.left true 213750000000000000000000000
(.stop 95 t28862 t31186)
(.left false 312500000000000000000000000
(.stop 95 t28867 t31186)
(.stop 95 t28868 t31186)))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28864 t31189)
(.stop 63 t28864 t31187))
(.right false 515625000000000000000000000
(.stop 95 t28863 t31189)
(.stop 95 t28863 t31187)))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28864 t31188)
(.left true 124687500000000000000000000
(.stop 63 t28874 t31186)
(.stop 95 t28873 t31186)))
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t28869 t31188)
(.stop 95 t28870 t31188))
(.left false 437500000000000000000000000
(.stop 95 t28869 t31186)
(.stop 127 t28870 t31186)))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28857 t31192)
(.right false 721875000000000000000000000
(.stop 95 t28857 t31190)
(.stop 95 t28857 t31191)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28858 t31194)
(.stop 95 t28858 t31193))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t28865 t31190)
(.stop 127 t28866 t31190))
(.left false 187500000000000000000000000
(.stop 95 t28865 t31191)
(.left true 213750000000000000000000000
(.stop 95 t28907 t31191)
(.stop 95 t28906 t31191))))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28859 t31194)
(.left true 213750000000000000000000000
(.stop 95 t28862 t31193)
(.stop 95 t28861 t31193)))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28872 t31190)
(.stop 95 t28871 t31190))
(.left true 124687500000000000000000000
(.stop 95 t28872 t31191)
(.stop 95 t28871 t31191)))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t28867 t31190)
(.stop 95 t28868 t31190))
(.left false 312500000000000000000000000
(.stop 95 t28867 t31191)
(.stop 127 t28868 t31191)))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28864 t31194)
(.stop 95 t28864 t31193))
(.right true 124687500000000000000000000
(.stop 63 t28863 t31194)
(.stop 127 t28863 t31193)))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28874 t31190)
(.stop 95 t28873 t31190))
(.left true 124687500000000000000000000
(.stop 95 t28874 t31191)
(.stop 95 t28873 t31191)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t28869 t31190)
(.stop 127 t28870 t31190))
(.left false 437500000000000000000000000
(.stop 127 t28869 t31191)
(.right true 267187500000000000000000000
(.stop 95 t28870 t31196)
(.stop 127 t28870 t31195))))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t28875 t31179)
(.left true 213750000000000000000000000
(.stop 63 t28877 t31180)
(.stop 95 t28876 t31180)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28879 t31179)
(.stop 63 t28878 t31179))
(.left true 213750000000000000000000000
(.stop 63 t28879 t31180)
(.right true 213750000000000000000000000
(.stop 95 t28878 t31198)
(.stop 95 t28878 t31197)))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28877 t31177)
(.right true 213750000000000000000000000
(.stop 95 t28876 t31184)
(.stop 95 t28876 t31183)))
(.left true 213750000000000000000000000
(.stop 95 t28879 t31177)
(.right true 213750000000000000000000000
(.stop 95 t28878 t31184)
(.right false 257812500000000000000000000
(.stop 95 t28878 t31199)
(.stop 95 t28878 t31200)))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28877 t31182)
(.stop 95 t28877 t31181))
(.right true 213750000000000000000000000
(.stop 63 t28879 t31182)
(.stop 95 t28879 t31181)))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28876 t31182)
(.right false 360937500000000000000000000
(.stop 95 t28876 t31201)
(.stop 95 t28876 t31202)))
(.right true 213750000000000000000000000
(.stop 127 t28878 t31182)
(.right false 360937500000000000000000000
(.stop 95 t28878 t31201)
(.stop 127 t28878 t31202)))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28881 t31179)
(.stop 95 t28880 t31179))
(.left true 213750000000000000000000000
(.stop 63 t28881 t31180)
(.right true 213750000000000000000000000
(.stop 95 t28880 t31198)
(.stop 95 t28880 t31197))))
(.left true 213750000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t28883 t31179)
(.stop 63 t28883 t31180))
(.right false 103125000000000000000000000
(.stop 95 t28882 t31179)
(.right true 213750000000000000000000000
(.stop 95 t28882 t31198)
(.stop 95 t28882 t31197)))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28887 t31177)
(.stop 95 t28886 t31177))
(.left true 124687500000000000000000000
(.stop 63 t28889 t31177)
(.stop 95 t28888 t31177)))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28880 t31184)
(.right false 257812500000000000000000000
(.stop 95 t28880 t31199)
(.stop 95 t28880 t31200)))
(.right true 213750000000000000000000000
(.stop 159 t28882 t31184)
(.right false 257812500000000000000000000
(.stop 95 t28882 t31199)
(.stop 95 t28882 t31200)))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28881 t31182)
(.stop 95 t28881 t31181))
(.right true 213750000000000000000000000
(.stop 95 t28883 t31182)
(.stop 127 t28883 t31181)))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28880 t31204)
(.stop 95 t28880 t31203))
(.right true 124687500000000000000000000
(.stop 95 t28882 t31204)
(.stop 95 t28882 t31203)))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t28880 t31201)
(.stop 127 t28880 t31202))
(.right false 360937500000000000000000000
(.stop 127 t28882 t31201)
(.stop 127 t28882 t31202))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28877 t31189)
(.stop 95 t28877 t31187))
(.right false 515625000000000000000000000
(.stop 95 t28879 t31189)
(.stop 95 t28879 t31187)))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t28877 t31188)
(.stop 159 t28879 t31188))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28893 t31186)
(.stop 95 t28892 t31186))
(.left true 124687500000000000000000000
(.stop 95 t28895 t31186)
(.stop 95 t28894 t31186)))))
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28876 t31211)
(.right false 515625000000000000000000000
(.stop 95 t28876 t31209)
(.stop 95 t28876 t31210)))
(.right true 124687500000000000000000000
(.stop 95 t28878 t31211)
(.right false 515625000000000000000000000
(.stop 95 t28878 t31209)
(.stop 95 t28878 t31210))))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28876 t31206)
(.left true 267187500000000000000000000
(.stop 95 t28897 t31205)
(.stop 127 t28896 t31205)))
(.right true 267187500000000000000000000
(.stop 127 t28876 t31208)
(.left true 267187500000000000000000000
(.stop 127 t28897 t31207)
(.stop 127 t28896 t31207))))
(.right false 515625000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t28891 t31188)
(.right true 267187500000000000000000000
(.stop 127 t28890 t31206)
(.stop 127 t28890 t31205)))
(.right true 267187500000000000000000000
(.stop 127 t28878 t31208)
(.left true 267187500000000000000000000
(.stop 127 t28891 t31207)
(.stop 127 t28890 t31207)))))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28877 t31194)
(.stop 95 t28877 t31193))
(.right true 124687500000000000000000000
(.stop 63 t28879 t31194)
(.stop 95 t28879 t31193)))
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t28893 t31190)
(.stop 95 t28895 t31190))
(.left false 625000000000000000000000000
(.stop 95 t28893 t31191)
(.stop 95 t28895 t31191)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28892 t31190)
(.stop 95 t28892 t31191))
(.right false 721875000000000000000000000
(.stop 95 t28894 t31190)
(.stop 95 t28894 t31191)))))
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28876 t31194)
(.stop 127 t28876 t31193))
(.right true 124687500000000000000000000
(.stop 95 t28878 t31194)
(.stop 127 t28878 t31193)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28876 t31213)
(.left true 267187500000000000000000000
(.stop 127 t28897 t31212)
(.stop 127 t28896 t31212)))
(.right true 267187500000000000000000000
(.stop 127 t28876 t31196)
(.left true 267187500000000000000000000
(.stop 127 t28897 t31195)
(.stop 127 t28896 t31195))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28878 t31213)
(.left true 267187500000000000000000000
(.stop 127 t28891 t31212)
(.stop 127 t28890 t31212)))
(.right true 267187500000000000000000000
(.stop 127 t28878 t31196)
(.left true 267187500000000000000000000
(.stop 127 t28891 t31195)
(.stop 127 t28890 t31195))))))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28881 t31189)
(.stop 95 t28881 t31187))
(.right false 515625000000000000000000000
(.stop 95 t28883 t31189)
(.stop 95 t28883 t31187)))
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28880 t31211)
(.right false 515625000000000000000000000
(.stop 95 t28880 t31209)
(.stop 95 t28880 t31210)))
(.right true 124687500000000000000000000
(.stop 95 t28882 t31211)
(.right false 515625000000000000000000000
(.stop 95 t28882 t31209)
(.stop 95 t28882 t31210)))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28887 t31188)
(.stop 95 t28886 t31188))
(.left true 124687500000000000000000000
(.stop 63 t28889 t31188)
(.stop 95 t28888 t31188)))
(.left true 124687500000000000000000000
(.stop 95 t28903 t31186)
(.left false 875000000000000000000000000
(.stop 95 t28886 t31186)
(.stop 95 t28888 t31186))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t28900 t31188)
(.right true 267187500000000000000000000
(.stop 127 t28899 t31206)
(.stop 127 t28899 t31205)))
(.left true 267187500000000000000000000
(.stop 127 t28902 t31188)
(.right true 267187500000000000000000000
(.stop 127 t28901 t31206)
(.stop 127 t28901 t31205))))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28880 t31208)
(.left true 267187500000000000000000000
(.stop 127 t28900 t31207)
(.stop 127 t28899 t31207)))
(.right true 267187500000000000000000000
(.stop 127 t28882 t31208)
(.left true 267187500000000000000000000
(.stop 127 t28902 t31207)
(.stop 127 t28901 t31207)))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28881 t31194)
(.stop 95 t28881 t31193))
(.right true 124687500000000000000000000
(.stop 63 t28883 t31194)
(.stop 95 t28883 t31193)))
(.right true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t28880 t31194)
(.stop 95 t28882 t31194))
(.left false 875000000000000000000000000
(.stop 127 t28880 t31193)
(.stop 159 t28882 t31193))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t28887 t31190)
(.stop 95 t28889 t31190))
(.left false 875000000000000000000000000
(.stop 95 t28887 t31191)
(.stop 95 t28889 t31191)))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28886 t31190)
(.stop 95 t28886 t31191))
(.right false 721875000000000000000000000
(.stop 95 t28888 t31190)
(.stop 95 t28888 t31191))))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t28880 t31213)
(.stop 127 t28880 t31196))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t28900 t31212)
(.stop 127 t28899 t31212))
(.left true 267187500000000000000000000
(.stop 127 t28900 t31195)
(.stop 127 t28899 t31195))))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t28882 t31213)
(.stop 127 t28882 t31196))
(.left true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t28902 t31212)
(.stop 95 t28902 t31195))
(.right false 721875000000000000000000000
(.stop 127 t28901 t31212)
(.stop 127 t28901 t31195)))))))))))

theorem tree11_ok : Route.test 92 359 61686766290721 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t28856 t31214)
(.right false 309375000000000000000000000
(.stop 127 t28856 t31215)
(.left false 125000000000000000000000000
(.stop 63 t28857 t31216)
(.stop 95 t28858 t31216))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t28859 t31217)
(.stop 63 t28859 t31218))
(.right false 103125000000000000000000000
(.stop 63 t28860 t31217)
(.left true 213750000000000000000000000
(.stop 63 t28864 t31218)
(.stop 63 t28863 t31218))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28862 t31215)
(.stop 95 t28861 t31215))
(.left true 213750000000000000000000000
(.stop 95 t28862 t31216)
(.left false 312500000000000000000000000
(.stop 95 t28867 t31216)
(.stop 95 t28868 t31216))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28864 t31215)
(.right false 257812500000000000000000000
(.stop 95 t28863 t31219)
(.stop 95 t28863 t31220)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28874 t31216)
(.stop 95 t28873 t31216))
(.right false 360937500000000000000000000
(.stop 127 t28863 t31221)
(.left false 437500000000000000000000000
(.stop 95 t28869 t31222)
(.stop 95 t28870 t31222))))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28857 t31223)
(.stop 95 t28857 t31224))
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t28865 t31223)
(.left true 213750000000000000000000000
(.stop 95 t28907 t31223)
(.stop 95 t28906 t31223)))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28909 t31224)
(.stop 95 t28908 t31224))
(.left true 213750000000000000000000000
(.stop 95 t28907 t31224)
(.stop 127 t28906 t31224)))))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28872 t31223)
(.stop 95 t28871 t31223))
(.left false 312500000000000000000000000
(.stop 95 t28867 t31223)
(.stop 159 t28868 t31223)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28872 t31224)
(.left false 312500000000000000000000000
(.stop 95 t28910 t31224)
(.stop 95 t28911 t31224)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t28867 t31225)
(.stop 127 t28867 t31226))
(.right false 567187500000000000000000000
(.stop 127 t28868 t31225)
(.stop 127 t28868 t31226)))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28874 t31223)
(.stop 127 t28873 t31223))
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t28869 t31227)
(.stop 127 t28869 t31228))
(.right false 464062500000000000000000000
(.stop 127 t28870 t31227)
(.stop 127 t28870 t31228))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28874 t31224)
(.left false 437500000000000000000000000
(.stop 95 t28920 t31224)
(.stop 95 t28921 t31224)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t28869 t31225)
(.stop 159 t28869 t31226))
(.left true 267187500000000000000000000
(.stop 159 t28917 t31224)
(.stop 191 t28916 t31224)))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t28904 t31229)
(.right false 670312500000000000000000000
(.stop 95 t28905 t31230)
(.stop 95 t28905 t31231)))
(.left false 62500000000000000000000000
(.stop 95 t28904 t31232)
(.right false 773437500000000000000000000
(.stop 95 t28905 t31233)
(.left true 213750000000000000000000000
(.stop 95 t28923 t31234)
(.stop 95 t28922 t31234)))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.stop 127 t28909 t31229)
(.right false 670312500000000000000000000
(.stop 95 t28908 t31230)
(.stop 95 t28908 t31231)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28943 t31229)
(.stop 95 t28942 t31229))
(.right false 670312500000000000000000000
(.stop 127 t28906 t31230)
(.stop 127 t28906 t31231))))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t28909 t31233)
(.stop 95 t28909 t31234))
(.right false 773437500000000000000000000
(.stop 127 t28908 t31233)
(.stop 127 t28908 t31234)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28943 t31232)
(.stop 159 t28942 t31232))
(.right false 773437500000000000000000000
(.stop 255 t28906 t31233)
(.left false 218750000000000000000000000
(.stop 127 t28938 t31234)
(.stop 127 t28939 t31234)))))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 127 t28872 t31229)
(.left false 312500000000000000000000000
(.stop 127 t28910 t31229)
(.stop 127 t28911 t31229)))
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t28872 t31233)
(.stop 95 t28872 t31234))
(.left false 312500000000000000000000000
(.stop 127 t28910 t31232)
(.stop 127 t28911 t31232))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t28867 t31230)
(.left false 281250000000000000000000000
(.stop 127 t28912 t31231)
(.stop 127 t28913 t31231)))
(.right false 670312500000000000000000000
(.stop 159 t28868 t31230)
(.left true 267187500000000000000000000
(.stop 127 t28915 t31231)
(.stop 127 t28914 t31231))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t28912 t31233)
(.stop 127 t28913 t31233))
(.left false 281250000000000000000000000
(.stop 127 t28912 t31234)
(.stop 127 t28913 t31234)))
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t28915 t31233)
(.stop 127 t28915 t31234))
(.right false 773437500000000000000000000
(.stop 159 t28914 t31233)
(.stop 159 t28914 t31234))))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28874 t31229)
(.left false 437500000000000000000000000
(.stop 127 t28920 t31229)
(.stop 127 t28921 t31229)))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t28985 t31232)
(.stop 95 t28984 t31232))
(.left false 437500000000000000000000000
(.stop 127 t28920 t31232)
(.stop 127 t28921 t31232))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t28919 t31229)
(.stop 191 t28918 t31229))
(.left true 267187500000000000000000000
(.stop 159 t28917 t31229)
(.stop 191 t28916 t31229)))
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t28919 t31232)
(.stop 191 t28918 t31232))
(.left true 267187500000000000000000000
(.stop 159 t28917 t31232)
(.stop 159 t28916 t31232)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28877 t31217)
(.stop 63 t28876 t31217))
(.left true 213750000000000000000000000
(.stop 63 t28877 t31218)
(.stop 95 t28876 t31218)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28879 t31217)
(.stop 95 t28878 t31217))
(.left true 213750000000000000000000000
(.stop 63 t28879 t31218)
(.right false 154687500000000000000000000
(.stop 95 t28878 t31235)
(.stop 95 t28878 t31236)))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28877 t31215)
(.right false 257812500000000000000000000
(.stop 95 t28876 t31219)
(.left false 562500000000000000000000000
(.stop 95 t28988 t31220)
(.stop 95 t28989 t31220))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28895 t31215)
(.stop 95 t28894 t31215))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28990 t31219)
(.stop 95 t28991 t31219))
(.left false 687500000000000000000000000
(.stop 127 t28990 t31220)
(.stop 127 t28991 t31220)))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28893 t31216)
(.stop 95 t28892 t31216))
(.left true 124687500000000000000000000
(.stop 63 t28895 t31216)
(.stop 95 t28894 t31216)))
(.left false 625000000000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t28988 t31221)
(.stop 127 t28989 t31221))
(.left false 562500000000000000000000000
(.stop 127 t28988 t31222)
(.stop 159 t28989 t31222)))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t28990 t31221)
(.left true 267187500000000000000000000
(.stop 95 t28993 t31221)
(.stop 127 t28992 t31221)))
(.left true 267187500000000000000000000
(.stop 159 t28891 t31222)
(.left false 687500000000000000000000000
(.stop 127 t28998 t31222)
(.stop 159 t28992 t31222))))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28881 t31217)
(.stop 95 t28880 t31217))
(.left true 213750000000000000000000000
(.stop 63 t28881 t31218)
(.right false 154687500000000000000000000
(.stop 95 t28880 t31235)
(.left false 812500000000000000000000000
(.stop 95 t29002 t31236)
(.stop 95 t29003 t31236)))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28883 t31217)
(.right false 51562500000000000000000000
(.stop 95 t28882 t31237)
(.stop 95 t28882 t31238)))
(.left true 213750000000000000000000000
(.stop 95 t28883 t31218)
(.right false 154687500000000000000000000
(.stop 127 t28882 t31235)
(.left false 937500000000000000000000000
(.stop 95 t29006 t31236)
(.stop 95 t29007 t31236))))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28887 t31215)
(.stop 95 t28886 t31215))
(.left true 124687500000000000000000000
(.stop 63 t28889 t31215)
(.stop 95 t28888 t31215)))
(.left false 875000000000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29002 t31219)
(.stop 127 t29003 t31219))
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t29013 t31220)
(.stop 127 t29012 t31220))
(.left true 267187500000000000000000000
(.stop 95 t29011 t31220)
(.stop 127 t29010 t31220))))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29006 t31219)
(.left true 267187500000000000000000000
(.stop 95 t29019 t31219)
(.stop 127 t29018 t31219)))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t29017 t31220)
(.stop 127 t29016 t31220))
(.left true 267187500000000000000000000
(.stop 95 t29019 t31220)
(.stop 127 t29018 t31220))))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28887 t31216)
(.stop 95 t28886 t31216))
(.left true 124687500000000000000000000
(.stop 63 t28889 t31216)
(.stop 127 t28888 t31216)))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t29013 t31221)
(.stop 159 t29012 t31221))
(.left true 267187500000000000000000000
(.stop 127 t29011 t31221)
(.stop 159 t29010 t31221)))
(.left true 267187500000000000000000000
(.stop 191 t28900 t31222)
(.left false 812500000000000000000000000
(.stop 159 t29012 t31222)
(.stop 159 t29010 t31222))))
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t29017 t31221)
(.stop 159 t29016 t31221))
(.left true 267187500000000000000000000
(.stop 127 t29019 t31221)
(.stop 159 t29018 t31221)))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29017 t31222)
(.stop 127 t29019 t31222))
(.left false 937500000000000000000000000
(.stop 191 t29016 t31222)
(.stop 159 t29018 t31222)))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28893 t31223)
(.stop 127 t28892 t31223))
(.left true 124687500000000000000000000
(.stop 95 t28895 t31223)
(.stop 127 t28894 t31223)))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28893 t31224)
(.stop 159 t28892 t31224))
(.left true 124687500000000000000000000
(.stop 95 t28895 t31224)
(.stop 127 t28894 t31224))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.right false 464062500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t28988 t31227)
(.left true 267187500000000000000000000
(.stop 127 t28995 t31227)
(.stop 127 t28994 t31227)))
(.left true 267187500000000000000000000
(.stop 159 t28897 t31228)
(.left false 562500000000000000000000000
(.stop 127 t28996 t31228)
(.stop 127 t28994 t31228))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t28891 t31227)
(.stop 191 t28891 t31228))
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t28998 t31227)
(.stop 159 t28992 t31227))
(.left false 687500000000000000000000000
(.stop 159 t28998 t31228)
(.stop 159 t28992 t31228)))))
(.left false 625000000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t28997 t31224)
(.stop 159 t28995 t31224))
(.left false 562500000000000000000000000
(.stop 255 t28996 t31224)
(.right false 567187500000000000000000000
(.stop 127 t28994 t31225)
(.stop 127 t28994 t31226))))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t28891 t31225)
(.stop 159 t28891 t31226))
(.right false 567187500000000000000000000
(.stop 255 t28890 t31225)
(.stop 191 t28890 t31226))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t28893 t31229)
(.stop 95 t28895 t31229))
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29033 t31232)
(.stop 95 t29032 t31232))
(.left true 66796875000000000000000000
(.stop 95 t29035 t31232)
(.stop 95 t29034 t31232))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 159 t28892 t31229)
(.left true 173671875000000000000000000
(.stop 95 t29029 t31232)
(.stop 127 t29028 t31232)))
(.right false 721875000000000000000000000
(.stop 127 t28894 t31229)
(.stop 159 t28894 t31232))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t28997 t31229)
(.stop 159 t28995 t31229))
(.left false 562500000000000000000000000
(.stop 159 t28996 t31229)
(.stop 159 t28994 t31229)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t28997 t31232)
(.stop 127 t28995 t31232))
(.left false 562500000000000000000000000
(.stop 159 t28996 t31232)
(.stop 159 t28994 t31232))))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t29025 t31229)
(.stop 159 t29024 t31229))
(.left false 687500000000000000000000000
(.stop 159 t28998 t31229)
(.stop 159 t28992 t31229)))
(.left true 267187500000000000000000000
(.stop 191 t28891 t31232)
(.stop 191 t28890 t31232))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28887 t31223)
(.stop 127 t28886 t31223))
(.left true 124687500000000000000000000
(.stop 95 t28889 t31223)
(.stop 127 t28888 t31223)))
(.left true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t28887 t31224)
(.stop 95 t28889 t31224))
(.left false 875000000000000000000000000
(.stop 127 t28886 t31224)
(.stop 127 t28888 t31224))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.stop 255 t28900 t31227)
(.stop 191 t28900 t31228))
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29012 t31227)
(.stop 159 t29010 t31227))
(.left false 812500000000000000000000000
(.stop 159 t29012 t31228)
(.stop 159 t29010 t31228))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.stop 255 t28902 t31227)
(.stop 159 t28902 t31228))
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29016 t31227)
(.stop 159 t29018 t31227))
(.left false 937500000000000000000000000
(.stop 159 t29016 t31228)
(.stop 159 t29018 t31228)))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t28900 t31225)
(.stop 159 t28900 t31226))
(.right false 567187500000000000000000000
(.stop 191 t28899 t31225)
(.stop 159 t28899 t31226)))
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t29043 t31224)
(.stop 191 t29042 t31224))
(.right false 567187500000000000000000000
(.stop 191 t28901 t31225)
(.stop 159 t28901 t31226))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t28887 t31229)
(.stop 127 t28889 t31229))
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29045 t31232)
(.stop 95 t29044 t31232))
(.left true 66796875000000000000000000
(.stop 95 t29047 t31232)
(.stop 95 t29046 t31232))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t28886 t31229)
(.stop 127 t28886 t31232))
(.right false 721875000000000000000000000
(.stop 127 t28888 t31229)
(.stop 127 t28888 t31232))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t28900 t31229)
(.right false 670312500000000000000000000
(.stop 159 t28899 t31230)
(.stop 159 t28899 t31231)))
(.left true 267187500000000000000000000
(.stop 159 t28900 t31232)
(.stop 159 t28899 t31232)))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t28902 t31229)
(.stop 191 t28901 t31229))
(.left true 267187500000000000000000000
(.stop 159 t28902 t31232)
(.stop 159 t28901 t31232)))))))))

theorem tree10_ok : Route.test 92 359 61686766290721 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t29048 t31176)
(.left true 358671875000000000000000000
(.stop 63 t29049 t31176)
(.stop 47 t29050 t31176)))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t29051 t31177)
(.stop 63 t29051 t31178))
(.right false 309375000000000000000000000
(.stop 47 t29052 t31177)
(.stop 63 t29052 t31178)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29049 t31177)
(.stop 95 t29049 t31178))
(.right false 309375000000000000000000000
(.stop 63 t29050 t31177)
(.left true 450761718750000000000000000
(.stop 63 t29053 t31178)
(.stop 47 t29054 t31178))))))
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29055 t31176)
(.stop 47 t29055 t31239))
(.right false 206250000000000000000000000
(.stop 47 t29056 t31176)
(.stop 95 t29056 t31239)))
(.left false 125000000000000000000000000
(.stop 31 t29094 t31240)
(.stop 31 t29095 t31240))))
(.left true 579687500000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29058 t31176)
(.left true 450761718750000000000000000
(.stop 63 t29059 t31176)
(.stop 47 t29060 t31176)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 95 t29058 t31177)
(.right true 213750000000000000000000000
(.stop 63 t29058 t31182)
(.left false 312500000000000000000000000
(.stop 63 t29096 t31181)
(.stop 95 t29097 t31181))))
(.right false 309375000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29059 t31177)
(.stop 63 t29060 t31177))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t29061 t31178)
(.stop 95 t29062 t31178))
(.left false 312500000000000000000000000
(.stop 63 t29098 t31178)
(.stop 63 t29099 t31178))))))
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29063 t31179)
(.stop 95 t29063 t31180))
(.right false 103125000000000000000000000
(.stop 63 t29064 t31179)
(.left true 450761718750000000000000000
(.stop 63 t29065 t31180)
(.stop 63 t29066 t31180))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29063 t31184)
(.stop 127 t29063 t31183))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29067 t31177)
(.stop 95 t29068 t31177))
(.left false 437500000000000000000000000
(.stop 63 t29071 t31177)
(.stop 95 t29072 t31177))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29063 t31182)
(.left false 437500000000000000000000000
(.stop 95 t29069 t31181)
(.stop 95 t29070 t31181)))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29065 t31182)
(.left false 437500000000000000000000000
(.stop 95 t29067 t31181)
(.stop 95 t29068 t31181)))
(.left false 437500000000000000000000000
(.stop 95 t29071 t31178)
(.right true 213750000000000000000000000
(.stop 63 t29072 t31182)
(.stop 95 t29072 t31181))))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t29073 t31176)
(.left true 745449218750000000000000000
(.stop 63 t29074 t31239)
(.stop 47 t29075 t31239)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t29076 t31176)
(.stop 47 t29077 t31176))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29076 t31177)
(.left false 437500000000000000000000000
(.stop 47 t29113 t31178)
(.stop 63 t29114 t31178)))
(.stop 47 t29077 t31239))))
(.left false 375000000000000000000000000
(.stop 47 t29078 t31240)
(.left true 1187480468750000000000000000
(.stop 47 t29117 t31240)
(.stop 31 t29118 t31240))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29051 t31185)
(.right true 213750000000000000000000000
(.stop 63 t29051 t31187)
(.stop 63 t29051 t31186)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29080 t31185)
(.stop 47 t29081 t31185))
(.left true 450761718750000000000000000
(.stop 95 t29080 t31241)
(.stop 63 t29081 t31241))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29049 t31189)
(.stop 95 t29049 t31188))
(.right true 213750000000000000000000000
(.stop 63 t29049 t31187)
(.left false 187500000000000000000000000
(.stop 95 t29082 t31186)
(.stop 95 t29083 t31186))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 63 t29086 t31185)
(.stop 95 t29087 t31185))
(.stop 63 t29054 t31185))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29053 t31187)
(.left false 187500000000000000000000000
(.stop 63 t29086 t31186)
(.stop 95 t29087 t31186)))
(.left false 187500000000000000000000000
(.stop 63 t29084 t31241)
(.stop 63 t29085 t31241))))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29051 t31192)
(.right false 721875000000000000000000000
(.stop 95 t29051 t31190)
(.stop 95 t29051 t31191)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29080 t31192)
(.stop 63 t29081 t31192))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29080 t31190)
(.stop 63 t29081 t31190))
(.left true 450761718750000000000000000
(.stop 95 t29080 t31191)
(.stop 63 t29081 t31191)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29049 t31242)
(.stop 95 t29049 t31243))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29082 t31190)
(.stop 95 t29083 t31190))
(.left false 187500000000000000000000000
(.stop 95 t29082 t31191)
(.left false 218750000000000000000000000
(.stop 95 t29266 t31191)
(.stop 95 t29267 t31191)))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29053 t31242)
(.stop 63 t29053 t31243))
(.stop 95 t29054 t31192))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29086 t31190)
(.stop 95 t29087 t31190))
(.left false 187500000000000000000000000
(.stop 95 t29086 t31191)
(.stop 95 t29087 t31191)))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t29084 t31190)
(.stop 63 t29085 t31190))
(.left false 187500000000000000000000000
(.stop 63 t29084 t31191)
(.stop 95 t29085 t31191))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29088 t31244)
(.stop 47 t29089 t31244))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t29090 t31185)
(.stop 47 t29090 t31241))
(.stop 47 t29091 t31244)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t29088 t31245)
(.stop 63 t29088 t31246))
(.stop 47 t29089 t31247))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29090 t31245)
(.left false 187500000000000000000000000
(.stop 47 t29092 t31246)
(.stop 63 t29093 t31246)))
(.stop 47 t29091 t31247))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t29094 t31244)
(.stop 31 t29095 t31244))
(.left false 125000000000000000000000000
(.stop 47 t29094 t31247)
(.stop 47 t29095 t31247)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29058 t31189)
(.left false 312500000000000000000000000
(.stop 63 t29096 t31187)
(.stop 95 t29097 t31187)))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t29096 t31188)
(.stop 95 t29097 t31188))
(.left false 312500000000000000000000000
(.stop 95 t29096 t31186)
(.stop 127 t29097 t31186))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29059 t31189)
(.stop 95 t29059 t31187))
(.left false 312500000000000000000000000
(.stop 63 t29098 t31248)
(.stop 95 t29099 t31248)))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29061 t31188)
(.stop 63 t29098 t31188))
(.left true 450761718750000000000000000
(.stop 95 t29062 t31188)
(.stop 63 t29099 t31188)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29061 t31186)
(.stop 63 t29098 t31186))
(.left true 450761718750000000000000000
(.stop 95 t29062 t31186)
(.stop 95 t29099 t31186))))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29063 t31249)
(.stop 95 t29063 t31209))
(.right true 124687500000000000000000000
(.stop 63 t29063 t31250)
(.stop 95 t29063 t31210)))
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t29069 t31188)
(.stop 127 t29070 t31188))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29069 t31208)
(.stop 127 t29069 t31207))
(.right true 267187500000000000000000000
(.stop 127 t29070 t31208)
(.stop 127 t29070 t31207)))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29067 t31189)
(.stop 95 t29068 t31189))
(.right true 124687500000000000000000000
(.stop 63 t29065 t31250)
(.stop 95 t29065 t31210)))
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29071 t31189)
(.stop 95 t29072 t31189))
(.left false 437500000000000000000000000
(.stop 63 t29071 t31187)
(.stop 95 t29072 t31187))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29067 t31188)
(.stop 127 t29068 t31188))
(.left false 437500000000000000000000000
(.stop 95 t29071 t31188)
(.stop 127 t29072 t31188)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29348 t31186)
(.stop 95 t29349 t31186))
(.right true 267187500000000000000000000
(.stop 127 t29068 t31208)
(.stop 159 t29068 t31207)))
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29107 t31186)
(.stop 95 t29108 t31186))
(.left true 510620117187500000000000000
(.stop 95 t29109 t31186)
(.stop 95 t29110 t31186))))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29058 t31194)
(.right false 721875000000000000000000000
(.stop 95 t29058 t31253)
(.stop 95 t29058 t31254)))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29096 t31251)
(.stop 127 t29096 t31252))
(.right true 267187500000000000000000000
(.stop 95 t29096 t31196)
(.stop 159 t29096 t31195)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29097 t31213)
(.stop 127 t29097 t31212))
(.right true 267187500000000000000000000
(.stop 127 t29097 t31196)
(.left true 303417968750000000000000000
(.stop 95 t29322 t31195)
(.stop 127 t29323 t31195))))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29061 t31242)
(.stop 63 t29061 t31243))
(.stop 95 t29098 t31192))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29062 t31194)
(.stop 95 t29062 t31193))
(.right false 721875000000000000000000000
(.stop 63 t29099 t31242)
(.stop 63 t29099 t31243))))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29061 t31190)
(.left true 400112304687500000000000000
(.stop 127 t29340 t31191)
(.stop 95 t29341 t31191)))
(.right false 721875000000000000000000000
(.stop 95 t29098 t31190)
(.left true 510620117187500000000000000
(.stop 95 t31255 t31191)
(.stop 63 t31256 t31191))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29101 t31190)
(.stop 95 t29102 t31190))
(.left true 400112304687500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29101 t31196)
(.stop 127 t29101 t31195))
(.right false 773437500000000000000000000
(.stop 95 t29102 t31257)
(.stop 127 t29102 t31258))))
(.right false 721875000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29103 t31190)
(.stop 95 t29104 t31190))
(.left true 510620117187500000000000000
(.stop 191 t29103 t31191)
(.stop 95 t29104 t31191)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29063 t31194)
(.right false 721875000000000000000000000
(.stop 95 t29063 t31253)
(.stop 95 t29063 t31254)))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29065 t31194)
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29067 t31253)
(.stop 95 t29068 t31253))
(.left false 437500000000000000000000000
(.stop 95 t29067 t31254)
(.stop 95 t29068 t31254))))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29071 t31242)
(.stop 95 t29071 t31243))
(.right true 124687500000000000000000000
(.stop 63 t29072 t31194)
(.right false 721875000000000000000000000
(.stop 95 t29072 t31253)
(.stop 95 t29072 t31254))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29069 t31213)
(.stop 159 t29069 t31212))
(.right true 267187500000000000000000000
(.stop 127 t29070 t31213)
(.stop 159 t29070 t31212)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29069 t31196)
(.left true 303417968750000000000000000
(.stop 127 t29328 t31195)
(.stop 159 t29329 t31195)))
(.right true 267187500000000000000000000
(.stop 127 t29070 t31196)
(.stop 191 t29070 t31195))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29348 t31213)
(.stop 127 t29348 t31212))
(.stop 159 t29349 t31190))
(.right true 267187500000000000000000000
(.stop 127 t29068 t31213)
(.left true 400112304687500000000000000
(.stop 127 t29105 t31212)
(.stop 127 t29106 t31212))))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t29067 t31196)
(.left true 400112304687500000000000000
(.stop 159 t29348 t31195)
(.stop 159 t29349 t31195)))
(.right true 267187500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29105 t31196)
(.stop 127 t29106 t31196))
(.left true 400112304687500000000000000
(.stop 159 t29105 t31195)
(.stop 191 t29106 t31195)))))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29107 t31190)
(.stop 95 t29108 t31190))
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.stop 95 t29107 t31257)
(.stop 127 t29107 t31258))
(.stop 127 t29108 t31191)))
(.right false 721875000000000000000000000
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29109 t31213)
(.stop 127 t29109 t31212))
(.stop 95 t29110 t31190))
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29109 t31196)
(.stop 191 t29109 t31195))
(.right true 267187500000000000000000000
(.stop 95 t29110 t31196)
(.stop 127 t29110 t31195))))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29074 t31185)
(.left false 312500000000000000000000000
(.stop 47 t29111 t31241)
(.stop 63 t29112 t31241)))
(.stop 47 t29075 t31244))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29113 t31185)
(.stop 95 t29114 t31185))
(.left false 437500000000000000000000000
(.stop 95 t29113 t31241)
(.right true 213750000000000000000000000
(.stop 63 t29114 t31187)
(.stop 95 t29114 t31186))))
(.left false 437500000000000000000000000
(.stop 47 t29115 t31244)
(.stop 63 t29116 t31244))))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29111 t31245)
(.stop 95 t29111 t31246))
(.right false 721875000000000000000000000
(.stop 95 t29112 t31245)
(.right true 213750000000000000000000000
(.stop 47 t29112 t31243)
(.stop 63 t29112 t31191))))
(.left false 312500000000000000000000000
(.stop 47 t31259 t31247)
(.stop 47 t31260 t31247)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29113 t31192)
(.right false 721875000000000000000000000
(.stop 63 t29114 t31242)
(.stop 63 t29114 t31243)))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29113 t31190)
(.stop 95 t29113 t31191))
(.right false 721875000000000000000000000
(.stop 95 t29114 t31190)
(.left true 657963867187500000000000000
(.stop 95 t31261 t31191)
(.stop 63 t31262 t31191)))))
(.left false 437500000000000000000000000
(.stop 63 t29115 t31247)
(.right false 721875000000000000000000000
(.stop 47 t29116 t31245)
(.stop 63 t29116 t31246))))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t29078 t31244)
(.stop 47 t29078 t31247))
(.right false 618750000000000000000000000
(.stop 47 t29079 t31244)
(.left true 1187480468750000000000000000
(.stop 47 t29117 t31247)
(.stop 31 t29118 t31247))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t29119 t31240)
(.stop 23 t29120 t31240))
(.left true 2126796875000000000000000000
(.stop 31 t29119 t31263)
(.stop 23 t29120 t31263)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t29121 t31240)
(.left false 375000000000000000000000000
(.stop 31 t29122 t31263)
(.stop 31 t29123 t31263)))
(.right false 412500000000000000000000000
(.stop 23 t29124 t31240)
(.stop 23 t29124 t31263))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t29125 t31264)
(.stop 23 t29126 t31264))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29127 t31240)
(.stop 23 t29127 t31263))
(.stop 23 t29128 t31264)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29129 t31179)
(.left false 562500000000000000000000000
(.stop 95 t29143 t31180)
(.stop 95 t29144 t31180)))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29130 t31179)
(.stop 63 t29131 t31179))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29139 t31180)
(.stop 95 t29140 t31180))
(.left false 562500000000000000000000000
(.stop 63 t29141 t31180)
(.stop 95 t29142 t31180)))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t29132 t31179)
(.right true 213750000000000000000000000
(.stop 127 t29132 t31198)
(.right false 154687500000000000000000000
(.stop 95 t29132 t31265)
(.stop 95 t29132 t31266))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29135 t31179)
(.stop 95 t29136 t31179))
(.left false 687500000000000000000000000
(.stop 63 t29137 t31179)
(.stop 95 t29138 t31179)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29135 t31267)
(.stop 95 t29135 t31268))
(.right false 154687500000000000000000000
(.stop 95 t29136 t31267)
(.right true 213750000000000000000000000
(.stop 95 t29136 t31269)
(.stop 95 t29136 t31266))))
(.left false 687500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29137 t31267)
(.stop 95 t29137 t31268))
(.right false 154687500000000000000000000
(.stop 95 t29138 t31267)
(.left true 510620117187500000000000000
(.stop 95 t31270 t31268)
(.stop 95 t31271 t31268))))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29143 t31184)
(.stop 95 t29144 t31184))
(.right false 257812500000000000000000000
(.stop 95 t29129 t31199)
(.stop 127 t29129 t31200)))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29139 t31184)
(.stop 95 t29140 t31184))
(.left false 562500000000000000000000000
(.stop 95 t29139 t31183)
(.stop 127 t29140 t31183)))
(.left false 562500000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29141 t31184)
(.stop 95 t29141 t31183))
(.right true 213750000000000000000000000
(.stop 95 t29142 t31184)
(.stop 95 t29142 t31183)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29129 t31204)
(.stop 95 t29129 t31203))
(.left false 562500000000000000000000000
(.stop 127 t29143 t31181)
(.stop 255 t29144 t31181)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29130 t31204)
(.stop 127 t29130 t31203))
(.left false 562500000000000000000000000
(.stop 95 t29141 t31182)
(.stop 95 t29142 t31182)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29139 t31181)
(.stop 191 t29140 t31181))
(.left false 562500000000000000000000000
(.stop 95 t29141 t31181)
(.left true 510620117187500000000000000
(.stop 95 t29159 t31181)
(.stop 95 t29160 t31181)))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29132 t31273)
(.stop 127 t29132 t31272))
(.right false 257812500000000000000000000
(.stop 127 t29132 t31199)
(.stop 159 t29132 t31200)))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29135 t31184)
(.right true 124687500000000000000000000
(.stop 95 t29136 t31273)
(.stop 95 t29136 t31272)))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t31199)
(.stop 95 t29136 t31199))
(.left false 687500000000000000000000000
(.stop 95 t29135 t31200)
(.stop 127 t29136 t31200))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29137 t31184)
(.right true 124687500000000000000000000
(.stop 95 t29138 t31273)
(.stop 95 t29138 t31272)))
(.left false 687500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29137 t31199)
(.stop 95 t29137 t31200))
(.right false 257812500000000000000000000
(.stop 95 t29138 t31199)
(.stop 127 t29138 t31200))))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29132 t31204)
(.stop 127 t29132 t31203))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29161 t31201)
(.stop 127 t29162 t31201))
(.left false 687500000000000000000000000
(.stop 127 t29161 t31202)
(.stop 127 t29162 t31202))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t31204)
(.stop 95 t29136 t31204))
(.left false 687500000000000000000000000
(.stop 95 t29135 t31203)
(.stop 95 t29136 t31203)))
(.left false 687500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29137 t31204)
(.stop 95 t29137 t31203))
(.right true 124687500000000000000000000
(.stop 95 t29138 t31204)
(.stop 127 t29138 t31203))))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t29135 t31201)
(.stop 127 t29135 t31202))
(.right false 360937500000000000000000000
(.stop 127 t29136 t31201)
(.stop 127 t29136 t31202)))
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t29137 t31201)
(.stop 127 t29137 t31202))
(.right false 360937500000000000000000000
(.stop 127 t29138 t31201)
(.stop 127 t29138 t31202)))))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29147 t31176)
(.stop 95 t29148 t31176))
(.stop 47 t29146 t31176))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29147 t31177)
(.stop 95 t29148 t31177))
(.left false 562500000000000000000000000
(.stop 95 t29147 t31178)
(.right true 213750000000000000000000000
(.stop 63 t29148 t31182)
(.stop 95 t29148 t31181))))
(.right false 309375000000000000000000000
(.stop 47 t29146 t31177)
(.stop 63 t29146 t31178))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29150 t31179)
(.stop 63 t29151 t31179))
(.left false 687500000000000000000000000
(.stop 95 t29150 t31180)
(.left true 657963867187500000000000000
(.stop 95 t29176 t31180)
(.stop 63 t29177 t31180))))
(.left false 687500000000000000000000000
(.stop 47 t29168 t31176)
(.stop 63 t29169 t31176)))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29150 t31184)
(.stop 95 t29150 t31183))
(.right true 213750000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29176 t31184)
(.stop 63 t29177 t31184))
(.left true 657963867187500000000000000
(.stop 95 t29176 t31183)
(.stop 63 t29177 t31183))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29150 t31182)
(.left true 657963867187500000000000000
(.stop 95 t29176 t31182)
(.stop 63 t29177 t31182)))
(.left false 687500000000000000000000000
(.stop 127 t29150 t31181)
(.left true 657963867187500000000000000
(.stop 95 t29176 t31181)
(.stop 95 t29177 t31181)))))
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t29168 t31177)
(.stop 63 t29169 t31177))
(.left false 687500000000000000000000000
(.stop 63 t29168 t31178)
(.stop 63 t29169 t31178))))))
(.left false 625000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29153 t31240)
(.stop 31 t29154 t31240))
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29155 t31176)
(.stop 47 t29155 t31239))
(.stop 31 t29156 t31240)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 127 t29129 t31211)
(.right false 515625000000000000000000000
(.stop 95 t29129 t31209)
(.stop 95 t29129 t31210)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29130 t31249)
(.stop 95 t29130 t31250))
(.left false 562500000000000000000000000
(.stop 63 t29141 t31211)
(.stop 95 t29142 t31211)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29139 t31209)
(.stop 95 t29140 t31209))
(.left false 562500000000000000000000000
(.stop 95 t29141 t31209)
(.stop 95 t29142 t31209)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29139 t31210)
(.stop 95 t29140 t31210))
(.left false 562500000000000000000000000
(.stop 95 t29141 t31210)
(.stop 95 t29142 t31210))))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t29143 t31188)
(.right true 267187500000000000000000000
(.stop 127 t29144 t31206)
(.stop 127 t29144 t31205)))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29143 t31208)
(.stop 127 t29144 t31208))
(.left false 562500000000000000000000000
(.stop 159 t29143 t31207)
(.stop 159 t29144 t31207))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t29139 t31274)
(.stop 127 t29139 t31275))
(.right true 267187500000000000000000000
(.stop 127 t29140 t31206)
(.stop 159 t29140 t31205)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29157 t31188)
(.stop 95 t29158 t31188))
(.left true 510620117187500000000000000
(.stop 127 t29159 t31188)
(.stop 95 t29160 t31188))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29139 t31208)
(.stop 255 t29139 t31207))
(.right true 267187500000000000000000000
(.stop 127 t29140 t31208)
(.stop 191 t29140 t31207)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29157 t31186)
(.stop 95 t29158 t31186))
(.left true 510620117187500000000000000
(.stop 159 t29159 t31186)
(.stop 127 t29160 t31186)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29132 t31249)
(.stop 95 t29132 t31250))
(.right false 515625000000000000000000000
(.stop 127 t29132 t31209)
(.stop 127 t29132 t31210)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t31249)
(.stop 95 t29136 t31249))
(.left false 687500000000000000000000000
(.stop 95 t29135 t31250)
(.stop 95 t29136 t31250)))
(.left false 687500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29137 t31249)
(.stop 95 t29137 t31250))
(.right false 515625000000000000000000000
(.stop 95 t29138 t31249)
(.stop 95 t29138 t31250))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t31209)
(.stop 127 t29136 t31209))
(.left false 687500000000000000000000000
(.stop 95 t29137 t31209)
(.stop 127 t29138 t31209)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t31210)
(.stop 95 t29136 t31210))
(.left false 687500000000000000000000000
(.stop 95 t29137 t31210)
(.stop 95 t29138 t31210))))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29161 t31206)
(.stop 127 t29162 t31206))
(.left false 687500000000000000000000000
(.stop 159 t29161 t31205)
(.stop 159 t29162 t31205)))
(.right true 267187500000000000000000000
(.stop 191 t29132 t31208)
(.left false 687500000000000000000000000
(.stop 159 t29161 t31207)
(.stop 127 t29162 t31207))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29135 t31206)
(.stop 159 t29135 t31205))
(.right true 267187500000000000000000000
(.stop 159 t29136 t31206)
(.stop 191 t29136 t31205)))
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31276 t31188)
(.stop 127 t31277 t31188))
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t31270 t31206)
(.stop 127 t31270 t31205))
(.stop 159 t31271 t31188))))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29135 t31208)
(.stop 159 t29136 t31208))
(.left false 687500000000000000000000000
(.stop 191 t29135 t31207)
(.stop 191 t29136 t31207)))
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t31276 t31208)
(.stop 127 t31276 t31207))
(.stop 127 t31277 t31186))
(.right true 267187500000000000000000000
(.stop 159 t29138 t31208)
(.stop 191 t29138 t31207))))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29129 t31194)
(.right false 721875000000000000000000000
(.stop 95 t29129 t31253)
(.stop 127 t29129 t31254)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29139 t31194)
(.stop 95 t29140 t31194))
(.left false 562500000000000000000000000
(.stop 63 t29141 t31194)
(.stop 95 t29142 t31194)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29139 t31253)
(.stop 95 t29140 t31253))
(.left false 562500000000000000000000000
(.stop 95 t29139 t31254)
(.stop 95 t29140 t31254)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29141 t31253)
(.stop 95 t29142 t31253))
(.left false 562500000000000000000000000
(.stop 95 t29141 t31254)
(.stop 95 t29142 t31254))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29143 t31213)
(.stop 127 t29144 t31213))
(.left false 562500000000000000000000000
(.stop 159 t29143 t31212)
(.stop 159 t29144 t31212)))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29143 t31196)
(.stop 127 t29144 t31196))
(.left false 562500000000000000000000000
(.stop 159 t29143 t31195)
(.stop 159 t29144 t31195))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t29139 t31213)
(.left true 400112304687500000000000000
(.stop 127 t29164 t31212)
(.stop 159 t29165 t31212)))
(.right true 267187500000000000000000000
(.stop 159 t29140 t31213)
(.left true 400112304687500000000000000
(.stop 127 t31278 t31212)
(.stop 159 t31279 t31212))))
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29164 t31196)
(.stop 127 t29165 t31196))
(.left true 400112304687500000000000000
(.stop 159 t29164 t31195)
(.stop 191 t29165 t31195)))
(.right true 267187500000000000000000000
(.stop 191 t29140 t31196)
(.left true 400112304687500000000000000
(.stop 127 t31278 t31195)
(.stop 159 t31279 t31195)))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29157 t31213)
(.stop 127 t29157 t31212))
(.stop 159 t29158 t31190))
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29159 t31213)
(.stop 159 t29159 t31212))
(.right true 267187500000000000000000000
(.stop 95 t29160 t31213)
(.stop 127 t29160 t31212))))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29157 t31196)
(.stop 159 t29157 t31195))
(.right true 267187500000000000000000000
(.stop 95 t29158 t31196)
(.stop 159 t29158 t31195)))
(.right true 267187500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29159 t31196)
(.stop 127 t29160 t31196))
(.left true 510620117187500000000000000
(.stop 159 t29159 t31195)
(.stop 159 t29160 t31195))))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29132 t31282)
(.stop 95 t29132 t31283))
(.right false 721875000000000000000000000
(.stop 127 t29132 t31253)
(.stop 127 t29132 t31254)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t31194)
(.right false 721875000000000000000000000
(.stop 95 t29136 t31282)
(.stop 95 t29136 t31283)))
(.left false 687500000000000000000000000
(.stop 127 t29137 t31194)
(.right false 721875000000000000000000000
(.stop 95 t29138 t31282)
(.stop 95 t29138 t31283))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t31253)
(.stop 95 t29136 t31253))
(.left false 687500000000000000000000000
(.stop 95 t29135 t31254)
(.stop 127 t29136 t31254)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29137 t31253)
(.stop 95 t29138 t31253))
(.left false 687500000000000000000000000
(.stop 95 t29137 t31254)
(.stop 95 t29138 t31254))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t29132 t31213)
(.left false 687500000000000000000000000
(.stop 127 t29161 t31212)
(.stop 127 t29162 t31212)))
(.right true 267187500000000000000000000
(.stop 191 t29132 t31196)
(.left false 687500000000000000000000000
(.stop 127 t29161 t31195)
(.stop 127 t29162 t31195))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29135 t31213)
(.stop 159 t29136 t31213))
(.left false 687500000000000000000000000
(.stop 255 t29135 t31212)
(.stop 191 t29136 t31212)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29135 t31196)
(.stop 159 t29136 t31196))
(.left false 687500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t31280 t31195)
(.stop 159 t31281 t31195))
(.stop 191 t29136 t31195))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t29137 t31213)
(.left true 510620117187500000000000000
(.stop 127 t31276 t31212)
(.stop 127 t31277 t31212)))
(.right true 267187500000000000000000000
(.stop 159 t29138 t31213)
(.left true 510620117187500000000000000
(.stop 159 t31270 t31212)
(.stop 127 t31271 t31212))))
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t29137 t31196)
(.left true 510620117187500000000000000
(.stop 159 t31276 t31195)
(.stop 127 t31277 t31195)))
(.right true 267187500000000000000000000
(.stop 191 t29138 t31196)
(.left true 510620117187500000000000000
(.stop 159 t31270 t31195)
(.stop 127 t31271 t31195))))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29147 t31189)
(.stop 95 t29148 t31189))
(.left false 562500000000000000000000000
(.stop 63 t29147 t31187)
(.stop 95 t29148 t31187)))
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29147 t31188)
(.stop 95 t29148 t31188))
(.left false 562500000000000000000000000
(.stop 95 t29147 t31186)
(.left true 657963867187500000000000000
(.stop 95 t29172 t31186)
(.stop 63 t29173 t31186)))))
(.right false 515625000000000000000000000
(.stop 95 t29146 t31185)
(.left false 562500000000000000000000000
(.stop 47 t29166 t31241)
(.stop 63 t29167 t31241))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29150 t31249)
(.stop 95 t29150 t31209))
(.right true 124687500000000000000000000
(.stop 95 t29151 t31249)
(.stop 95 t29151 t31209)))
(.left false 687500000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29150 t31250)
(.stop 95 t29150 t31210))
(.right true 124687500000000000000000000
(.stop 95 t29151 t31250)
(.stop 95 t29151 t31210))))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29174 t31188)
(.stop 63 t29175 t31188))
(.left true 657963867187500000000000000
(.stop 95 t29176 t31188)
(.stop 95 t29177 t31188)))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29174 t31186)
(.stop 95 t29175 t31186))
(.left true 657963867187500000000000000
(.stop 127 t29176 t31186)
(.stop 95 t29177 t31186)))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29168 t31248)
(.right false 515625000000000000000000000
(.stop 63 t29169 t31189)
(.stop 63 t29169 t31187)))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29168 t31188)
(.stop 63 t29169 t31188))
(.left false 687500000000000000000000000
(.stop 63 t29168 t31186)
(.stop 63 t29169 t31186))))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29147 t31242)
(.stop 127 t29147 t31243))
(.right true 124687500000000000000000000
(.stop 63 t29148 t31194)
(.right false 721875000000000000000000000
(.stop 95 t29148 t31253)
(.stop 95 t29148 t31254))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29170 t31190)
(.stop 63 t29171 t31190))
(.left true 657963867187500000000000000
(.stop 95 t29172 t31190)
(.stop 63 t29173 t31190)))
(.left false 562500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29170 t31191)
(.stop 63 t29171 t31191))
(.left true 657963867187500000000000000
(.stop 127 t29172 t31191)
(.stop 95 t29173 t31191)))))
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29166 t31192)
(.stop 63 t29167 t31192))
(.left false 562500000000000000000000000
(.stop 63 t29166 t31284)
(.stop 95 t29167 t31284))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29150 t31194)
(.right false 721875000000000000000000000
(.stop 95 t29151 t31282)
(.stop 95 t29151 t31283)))
(.left false 687500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29150 t31253)
(.stop 95 t29150 t31254))
(.right false 721875000000000000000000000
(.stop 95 t29151 t31253)
(.stop 95 t29151 t31254))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29174 t31190)
(.stop 95 t29175 t31190))
(.left true 657963867187500000000000000
(.stop 127 t29176 t31190)
(.stop 95 t29177 t31190)))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 191 t29174 t31191)
(.stop 95 t29175 t31191))
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29176 t31196)
(.stop 127 t29176 t31195))
(.stop 95 t29177 t31191)))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29168 t31192)
(.right false 721875000000000000000000000
(.stop 63 t29169 t31242)
(.stop 63 t29169 t31243)))
(.left false 687500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29168 t31190)
(.stop 63 t29168 t31191))
(.right false 721875000000000000000000000
(.stop 95 t29169 t31190)
(.stop 95 t29169 t31191)))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29153 t31244)
(.stop 31 t29154 t31244))
(.left true 1187480468750000000000000000
(.stop 47 t29153 t31247)
(.stop 31 t29154 t31247)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t29155 t31244)
(.stop 31 t29156 t31244))
(.left true 1187480468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t31285 t31247)
(.stop 47 t31286 t31247))
(.stop 31 t29156 t31247)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29359 t31179)
(.stop 95 t29360 t31179))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29359 t31198)
(.stop 95 t29360 t31198))
(.right false 154687500000000000000000000
(.stop 95 t29178 t31265)
(.stop 127 t29178 t31266))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t31179)
(.right false 51562500000000000000000000
(.stop 95 t29182 t31287)
(.stop 95 t29182 t31288)))
(.left false 812500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31289 t31179)
(.stop 95 t31290 t31179))
(.left true 510620117187500000000000000
(.right false 51562500000000000000000000
(.stop 95 t31291 t31287)
(.stop 95 t31291 t31288))
(.right false 51562500000000000000000000
(.stop 95 t31292 t31287)
(.stop 95 t31292 t31288)))))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29181 t31293)
(.stop 95 t29181 t31269))
(.right false 154687500000000000000000000
(.stop 95 t29181 t31265)
(.stop 95 t29181 t31266)))
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29182 t31293)
(.right true 124687500000000000000000000
(.stop 95 t29182 t31295)
(.stop 95 t29182 t31294)))
(.right false 154687500000000000000000000
(.stop 95 t29182 t31265)
(.stop 127 t29182 t31266))))
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31289 t31267)
(.stop 95 t31290 t31267))
(.right true 213750000000000000000000000
(.stop 127 t29183 t31269)
(.left true 510620117187500000000000000
(.stop 95 t31289 t31266)
(.stop 95 t31290 t31266))))
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.right true 213750000000000000000000000
(.stop 95 t31291 t31293)
(.stop 95 t31291 t31265))
(.right true 213750000000000000000000000
(.stop 95 t31292 t31293)
(.stop 95 t31292 t31265)))
(.right true 213750000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31291 t31269)
(.right true 124687500000000000000000000
(.stop 95 t31292 t31295)
(.stop 95 t31292 t31294)))
(.left true 510620117187500000000000000
(.stop 127 t31291 t31266)
(.stop 127 t31292 t31266))))))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29361 t31179)
(.stop 95 t29362 t31179))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t29188 t31287)
(.left true 400112304687500000000000000
(.stop 95 t29375 t31288)
(.stop 95 t29376 t31288)))
(.right false 51562500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29373 t31287)
(.stop 95 t29374 t31287))
(.left true 400112304687500000000000000
(.stop 95 t29373 t31288)
(.left false 968750000000000000000000000
(.stop 95 t31296 t31288)
(.stop 95 t31297 t31288)))))
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.right false 51562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31298 t31287)
(.stop 95 t31299 t31287))
(.left false 906250000000000000000000000
(.stop 95 t31298 t31288)
(.right true 213750000000000000000000000
(.stop 95 t31299 t31301)
(.stop 95 t31299 t31300))))
(.right false 51562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31302 t31287)
(.stop 95 t31303 t31287))
(.left false 906250000000000000000000000
(.stop 95 t31302 t31288)
(.left true 544002685546875000000000000
(.stop 127 t31304 t31288)
(.stop 95 t31305 t31288)))))
(.left true 510620117187500000000000000
(.right false 51562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31287)
(.left true 479539794921875000000000000
(.stop 95 t31307 t31287)
(.stop 95 t31308 t31287)))
(.left false 968750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t31306 t31301)
(.right false 77343750000000000000000000
(.stop 95 t31306 t31309)
(.stop 95 t31306 t31310)))
(.right true 213750000000000000000000000
(.left true 479539794921875000000000000
(.stop 95 t31307 t31301)
(.stop 95 t31308 t31301))
(.right false 77343750000000000000000000
(.stop 127 t31311 t31309)
(.left true 479539794921875000000000000
(.stop 95 t31307 t31310)
(.stop 95 t31308 t31310))))))
(.right false 51562500000000000000000000
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.stop 95 t31312 t31287)
(.stop 95 t31313 t31287))
(.left true 544002685546875000000000000
(.right false 25781250000000000000000000
(.stop 95 t31314 t31315)
(.left false 984375000000000000000000000
(.stop 95 t31316 t31317)
(.stop 95 t31318 t31317)))
(.right false 25781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31315)
(.stop 95 t31320 t31315))
(.left false 984375000000000000000000000
(.stop 95 t31319 t31317)
(.left true 561557312011718750000000000
(.stop 95 t31321 t31317)
(.stop 95 t31322 t31317))))))
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.right true 213750000000000000000000000
(.stop 95 t31312 t31301)
(.stop 127 t31312 t31300))
(.right true 213750000000000000000000000
(.stop 95 t31313 t31301)
(.stop 127 t31313 t31300)))
(.left true 544002685546875000000000000
(.right true 213750000000000000000000000
(.right false 77343750000000000000000000
(.stop 127 t31314 t31323)
(.right true 124687500000000000000000000
(.stop 95 t31314 t31325)
(.stop 95 t31314 t31324)))
(.right false 77343750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31316 t31309)
(.stop 95 t31318 t31309))
(.left false 984375000000000000000000000
(.stop 95 t31316 t31310)
(.stop 95 t31318 t31310))))
(.right true 213750000000000000000000000
(.right false 77343750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31323)
(.stop 95 t31320 t31323))
(.right true 124687500000000000000000000
(.stop 95 t31326 t31325)
(.stop 127 t31326 t31324)))
(.right false 77343750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31309)
(.stop 95 t31320 t31309))
(.left false 984375000000000000000000000
(.stop 95 t31319 t31310)
(.stop 127 t31320 t31310)))))))))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29361 t31198)
(.stop 95 t29362 t31198))
(.right false 154687500000000000000000000
(.stop 95 t29187 t31265)
(.stop 159 t29187 t31266)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29375 t31293)
(.stop 95 t29376 t31293))
(.right true 124687500000000000000000000
(.stop 95 t29188 t31295)
(.stop 95 t29188 t31294)))
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29375 t31265)
(.stop 95 t29376 t31265))
(.left true 400112304687500000000000000
(.stop 95 t29375 t31266)
(.stop 127 t29376 t31266))))
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29373 t31293)
(.stop 127 t29374 t31293))
(.right true 124687500000000000000000000
(.stop 95 t29189 t31295)
(.stop 127 t29189 t31294)))
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29373 t31265)
(.stop 127 t29374 t31265))
(.left true 400112304687500000000000000
(.stop 95 t29373 t31266)
(.stop 127 t29374 t31266)))))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 510620117187500000000000000
(.right false 154687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31298 t31293)
(.stop 127 t31299 t31293))
(.right true 124687500000000000000000000
(.stop 95 t29193 t31295)
(.left false 906250000000000000000000000
(.stop 95 t31298 t31294)
(.stop 95 t31299 t31294))))
(.right false 154687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31302 t31293)
(.right true 124687500000000000000000000
(.stop 95 t31303 t31328)
(.stop 95 t31303 t31327)))
(.right true 124687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31302 t31295)
(.stop 95 t31303 t31295))
(.left false 906250000000000000000000000
(.stop 95 t31302 t31294)
(.stop 95 t31303 t31294)))))
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.left false 906250000000000000000000000
(.stop 95 t31298 t31265)
(.stop 127 t31299 t31265))
(.left false 906250000000000000000000000
(.stop 95 t31302 t31265)
(.stop 127 t31303 t31265)))
(.left true 510620117187500000000000000
(.left false 906250000000000000000000000
(.stop 127 t31298 t31266)
(.stop 127 t31299 t31266))
(.left false 906250000000000000000000000
(.stop 127 t31302 t31266)
(.stop 159 t31303 t31266)))))
(.right true 213750000000000000000000000
(.left true 510620117187500000000000000
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31306 t31328)
(.stop 95 t31306 t31327))
(.right true 124687500000000000000000000
(.stop 95 t31311 t31328)
(.left true 479539794921875000000000000
(.stop 95 t31307 t31327)
(.stop 95 t31308 t31327))))
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31295)
(.stop 95 t31311 t31295))
(.left false 968750000000000000000000000
(.stop 95 t31306 t31294)
(.stop 127 t31311 t31294))))
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.right true 124687500000000000000000000
(.stop 127 t31333 t31328)
(.left true 544002685546875000000000000
(.stop 95 t31312 t31327)
(.stop 95 t31313 t31327)))
(.right true 124687500000000000000000000
(.left true 544002685546875000000000000
(.stop 127 t31314 t31328)
(.left false 984375000000000000000000000
(.stop 95 t31319 t31328)
(.stop 95 t31320 t31328)))
(.left true 544002685546875000000000000
(.right false 128906250000000000000000000
(.stop 95 t31314 t31334)
(.stop 95 t31314 t31335))
(.right false 128906250000000000000000000
(.stop 127 t31326 t31334)
(.stop 95 t31326 t31335)))))
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t31333 t31295)
(.left true 544002685546875000000000000
(.stop 127 t31314 t31295)
(.right true 66796875000000000000000000
(.stop 95 t31326 t31339)
(.stop 95 t31326 t31338))))
(.left false 968750000000000000000000000
(.stop 127 t31333 t31294)
(.left true 544002685546875000000000000
(.stop 127 t31314 t31294)
(.right false 180468750000000000000000000
(.stop 95 t31326 t31336)
(.stop 95 t31326 t31337)))))))
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.right false 128906250000000000000000000
(.stop 95 t31306 t31329)
(.stop 127 t31306 t31330))
(.right false 128906250000000000000000000
(.left true 479539794921875000000000000
(.stop 95 t31307 t31329)
(.stop 95 t31308 t31329))
(.stop 127 t31311 t31330)))
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.right false 128906250000000000000000000
(.stop 95 t31312 t31329)
(.stop 95 t31312 t31330))
(.right false 128906250000000000000000000
(.stop 95 t31313 t31329)
(.stop 95 t31313 t31330)))
(.left true 544002685546875000000000000
(.right false 128906250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31316 t31329)
(.stop 127 t31318 t31329))
(.stop 127 t31314 t31330))
(.right false 128906250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31329)
(.stop 127 t31320 t31329))
(.stop 127 t31326 t31330)))))
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.right false 180468750000000000000000000
(.stop 127 t31306 t31331)
(.stop 127 t31306 t31332))
(.right false 180468750000000000000000000
(.stop 127 t31311 t31331)
(.stop 127 t31311 t31332)))
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.stop 159 t31312 t31266)
(.stop 127 t31313 t31266))
(.left true 544002685546875000000000000
(.right false 180468750000000000000000000
(.stop 127 t31314 t31331)
(.stop 95 t31314 t31332))
(.right false 180468750000000000000000000
(.stop 127 t31326 t31331)
(.stop 95 t31326 t31332))))))))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29178 t31273)
(.left false 812500000000000000000000000
(.stop 95 t29359 t31272)
(.stop 95 t29360 t31272)))
(.right false 257812500000000000000000000
(.stop 159 t29178 t31199)
(.stop 255 t29178 t31200)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29181 t31273)
(.right false 257812500000000000000000000
(.stop 95 t29181 t31342)
(.stop 95 t29181 t31343)))
(.right true 124687500000000000000000000
(.stop 95 t29182 t31273)
(.right false 257812500000000000000000000
(.stop 95 t29182 t31342)
(.stop 95 t29182 t31343))))
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29183 t31273)
(.left true 510620117187500000000000000
(.stop 95 t31289 t31272)
(.stop 95 t31290 t31272)))
(.right true 124687500000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31291 t31273)
(.stop 95 t31292 t31273))
(.left true 510620117187500000000000000
(.right false 257812500000000000000000000
(.stop 95 t31291 t31342)
(.stop 95 t31291 t31343))
(.right false 257812500000000000000000000
(.stop 95 t31292 t31342)
(.stop 95 t31292 t31343))))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t31199)
(.left true 400112304687500000000000000
(.stop 95 t31340 t31199)
(.stop 127 t31341 t31199)))
(.left false 812500000000000000000000000
(.stop 127 t29181 t31200)
(.stop 191 t29182 t31200)))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31289 t31199)
(.stop 95 t31290 t31199))
(.left true 510620117187500000000000000
(.stop 95 t31289 t31200)
(.stop 95 t31290 t31200)))
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31291 t31199)
(.stop 127 t31292 t31199))
(.left true 510620117187500000000000000
(.stop 127 t31291 t31200)
(.stop 127 t31292 t31200)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29178 t31204)
(.stop 127 t29178 t31203))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t31204)
(.stop 95 t29182 t31204))
(.left false 812500000000000000000000000
(.stop 127 t29181 t31203)
(.right false 360937500000000000000000000
(.stop 95 t29182 t31344)
(.stop 95 t29182 t31345))))
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29183 t31204)
(.left true 510620117187500000000000000
(.stop 127 t31289 t31203)
(.stop 95 t31290 t31203)))
(.right true 124687500000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31291 t31204)
(.stop 95 t31292 t31204))
(.left true 510620117187500000000000000
(.right false 360937500000000000000000000
(.stop 95 t31291 t31344)
(.stop 95 t31291 t31345))
(.stop 159 t31292 t31203))))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29359 t31201)
(.stop 127 t29360 t31201))
(.left false 812500000000000000000000000
(.stop 127 t29359 t31202)
(.stop 127 t29360 t31202)))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t31201)
(.stop 159 t29182 t31201))
(.left false 812500000000000000000000000
(.stop 159 t29181 t31202)
(.stop 159 t29182 t31202)))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31289 t31201)
(.stop 127 t31290 t31201))
(.stop 159 t29183 t31202))
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31291 t31201)
(.stop 127 t31292 t31201))
(.left true 510620117187500000000000000
(.stop 127 t31291 t31202)
(.stop 127 t31292 t31202))))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29187 t31273)
(.left false 937500000000000000000000000
(.stop 95 t29361 t31272)
(.stop 95 t29362 t31272)))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29361 t31199)
(.stop 95 t29362 t31199))
(.left false 937500000000000000000000000
(.stop 95 t29361 t31200)
(.stop 95 t29362 t31200))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29375 t31273)
(.stop 95 t29376 t31273))
(.right false 257812500000000000000000000
(.stop 127 t29188 t31342)
(.stop 95 t29188 t31343)))
(.right true 124687500000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29189 t31350)
(.stop 127 t29189 t31349))
(.right false 257812500000000000000000000
(.stop 127 t29189 t31342)
(.stop 127 t29189 t31343))))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.left true 510620117187500000000000000
(.right false 257812500000000000000000000
(.stop 95 t29193 t31351)
(.stop 127 t29193 t31352))
(.left false 906250000000000000000000000
(.stop 95 t31302 t31273)
(.right false 257812500000000000000000000
(.stop 95 t31303 t31351)
(.stop 95 t31303 t31352))))
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29193 t31342)
(.left false 906250000000000000000000000
(.stop 95 t31302 t31342)
(.stop 95 t31303 t31342)))
(.left true 510620117187500000000000000
(.stop 127 t29193 t31343)
(.stop 127 t29194 t31343))))
(.right true 124687500000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t31306 t31351)
(.stop 95 t31306 t31352))
(.right false 257812500000000000000000000
(.stop 127 t31311 t31351)
(.right true 66796875000000000000000000
(.stop 95 t31311 t31354)
(.stop 95 t31311 t31353))))
(.left false 968750000000000000000000000
(.right false 257812500000000000000000000
(.left true 544002685546875000000000000
(.stop 95 t31312 t31351)
(.stop 95 t31313 t31351))
(.right true 66796875000000000000000000
(.stop 95 t31333 t31354)
(.stop 95 t31333 t31353)))
(.right false 257812500000000000000000000
(.left true 544002685546875000000000000
(.right true 66796875000000000000000000
(.stop 95 t31314 t31356)
(.stop 95 t31314 t31355))
(.right true 66796875000000000000000000
(.stop 127 t31326 t31356)
(.stop 95 t31326 t31355)))
(.right true 66796875000000000000000000
(.left true 544002685546875000000000000
(.stop 95 t31314 t31354)
(.stop 127 t31326 t31354))
(.stop 127 t31346 t31353)))))
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31342)
(.stop 127 t31311 t31342))
(.left false 968750000000000000000000000
(.stop 127 t31333 t31342)
(.left true 544002685546875000000000000
(.stop 127 t31314 t31342)
(.stop 127 t31326 t31342))))
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31343)
(.stop 127 t31311 t31343))
(.left false 968750000000000000000000000
(.stop 127 t31333 t31343)
(.stop 159 t31346 t31343)))))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29375 t31199)
(.stop 127 t29376 t31199))
(.left true 400112304687500000000000000
(.stop 95 t29373 t31199)
(.stop 127 t29374 t31199)))
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29375 t31200)
(.stop 127 t29376 t31200))
(.left true 400112304687500000000000000
(.stop 127 t29373 t31200)
(.stop 127 t29374 t31200))))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.left false 906250000000000000000000000
(.stop 127 t31298 t31199)
(.stop 127 t31299 t31199))
(.left false 906250000000000000000000000
(.stop 127 t31302 t31199)
(.stop 127 t31303 t31199)))
(.left true 510620117187500000000000000
(.stop 159 t29193 t31200)
(.stop 159 t29194 t31200)))
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.stop 127 t31306 t31199)
(.stop 159 t31311 t31199))
(.left false 968750000000000000000000000
(.stop 127 t31333 t31199)
(.right false 232031250000000000000000000
(.stop 127 t31346 t31347)
(.stop 127 t31346 t31348))))
(.left true 510620117187500000000000000
(.stop 255 t29191 t31200)
(.left false 968750000000000000000000000
(.stop 127 t31333 t31200)
(.stop 127 t31346 t31200))))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29187 t31204)
(.stop 159 t29187 t31203))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29188 t31358)
(.stop 95 t29188 t31357))
(.right true 66796875000000000000000000
(.stop 95 t29189 t31358)
(.stop 95 t29189 t31357)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29188 t31344)
(.stop 127 t29188 t31345))
(.right false 360937500000000000000000000
(.stop 127 t29189 t31344)
(.stop 127 t29189 t31345))))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.left true 510620117187500000000000000
(.right true 66796875000000000000000000
(.stop 95 t29193 t31358)
(.stop 95 t29193 t31357))
(.right true 66796875000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31302 t31358)
(.stop 95 t31303 t31358))
(.left false 906250000000000000000000000
(.stop 95 t31302 t31357)
(.stop 95 t31303 t31357))))
(.left true 510620117187500000000000000
(.right false 360937500000000000000000000
(.stop 127 t29193 t31344)
(.stop 127 t29193 t31345))
(.right false 360937500000000000000000000
(.stop 127 t29194 t31344)
(.stop 127 t29194 t31345))))
(.right true 124687500000000000000000000
(.left true 510620117187500000000000000
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31358)
(.stop 127 t31311 t31358))
(.left false 968750000000000000000000000
(.stop 95 t31306 t31357)
(.stop 127 t31311 t31357)))
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.stop 95 t31312 t31358)
(.stop 95 t31313 t31358))
(.left true 544002685546875000000000000
(.right false 360937500000000000000000000
(.stop 95 t31314 t31361)
(.stop 95 t31314 t31362))
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31361)
(.stop 95 t31320 t31361))
(.right true 34511718750000000000000000
(.stop 95 t31326 t31364)
(.stop 95 t31326 t31363)))))
(.left false 968750000000000000000000000
(.stop 127 t31333 t31357)
(.right false 360937500000000000000000000
(.stop 127 t31346 t31359)
(.stop 95 t31346 t31360)))))
(.left true 510620117187500000000000000
(.right false 360937500000000000000000000
(.stop 127 t29191 t31344)
(.stop 127 t29191 t31345))
(.right false 360937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t31333 t31344)
(.stop 127 t31346 t31344))
(.left false 968750000000000000000000000
(.stop 127 t31333 t31345)
(.stop 127 t31346 t31345))))))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29361 t31201)
(.stop 127 t29362 t31201))
(.left false 937500000000000000000000000
(.stop 127 t29361 t31202)
(.stop 127 t29362 t31202)))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29188 t31201)
(.stop 159 t29189 t31201))
(.left false 937500000000000000000000000
(.stop 191 t29188 t31202)
(.stop 191 t29189 t31202)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29193 t31201)
(.stop 159 t29194 t31201))
(.left true 510620117187500000000000000
(.stop 159 t29193 t31202)
(.stop 127 t29194 t31202)))
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t29191 t31201)
(.stop 319 t29192 t31201))
(.left true 510620117187500000000000000
(.stop 159 t29191 t31202)
(.stop 159 t29192 t31202))))))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29237 t31179)
(.stop 63 t29238 t31179))
(.left true 657963867187500000000000000
(.right false 51562500000000000000000000
(.stop 95 t29203 t31287)
(.stop 95 t29203 t31288))
(.stop 95 t29204 t31179)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.stop 95 t29237 t31267)
(.stop 95 t29237 t31268))
(.stop 63 t29238 t31180))
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t31365 t31267)
(.stop 95 t31366 t31267))
(.right true 213750000000000000000000000
(.stop 95 t29203 t31269)
(.stop 95 t29203 t31266)))
(.right false 154687500000000000000000000
(.stop 95 t29204 t31267)
(.stop 95 t29204 t31268)))))
(.left false 812500000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29205 t31179)
(.stop 63 t29205 t31180))
(.right false 103125000000000000000000000
(.stop 63 t29206 t31179)
(.stop 95 t29206 t31180))))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.left true 657963867187500000000000000
(.right true 124687500000000000000000000
(.stop 95 t29237 t31273)
(.stop 95 t29237 t31272))
(.stop 95 t29238 t31184))
(.left true 657963867187500000000000000
(.right false 257812500000000000000000000
(.stop 95 t29237 t31199)
(.stop 95 t29237 t31200))
(.stop 95 t29238 t31183)))
(.right true 213750000000000000000000000
(.left true 657963867187500000000000000
(.right true 124687500000000000000000000
(.stop 95 t29203 t31273)
(.right false 257812500000000000000000000
(.stop 95 t29203 t31342)
(.stop 95 t29203 t31343)))
(.stop 127 t29204 t31184))
(.left true 657963867187500000000000000
(.right false 257812500000000000000000000
(.stop 95 t29203 t31199)
(.stop 95 t29203 t31200))
(.stop 127 t29204 t31183))))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 159 t29201 t31204)
(.left true 657963867187500000000000000
(.stop 95 t29237 t31203)
(.stop 95 t29238 t31203)))
(.right true 124687500000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29203 t31204)
(.stop 95 t29204 t31204))
(.left true 657963867187500000000000000
(.stop 127 t29203 t31203)
(.stop 95 t29204 t31203))))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 159 t29237 t31181)
(.stop 95 t29238 t31181))
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.stop 127 t29203 t31201)
(.stop 127 t29203 t31202))
(.stop 127 t29204 t31181)))))
(.right false 309375000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29205 t31177)
(.left true 842143554687500000000000000
(.stop 95 t31367 t31177)
(.stop 63 t31368 t31177)))
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29205 t31182)
(.stop 95 t29205 t31181))
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t31367 t31182)
(.stop 63 t31368 t31182))
(.stop 95 t29206 t31181))))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right false 51562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31287)
(.stop 95 t31370 t31287))
(.left false 906250000000000000000000000
(.stop 95 t31369 t31288)
(.left true 617674560546875000000000000
(.stop 95 t31371 t31288)
(.stop 95 t31372 t31288))))
(.right false 51562500000000000000000000
(.stop 95 t29208 t31287)
(.stop 95 t29208 t31288)))
(.left true 657963867187500000000000000
(.right false 51562500000000000000000000
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.stop 95 t31373 t31287)
(.stop 95 t31374 t31287))
(.left true 617674560546875000000000000
(.right false 25781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31315)
(.stop 95 t31376 t31315))
(.left false 984375000000000000000000000
(.stop 95 t31375 t31317)
(.left true 598393249511718750000000000
(.stop 95 t31377 t31317)
(.stop 95 t31378 t31317))))
(.right false 25781250000000000000000000
(.stop 95 t31379 t31315)
(.stop 127 t31379 t31317))))
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.right true 213750000000000000000000000
(.stop 95 t31373 t31301)
(.stop 95 t31373 t31300))
(.stop 95 t31374 t31288))
(.left true 617674560546875000000000000
(.right true 213750000000000000000000000
(.right false 77343750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31323)
(.stop 95 t31376 t31323))
(.left false 984375000000000000000000000
(.stop 95 t31375 t31380)
(.right true 124687500000000000000000000
(.stop 95 t31376 t31325)
(.stop 95 t31376 t31324))))
(.right false 77343750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31309)
(.stop 95 t31376 t31309))
(.left false 984375000000000000000000000
(.stop 95 t31375 t31310)
(.stop 127 t31376 t31310))))
(.right true 213750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31381 t31301)
(.right false 77343750000000000000000000
(.stop 95 t31382 t31323)
(.stop 95 t31382 t31380)))
(.right false 77343750000000000000000000
(.stop 95 t31379 t31309)
(.stop 95 t31379 t31310))))))
(.left false 968750000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t31383 t31287)
(.stop 95 t31383 t31288))
(.right false 51562500000000000000000000
(.left true 700555419921875000000000000
(.stop 95 t31384 t31287)
(.stop 95 t31385 t31287))
(.left true 700555419921875000000000000
(.stop 95 t31384 t31288)
(.stop 95 t31385 t31288))))))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.left false 906250000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t31369 t31293)
(.stop 95 t31369 t31265))
(.right true 213750000000000000000000000
(.left true 617674560546875000000000000
(.stop 95 t31371 t31293)
(.stop 95 t31372 t31293))
(.stop 127 t31370 t31265)))
(.right true 213750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31269)
(.right true 124687500000000000000000000
(.stop 95 t31370 t31295)
(.stop 95 t31370 t31294)))
(.left false 906250000000000000000000000
(.stop 95 t31369 t31266)
(.stop 127 t31370 t31266))))
(.right false 154687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31386 t31267)
(.stop 95 t31387 t31267))
(.right true 213750000000000000000000000
(.stop 159 t29208 t31269)
(.stop 95 t29208 t31266))))
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.right true 213750000000000000000000000
(.left true 617674560546875000000000000
(.right true 124687500000000000000000000
(.stop 95 t31373 t31328)
(.stop 95 t31373 t31327))
(.stop 95 t31374 t31293))
(.left true 617674560546875000000000000
(.stop 127 t31373 t31265)
(.stop 95 t31374 t31265)))
(.right true 213750000000000000000000000
(.left true 617674560546875000000000000
(.right true 124687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31328)
(.stop 95 t31376 t31328))
(.right false 128906250000000000000000000
(.stop 127 t31388 t31334)
(.stop 95 t31388 t31335)))
(.right true 124687500000000000000000000
(.stop 127 t31379 t31328)
(.stop 127 t31379 t31327)))
(.left true 617674560546875000000000000
(.right false 128906250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31329)
(.stop 127 t31376 t31329))
(.stop 127 t31388 t31330))
(.right false 128906250000000000000000000
(.stop 95 t31379 t31329)
(.stop 95 t31379 t31330)))))
(.right true 213750000000000000000000000
(.left false 968750000000000000000000000
(.right true 124687500000000000000000000
(.left true 617674560546875000000000000
(.stop 95 t31373 t31295)
(.stop 95 t31374 t31295))
(.left true 617674560546875000000000000
(.stop 95 t31373 t31294)
(.stop 95 t31374 t31294)))
(.right true 124687500000000000000000000
(.left true 617674560546875000000000000
(.right true 66796875000000000000000000
(.stop 95 t31388 t31339)
(.stop 95 t31388 t31338))
(.right true 66796875000000000000000000
(.stop 95 t31379 t31339)
(.stop 95 t31379 t31338)))
(.left true 617674560546875000000000000
(.right false 180468750000000000000000000
(.stop 95 t31388 t31336)
(.stop 95 t31388 t31337))
(.stop 127 t31379 t31294))))
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.stop 127 t31373 t31266)
(.stop 95 t31374 t31266))
(.left true 617674560546875000000000000
(.right false 180468750000000000000000000
(.stop 95 t31388 t31331)
(.stop 95 t31388 t31332))
(.stop 127 t31379 t31266)))))
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t31383 t31293)
(.stop 95 t31383 t31265))
(.right true 213750000000000000000000000
(.left true 700555419921875000000000000
(.stop 95 t31384 t31293)
(.stop 95 t31385 t31293))
(.left true 700555419921875000000000000
(.stop 95 t31384 t31265)
(.stop 95 t31385 t31265))))
(.right true 213750000000000000000000000
(.left false 968750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31383 t31295)
(.stop 95 t31383 t31294))
(.right true 124687500000000000000000000
(.left true 700555419921875000000000000
(.stop 95 t31384 t31295)
(.stop 95 t31385 t31295))
(.stop 127 t31389 t31294)))
(.left false 968750000000000000000000000
(.stop 95 t31383 t31266)
(.stop 95 t31389 t31266)))))))
(.left false 937500000000000000000000000
(.right false 103125000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t29217 t31179)
(.stop 63 t29218 t31179))
(.left true 842143554687500000000000000
(.stop 95 t29217 t31180)
(.stop 63 t29218 t31180)))
(.right false 103125000000000000000000000
(.left true 842143554687500000000000000
(.left false 968750000000000000000000000
(.stop 63 t31390 t31179)
(.stop 95 t31391 t31179))
(.stop 63 t29214 t31179))
(.left true 842143554687500000000000000
(.right false 154687500000000000000000000
(.stop 127 t29213 t31267)
(.left false 968750000000000000000000000
(.stop 95 t31390 t31268)
(.stop 95 t31391 t31268)))
(.stop 63 t29214 t31180)))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 657963867187500000000000000
(.right true 124687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31273)
(.right false 257812500000000000000000000
(.stop 95 t31370 t31351)
(.stop 95 t31370 t31352)))
(.right false 257812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31342)
(.stop 95 t31370 t31342))
(.left false 906250000000000000000000000
(.stop 95 t31369 t31343)
(.stop 95 t31370 t31343))))
(.right true 124687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31386 t31273)
(.stop 95 t31387 t31273))
(.right false 257812500000000000000000000
(.stop 95 t29208 t31342)
(.stop 95 t29208 t31343))))
(.left true 657963867187500000000000000
(.right false 257812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31199)
(.stop 127 t31370 t31199))
(.stop 191 t29207 t31200))
(.right false 257812500000000000000000000
(.stop 95 t29208 t31199)
(.stop 95 t29208 t31200))))
(.right true 213750000000000000000000000
(.left true 657963867187500000000000000
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.right false 257812500000000000000000000
(.left true 617674560546875000000000000
(.stop 95 t31373 t31351)
(.stop 95 t31374 t31351))
(.left true 617674560546875000000000000
(.stop 127 t31373 t31352)
(.stop 95 t31374 t31352)))
(.right false 257812500000000000000000000
(.left true 617674560546875000000000000
(.right true 66796875000000000000000000
(.stop 127 t31388 t31356)
(.stop 95 t31388 t31355))
(.right true 66796875000000000000000000
(.stop 95 t31379 t31356)
(.stop 95 t31379 t31355)))
(.left true 617674560546875000000000000
(.right true 66796875000000000000000000
(.stop 127 t31388 t31354)
(.stop 95 t31388 t31353))
(.right true 66796875000000000000000000
(.stop 95 t31379 t31354)
(.stop 95 t31379 t31353)))))
(.right false 257812500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t31392 t31342)
(.left true 617674560546875000000000000
(.stop 127 t31388 t31342)
(.stop 95 t31379 t31342)))
(.left false 968750000000000000000000000
(.stop 127 t31392 t31343)
(.left true 617674560546875000000000000
(.stop 127 t31388 t31343)
(.stop 95 t31379 t31343)))))
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.left true 700555419921875000000000000
(.stop 95 t31394 t31273)
(.stop 95 t31395 t31273))
(.left true 700555419921875000000000000
(.right false 257812500000000000000000000
(.stop 95 t31384 t31351)
(.stop 95 t31384 t31352))
(.stop 95 t31385 t31273)))
(.right false 257812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31383 t31342)
(.stop 95 t31389 t31342))
(.left false 968750000000000000000000000
(.stop 95 t31383 t31343)
(.stop 95 t31389 t31343)))))
(.right false 257812500000000000000000000
(.left true 657963867187500000000000000
(.left false 968750000000000000000000000
(.stop 127 t31392 t31199)
(.left true 617674560546875000000000000
(.stop 127 t31388 t31199)
(.stop 95 t31379 t31199)))
(.left false 968750000000000000000000000
(.stop 95 t31383 t31199)
(.stop 95 t31389 t31199)))
(.left true 657963867187500000000000000
(.left false 968750000000000000000000000
(.stop 127 t31392 t31200)
(.stop 127 t31393 t31200))
(.stop 127 t29210 t31200)))))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.right true 213750000000000000000000000
(.stop 95 t29217 t31184)
(.stop 95 t29217 t31183))
(.stop 63 t29218 t31177))
(.left true 842143554687500000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31390 t31273)
(.stop 95 t31391 t31273))
(.stop 95 t29213 t31272))
(.right false 257812500000000000000000000
(.stop 95 t29213 t31199)
(.stop 95 t29213 t31200)))
(.stop 191 t29214 t31177))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.left true 657963867187500000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31204)
(.right true 66796875000000000000000000
(.stop 95 t31370 t31358)
(.stop 95 t31370 t31357)))
(.left false 906250000000000000000000000
(.stop 95 t31386 t31204)
(.stop 95 t31387 t31204)))
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.stop 127 t29207 t31344)
(.stop 127 t29207 t31345))
(.stop 159 t29208 t31203)))
(.right true 124687500000000000000000000
(.left true 657963867187500000000000000
(.left false 968750000000000000000000000
(.right true 66796875000000000000000000
(.left true 617674560546875000000000000
(.stop 95 t31373 t31358)
(.stop 95 t31374 t31358))
(.right false 360937500000000000000000000
(.stop 95 t31392 t31359)
(.stop 95 t31392 t31360)))
(.right true 66796875000000000000000000
(.left true 617674560546875000000000000
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31361)
(.stop 95 t31376 t31361))
(.left false 984375000000000000000000000
(.stop 95 t31375 t31362)
(.stop 95 t31376 t31362)))
(.right false 360937500000000000000000000
(.stop 127 t31379 t31361)
(.stop 127 t31379 t31362)))
(.right false 360937500000000000000000000
(.stop 127 t31393 t31359)
(.stop 95 t31393 t31360))))
(.left false 968750000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t31383 t31358)
(.stop 95 t31383 t31357))
(.right true 66796875000000000000000000
(.left true 700555419921875000000000000
(.stop 95 t31384 t31358)
(.stop 95 t31385 t31358))
(.stop 127 t31389 t31357))))
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t31392 t31344)
(.stop 127 t31393 t31344))
(.left false 968750000000000000000000000
(.stop 127 t31392 t31345)
(.stop 127 t31393 t31345)))
(.left false 968750000000000000000000000
(.stop 127 t31383 t31203)
(.right false 360937500000000000000000000
(.stop 95 t31389 t31344)
(.stop 95 t31389 t31345))))))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.stop 127 t29207 t31201)
(.stop 127 t29207 t31202))
(.right false 360937500000000000000000000
(.stop 95 t29208 t31201)
(.stop 95 t29208 t31202)))
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t31392 t31201)
(.stop 127 t31393 t31201))
(.stop 159 t29209 t31202))
(.right false 360937500000000000000000000
(.stop 127 t29210 t31201)
(.stop 127 t29210 t31202)))))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.right true 124687500000000000000000000
(.stop 95 t29217 t31204)
(.stop 95 t29217 t31203))
(.stop 63 t29218 t31182))
(.left true 842143554687500000000000000
(.stop 95 t29217 t31181)
(.stop 63 t29218 t31181)))
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31390 t31204)
(.stop 95 t31391 t31204))
(.stop 95 t29213 t31203))
(.stop 95 t29214 t31182))
(.left true 842143554687500000000000000
(.stop 127 t29213 t31181)
(.stop 63 t29214 t31181))))))))
(.left false 875000000000000000000000000
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 63 t29219 t31176)
(.left false 812500000000000000000000000
(.stop 47 t29221 t31239)
(.stop 63 t29222 t31239)))
(.stop 47 t29220 t31240))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t31176)
(.stop 95 t29224 t31176))
(.stop 47 t29225 t31176))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29223 t31177)
(.stop 63 t29223 t31178))
(.right false 309375000000000000000000000
(.stop 63 t29224 t31177)
(.left true 1063159179687500000000000000
(.stop 63 t31396 t31178)
(.stop 47 t31397 t31178))))
(.stop 95 t29225 t31239))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29178 t31249)
(.stop 95 t29178 t31250))
(.right false 515625000000000000000000000
(.stop 127 t29178 t31209)
(.stop 127 t29178 t31210)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t31249)
(.stop 95 t29182 t31249))
(.left false 812500000000000000000000000
(.stop 95 t29181 t31250)
(.stop 127 t29182 t31250)))
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29183 t31249)
(.stop 95 t29183 t31250))
(.right false 515625000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31291 t31249)
(.stop 95 t31292 t31249))
(.left true 510620117187500000000000000
(.stop 127 t31291 t31250)
(.stop 127 t31292 t31250)))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t31209)
(.stop 127 t29182 t31209))
(.left false 812500000000000000000000000
(.stop 127 t29183 t31209)
(.left true 510620117187500000000000000
(.stop 127 t31291 t31209)
(.stop 127 t31292 t31209))))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t31210)
(.stop 127 t29182 t31210))
(.left false 812500000000000000000000000
(.stop 127 t29183 t31210)
(.left true 510620117187500000000000000
(.stop 127 t31291 t31210)
(.stop 127 t31292 t31210)))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t29178 t31206)
(.right false 464062500000000000000000000
(.stop 127 t29178 t31398)
(.stop 127 t29178 t31399)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t31206)
(.stop 191 t29182 t31206))
(.left false 812500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29181 t31398)
(.stop 127 t29181 t31399))
(.stop 255 t29182 t31205)))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31289 t31206)
(.stop 127 t31290 t31206))
(.left true 510620117187500000000000000
(.stop 159 t31289 t31205)
(.stop 127 t31290 t31205)))
(.right true 267187500000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t31291 t31206)
(.stop 127 t31292 t31206))
(.left true 510620117187500000000000000
(.stop 159 t31291 t31205)
(.stop 159 t31292 t31205))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t29178 t31208)
(.stop 191 t29178 t31207))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t31208)
(.stop 159 t29182 t31208))
(.left false 812500000000000000000000000
(.stop 159 t29181 t31207)
(.stop 159 t29182 t31207)))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 319 t29183 t31208)
(.left true 510620117187500000000000000
(.stop 127 t31289 t31207)
(.stop 127 t31290 t31207)))
(.right true 267187500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31291 t31208)
(.stop 127 t31292 t31208))
(.left true 510620117187500000000000000
(.stop 127 t31291 t31207)
(.stop 127 t31292 t31207))))))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29187 t31249)
(.stop 127 t29187 t31250))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29188 t31407)
(.stop 95 t29188 t31406))
(.right true 66796875000000000000000000
(.stop 95 t29189 t31407)
(.stop 95 t29189 t31406)))
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29188 t31409)
(.stop 95 t29188 t31408))
(.right true 66796875000000000000000000
(.stop 95 t29189 t31409)
(.stop 95 t29189 t31408))))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.left true 510620117187500000000000000
(.right true 66796875000000000000000000
(.stop 95 t29193 t31407)
(.stop 95 t29193 t31406))
(.right true 66796875000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31302 t31407)
(.stop 95 t31303 t31407))
(.stop 127 t29194 t31406)))
(.left true 510620117187500000000000000
(.right true 66796875000000000000000000
(.stop 95 t29193 t31409)
(.stop 95 t29193 t31408))
(.right true 66796875000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31302 t31409)
(.stop 95 t31303 t31409))
(.stop 95 t29194 t31408))))
(.right false 515625000000000000000000000
(.left true 510620117187500000000000000
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31407)
(.stop 127 t31311 t31407))
(.stop 127 t29191 t31406))
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.stop 95 t31312 t31407)
(.stop 95 t31313 t31407))
(.left true 544002685546875000000000000
(.right true 34511718750000000000000000
(.stop 95 t31314 t31411)
(.stop 95 t31314 t31410))
(.right true 34511718750000000000000000
(.stop 127 t31326 t31411)
(.stop 95 t31326 t31410))))
(.left false 968750000000000000000000000
(.stop 95 t31333 t31406)
(.stop 127 t31346 t31406))))
(.left true 510620117187500000000000000
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31409)
(.stop 159 t31311 t31409))
(.stop 95 t29191 t31408))
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.stop 95 t31312 t31409)
(.stop 95 t31313 t31409))
(.left true 544002685546875000000000000
(.right true 34511718750000000000000000
(.stop 95 t31314 t31413)
(.stop 95 t31314 t31412))
(.right true 34511718750000000000000000
(.stop 127 t31326 t31413)
(.stop 95 t31326 t31412))))
(.left false 968750000000000000000000000
(.stop 95 t31333 t31408)
(.stop 95 t31346 t31408))))))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t29187 t31209)
(.stop 127 t29187 t31210))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29188 t31209)
(.right true 173671875000000000000000000
(.stop 95 t29189 t31401)
(.stop 127 t29189 t31400)))
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.right true 173671875000000000000000000
(.stop 95 t29193 t31401)
(.stop 127 t29193 t31400))
(.right false 464062500000000000000000000
(.stop 127 t29194 t31402)
(.stop 127 t29194 t31403)))
(.left true 510620117187500000000000000
(.right true 173671875000000000000000000
(.stop 95 t29191 t31401)
(.stop 127 t29191 t31400))
(.right true 173671875000000000000000000
(.stop 127 t29192 t31401)
(.stop 127 t29192 t31400)))))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29188 t31210)
(.stop 127 t29189 t31210))
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29193 t31210)
(.stop 159 t29194 t31210))
(.left true 510620117187500000000000000
(.stop 159 t29191 t31210)
(.right true 173671875000000000000000000
(.stop 95 t29192 t31405)
(.stop 95 t29192 t31404))))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t29187 t31206)
(.right false 464062500000000000000000000
(.stop 127 t29187 t31398)
(.stop 127 t29187 t31399)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t29188 t31206)
(.stop 191 t29189 t31206))
(.left false 937500000000000000000000000
(.stop 191 t29188 t31205)
(.stop 159 t29189 t31205)))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t29193 t31206)
(.stop 159 t29194 t31206))
(.right false 464062500000000000000000000
(.stop 127 t29190 t31398)
(.stop 127 t29190 t31399)))
(.right true 267187500000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t29191 t31206)
(.stop 191 t29192 t31206))
(.right false 464062500000000000000000000
(.stop 127 t29195 t31398)
(.stop 127 t29195 t31399))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t29187 t31208)
(.stop 159 t29187 t31207))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29188 t31208)
(.stop 127 t29189 t31208))
(.left false 937500000000000000000000000
(.stop 159 t29188 t31207)
(.stop 127 t29189 t31207)))
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29193 t31208)
(.stop 127 t29194 t31208))
(.left true 510620117187500000000000000
(.stop 127 t29191 t31208)
(.stop 127 t29192 t31208)))
(.left false 937500000000000000000000000
(.stop 191 t29190 t31207)
(.stop 159 t29195 t31207))))))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29178 t31282)
(.stop 95 t29178 t31283))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29181 t31282)
(.stop 95 t29181 t31283))
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29182 t31415)
(.stop 95 t29182 t31414))
(.right true 66796875000000000000000000
(.stop 95 t29182 t31417)
(.stop 95 t29182 t31416))))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29183 t31282)
(.stop 95 t29183 t31283))
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29184 t31415)
(.stop 95 t29184 t31414))
(.right true 66796875000000000000000000
(.stop 127 t29184 t31417)
(.stop 95 t29184 t31416))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29178 t31253)
(.stop 127 t29178 t31254))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t31253)
(.stop 127 t29182 t31253))
(.left false 812500000000000000000000000
(.stop 127 t29181 t31254)
(.stop 127 t29182 t31254)))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29183 t31253)
(.left true 510620117187500000000000000
(.stop 127 t31291 t31253)
(.stop 127 t31292 t31253)))
(.left false 812500000000000000000000000
(.stop 127 t29183 t31254)
(.left true 510620117187500000000000000
(.stop 127 t31291 t31254)
(.stop 127 t31292 t31254)))))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29361 t31282)
(.stop 95 t29362 t31282))
(.left false 937500000000000000000000000
(.stop 95 t29361 t31283)
(.stop 95 t29362 t31283)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29188 t31415)
(.stop 95 t29188 t31414))
(.right true 66796875000000000000000000
(.stop 95 t29188 t31417)
(.stop 95 t29188 t31416)))
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29189 t31415)
(.stop 95 t29189 t31414))
(.right true 66796875000000000000000000
(.stop 127 t29189 t31417)
(.stop 95 t29189 t31416))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29193 t31415)
(.left false 906250000000000000000000000
(.stop 95 t31302 t31415)
(.stop 95 t31303 t31415)))
(.left true 510620117187500000000000000
(.stop 95 t29193 t31414)
(.stop 95 t29194 t31414)))
(.right true 66796875000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29193 t31417)
(.left false 906250000000000000000000000
(.stop 95 t31302 t31417)
(.stop 95 t31303 t31417)))
(.left true 510620117187500000000000000
(.stop 95 t29193 t31416)
(.stop 95 t29194 t31416))))
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31415)
(.right true 34511718750000000000000000
(.stop 95 t31311 t31423)
(.stop 95 t31311 t31422)))
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.stop 95 t31312 t31415)
(.stop 95 t31313 t31415))
(.left true 544002685546875000000000000
(.right true 34511718750000000000000000
(.stop 95 t31314 t31423)
(.stop 95 t31314 t31422))
(.right true 34511718750000000000000000
(.stop 127 t31326 t31423)
(.stop 95 t31326 t31422)))))
(.left true 510620117187500000000000000
(.stop 95 t29191 t31414)
(.stop 127 t29192 t31414)))
(.right true 66796875000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.stop 95 t31306 t31417)
(.right true 34511718750000000000000000
(.stop 95 t31311 t31425)
(.stop 95 t31311 t31424)))
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.stop 95 t31312 t31417)
(.stop 127 t31313 t31417))
(.left true 544002685546875000000000000
(.right true 34511718750000000000000000
(.stop 95 t31314 t31425)
(.stop 95 t31314 t31424))
(.right true 34511718750000000000000000
(.stop 127 t31326 t31425)
(.stop 95 t31326 t31424)))))
(.left true 510620117187500000000000000
(.stop 95 t29191 t31416)
(.stop 95 t29192 t31416)))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29187 t31253)
(.stop 127 t29187 t31254))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29188 t31253)
(.stop 127 t29189 t31253))
(.left false 937500000000000000000000000
(.stop 127 t29188 t31254)
(.stop 127 t29189 t31254)))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29193 t31253)
(.stop 127 t29194 t31253))
(.right true 173671875000000000000000000
(.stop 127 t29195 t31419)
(.stop 127 t29195 t31418)))
(.left false 937500000000000000000000000
(.right true 173671875000000000000000000
(.stop 95 t29190 t31421)
(.stop 127 t29190 t31420))
(.right true 173671875000000000000000000
(.stop 127 t29195 t31421)
(.stop 127 t29195 t31420))))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 159 t29178 t31213)
(.stop 159 t29178 t31196))
(.right false 721875000000000000000000000
(.stop 159 t29178 t31212)
(.stop 159 t29178 t31195)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t31213)
(.stop 159 t29182 t31213))
(.left false 812500000000000000000000000
(.stop 159 t29181 t31212)
(.stop 159 t29182 t31212)))
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t31196)
(.stop 127 t29182 t31196))
(.left false 812500000000000000000000000
(.stop 159 t29181 t31195)
(.stop 127 t29182 t31195))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t29183 t31213)
(.stop 319 t29184 t31213))
(.left false 812500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31289 t31212)
(.stop 127 t31290 t31212))
(.left true 510620117187500000000000000
(.stop 127 t31291 t31212)
(.stop 127 t31292 t31212))))
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t29183 t31196)
(.stop 191 t29184 t31196))
(.left false 812500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31289 t31195)
(.stop 127 t31290 t31195))
(.stop 191 t29184 t31195))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29187 t31213)
(.stop 127 t29187 t31196))
(.right false 721875000000000000000000000
(.stop 127 t29187 t31212)
(.stop 127 t29187 t31195)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29188 t31213)
(.stop 127 t29189 t31213))
(.stop 255 t29226 t31196))
(.right false 721875000000000000000000000
(.stop 191 t29226 t31212)
(.stop 159 t29226 t31195)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t29190 t31213)
(.stop 191 t29195 t31213))
(.left false 937500000000000000000000000
(.stop 159 t29190 t31212)
(.stop 159 t29195 t31212)))
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t29190 t31196)
(.stop 159 t29195 t31196))
(.left false 937500000000000000000000000
(.stop 159 t29190 t31195)
(.stop 127 t29195 t31195)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t29201 t31249)
(.stop 127 t29201 t31250))
(.right false 515625000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29203 t31249)
(.stop 95 t29204 t31249))
(.left true 657963867187500000000000000
(.stop 127 t29203 t31250)
(.stop 95 t29204 t31250))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29237 t31209)
(.stop 95 t29238 t31209))
(.left true 657963867187500000000000000
(.stop 127 t29203 t31209)
(.stop 95 t29204 t31209)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29237 t31210)
(.stop 95 t29238 t31210))
(.left true 657963867187500000000000000
(.stop 127 t29203 t31210)
(.stop 95 t29204 t31210)))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 159 t29237 t31188)
(.stop 95 t29238 t31188))
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29203 t31206)
(.stop 127 t29203 t31205))
(.stop 127 t29204 t31188)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29237 t31208)
(.stop 127 t29237 t31207))
(.stop 95 t29238 t31186))
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29203 t31208)
(.stop 127 t29203 t31207))
(.stop 127 t29204 t31186)))))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29205 t31189)
(.stop 95 t29205 t31187))
(.right false 515625000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t31367 t31189)
(.stop 63 t31368 t31189))
(.left true 842143554687500000000000000
(.stop 95 t31367 t31187)
(.stop 63 t31368 t31187))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29205 t31188)
(.stop 95 t29206 t31188))
(.left false 812500000000000000000000000
(.stop 95 t29205 t31186)
(.stop 127 t29206 t31186)))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31407)
(.stop 95 t31370 t31407))
(.stop 127 t29207 t31406))
(.left false 906250000000000000000000000
(.stop 95 t31386 t31249)
(.stop 95 t31387 t31249)))
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31409)
(.stop 95 t31370 t31409))
(.stop 95 t29207 t31408))
(.right true 66796875000000000000000000
(.stop 95 t29208 t31409)
(.stop 95 t29208 t31408))))
(.right false 515625000000000000000000000
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.stop 95 t31373 t31407)
(.stop 95 t31374 t31407))
(.left true 617674560546875000000000000
(.right true 34511718750000000000000000
(.stop 127 t31388 t31411)
(.stop 95 t31388 t31410))
(.right true 34511718750000000000000000
(.stop 95 t31379 t31411)
(.stop 95 t31379 t31410))))
(.left false 968750000000000000000000000
(.stop 95 t31392 t31406)
(.stop 127 t31393 t31406)))
(.left false 968750000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t31383 t31407)
(.stop 95 t31383 t31406))
(.right true 66796875000000000000000000
(.left true 700555419921875000000000000
(.stop 95 t31384 t31407)
(.stop 95 t31385 t31407))
(.stop 95 t31389 t31406))))
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.stop 95 t31373 t31409)
(.stop 95 t31374 t31409))
(.left true 617674560546875000000000000
(.right true 34511718750000000000000000
(.stop 127 t31388 t31413)
(.stop 95 t31388 t31412))
(.right true 34511718750000000000000000
(.stop 95 t31379 t31413)
(.stop 95 t31379 t31412))))
(.left false 968750000000000000000000000
(.stop 95 t31392 t31408)
(.stop 95 t31393 t31408)))
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31383 t31409)
(.left true 700555419921875000000000000
(.stop 95 t31384 t31409)
(.stop 95 t31385 t31409)))
(.stop 127 t29210 t31408)))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right false 464062500000000000000000000
(.stop 127 t29207 t31402)
(.stop 127 t29207 t31403))
(.stop 127 t29208 t31209))
(.left true 657963867187500000000000000
(.left false 968750000000000000000000000
(.stop 191 t31392 t31209)
(.right false 464062500000000000000000000
(.stop 127 t31393 t31402)
(.stop 127 t31393 t31403)))
(.left false 968750000000000000000000000
(.stop 127 t31383 t31209)
(.stop 127 t31389 t31209))))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 159 t29207 t31210)
(.stop 127 t29208 t31210))
(.left true 657963867187500000000000000
(.right true 173671875000000000000000000
(.stop 95 t29209 t31405)
(.stop 95 t29209 t31404))
(.stop 127 t29210 t31210)))))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.left true 842143554687500000000000000
(.right true 124687500000000000000000000
(.stop 95 t29217 t31249)
(.stop 95 t29217 t31209))
(.stop 63 t29218 t31189))
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29217 t31250)
(.stop 63 t29218 t31250))
(.stop 127 t29211 t31210)))
(.right false 515625000000000000000000000
(.left true 842143554687500000000000000
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31390 t31249)
(.stop 95 t31391 t31249))
(.stop 95 t29213 t31209))
(.stop 95 t29214 t31189))
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.left false 968750000000000000000000000
(.stop 95 t31390 t31250)
(.stop 95 t31391 t31250))
(.stop 95 t29214 t31250))
(.left true 842143554687500000000000000
(.stop 95 t29213 t31210)
(.stop 63 t29214 t31210))))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 159 t29207 t31206)
(.stop 127 t29207 t31205))
(.right true 267187500000000000000000000
(.stop 127 t29208 t31206)
(.stop 95 t29208 t31205)))
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 159 t29209 t31206)
(.stop 127 t29209 t31205))
(.right true 267187500000000000000000000
(.stop 127 t29210 t31206)
(.stop 127 t29210 t31205))))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29207 t31208)
(.stop 127 t29207 t31207))
(.stop 159 t29208 t31186))
(.right true 267187500000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29209 t31208)
(.stop 127 t29210 t31208))
(.stop 159 t29216 t31207))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29217 t31188)
(.stop 63 t29218 t31188))
(.left true 842143554687500000000000000
(.stop 95 t29213 t31188)
(.stop 63 t29214 t31188)))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29217 t31186)
(.stop 63 t29218 t31186))
(.left true 842143554687500000000000000
(.stop 95 t29213 t31186)
(.stop 63 t29214 t31186)))))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29201 t31282)
(.left true 657963867187500000000000000
(.stop 95 t29237 t31283)
(.stop 63 t29238 t31283)))
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.stop 95 t29203 t31415)
(.stop 95 t29203 t31414))
(.stop 95 t29204 t31282))
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.stop 95 t29203 t31417)
(.stop 95 t29203 t31416))
(.stop 95 t29204 t31283))))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29237 t31253)
(.stop 95 t29238 t31253))
(.left true 657963867187500000000000000
(.stop 95 t29237 t31254)
(.stop 95 t29238 t31254)))
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29203 t31253)
(.stop 95 t29204 t31253))
(.left true 657963867187500000000000000
(.stop 95 t29203 t31254)
(.stop 95 t29204 t31254)))))
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29205 t31194)
(.stop 127 t29205 t31193))
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t31367 t31194)
(.stop 63 t31368 t31194))
(.right false 721875000000000000000000000
(.stop 95 t29206 t31253)
(.stop 95 t29206 t31254)))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29237 t31213)
(.stop 127 t29237 t31212))
(.stop 95 t29238 t31190))
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29203 t31213)
(.stop 127 t29203 t31212))
(.stop 127 t29204 t31190)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.right true 267187500000000000000000000
(.stop 127 t29237 t31196)
(.stop 127 t29237 t31195))
(.stop 95 t29238 t31191))
(.right true 267187500000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29203 t31196)
(.stop 95 t29204 t31196))
(.stop 191 t29202 t31195))))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29205 t31190)
(.stop 95 t29205 t31191))
(.right false 721875000000000000000000000
(.stop 127 t29206 t31190)
(.stop 127 t29206 t31191)))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31415)
(.stop 95 t31370 t31415))
(.stop 95 t29207 t31414))
(.right true 66796875000000000000000000
(.stop 95 t29208 t31415)
(.stop 95 t29208 t31414)))
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31417)
(.stop 95 t31370 t31417))
(.stop 95 t29207 t31416))
(.right true 66796875000000000000000000
(.stop 95 t29208 t31417)
(.stop 95 t29208 t31416))))
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.stop 95 t31373 t31415)
(.stop 95 t31374 t31415))
(.left true 617674560546875000000000000
(.right true 34511718750000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31423)
(.stop 95 t31376 t31423))
(.stop 95 t31388 t31422))
(.right true 34511718750000000000000000
(.stop 95 t31379 t31423)
(.stop 95 t31379 t31422))))
(.stop 127 t29209 t31414))
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31383 t31415)
(.left true 700555419921875000000000000
(.stop 95 t31384 t31415)
(.stop 95 t31385 t31415)))
(.stop 95 t29210 t31414)))
(.left true 657963867187500000000000000
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.stop 127 t31373 t31417)
(.stop 95 t31374 t31417))
(.left true 617674560546875000000000000
(.right true 34511718750000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31425)
(.stop 95 t31376 t31425))
(.stop 95 t31388 t31424))
(.right true 34511718750000000000000000
(.stop 95 t31379 t31425)
(.stop 95 t31379 t31424))))
(.stop 95 t29209 t31416))
(.right true 66796875000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31383 t31417)
(.left true 700555419921875000000000000
(.stop 127 t31384 t31417)
(.stop 95 t31385 t31417)))
(.stop 95 t29210 t31416)))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29207 t31253)
(.stop 95 t29208 t31253))
(.left true 657963867187500000000000000
(.stop 127 t29207 t31254)
(.stop 95 t29208 t31254)))
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29209 t31253)
(.stop 127 t29210 t31253))
(.left true 657963867187500000000000000
(.stop 127 t29209 t31254)
(.stop 127 t29210 t31254)))))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.right false 721875000000000000000000000
(.stop 95 t29217 t31282)
(.stop 95 t29217 t31283))
(.stop 63 t29218 t31194))
(.right false 721875000000000000000000000
(.stop 127 t29211 t31253)
(.stop 95 t29211 t31254)))
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31390 t31282)
(.stop 95 t31391 t31282))
(.left false 968750000000000000000000000
(.stop 95 t31390 t31283)
(.stop 127 t31391 t31283)))
(.stop 95 t29214 t31194))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29213 t31253)
(.stop 63 t29214 t31253))
(.stop 127 t29212 t31254)))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29207 t31213)
(.stop 95 t29208 t31213))
(.stop 159 t29215 t31212))
(.right true 267187500000000000000000000
(.stop 319 t29216 t31213)
(.stop 127 t29216 t31212)))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t29215 t31196)
(.stop 159 t29215 t31195))
(.right true 267187500000000000000000000
(.stop 159 t29216 t31196)
(.stop 127 t29216 t31195))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29217 t31190)
(.stop 63 t29218 t31190))
(.left true 842143554687500000000000000
(.stop 95 t29217 t31191)
(.stop 63 t29218 t31191)))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29213 t31190)
(.stop 63 t29214 t31190))
(.left true 842143554687500000000000000
(.stop 95 t29213 t31191)
(.stop 63 t29214 t31191))))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29221 t31244)
(.right true 213750000000000000000000000
(.stop 63 t29222 t31248)
(.stop 63 t29222 t31426)))
(.stop 47 t29220 t31244))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t29221 t31192)
(.stop 63 t29222 t31192))
(.stop 95 t29219 t31284))
(.stop 47 t29220 t31247)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29223 t31248)
(.stop 63 t29223 t31426))
(.right true 213750000000000000000000000
(.left true 1063159179687500000000000000
(.stop 95 t31396 t31248)
(.stop 47 t31397 t31248))
(.right false 515625000000000000000000000
(.stop 63 t29224 t31188)
(.stop 63 t29224 t31186))))
(.left false 937500000000000000000000000
(.stop 47 t29239 t31244)
(.stop 47 t29240 t31244)))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t31427 t31192)
(.stop 47 t31428 t31192))
(.left true 1063159179687500000000000000
(.stop 127 t31396 t31192)
(.stop 63 t31397 t31192)))
(.left false 937500000000000000000000000
(.stop 63 t29223 t31284)
(.stop 95 t29224 t31284)))
(.left false 937500000000000000000000000
(.stop 47 t29239 t31247)
(.stop 63 t29240 t31247)))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t29241 t31240)
(.stop 31 t29242 t31240))
(.left false 625000000000000000000000000
(.stop 31 t29241 t31263)
(.right false 618750000000000000000000000
(.stop 31 t29242 t31244)
(.stop 31 t29242 t31247))))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29243 t31240)
(.stop 23 t29244 t31240))
(.left false 625000000000000000000000000
(.stop 23 t29243 t31263)
(.stop 23 t29244 t31263))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29245 t31264)
(.stop 23 t29246 t31264))
(.left false 625000000000000000000000000
(.stop 15 t29247 t31264)
(.stop 15 t29248 t31264))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t31429 t31240)
(.stop 23 t31430 t31240))
(.right false 618750000000000000000000000
(.stop 47 t29249 t31244)
(.stop 47 t29249 t31247)))
(.right false 412500000000000000000000000
(.stop 23 t29250 t31240)
(.stop 23 t29250 t31263)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29251 t31240)
(.stop 23 t29252 t31240))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29251 t31244)
(.stop 23 t29252 t31244))
(.left true 1776855468750000000000000000
(.stop 31 t29251 t31247)
(.stop 23 t29252 t31247))))
(.right false 412500000000000000000000000
(.stop 31 t29253 t31240)
(.left true 2513574218750000000000000000
(.stop 23 t29254 t31263)
(.stop 23 t29255 t31263)))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t29256 t31240)
(.stop 15 t29256 t31263))
(.right false 412500000000000000000000000
(.stop 15 t29257 t31240)
(.stop 15 t29257 t31263)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29258 t31240)
(.stop 23 t29258 t31263))
(.left true 4429042968750000000000000000
(.stop 15 t29259 t31264)
(.stop 15 t29260 t31264))))))))

theorem tree01_ok : Route.test 92 359 61686766290721 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t29048 t31214)
(.left true 358671875000000000000000000
(.stop 63 t29049 t31214)
(.stop 63 t29050 t31214)))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29048 t31215)
(.left true 358671875000000000000000000
(.stop 63 t29051 t31216)
(.stop 63 t29052 t31216)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29049 t31215)
(.stop 95 t29049 t31216))
(.right false 309375000000000000000000000
(.stop 63 t29050 t31215)
(.left true 450761718750000000000000000
(.stop 63 t29053 t31216)
(.stop 47 t29054 t31216))))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t29055 t31214)
(.stop 47 t29056 t31214))
(.left false 125000000000000000000000000
(.stop 47 t29055 t31431)
(.stop 63 t29056 t31431)))
(.left false 125000000000000000000000000
(.stop 31 t29094 t31432)
(.stop 31 t29095 t31432))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29058 t31214)
(.right false 103125000000000000000000000
(.stop 63 t29261 t31217)
(.stop 63 t29261 t31218)))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29063 t31217)
(.stop 95 t29063 t31218))
(.right false 103125000000000000000000000
(.stop 95 t29064 t31217)
(.left true 450761718750000000000000000
(.stop 63 t29065 t31218)
(.stop 63 t29066 t31218)))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29058 t31215)
(.left true 450761718750000000000000000
(.stop 63 t29059 t31215)
(.stop 63 t29060 t31215)))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t29096 t31216)
(.stop 95 t29097 t31216))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t29061 t31216)
(.stop 95 t29062 t31216))
(.stop 95 t29060 t31216))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29063 t31219)
(.stop 95 t29063 t31220))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29067 t31215)
(.stop 95 t29068 t31215))
(.left false 437500000000000000000000000
(.stop 63 t29071 t31215)
(.stop 63 t29072 t31215))))
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.stop 191 t29069 t31216)
(.right false 360937500000000000000000000
(.stop 95 t29070 t31221)
(.stop 127 t29070 t31222)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29067 t31216)
(.stop 95 t29068 t31216))
(.left false 437500000000000000000000000
(.stop 63 t29071 t31216)
(.stop 95 t29072 t31216)))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t29073 t31214)
(.left true 745449218750000000000000000
(.stop 63 t29074 t31431)
(.stop 47 t29075 t31431)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t29076 t31214)
(.stop 47 t29077 t31214))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29076 t31215)
(.stop 95 t29076 t31216))
(.stop 47 t29077 t31431))))
(.left false 375000000000000000000000000
(.stop 47 t29078 t31432)
(.left true 1187480468750000000000000000
(.stop 47 t29117 t31432)
(.stop 31 t29118 t31432))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29051 t31223)
(.left false 62500000000000000000000000
(.stop 95 t29262 t31224)
(.stop 95 t29263 t31224)))
(.right false 515625000000000000000000000
(.stop 63 t29052 t31223)
(.left true 450761718750000000000000000
(.stop 63 t29080 t31224)
(.stop 63 t29081 t31224))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29082 t31223)
(.stop 95 t29083 t31223))
(.left false 187500000000000000000000000
(.stop 127 t29082 t31224)
(.right false 567187500000000000000000000
(.stop 95 t29083 t31225)
(.stop 127 t29083 t31226))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29053 t31223)
(.stop 63 t29054 t31223))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 63 t29086 t31224)
(.stop 95 t29087 t31224))
(.stop 95 t29054 t31224)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t29262 t31229)
(.right false 670312500000000000000000000
(.stop 95 t29263 t31230)
(.stop 95 t29263 t31231)))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29262 t31233)
(.stop 95 t29262 t31234))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t29268 t31233)
(.stop 95 t29269 t31233))
(.left true 303417968750000000000000000
(.stop 95 t29268 t31234)
(.stop 95 t29269 t31234)))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29080 t31229)
(.stop 63 t29081 t31229))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 95 t29284 t31232)
(.stop 95 t29285 t31232))
(.stop 63 t29081 t31232))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29082 t31230)
(.left false 156250000000000000000000000
(.stop 95 t29264 t31231)
(.stop 95 t29265 t31231)))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t29266 t31230)
(.stop 127 t29267 t31230))
(.left false 218750000000000000000000000
(.stop 127 t29266 t31231)
(.stop 127 t29267 t31231))))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t29264 t31233)
(.stop 127 t29265 t31233))
(.left false 156250000000000000000000000
(.stop 159 t29264 t31234)
(.left true 303417968750000000000000000
(.stop 95 t29286 t31234)
(.stop 95 t29287 t31234))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.stop 159 t29266 t31233)
(.stop 319 t29267 t31233))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29292 t31234)
(.stop 127 t29293 t31234))
(.left true 303417968750000000000000000
(.stop 127 t29294 t31234)
(.stop 127 t29295 t31234))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29086 t31229)
(.right false 670312500000000000000000000
(.stop 95 t29087 t31230)
(.stop 95 t29087 t31231)))
(.left false 187500000000000000000000000
(.stop 63 t29084 t31229)
(.stop 63 t29085 t31229)))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29086 t31233)
(.stop 95 t29086 t31234))
(.right false 773437500000000000000000000
(.stop 127 t29087 t31233)
(.left true 400112304687500000000000000
(.stop 95 t29312 t31234)
(.stop 95 t29313 t31234))))
(.left false 187500000000000000000000000
(.stop 63 t29084 t31232)
(.stop 95 t29085 t31232)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29088 t31433)
(.stop 47 t29089 t31433))
(.left true 745449218750000000000000000
(.stop 63 t29090 t31433)
(.stop 47 t29091 t31433)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t29088 t31434)
(.stop 47 t29089 t31434))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29090 t31229)
(.stop 63 t29090 t31232))
(.stop 47 t29091 t31434))))
(.right false 618750000000000000000000000
(.stop 47 t29057 t31433)
(.left false 125000000000000000000000000
(.stop 47 t29094 t31434)
(.stop 47 t29095 t31434)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t29096 t31223)
(.right false 464062500000000000000000000
(.stop 95 t29097 t31227)
(.stop 127 t29097 t31228)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29096 t31225)
(.stop 127 t29096 t31226))
(.right false 567187500000000000000000000
(.stop 127 t29097 t31225)
(.stop 191 t29097 t31226))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29061 t31223)
(.stop 63 t29098 t31223))
(.left true 450761718750000000000000000
(.stop 95 t29062 t31223)
(.stop 63 t29099 t31223)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29061 t31224)
(.stop 63 t29098 t31224))
(.left true 450761718750000000000000000
(.stop 127 t29062 t31224)
(.stop 95 t29099 t31224)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29069 t31227)
(.stop 127 t29069 t31228))
(.right false 464062500000000000000000000
(.stop 127 t29070 t31227)
(.stop 127 t29070 t31228)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t29069 t31225)
(.stop 159 t29069 t31226))
(.right false 567187500000000000000000000
(.stop 159 t29070 t31225)
(.stop 159 t29070 t31226))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 127 t29067 t31223)
(.stop 127 t29068 t31223))
(.left false 437500000000000000000000000
(.stop 95 t29071 t31223)
(.stop 127 t29072 t31223)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 159 t29067 t31224)
(.right false 567187500000000000000000000
(.stop 127 t29068 t31225)
(.stop 127 t29068 t31226)))
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29107 t31224)
(.stop 95 t29108 t31224))
(.left true 510620117187500000000000000
(.stop 127 t29109 t31224)
(.stop 95 t29110 t31224)))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t31435 t31230)
(.stop 127 t31436 t31230))
(.left false 281250000000000000000000000
(.stop 159 t31435 t31231)
(.stop 159 t31436 t31231)))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29322 t31230)
(.stop 159 t29323 t31230))
(.left true 303417968750000000000000000
(.stop 159 t29322 t31231)
(.stop 191 t29323 t31231))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.stop 191 t31435 t31233)
(.stop 159 t31436 t31233))
(.left false 281250000000000000000000000
(.stop 255 t31435 t31234)
(.stop 159 t31436 t31234)))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29322 t31233)
(.stop 255 t29323 t31233))
(.left true 303417968750000000000000000
(.stop 159 t29322 t31234)
(.left false 343750000000000000000000000
(.stop 127 t29324 t31234)
(.stop 127 t29325 t31234))))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29061 t31230)
(.stop 127 t29061 t31231))
(.stop 95 t29098 t31229))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 95 t29340 t31233)
(.stop 127 t29340 t31234))
(.stop 127 t29341 t31232))
(.left true 510620117187500000000000000
(.stop 95 t31255 t31232)
(.stop 63 t31256 t31232))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29101 t31229)
(.stop 95 t29102 t31229))
(.left true 510620117187500000000000000
(.stop 95 t29103 t31229)
(.stop 95 t29104 t31229)))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 127 t29101 t31233)
(.stop 127 t29101 t31234))
(.stop 159 t29102 t31232))
(.left true 510620117187500000000000000
(.stop 159 t29103 t31232)
(.stop 95 t29104 t31232))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 191 t29069 t31230)
(.stop 191 t29069 t31231))
(.right false 670312500000000000000000000
(.stop 159 t29070 t31230)
(.stop 159 t29070 t31231)))
(.left false 437500000000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t29328 t31232)
(.right false 773437500000000000000000000
(.stop 159 t29329 t31233)
(.stop 191 t29329 t31234)))
(.left true 303417968750000000000000000
(.stop 159 t29326 t31232)
(.stop 255 t29327 t31232))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t29348 t31229)
(.stop 127 t29349 t31229))
(.left true 400112304687500000000000000
(.stop 159 t29105 t31229)
(.stop 159 t29106 t31229)))
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 255 t29348 t31232)
(.right false 773437500000000000000000000
(.stop 127 t29349 t31233)
(.stop 127 t29349 t31234)))
(.left true 400112304687500000000000000
(.stop 191 t29105 t31232)
(.right false 773437500000000000000000000
(.stop 127 t29106 t31233)
(.stop 159 t29106 t31234)))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29107 t31229)
(.stop 95 t29108 t31229))
(.left true 510620117187500000000000000
(.stop 159 t29109 t31229)
(.stop 95 t29110 t31229)))
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.stop 95 t29107 t31233)
(.stop 127 t29107 t31234))
(.stop 127 t29108 t31232))
(.left true 510620117187500000000000000
(.right false 773437500000000000000000000
(.stop 127 t29109 t31233)
(.stop 127 t29109 t31234))
(.stop 159 t29110 t31232))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29074 t31223)
(.stop 63 t29074 t31224))
(.stop 47 t29075 t31433))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29113 t31223)
(.stop 63 t29114 t31223))
(.left false 437500000000000000000000000
(.stop 63 t29113 t31224)
(.stop 95 t29114 t31224)))
(.stop 63 t29077 t31433)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t29111 t31229)
(.stop 63 t29112 t31229))
(.left false 312500000000000000000000000
(.stop 63 t29111 t31232)
(.stop 63 t29112 t31232)))
(.stop 63 t29075 t31434))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29113 t31229)
(.stop 95 t29114 t31229))
(.left false 437500000000000000000000000
(.stop 95 t29113 t31232)
(.left true 657963867187500000000000000
(.stop 95 t31261 t31232)
(.stop 63 t31262 t31232))))
(.right false 721875000000000000000000000
(.stop 63 t29077 t31229)
(.stop 63 t29077 t31232)))))
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t29078 t31433)
(.stop 47 t29079 t31433))
(.left false 375000000000000000000000000
(.stop 47 t29078 t31434)
(.left true 1187480468750000000000000000
(.stop 47 t29117 t31434)
(.stop 31 t29118 t31434))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t29119 t31432)
(.stop 23 t29120 t31432))
(.left true 2126796875000000000000000000
(.stop 31 t29119 t31437)
(.stop 23 t29120 t31437)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t29121 t31432)
(.stop 23 t29124 t31432))
(.left true 2126796875000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t29122 t31437)
(.stop 31 t29123 t31437))
(.stop 23 t29124 t31437))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t29125 t31438)
(.stop 23 t29126 t31438))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29127 t31432)
(.stop 15 t29127 t31437))
(.stop 23 t29128 t31438)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29129 t31217)
(.right false 154687500000000000000000000
(.stop 95 t29129 t31235)
(.stop 95 t29129 t31236)))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29130 t31217)
(.stop 95 t29131 t31217))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29139 t31218)
(.stop 95 t29140 t31218))
(.left false 562500000000000000000000000
(.stop 63 t29141 t31218)
(.stop 95 t29142 t31218)))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29132 t31217)
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29135 t31217)
(.stop 95 t29136 t31217))
(.left false 687500000000000000000000000
(.stop 63 t29137 t31217)
(.stop 95 t29138 t31217))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29132 t31235)
(.stop 127 t29132 t31236))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29135 t31218)
(.right false 154687500000000000000000000
(.stop 95 t29136 t31235)
(.stop 95 t29136 t31236)))
(.left false 687500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29137 t31235)
(.stop 95 t29137 t31236))
(.right false 154687500000000000000000000
(.stop 95 t29138 t31235)
(.stop 95 t29138 t31236)))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 127 t29129 t31219)
(.left false 562500000000000000000000000
(.stop 95 t29143 t31220)
(.stop 95 t29144 t31220)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29130 t31219)
(.left false 562500000000000000000000000
(.stop 95 t29139 t31220)
(.stop 95 t29140 t31220)))
(.left false 562500000000000000000000000
(.stop 95 t29141 t31215)
(.right false 257812500000000000000000000
(.stop 95 t29142 t31219)
(.stop 95 t29142 t31220)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29143 t31221)
(.stop 127 t29144 t31221))
(.left false 562500000000000000000000000
(.stop 127 t29143 t31222)
(.stop 159 t29144 t31222)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29139 t31216)
(.right false 360937500000000000000000000
(.stop 95 t29140 t31221)
(.stop 95 t29140 t31222)))
(.left false 562500000000000000000000000
(.stop 127 t29141 t31216)
(.right false 360937500000000000000000000
(.stop 95 t29142 t31221)
(.stop 95 t29142 t31222))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29161 t31219)
(.stop 95 t29162 t31219))
(.left false 687500000000000000000000000
(.stop 127 t29161 t31220)
(.stop 127 t29162 t31220)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t31219)
(.stop 95 t29136 t31219))
(.left false 687500000000000000000000000
(.stop 95 t29135 t31220)
(.stop 127 t29136 t31220)))
(.left false 687500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29137 t31219)
(.stop 95 t29137 t31220))
(.right false 257812500000000000000000000
(.stop 127 t29138 t31219)
(.stop 159 t29138 t31220)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29161 t31221)
(.stop 159 t29162 t31221))
(.left false 687500000000000000000000000
(.stop 191 t29161 t31222)
(.stop 255 t29162 t31222)))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29135 t31221)
(.stop 127 t29136 t31221))
(.left false 687500000000000000000000000
(.stop 127 t29135 t31222)
(.stop 127 t29136 t31222)))
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t29137 t31221)
(.stop 127 t29137 t31222))
(.right false 360937500000000000000000000
(.stop 159 t29138 t31221)
(.stop 127 t29138 t31222))))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29145 t31217)
(.stop 95 t29145 t31218))
(.stop 47 t29146 t31214))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29147 t31215)
(.stop 63 t29148 t31215))
(.left false 562500000000000000000000000
(.stop 63 t29147 t31216)
(.stop 95 t29148 t31216)))
(.right false 309375000000000000000000000
(.stop 47 t29146 t31215)
(.stop 63 t29146 t31216))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29150 t31217)
(.stop 95 t29151 t31217))
(.left false 687500000000000000000000000
(.stop 63 t29150 t31218)
(.left true 657963867187500000000000000
(.stop 95 t29176 t31218)
(.stop 63 t29177 t31218))))
(.left false 687500000000000000000000000
(.stop 47 t29168 t31214)
(.stop 63 t29169 t31214)))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29150 t31215)
(.left true 657963867187500000000000000
(.stop 95 t29176 t31215)
(.stop 63 t29177 t31215)))
(.left false 687500000000000000000000000
(.stop 127 t29150 t31216)
(.left true 657963867187500000000000000
(.stop 95 t29176 t31216)
(.stop 95 t29177 t31216))))
(.right false 309375000000000000000000000
(.stop 95 t29152 t31215)
(.stop 127 t29152 t31216)))))
(.left false 625000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29153 t31432)
(.stop 31 t29154 t31432))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29155 t31214)
(.stop 31 t29156 t31214))
(.left true 1187480468750000000000000000
(.stop 47 t29155 t31431)
(.stop 31 t29156 t31431))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29143 t31227)
(.stop 159 t29143 t31228))
(.right false 464062500000000000000000000
(.stop 159 t29144 t31227)
(.stop 159 t29144 t31228)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 191 t29139 t31223)
(.right false 464062500000000000000000000
(.stop 127 t29140 t31227)
(.stop 127 t29140 t31228)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29157 t31223)
(.stop 95 t29158 t31223))
(.left true 510620117187500000000000000
(.stop 127 t29159 t31223)
(.stop 95 t29160 t31223)))))
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t29143 t31225)
(.stop 159 t29143 t31226))
(.right false 567187500000000000000000000
(.stop 159 t29144 t31225)
(.stop 159 t29144 t31226)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29139 t31225)
(.stop 159 t29139 t31226))
(.right false 567187500000000000000000000
(.stop 127 t29140 t31225)
(.stop 159 t29140 t31226)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29157 t31224)
(.stop 95 t29158 t31224))
(.left true 510620117187500000000000000
(.stop 127 t29159 t31224)
(.stop 127 t29160 t31224))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t29161 t31227)
(.stop 191 t29162 t31227))
(.left false 687500000000000000000000000
(.stop 159 t29161 t31228)
(.stop 191 t29162 t31228)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29135 t31227)
(.stop 127 t29135 t31228))
(.right false 464062500000000000000000000
(.stop 127 t29136 t31227)
(.stop 127 t29136 t31228)))
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31276 t31223)
(.stop 127 t31277 t31223))
(.right false 464062500000000000000000000
(.stop 127 t29138 t31227)
(.stop 127 t29138 t31228)))))
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t29161 t31225)
(.stop 159 t29161 t31226))
(.right false 567187500000000000000000000
(.stop 159 t29162 t31225)
(.stop 127 t29162 t31226)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29135 t31225)
(.stop 159 t29135 t31226))
(.stop 255 t29136 t31224))
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t31276 t31224)
(.stop 127 t31277 t31224))
(.left true 510620117187500000000000000
(.stop 159 t31270 t31224)
(.stop 127 t31271 t31224)))))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t29143 t31230)
(.stop 159 t29143 t31231))
(.stop 191 t29144 t31229))
(.left false 562500000000000000000000000
(.stop 255 t29143 t31232)
(.stop 191 t29144 t31232)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t29164 t31229)
(.stop 191 t29165 t31229))
(.left true 400112304687500000000000000
(.stop 159 t31278 t31229)
(.stop 159 t31279 t31229)))
(.left false 562500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t29164 t31232)
(.stop 255 t29165 t31232))
(.left true 400112304687500000000000000
(.stop 159 t31278 t31232)
(.stop 191 t31279 t31232))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t29157 t31229)
(.stop 127 t29158 t31229))
(.left true 510620117187500000000000000
(.stop 159 t29159 t31229)
(.stop 159 t29160 t31229)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 255 t29157 t31232)
(.stop 191 t29158 t31232))
(.left true 510620117187500000000000000
(.stop 255 t29159 t31232)
(.stop 191 t29160 t31232))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t29161 t31229)
(.stop 159 t29162 t31229))
(.left false 687500000000000000000000000
(.stop 159 t29161 t31232)
(.stop 159 t29162 t31232)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t31280 t31229)
(.stop 159 t31281 t31229))
(.stop 191 t29136 t31229))
(.left false 687500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t31280 t31232)
(.stop 159 t31281 t31232))
(.stop 159 t29136 t31232)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t31276 t31229)
(.stop 127 t31277 t31229))
(.left true 510620117187500000000000000
(.stop 159 t31270 t31229)
(.stop 127 t31271 t31229)))
(.left false 687500000000000000000000000
(.left true 510620117187500000000000000
(.stop 191 t31276 t31232)
(.stop 159 t31277 t31232))
(.left true 510620117187500000000000000
(.stop 159 t31270 t31232)
(.stop 159 t31271 t31232))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29147 t31223)
(.stop 95 t29148 t31223))
(.left false 562500000000000000000000000
(.stop 95 t29147 t31224)
(.stop 191 t29148 t31224)))
(.right false 515625000000000000000000000
(.stop 63 t29146 t31223)
(.stop 63 t29146 t31224)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29150 t31223)
(.left true 657963867187500000000000000
(.stop 127 t29176 t31223)
(.stop 95 t29177 t31223)))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29174 t31224)
(.stop 95 t29175 t31224))
(.left true 657963867187500000000000000
(.stop 127 t29176 t31224)
(.stop 95 t29177 t31224))))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29168 t31223)
(.stop 63 t29169 t31223))
(.left false 687500000000000000000000000
(.stop 63 t29168 t31224)
(.stop 63 t29169 t31224)))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29170 t31229)
(.stop 63 t29171 t31229))
(.left true 657963867187500000000000000
(.stop 95 t29172 t31229)
(.stop 63 t29173 t31229)))
(.left false 562500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29170 t31232)
(.stop 63 t29171 t31232))
(.left true 657963867187500000000000000
(.stop 127 t29172 t31232)
(.stop 95 t29173 t31232))))
(.right false 721875000000000000000000000
(.stop 95 t29146 t31229)
(.stop 127 t29146 t31232)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29174 t31229)
(.stop 95 t29175 t31229))
(.left true 657963867187500000000000000
(.stop 127 t29176 t31229)
(.stop 95 t29177 t31229)))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29174 t31232)
(.stop 95 t29175 t31232))
(.left true 657963867187500000000000000
(.stop 127 t29176 t31232)
(.stop 95 t29177 t31232))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29168 t31229)
(.stop 95 t29169 t31229))
(.left false 687500000000000000000000000
(.stop 63 t29168 t31232)
(.stop 95 t29169 t31232))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29153 t31433)
(.stop 31 t29154 t31433))
(.left true 1187480468750000000000000000
(.stop 47 t29153 t31434)
(.stop 31 t29154 t31434)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29155 t31433)
(.stop 31 t29156 t31433))
(.left true 1187480468750000000000000000
(.stop 63 t29155 t31434)
(.stop 31 t29156 t31434)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29359 t31217)
(.stop 95 t29360 t31217))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t29181 t31237)
(.stop 95 t29181 t31238))
(.right false 51562500000000000000000000
(.stop 95 t29182 t31237)
(.stop 95 t29182 t31238)))
(.left false 812500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t29183 t31237)
(.stop 95 t29183 t31238))
(.right false 51562500000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31291 t31237)
(.stop 95 t31292 t31237))
(.left true 510620117187500000000000000
(.stop 95 t31291 t31238)
(.stop 127 t31292 t31238))))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.stop 127 t29178 t31235)
(.left false 812500000000000000000000000
(.stop 95 t29359 t31236)
(.stop 95 t29360 t31236)))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t31235)
(.left true 400112304687500000000000000
(.stop 95 t31340 t31235)
(.stop 95 t31341 t31235)))
(.left false 812500000000000000000000000
(.stop 127 t29181 t31236)
(.left true 400112304687500000000000000
(.stop 95 t31340 t31236)
(.stop 127 t31341 t31236))))
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31289 t31235)
(.stop 95 t31290 t31235))
(.left true 510620117187500000000000000
(.stop 95 t31289 t31236)
(.stop 95 t31290 t31236)))
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.left false 843750000000000000000000000
(.stop 95 t31439 t31235)
(.stop 95 t31440 t31235))
(.left false 843750000000000000000000000
(.stop 95 t31441 t31235)
(.stop 95 t31442 t31235)))
(.left true 510620117187500000000000000
(.left false 843750000000000000000000000
(.stop 95 t31439 t31236)
(.stop 127 t31440 t31236))
(.left false 843750000000000000000000000
(.stop 95 t31441 t31236)
(.stop 95 t31442 t31236))))))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29361 t31217)
(.stop 95 t29362 t31217))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29375 t31237)
(.stop 95 t29376 t31237))
(.left true 400112304687500000000000000
(.stop 95 t29375 t31238)
(.stop 95 t29376 t31238)))
(.right false 51562500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29373 t31237)
(.stop 95 t29374 t31237))
(.left true 400112304687500000000000000
(.stop 95 t29373 t31238)
(.left false 968750000000000000000000000
(.stop 95 t31296 t31238)
(.stop 95 t31297 t31238)))))
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.left true 510620117187500000000000000
(.left false 906250000000000000000000000
(.stop 95 t31298 t31237)
(.stop 95 t31299 t31237))
(.left false 906250000000000000000000000
(.stop 95 t31302 t31237)
(.left true 544002685546875000000000000
(.stop 95 t31304 t31237)
(.stop 95 t31305 t31237))))
(.left true 510620117187500000000000000
(.left false 906250000000000000000000000
(.stop 95 t31298 t31238)
(.right false 77343750000000000000000000
(.stop 95 t31299 t31443)
(.stop 95 t31299 t31444)))
(.left false 906250000000000000000000000
(.stop 95 t31302 t31238)
(.left true 544002685546875000000000000
(.right false 77343750000000000000000000
(.stop 95 t31304 t31443)
(.stop 95 t31304 t31444))
(.right false 77343750000000000000000000
(.stop 95 t31305 t31443)
(.stop 95 t31305 t31444))))))
(.right false 51562500000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31306 t31445)
(.stop 95 t31306 t31446))
(.right true 298750000000000000000000000
(.right false 25781250000000000000000000
(.stop 95 t31311 t31447)
(.stop 95 t31311 t31448))
(.stop 95 t31311 t31446)))
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.right true 298750000000000000000000000
(.stop 95 t31312 t31445)
(.stop 95 t31312 t31446))
(.right true 298750000000000000000000000
(.stop 95 t31313 t31445)
(.stop 95 t31313 t31446)))
(.left true 544002685546875000000000000
(.right true 298750000000000000000000000
(.right false 25781250000000000000000000
(.stop 95 t31314 t31447)
(.stop 127 t31314 t31448))
(.stop 95 t31314 t31446))
(.right true 298750000000000000000000000
(.right false 25781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31447)
(.stop 95 t31320 t31447))
(.left false 984375000000000000000000000
(.stop 95 t31319 t31448)
(.stop 95 t31320 t31448)))
(.stop 95 t31326 t31446)))))
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31306 t31449)
(.stop 95 t31306 t31450))
(.right true 298750000000000000000000000
(.stop 95 t31306 t31451)
(.stop 95 t31306 t31452)))
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t31311 t31449)
(.stop 95 t31311 t31450))
(.right true 298750000000000000000000000
(.left true 479539794921875000000000000
(.stop 95 t31307 t31451)
(.stop 95 t31308 t31451))
(.stop 95 t31311 t31452))))
(.left false 968750000000000000000000000
(.left true 544002685546875000000000000
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31312 t31449)
(.stop 95 t31312 t31450))
(.right true 298750000000000000000000000
(.stop 95 t31312 t31451)
(.stop 95 t31312 t31452)))
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31313 t31449)
(.stop 95 t31313 t31450))
(.right true 298750000000000000000000000
(.stop 95 t31313 t31451)
(.stop 95 t31313 t31452))))
(.left true 544002685546875000000000000
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31316 t31449)
(.stop 95 t31318 t31449))
(.stop 95 t31314 t31450))
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31316 t31451)
(.stop 95 t31318 t31451))
(.stop 95 t31314 t31452)))
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31449)
(.stop 127 t31320 t31449))
(.stop 95 t31326 t31450))
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31451)
(.stop 127 t31320 t31451))
(.stop 95 t31326 t31452))))))))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29361 t31235)
(.stop 95 t29362 t31235))
(.left false 937500000000000000000000000
(.stop 95 t29361 t31236)
(.stop 127 t29362 t31236)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29375 t31235)
(.left false 906250000000000000000000000
(.stop 95 t31453 t31235)
(.stop 95 t31454 t31235)))
(.left true 400112304687500000000000000
(.stop 95 t29375 t31236)
(.left false 906250000000000000000000000
(.stop 95 t31453 t31236)
(.stop 127 t31454 t31236))))
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29373 t31235)
(.left false 968750000000000000000000000
(.stop 95 t31296 t31235)
(.stop 127 t31297 t31235)))
(.left true 400112304687500000000000000
(.stop 95 t29373 t31236)
(.left false 968750000000000000000000000
(.stop 127 t31296 t31236)
(.stop 127 t31297 t31236)))))
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.left false 906250000000000000000000000
(.stop 127 t31298 t31235)
(.right false 128906250000000000000000000
(.stop 127 t31299 t31455)
(.stop 127 t31299 t31456)))
(.left false 906250000000000000000000000
(.right false 128906250000000000000000000
(.stop 95 t31302 t31455)
(.stop 95 t31302 t31456))
(.right false 128906250000000000000000000
(.stop 127 t31303 t31455)
(.stop 159 t31303 t31456))))
(.left true 510620117187500000000000000
(.left false 906250000000000000000000000
(.right false 180468750000000000000000000
(.stop 95 t31298 t31457)
(.stop 95 t31298 t31458))
(.right false 180468750000000000000000000
(.stop 127 t31299 t31457)
(.stop 127 t31299 t31458)))
(.left false 906250000000000000000000000
(.right false 180468750000000000000000000
(.stop 95 t31302 t31457)
(.stop 95 t31302 t31458))
(.right false 180468750000000000000000000
(.stop 127 t31303 t31457)
(.stop 127 t31303 t31458)))))
(.right false 154687500000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31306 t31459)
(.stop 95 t31306 t31460))
(.right true 298750000000000000000000000
(.stop 95 t31306 t31461)
(.stop 95 t31306 t31462)))
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.left true 479539794921875000000000000
(.stop 95 t31307 t31459)
(.stop 95 t31308 t31459))
(.stop 95 t31311 t31460))
(.right true 298750000000000000000000000
(.stop 127 t31311 t31461)
(.stop 95 t31311 t31462))))
(.left false 968750000000000000000000000
(.right false 128906250000000000000000000
(.left true 544002685546875000000000000
(.right true 298750000000000000000000000
(.stop 95 t31312 t31459)
(.stop 95 t31312 t31460))
(.right true 298750000000000000000000000
(.stop 95 t31313 t31459)
(.stop 95 t31313 t31460)))
(.left true 544002685546875000000000000
(.right true 298750000000000000000000000
(.stop 95 t31312 t31461)
(.stop 95 t31312 t31462))
(.right true 298750000000000000000000000
(.stop 95 t31313 t31461)
(.stop 95 t31313 t31462))))
(.right false 128906250000000000000000000
(.left true 544002685546875000000000000
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31316 t31459)
(.stop 127 t31318 t31459))
(.stop 95 t31314 t31460))
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31319 t31459)
(.stop 127 t31320 t31459))
(.stop 95 t31326 t31460)))
(.left true 544002685546875000000000000
(.right true 298750000000000000000000000
(.stop 127 t31314 t31461)
(.stop 95 t31314 t31462))
(.right true 298750000000000000000000000
(.stop 127 t31326 t31461)
(.stop 95 t31326 t31462))))))
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t31306 t31463)
(.stop 95 t31306 t31464))
(.stop 127 t31306 t31458))
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t31311 t31463)
(.stop 95 t31311 t31464))
(.stop 191 t31311 t31458)))
(.left false 968750000000000000000000000
(.right false 180468750000000000000000000
(.left true 544002685546875000000000000
(.stop 127 t31312 t31457)
(.stop 127 t31313 t31457))
(.stop 159 t31333 t31458))
(.right false 180468750000000000000000000
(.left true 544002685546875000000000000
(.right true 298750000000000000000000000
(.stop 127 t31314 t31463)
(.stop 95 t31314 t31464))
(.right true 298750000000000000000000000
(.stop 127 t31326 t31463)
(.stop 95 t31326 t31464)))
(.left true 544002685546875000000000000
(.stop 127 t31314 t31458)
(.stop 127 t31326 t31458)))))))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29359 t31219)
(.stop 127 t29360 t31219))
(.left false 812500000000000000000000000
(.stop 159 t29359 t31220)
(.stop 159 t29360 t31220)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t31219)
(.left true 400112304687500000000000000
(.stop 95 t31340 t31219)
(.stop 127 t31341 t31219)))
(.left false 812500000000000000000000000
(.stop 159 t29181 t31220)
(.left true 400112304687500000000000000
(.stop 127 t31340 t31220)
(.stop 127 t31341 t31220))))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t31289 t31219)
(.stop 95 t31290 t31219))
(.left true 510620117187500000000000000
(.stop 127 t31289 t31220)
(.stop 127 t31290 t31220)))
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.left false 843750000000000000000000000
(.stop 95 t31439 t31219)
(.stop 127 t31440 t31219))
(.left false 843750000000000000000000000
(.stop 95 t31441 t31219)
(.stop 127 t31442 t31219)))
(.left true 510620117187500000000000000
(.stop 127 t31291 t31220)
(.stop 127 t31292 t31220))))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t29359 t31221)
(.right true 298750000000000000000000000
(.stop 127 t29360 t31465)
(.stop 159 t29360 t31466)))
(.left false 812500000000000000000000000
(.stop 255 t29359 t31222)
(.right true 298750000000000000000000000
(.stop 127 t29360 t31467)
(.stop 191 t29360 t31468))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t31221)
(.stop 159 t29182 t31221))
(.left false 812500000000000000000000000
(.stop 159 t29181 t31222)
(.stop 159 t29182 t31222)))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31289 t31221)
(.stop 127 t31290 t31221))
(.stop 159 t29183 t31222))
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31291 t31221)
(.stop 127 t31292 t31221))
(.stop 159 t29184 t31222))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29361 t31219)
(.stop 127 t29362 t31219))
(.left false 937500000000000000000000000
(.stop 191 t29361 t31220)
(.stop 191 t29362 t31220)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29375 t31219)
(.stop 191 t29376 t31219))
(.left true 400112304687500000000000000
(.stop 127 t29373 t31219)
(.right false 232031250000000000000000000
(.stop 127 t29374 t31469)
(.stop 127 t29374 t31470))))
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29375 t31220)
(.stop 127 t29376 t31220))
(.left true 400112304687500000000000000
(.stop 127 t29373 t31220)
(.stop 127 t29374 t31220))))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.left false 906250000000000000000000000
(.stop 127 t31298 t31219)
(.right false 232031250000000000000000000
(.stop 127 t31299 t31469)
(.stop 127 t31299 t31470)))
(.left false 906250000000000000000000000
(.stop 127 t31302 t31219)
(.right false 232031250000000000000000000
(.stop 127 t31303 t31469)
(.stop 127 t31303 t31470))))
(.left true 510620117187500000000000000
(.stop 191 t29193 t31220)
(.left false 906250000000000000000000000
(.stop 127 t31302 t31220)
(.stop 127 t31303 t31220))))
(.right false 257812500000000000000000000
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.right false 232031250000000000000000000
(.stop 127 t31306 t31469)
(.stop 127 t31306 t31470))
(.right false 232031250000000000000000000
(.stop 127 t31311 t31469)
(.stop 127 t31311 t31470)))
(.left false 968750000000000000000000000
(.right false 232031250000000000000000000
(.stop 127 t31333 t31469)
(.stop 127 t31333 t31470))
(.right false 232031250000000000000000000
(.stop 127 t31346 t31469)
(.stop 127 t31346 t31470))))
(.left true 510620117187500000000000000
(.left false 968750000000000000000000000
(.stop 127 t31306 t31220)
(.stop 127 t31311 t31220))
(.left false 968750000000000000000000000
(.stop 127 t31333 t31220)
(.stop 127 t31346 t31220)))))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t29361 t31465)
(.stop 159 t29361 t31466))
(.right true 298750000000000000000000000
(.stop 127 t29362 t31465)
(.stop 191 t29362 t31466)))
(.left false 937500000000000000000000000
(.stop 319 t29361 t31222)
(.stop 255 t29362 t31222)))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29188 t31221)
(.stop 191 t29189 t31221))
(.left false 937500000000000000000000000
(.stop 159 t29188 t31222)
(.stop 159 t29189 t31222)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29193 t31221)
(.stop 127 t29194 t31221))
(.stop 159 t29190 t31222))
(.right false 360937500000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29191 t31221)
(.stop 127 t29192 t31221))
(.stop 159 t29195 t31222))))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29237 t31217)
(.stop 63 t29238 t31217))
(.left true 657963867187500000000000000
(.right false 51562500000000000000000000
(.stop 95 t29203 t31237)
(.stop 95 t29203 t31238))
(.stop 95 t29204 t31217)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.stop 95 t29237 t31235)
(.stop 95 t29237 t31236))
(.stop 63 t29238 t31218))
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.stop 95 t29203 t31235)
(.stop 127 t29203 t31236))
(.stop 95 t29204 t31218))))
(.left false 812500000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29205 t31217)
(.stop 63 t29205 t31218))
(.right false 103125000000000000000000000
(.stop 95 t29206 t31217)
(.stop 95 t29206 t31218))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29237 t31219)
(.stop 63 t29238 t31219))
(.left true 657963867187500000000000000
(.stop 95 t29237 t31220)
(.stop 95 t29238 t31220)))
(.right false 257812500000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29203 t31219)
(.stop 95 t29204 t31219))
(.left true 657963867187500000000000000
(.stop 127 t29203 t31220)
(.stop 95 t29204 t31220))))
(.left false 812500000000000000000000000
(.stop 63 t29205 t31215)
(.stop 95 t29206 t31215)))
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.stop 95 t29237 t31221)
(.stop 95 t29237 t31222))
(.stop 95 t29238 t31216))
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.stop 127 t29203 t31221)
(.stop 95 t29203 t31222))
(.stop 127 t29204 t31216)))
(.left false 812500000000000000000000000
(.stop 95 t29205 t31216)
(.stop 95 t29206 t31216)))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right false 51562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31237)
(.left true 617674560546875000000000000
(.stop 95 t31371 t31237)
(.stop 95 t31372 t31237)))
(.left false 906250000000000000000000000
(.stop 95 t31369 t31238)
(.left true 617674560546875000000000000
(.stop 95 t31371 t31238)
(.stop 95 t31372 t31238))))
(.right false 51562500000000000000000000
(.stop 95 t29208 t31237)
(.stop 95 t29208 t31238)))
(.left true 657963867187500000000000000
(.right false 51562500000000000000000000
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.right true 298750000000000000000000000
(.stop 95 t31373 t31445)
(.stop 95 t31373 t31446))
(.stop 95 t31374 t31237))
(.left true 617674560546875000000000000
(.right true 298750000000000000000000000
(.right false 25781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31447)
(.stop 95 t31376 t31447))
(.left false 984375000000000000000000000
(.stop 95 t31375 t31448)
(.stop 95 t31376 t31448)))
(.stop 95 t31388 t31446))
(.right true 298750000000000000000000000
(.right false 25781250000000000000000000
(.stop 95 t31379 t31447)
(.stop 95 t31379 t31448))
(.stop 95 t31379 t31446))))
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31373 t31449)
(.stop 95 t31373 t31450))
(.right true 298750000000000000000000000
(.stop 95 t31373 t31451)
(.stop 95 t31373 t31452)))
(.right false 77343750000000000000000000
(.stop 95 t31374 t31443)
(.stop 95 t31374 t31444)))
(.left true 617674560546875000000000000
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31449)
(.stop 127 t31376 t31449))
(.stop 95 t31388 t31450))
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31451)
(.stop 127 t31376 t31451))
(.stop 95 t31388 t31452)))
(.right false 77343750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31379 t31449)
(.stop 63 t31379 t31450))
(.right true 298750000000000000000000000
(.stop 95 t31379 t31451)
(.stop 95 t31379 t31452))))))
(.right false 51562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31383 t31237)
(.left true 700555419921875000000000000
(.stop 95 t31384 t31237)
(.stop 95 t31385 t31237)))
(.left false 968750000000000000000000000
(.stop 95 t31383 t31238)
(.left true 700555419921875000000000000
(.right false 77343750000000000000000000
(.stop 95 t31384 t31443)
(.stop 95 t31384 t31444))
(.stop 95 t31385 t31238))))))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t31369 t31235)
(.left true 617674560546875000000000000
(.stop 127 t31371 t31235)
(.stop 95 t31372 t31235)))
(.left false 906250000000000000000000000
(.stop 127 t31369 t31236)
(.left true 617674560546875000000000000
(.stop 127 t31371 t31236)
(.stop 95 t31372 t31236))))
(.right false 154687500000000000000000000
(.stop 127 t29208 t31235)
(.stop 95 t29208 t31236)))
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31373 t31459)
(.stop 95 t31373 t31460))
(.stop 127 t31373 t31456))
(.right false 128906250000000000000000000
(.stop 95 t31374 t31455)
(.stop 95 t31374 t31456)))
(.left true 617674560546875000000000000
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t31375 t31459)
(.stop 127 t31376 t31459))
(.stop 95 t31388 t31460))
(.right true 298750000000000000000000000
(.stop 127 t31388 t31461)
(.stop 95 t31388 t31462)))
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31379 t31459)
(.stop 95 t31379 t31460))
(.stop 127 t31379 t31456))))
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.right false 180468750000000000000000000
(.stop 127 t31373 t31457)
(.stop 95 t31373 t31458))
(.stop 127 t31374 t31236))
(.left true 617674560546875000000000000
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31388 t31463)
(.stop 95 t31388 t31464))
(.stop 127 t31388 t31458))
(.right false 180468750000000000000000000
(.stop 95 t31379 t31457)
(.stop 95 t31379 t31458)))))
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t31383 t31235)
(.left true 700555419921875000000000000
(.stop 95 t31384 t31235)
(.stop 95 t31385 t31235)))
(.left false 968750000000000000000000000
(.stop 95 t31383 t31236)
(.stop 127 t31389 t31236))))))
(.left false 937500000000000000000000000
(.right false 103125000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t29217 t31217)
(.stop 63 t29218 t31217))
(.left true 842143554687500000000000000
(.stop 95 t29217 t31218)
(.stop 63 t29218 t31218)))
(.right false 103125000000000000000000000
(.left true 842143554687500000000000000
(.left false 968750000000000000000000000
(.stop 95 t31390 t31217)
(.stop 95 t31391 t31217))
(.stop 63 t29214 t31217))
(.left true 842143554687500000000000000
(.right false 154687500000000000000000000
(.stop 95 t29213 t31235)
(.stop 95 t29213 t31236))
(.stop 63 t29214 t31218)))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.left true 657963867187500000000000000
(.left false 906250000000000000000000000
(.stop 127 t31369 t31219)
(.stop 127 t31370 t31219))
(.stop 95 t29208 t31219))
(.left true 657963867187500000000000000
(.stop 159 t29207 t31220)
(.stop 95 t29208 t31220)))
(.right false 257812500000000000000000000
(.left true 657963867187500000000000000
(.left false 968750000000000000000000000
(.left true 617674560546875000000000000
(.stop 127 t31373 t31219)
(.stop 95 t31374 t31219))
(.left true 617674560546875000000000000
(.stop 127 t31388 t31219)
(.stop 127 t31379 t31219)))
(.left false 968750000000000000000000000
(.stop 95 t31383 t31219)
(.stop 95 t31389 t31219)))
(.left true 657963867187500000000000000
(.left false 968750000000000000000000000
(.stop 127 t31392 t31220)
(.stop 127 t31393 t31220))
(.stop 127 t29210 t31220))))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29217 t31215)
(.stop 63 t29218 t31215))
(.left true 842143554687500000000000000
(.right false 257812500000000000000000000
(.stop 95 t29213 t31219)
(.stop 95 t29213 t31220))
(.stop 63 t29214 t31215))))
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right false 360937500000000000000000000
(.stop 127 t29207 t31221)
(.stop 127 t29207 t31222))
(.stop 191 t29208 t31216))
(.right false 360937500000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29209 t31221)
(.stop 95 t29210 t31221))
(.left true 657963867187500000000000000
(.stop 127 t29209 t31222)
(.stop 95 t29210 t31222))))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29217 t31216)
(.stop 63 t29218 t31216))
(.left true 842143554687500000000000000
(.stop 95 t29213 t31216)
(.stop 63 t29214 t31216)))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t29219 t31214)
(.stop 47 t29220 t31214))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29219 t31215)
(.stop 63 t29219 t31216))
(.stop 47 t29220 t31431)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t31214)
(.stop 95 t29224 t31214))
(.stop 47 t29225 t31214))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t29223 t31215)
(.stop 63 t29224 t31215))
(.left false 937500000000000000000000000
(.stop 47 t29223 t31216)
(.stop 63 t29224 t31216)))
(.stop 47 t29225 t31431))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t29359 t31227)
(.stop 255 t29360 t31227))
(.left false 812500000000000000000000000
(.stop 191 t29359 t31228)
(.stop 159 t29360 t31228)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29181 t31227)
(.stop 127 t29181 t31228))
(.right false 464062500000000000000000000
(.stop 159 t29182 t31227)
(.stop 127 t29182 t31228)))
(.left false 812500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29183 t31227)
(.stop 127 t29183 t31228))
(.right false 464062500000000000000000000
(.stop 127 t29184 t31227)
(.stop 127 t29184 t31228)))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29359 t31225)
(.stop 159 t29360 t31225))
(.stop 191 t29178 t31226))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 191 t29181 t31224)
(.stop 159 t29182 t31224))
(.left false 812500000000000000000000000
(.left true 510620117187500000000000000
(.stop 159 t31289 t31224)
(.stop 127 t31290 t31224))
(.left true 510620117187500000000000000
(.stop 127 t31291 t31224)
(.stop 127 t31292 t31224))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t29361 t31227)
(.stop 191 t29362 t31227))
(.left false 937500000000000000000000000
(.stop 159 t29361 t31228)
(.stop 159 t29362 t31228)))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29188 t31227)
(.stop 159 t29189 t31227))
(.left false 937500000000000000000000000
(.stop 127 t29188 t31228)
(.stop 127 t29189 t31228)))
(.left false 937500000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t29190 t31227)
(.stop 127 t29190 t31228))
(.right false 464062500000000000000000000
(.stop 127 t29195 t31227)
(.stop 127 t29195 t31228)))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.stop 255 t29187 t31225)
(.stop 159 t29187 t31226))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29188 t31224)
(.stop 159 t29189 t31224))
(.left false 937500000000000000000000000
(.stop 191 t29190 t31224)
(.stop 159 t29195 t31224))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 255 t29178 t31229)
(.stop 159 t29178 t31232))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t31229)
(.stop 127 t29182 t31229))
(.left false 812500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31289 t31229)
(.stop 127 t31290 t31229))
(.stop 255 t29184 t31229)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t31232)
(.stop 127 t29182 t31232))
(.left false 812500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t31289 t31232)
(.stop 127 t31290 t31232))
(.stop 191 t29184 t31232)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 191 t29187 t31229)
(.stop 127 t29187 t31232))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t29226 t31229)
(.left false 937500000000000000000000000
(.stop 159 t29190 t31229)
(.stop 127 t29195 t31229)))
(.left true 450761718750000000000000000
(.stop 159 t29226 t31232)
(.left false 937500000000000000000000000
(.stop 159 t29190 t31232)
(.stop 127 t29195 t31232)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29237 t31223)
(.stop 95 t29238 t31223))
(.left true 657963867187500000000000000
(.stop 127 t29203 t31223)
(.stop 95 t29204 t31223)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29237 t31224)
(.stop 95 t29238 t31224))
(.left true 657963867187500000000000000
(.stop 127 t29203 t31224)
(.stop 95 t29204 t31224))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29205 t31223)
(.stop 95 t29206 t31223))
(.left false 812500000000000000000000000
(.stop 95 t29205 t31224)
(.stop 95 t29206 t31224))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 159 t29207 t31223)
(.stop 127 t29208 t31223))
(.left true 657963867187500000000000000
(.stop 159 t29209 t31223)
(.stop 127 t29210 t31223)))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29207 t31224)
(.stop 95 t29208 t31224))
(.stop 159 t29216 t31224)))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29211 t31223)
(.stop 127 t29212 t31223))
(.left false 937500000000000000000000000
(.stop 95 t29211 t31224)
(.stop 127 t29212 t31224)))))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29237 t31229)
(.stop 95 t29238 t31229))
(.stop 255 t29202 t31229))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29237 t31232)
(.stop 95 t29238 t31232))
(.stop 159 t29202 t31232)))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29205 t31229)
(.stop 95 t29206 t31229))
(.left false 812500000000000000000000000
(.stop 95 t29205 t31232)
(.stop 95 t29206 t31232))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29215 t31229)
(.stop 127 t29216 t31229))
(.left false 937500000000000000000000000
(.stop 127 t29215 t31232)
(.stop 127 t29216 t31232)))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29211 t31229)
(.stop 95 t29212 t31229))
(.left false 937500000000000000000000000
(.stop 95 t29211 t31232)
(.stop 95 t29212 t31232))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29219 t31223)
(.stop 63 t29219 t31224))
(.stop 47 t29220 t31433))
(.left true 1187480468750000000000000000
(.stop 95 t29219 t31434)
(.stop 47 t29220 t31434)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t31433)
(.stop 95 t29224 t31433))
(.stop 47 t29225 t31433))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t31434)
(.stop 63 t29224 t31434))
(.stop 47 t29225 t31434))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t29241 t31432)
(.stop 31 t29242 t31432))
(.left false 625000000000000000000000000
(.stop 31 t29241 t31437)
(.right false 618750000000000000000000000
(.stop 31 t29242 t31433)
(.stop 31 t29242 t31434))))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29243 t31432)
(.stop 23 t29244 t31432))
(.left false 625000000000000000000000000
(.stop 23 t29243 t31437)
(.stop 23 t29244 t31437))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29245 t31438)
(.stop 31 t29246 t31438))
(.left false 625000000000000000000000000
(.stop 15 t29247 t31438)
(.stop 15 t29248 t31438))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t31429 t31432)
(.stop 23 t31430 t31432))
(.right false 618750000000000000000000000
(.stop 31 t29249 t31433)
(.stop 31 t29249 t31434)))
(.right false 412500000000000000000000000
(.stop 23 t29250 t31432)
(.stop 23 t29250 t31437)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t29251 t31432)
(.stop 23 t29252 t31432))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29251 t31433)
(.stop 23 t29252 t31433))
(.stop 47 t29382 t31434)))
(.right false 412500000000000000000000000
(.stop 31 t29253 t31432)
(.stop 31 t29253 t31437))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t29256 t31432)
(.stop 15 t29256 t31437))
(.right false 412500000000000000000000000
(.stop 15 t29257 t31432)
(.stop 15 t29257 t31437)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29258 t31432)
(.stop 23 t29258 t31437))
(.right false 412500000000000000000000000
(.stop 23 t29383 t31432)
(.stop 23 t29383 t31437))))))))

theorem tree00_ok : Route.test 92 359 61686766290721 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R061
