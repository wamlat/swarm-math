import Subthree.CheckedTree
import Subthree.Sides.Part326
import Subthree.Sides.Part327
import Subthree.Sides.Part328
import Subthree.Sides.Part329
import Subthree.Sides.Part330
import Subthree.Sides.Part331
import Subthree.Sides.Part352
import Subthree.Sides.Part353
import Subthree.Sides.Part354
import Subthree.Sides.Part355
import Subthree.Sides.Part356
import Subthree.Sides.Part357
import Subthree.Sides.Part358

/-! All 2728 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R056
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,12,10,0,87218945,61374882025406⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,0⟩
def gy : Grid := ⟨200,92,0,0⟩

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
def t26155 : Card gy true := ⟨Group326.side26155,Group326.side26155_sound⟩
def t26156 : Card gy true := ⟨Group326.side26156,Group326.side26156_sound⟩
def t28857 : Card gx false := ⟨Group352.side28857,Group352.side28857_sound⟩
def t26158 : Card gy true := ⟨Group326.side26158,Group326.side26158_sound⟩
def t28858 : Card gx false := ⟨Group352.side28858,Group352.side28858_sound⟩
def t28859 : Card gx false := ⟨Group352.side28859,Group352.side28859_sound⟩
def t28860 : Card gx false := ⟨Group352.side28860,Group352.side28860_sound⟩
def t26192 : Card gy true := ⟨Group326.side26192,Group326.side26192_sound⟩
def t26193 : Card gy true := ⟨Group326.side26193,Group326.side26193_sound⟩
def t28861 : Card gx false := ⟨Group352.side28861,Group352.side28861_sound⟩
def t28862 : Card gx false := ⟨Group352.side28862,Group352.side28862_sound⟩
def t26162 : Card gy true := ⟨Group326.side26162,Group326.side26162_sound⟩
def t26163 : Card gy true := ⟨Group326.side26163,Group326.side26163_sound⟩
def t28863 : Card gx false := ⟨Group352.side28863,Group352.side28863_sound⟩
def t26199 : Card gy true := ⟨Group326.side26199,Group326.side26199_sound⟩
def t26200 : Card gy true := ⟨Group326.side26200,Group326.side26200_sound⟩
def t28864 : Card gx false := ⟨Group352.side28864,Group352.side28864_sound⟩
def t26166 : Card gy true := ⟨Group326.side26166,Group326.side26166_sound⟩
def t26167 : Card gy true := ⟨Group326.side26167,Group326.side26167_sound⟩
def t26168 : Card gy true := ⟨Group326.side26168,Group326.side26168_sound⟩
def t26169 : Card gy true := ⟨Group326.side26169,Group326.side26169_sound⟩
def t28865 : Card gx false := ⟨Group352.side28865,Group352.side28865_sound⟩
def t28866 : Card gx false := ⟨Group352.side28866,Group352.side28866_sound⟩
def t26173 : Card gy true := ⟨Group326.side26173,Group326.side26173_sound⟩
def t28867 : Card gx false := ⟨Group352.side28867,Group352.side28867_sound⟩
def t28868 : Card gx false := ⟨Group352.side28868,Group352.side28868_sound⟩
def t28869 : Card gx false := ⟨Group352.side28869,Group352.side28869_sound⟩
def t28870 : Card gx false := ⟨Group352.side28870,Group352.side28870_sound⟩
def t26174 : Card gy true := ⟨Group326.side26174,Group326.side26174_sound⟩
def t26175 : Card gy true := ⟨Group326.side26175,Group326.side26175_sound⟩
def t26176 : Card gy true := ⟨Group326.side26176,Group326.side26176_sound⟩
def t26177 : Card gy true := ⟨Group326.side26177,Group326.side26177_sound⟩
def t26178 : Card gy true := ⟨Group326.side26178,Group326.side26178_sound⟩
def t26185 : Card gy true := ⟨Group326.side26185,Group326.side26185_sound⟩
def t26186 : Card gy true := ⟨Group326.side26186,Group326.side26186_sound⟩
def t28871 : Card gx false := ⟨Group352.side28871,Group352.side28871_sound⟩
def t28872 : Card gx false := ⟨Group352.side28872,Group352.side28872_sound⟩
def t28873 : Card gx false := ⟨Group352.side28873,Group352.side28873_sound⟩
def t28874 : Card gx false := ⟨Group352.side28874,Group352.side28874_sound⟩
def t28875 : Card gx false := ⟨Group352.side28875,Group352.side28875_sound⟩
def t28876 : Card gx false := ⟨Group352.side28876,Group352.side28876_sound⟩
def t28877 : Card gx false := ⟨Group352.side28877,Group352.side28877_sound⟩
def t28878 : Card gx false := ⟨Group352.side28878,Group352.side28878_sound⟩
def t28879 : Card gx false := ⟨Group352.side28879,Group352.side28879_sound⟩
def t26532 : Card gy true := ⟨Group330.side26532,Group330.side26532_sound⟩
def t26533 : Card gy true := ⟨Group330.side26533,Group330.side26533_sound⟩
def t28880 : Card gx false := ⟨Group352.side28880,Group352.side28880_sound⟩
def t28881 : Card gx false := ⟨Group352.side28881,Group352.side28881_sound⟩
def t28882 : Card gx false := ⟨Group352.side28882,Group352.side28882_sound⟩
def t28883 : Card gx false := ⟨Group352.side28883,Group352.side28883_sound⟩
def t28884 : Card gy true := ⟨Group352.side28884,Group352.side28884_sound⟩
def t28885 : Card gy true := ⟨Group352.side28885,Group352.side28885_sound⟩
def t26534 : Card gy true := ⟨Group330.side26534,Group330.side26534_sound⟩
def t26535 : Card gy true := ⟨Group330.side26535,Group330.side26535_sound⟩
def t28886 : Card gx false := ⟨Group352.side28886,Group352.side28886_sound⟩
def t28887 : Card gx false := ⟨Group352.side28887,Group352.side28887_sound⟩
def t28888 : Card gx false := ⟨Group352.side28888,Group352.side28888_sound⟩
def t28889 : Card gx false := ⟨Group352.side28889,Group352.side28889_sound⟩
def t26221 : Card gy true := ⟨Group327.side26221,Group327.side26221_sound⟩
def t26222 : Card gy true := ⟨Group327.side26222,Group327.side26222_sound⟩
def t26207 : Card gy true := ⟨Group326.side26207,Group326.side26207_sound⟩
def t26208 : Card gy true := ⟨Group326.side26208,Group326.side26208_sound⟩
def t28890 : Card gx false := ⟨Group352.side28890,Group352.side28890_sound⟩
def t28891 : Card gx false := ⟨Group352.side28891,Group352.side28891_sound⟩
def t28892 : Card gx false := ⟨Group352.side28892,Group352.side28892_sound⟩
def t28893 : Card gx false := ⟨Group352.side28893,Group352.side28893_sound⟩
def t28894 : Card gx false := ⟨Group352.side28894,Group352.side28894_sound⟩
def t28895 : Card gx false := ⟨Group352.side28895,Group352.side28895_sound⟩
def t26436 : Card gy true := ⟨Group329.side26436,Group329.side26436_sound⟩
def t26437 : Card gy true := ⟨Group329.side26437,Group329.side26437_sound⟩
def t28896 : Card gx false := ⟨Group352.side28896,Group352.side28896_sound⟩
def t26211 : Card gy true := ⟨Group326.side26211,Group326.side26211_sound⟩
def t28897 : Card gx false := ⟨Group352.side28897,Group352.side28897_sound⟩
def t26212 : Card gy true := ⟨Group326.side26212,Group326.side26212_sound⟩
def t26214 : Card gy true := ⟨Group326.side26214,Group326.side26214_sound⟩
def t26216 : Card gy true := ⟨Group326.side26216,Group326.side26216_sound⟩
def t28898 : Card gx false := ⟨Group352.side28898,Group352.side28898_sound⟩
def t28899 : Card gx false := ⟨Group352.side28899,Group352.side28899_sound⟩
def t28900 : Card gx false := ⟨Group352.side28900,Group352.side28900_sound⟩
def t28901 : Card gx false := ⟨Group352.side28901,Group352.side28901_sound⟩
def t28902 : Card gx false := ⟨Group352.side28902,Group352.side28902_sound⟩
def t28903 : Card gx false := ⟨Group352.side28903,Group352.side28903_sound⟩
def t26233 : Card gy true := ⟨Group327.side26233,Group327.side26233_sound⟩
def t26234 : Card gy true := ⟨Group327.side26234,Group327.side26234_sound⟩
def t26235 : Card gy true := ⟨Group327.side26235,Group327.side26235_sound⟩
def t26236 : Card gy true := ⟨Group327.side26236,Group327.side26236_sound⟩
def t26237 : Card gy true := ⟨Group327.side26237,Group327.side26237_sound⟩
def t26334 : Card gy true := ⟨Group328.side26334,Group328.side26334_sound⟩
def t26335 : Card gy true := ⟨Group328.side26335,Group328.side26335_sound⟩
def t26238 : Card gy true := ⟨Group327.side26238,Group327.side26238_sound⟩
def t26239 : Card gy true := ⟨Group327.side26239,Group327.side26239_sound⟩
def t26240 : Card gy true := ⟨Group327.side26240,Group327.side26240_sound⟩
def t28904 : Card gx false := ⟨Group352.side28904,Group352.side28904_sound⟩
def t26242 : Card gy true := ⟨Group327.side26242,Group327.side26242_sound⟩
def t28905 : Card gx false := ⟨Group352.side28905,Group352.side28905_sound⟩
def t28906 : Card gx false := ⟨Group352.side28906,Group352.side28906_sound⟩
def t28907 : Card gx false := ⟨Group352.side28907,Group352.side28907_sound⟩
def t26244 : Card gy true := ⟨Group327.side26244,Group327.side26244_sound⟩
def t28908 : Card gx false := ⟨Group352.side28908,Group352.side28908_sound⟩
def t26245 : Card gy true := ⟨Group327.side26245,Group327.side26245_sound⟩
def t28909 : Card gx false := ⟨Group352.side28909,Group352.side28909_sound⟩
def t26336 : Card gy true := ⟨Group328.side26336,Group328.side26336_sound⟩
def t26337 : Card gy true := ⟨Group328.side26337,Group328.side26337_sound⟩
def t28910 : Card gx false := ⟨Group352.side28910,Group352.side28910_sound⟩
def t28911 : Card gx false := ⟨Group352.side28911,Group352.side28911_sound⟩
def t28912 : Card gx false := ⟨Group352.side28912,Group352.side28912_sound⟩
def t28913 : Card gx false := ⟨Group352.side28913,Group352.side28913_sound⟩
def t28914 : Card gx false := ⟨Group352.side28914,Group352.side28914_sound⟩
def t28915 : Card gx false := ⟨Group352.side28915,Group352.side28915_sound⟩
def t28916 : Card gx false := ⟨Group352.side28916,Group352.side28916_sound⟩
def t28917 : Card gx false := ⟨Group352.side28917,Group352.side28917_sound⟩
def t28918 : Card gx false := ⟨Group352.side28918,Group352.side28918_sound⟩
def t28919 : Card gx false := ⟨Group352.side28919,Group352.side28919_sound⟩
def t28920 : Card gx false := ⟨Group352.side28920,Group352.side28920_sound⟩
def t28921 : Card gx false := ⟨Group352.side28921,Group352.side28921_sound⟩
def t26254 : Card gy true := ⟨Group327.side26254,Group327.side26254_sound⟩
def t26255 : Card gy true := ⟨Group327.side26255,Group327.side26255_sound⟩
def t28922 : Card gx false := ⟨Group353.side28922,Group353.side28922_sound⟩
def t28923 : Card gx false := ⟨Group353.side28923,Group353.side28923_sound⟩
def t26259 : Card gy true := ⟨Group327.side26259,Group327.side26259_sound⟩
def t28924 : Card gx false := ⟨Group353.side28924,Group353.side28924_sound⟩
def t26261 : Card gy true := ⟨Group327.side26261,Group327.side26261_sound⟩
def t28925 : Card gx false := ⟨Group353.side28925,Group353.side28925_sound⟩
def t28926 : Card gx false := ⟨Group353.side28926,Group353.side28926_sound⟩
def t28927 : Card gx false := ⟨Group353.side28927,Group353.side28927_sound⟩
def t26287 : Card gy true := ⟨Group327.side26287,Group327.side26287_sound⟩
def t26288 : Card gy true := ⟨Group327.side26288,Group327.side26288_sound⟩
def t28928 : Card gx false := ⟨Group353.side28928,Group353.side28928_sound⟩
def t28929 : Card gx false := ⟨Group353.side28929,Group353.side28929_sound⟩
def t26262 : Card gy true := ⟨Group327.side26262,Group327.side26262_sound⟩
def t26303 : Card gy true := ⟨Group328.side26303,Group328.side26303_sound⟩
def t26263 : Card gy true := ⟨Group327.side26263,Group327.side26263_sound⟩
def t26264 : Card gy true := ⟨Group327.side26264,Group327.side26264_sound⟩
def t26265 : Card gy true := ⟨Group327.side26265,Group327.side26265_sound⟩
def t28930 : Card gx false := ⟨Group353.side28930,Group353.side28930_sound⟩
def t28931 : Card gx false := ⟨Group353.side28931,Group353.side28931_sound⟩
def t28932 : Card gx false := ⟨Group353.side28932,Group353.side28932_sound⟩
def t28933 : Card gx false := ⟨Group353.side28933,Group353.side28933_sound⟩
def t28934 : Card gy true := ⟨Group353.side28934,Group353.side28934_sound⟩
def t28935 : Card gy true := ⟨Group353.side28935,Group353.side28935_sound⟩
def t28936 : Card gx false := ⟨Group353.side28936,Group353.side28936_sound⟩
def t28937 : Card gx false := ⟨Group353.side28937,Group353.side28937_sound⟩
def t28938 : Card gx false := ⟨Group353.side28938,Group353.side28938_sound⟩
def t28939 : Card gx false := ⟨Group353.side28939,Group353.side28939_sound⟩
def t28940 : Card gy true := ⟨Group353.side28940,Group353.side28940_sound⟩
def t28941 : Card gy true := ⟨Group353.side28941,Group353.side28941_sound⟩
def t28942 : Card gx false := ⟨Group353.side28942,Group353.side28942_sound⟩
def t28943 : Card gx false := ⟨Group353.side28943,Group353.side28943_sound⟩
def t26285 : Card gy true := ⟨Group327.side26285,Group327.side26285_sound⟩
def t28944 : Card gy true := ⟨Group353.side28944,Group353.side28944_sound⟩
def t28945 : Card gy true := ⟨Group353.side28945,Group353.side28945_sound⟩
def t28946 : Card gy true := ⟨Group353.side28946,Group353.side28946_sound⟩
def t28947 : Card gx false := ⟨Group353.side28947,Group353.side28947_sound⟩
def t28948 : Card gy true := ⟨Group353.side28948,Group353.side28948_sound⟩
def t28949 : Card gx false := ⟨Group353.side28949,Group353.side28949_sound⟩
def t26293 : Card gy true := ⟨Group327.side26293,Group327.side26293_sound⟩
def t28950 : Card gx false := ⟨Group353.side28950,Group353.side28950_sound⟩
def t26294 : Card gy true := ⟨Group327.side26294,Group327.side26294_sound⟩
def t28951 : Card gx false := ⟨Group353.side28951,Group353.side28951_sound⟩
def t28952 : Card gx false := ⟨Group353.side28952,Group353.side28952_sound⟩
def t28953 : Card gx false := ⟨Group353.side28953,Group353.side28953_sound⟩
def t28954 : Card gx false := ⟨Group353.side28954,Group353.side28954_sound⟩
def t28955 : Card gx false := ⟨Group353.side28955,Group353.side28955_sound⟩
def t28956 : Card gx false := ⟨Group353.side28956,Group353.side28956_sound⟩
def t28957 : Card gx false := ⟨Group353.side28957,Group353.side28957_sound⟩
def t28958 : Card gx false := ⟨Group353.side28958,Group353.side28958_sound⟩
def t28959 : Card gx false := ⟨Group353.side28959,Group353.side28959_sound⟩
def t28960 : Card gy true := ⟨Group353.side28960,Group353.side28960_sound⟩
def t28961 : Card gy true := ⟨Group353.side28961,Group353.side28961_sound⟩
def t28962 : Card gx false := ⟨Group353.side28962,Group353.side28962_sound⟩
def t28963 : Card gx false := ⟨Group353.side28963,Group353.side28963_sound⟩
def t28964 : Card gx false := ⟨Group353.side28964,Group353.side28964_sound⟩
def t28965 : Card gx false := ⟨Group353.side28965,Group353.side28965_sound⟩
def t28966 : Card gx false := ⟨Group353.side28966,Group353.side28966_sound⟩
def t28967 : Card gx false := ⟨Group353.side28967,Group353.side28967_sound⟩
def t26276 : Card gy true := ⟨Group327.side26276,Group327.side26276_sound⟩
def t28968 : Card gx false := ⟨Group353.side28968,Group353.side28968_sound⟩
def t28969 : Card gx false := ⟨Group353.side28969,Group353.side28969_sound⟩
def t28970 : Card gy true := ⟨Group353.side28970,Group353.side28970_sound⟩
def t28971 : Card gy true := ⟨Group353.side28971,Group353.side28971_sound⟩
def t28972 : Card gx false := ⟨Group353.side28972,Group353.side28972_sound⟩
def t28973 : Card gx false := ⟨Group353.side28973,Group353.side28973_sound⟩
def t28974 : Card gx false := ⟨Group353.side28974,Group353.side28974_sound⟩
def t28975 : Card gx false := ⟨Group353.side28975,Group353.side28975_sound⟩
def t28976 : Card gx false := ⟨Group353.side28976,Group353.side28976_sound⟩
def t28977 : Card gx false := ⟨Group353.side28977,Group353.side28977_sound⟩
def t28978 : Card gx false := ⟨Group353.side28978,Group353.side28978_sound⟩
def t28979 : Card gx false := ⟨Group353.side28979,Group353.side28979_sound⟩
def t28980 : Card gx false := ⟨Group353.side28980,Group353.side28980_sound⟩
def t28981 : Card gx false := ⟨Group353.side28981,Group353.side28981_sound⟩
def t28982 : Card gx false := ⟨Group353.side28982,Group353.side28982_sound⟩
def t28983 : Card gx false := ⟨Group353.side28983,Group353.side28983_sound⟩
def t26327 : Card gy true := ⟨Group328.side26327,Group328.side26327_sound⟩
def t28984 : Card gx false := ⟨Group353.side28984,Group353.side28984_sound⟩
def t28985 : Card gx false := ⟨Group353.side28985,Group353.side28985_sound⟩
def t28986 : Card gy true := ⟨Group353.side28986,Group353.side28986_sound⟩
def t28987 : Card gy true := ⟨Group353.side28987,Group353.side28987_sound⟩
def t28988 : Card gx false := ⟨Group353.side28988,Group353.side28988_sound⟩
def t28989 : Card gx false := ⟨Group353.side28989,Group353.side28989_sound⟩
def t28990 : Card gx false := ⟨Group353.side28990,Group353.side28990_sound⟩
def t28991 : Card gx false := ⟨Group353.side28991,Group353.side28991_sound⟩
def t28992 : Card gx false := ⟨Group353.side28992,Group353.side28992_sound⟩
def t28993 : Card gx false := ⟨Group353.side28993,Group353.side28993_sound⟩
def t28994 : Card gx false := ⟨Group353.side28994,Group353.side28994_sound⟩
def t28995 : Card gx false := ⟨Group353.side28995,Group353.side28995_sound⟩
def t28996 : Card gx false := ⟨Group353.side28996,Group353.side28996_sound⟩
def t28997 : Card gx false := ⟨Group353.side28997,Group353.side28997_sound⟩
def t28998 : Card gx false := ⟨Group353.side28998,Group353.side28998_sound⟩
def t28999 : Card gx false := ⟨Group353.side28999,Group353.side28999_sound⟩
def t29000 : Card gy true := ⟨Group353.side29000,Group353.side29000_sound⟩
def t29001 : Card gy true := ⟨Group353.side29001,Group353.side29001_sound⟩
def t29002 : Card gx false := ⟨Group353.side29002,Group353.side29002_sound⟩
def t29003 : Card gx false := ⟨Group353.side29003,Group353.side29003_sound⟩
def t29004 : Card gy true := ⟨Group353.side29004,Group353.side29004_sound⟩
def t29005 : Card gy true := ⟨Group353.side29005,Group353.side29005_sound⟩
def t29006 : Card gx false := ⟨Group353.side29006,Group353.side29006_sound⟩
def t29007 : Card gx false := ⟨Group353.side29007,Group353.side29007_sound⟩
def t29008 : Card gy true := ⟨Group354.side29008,Group354.side29008_sound⟩
def t29009 : Card gy true := ⟨Group354.side29009,Group354.side29009_sound⟩
def t29010 : Card gx false := ⟨Group354.side29010,Group354.side29010_sound⟩
def t29011 : Card gx false := ⟨Group354.side29011,Group354.side29011_sound⟩
def t29012 : Card gx false := ⟨Group354.side29012,Group354.side29012_sound⟩
def t29013 : Card gx false := ⟨Group354.side29013,Group354.side29013_sound⟩
def t29014 : Card gy true := ⟨Group354.side29014,Group354.side29014_sound⟩
def t29015 : Card gy true := ⟨Group354.side29015,Group354.side29015_sound⟩
def t29016 : Card gx false := ⟨Group354.side29016,Group354.side29016_sound⟩
def t29017 : Card gx false := ⟨Group354.side29017,Group354.side29017_sound⟩
def t29018 : Card gx false := ⟨Group354.side29018,Group354.side29018_sound⟩
def t29019 : Card gx false := ⟨Group354.side29019,Group354.side29019_sound⟩
def t29020 : Card gy true := ⟨Group354.side29020,Group354.side29020_sound⟩
def t29021 : Card gy true := ⟨Group354.side29021,Group354.side29021_sound⟩
def t29022 : Card gy true := ⟨Group354.side29022,Group354.side29022_sound⟩
def t29023 : Card gy true := ⟨Group354.side29023,Group354.side29023_sound⟩
def t29024 : Card gx false := ⟨Group354.side29024,Group354.side29024_sound⟩
def t29025 : Card gx false := ⟨Group354.side29025,Group354.side29025_sound⟩
def t29026 : Card gx false := ⟨Group354.side29026,Group354.side29026_sound⟩
def t29027 : Card gx false := ⟨Group354.side29027,Group354.side29027_sound⟩
def t29028 : Card gx false := ⟨Group354.side29028,Group354.side29028_sound⟩
def t29029 : Card gx false := ⟨Group354.side29029,Group354.side29029_sound⟩
def t29030 : Card gx false := ⟨Group354.side29030,Group354.side29030_sound⟩
def t29031 : Card gx false := ⟨Group354.side29031,Group354.side29031_sound⟩
def t29032 : Card gx false := ⟨Group354.side29032,Group354.side29032_sound⟩
def t29033 : Card gx false := ⟨Group354.side29033,Group354.side29033_sound⟩
def t29034 : Card gx false := ⟨Group354.side29034,Group354.side29034_sound⟩
def t29035 : Card gx false := ⟨Group354.side29035,Group354.side29035_sound⟩
def t29036 : Card gx false := ⟨Group354.side29036,Group354.side29036_sound⟩
def t29037 : Card gx false := ⟨Group354.side29037,Group354.side29037_sound⟩
def t29038 : Card gx false := ⟨Group354.side29038,Group354.side29038_sound⟩
def t29039 : Card gx false := ⟨Group354.side29039,Group354.side29039_sound⟩
def t29040 : Card gx false := ⟨Group354.side29040,Group354.side29040_sound⟩
def t29041 : Card gx false := ⟨Group354.side29041,Group354.side29041_sound⟩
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
def t26379 : Card gy true := ⟨Group328.side26379,Group328.side26379_sound⟩
def t29056 : Card gx false := ⟨Group354.side29056,Group354.side29056_sound⟩
def t29057 : Card gx false := ⟨Group354.side29057,Group354.side29057_sound⟩
def t26382 : Card gy true := ⟨Group328.side26382,Group328.side26382_sound⟩
def t29058 : Card gx false := ⟨Group354.side29058,Group354.side29058_sound⟩
def t29059 : Card gx false := ⟨Group354.side29059,Group354.side29059_sound⟩
def t29060 : Card gx false := ⟨Group354.side29060,Group354.side29060_sound⟩
def t29061 : Card gx false := ⟨Group354.side29061,Group354.side29061_sound⟩
def t29062 : Card gx false := ⟨Group354.side29062,Group354.side29062_sound⟩
def t29063 : Card gx false := ⟨Group354.side29063,Group354.side29063_sound⟩
def t29064 : Card gx false := ⟨Group354.side29064,Group354.side29064_sound⟩
def t29065 : Card gx false := ⟨Group354.side29065,Group354.side29065_sound⟩
def t29066 : Card gx false := ⟨Group354.side29066,Group354.side29066_sound⟩
def t29067 : Card gx false := ⟨Group354.side29067,Group354.side29067_sound⟩
def t29068 : Card gx false := ⟨Group354.side29068,Group354.side29068_sound⟩
def t29069 : Card gx false := ⟨Group354.side29069,Group354.side29069_sound⟩
def t29070 : Card gx false := ⟨Group354.side29070,Group354.side29070_sound⟩
def t29071 : Card gx false := ⟨Group354.side29071,Group354.side29071_sound⟩
def t29072 : Card gx false := ⟨Group354.side29072,Group354.side29072_sound⟩
def t29073 : Card gx false := ⟨Group354.side29073,Group354.side29073_sound⟩
def t29074 : Card gx false := ⟨Group354.side29074,Group354.side29074_sound⟩
def t29075 : Card gx false := ⟨Group354.side29075,Group354.side29075_sound⟩
def t29076 : Card gx false := ⟨Group354.side29076,Group354.side29076_sound⟩
def t29077 : Card gx false := ⟨Group354.side29077,Group354.side29077_sound⟩
def t29078 : Card gx false := ⟨Group354.side29078,Group354.side29078_sound⟩
def t29079 : Card gx false := ⟨Group354.side29079,Group354.side29079_sound⟩
def t29080 : Card gx false := ⟨Group354.side29080,Group354.side29080_sound⟩
def t29081 : Card gx false := ⟨Group354.side29081,Group354.side29081_sound⟩
def t26406 : Card gy true := ⟨Group329.side26406,Group329.side26406_sound⟩
def t29082 : Card gx false := ⟨Group354.side29082,Group354.side29082_sound⟩
def t29083 : Card gx false := ⟨Group354.side29083,Group354.side29083_sound⟩
def t26170 : Card gy true := ⟨Group326.side26170,Group326.side26170_sound⟩
def t29084 : Card gx false := ⟨Group354.side29084,Group354.side29084_sound⟩
def t29085 : Card gx false := ⟨Group354.side29085,Group354.side29085_sound⟩
def t29086 : Card gx false := ⟨Group354.side29086,Group354.side29086_sound⟩
def t29087 : Card gx false := ⟨Group354.side29087,Group354.side29087_sound⟩
def t26514 : Card gy true := ⟨Group329.side26514,Group329.side26514_sound⟩
def t26458 : Card gy true := ⟨Group329.side26458,Group329.side26458_sound⟩
def t29088 : Card gx false := ⟨Group354.side29088,Group354.side29088_sound⟩
def t26418 : Card gy true := ⟨Group329.side26418,Group329.side26418_sound⟩
def t29089 : Card gx false := ⟨Group354.side29089,Group354.side29089_sound⟩
def t29090 : Card gx false := ⟨Group354.side29090,Group354.side29090_sound⟩
def t29091 : Card gx false := ⟨Group354.side29091,Group354.side29091_sound⟩
def t26422 : Card gy true := ⟨Group329.side26422,Group329.side26422_sound⟩
def t26423 : Card gy true := ⟨Group329.side26423,Group329.side26423_sound⟩
def t26424 : Card gy true := ⟨Group329.side26424,Group329.side26424_sound⟩
def t29092 : Card gx false := ⟨Group354.side29092,Group354.side29092_sound⟩
def t29093 : Card gx false := ⟨Group354.side29093,Group354.side29093_sound⟩
def t29094 : Card gx false := ⟨Group354.side29094,Group354.side29094_sound⟩
def t29095 : Card gx false := ⟨Group354.side29095,Group354.side29095_sound⟩
def t29096 : Card gx false := ⟨Group354.side29096,Group354.side29096_sound⟩
def t29097 : Card gx false := ⟨Group354.side29097,Group354.side29097_sound⟩
def t29098 : Card gx false := ⟨Group354.side29098,Group354.side29098_sound⟩
def t29099 : Card gx false := ⟨Group354.side29099,Group354.side29099_sound⟩
def t29100 : Card gy true := ⟨Group354.side29100,Group354.side29100_sound⟩
def t26450 : Card gy true := ⟨Group329.side26450,Group329.side26450_sound⟩
def t26451 : Card gy true := ⟨Group329.side26451,Group329.side26451_sound⟩
def t29101 : Card gx false := ⟨Group354.side29101,Group354.side29101_sound⟩
def t29102 : Card gx false := ⟨Group354.side29102,Group354.side29102_sound⟩
def t29103 : Card gx false := ⟨Group354.side29103,Group354.side29103_sound⟩
def t29104 : Card gx false := ⟨Group354.side29104,Group354.side29104_sound⟩
def t29105 : Card gx false := ⟨Group355.side29105,Group355.side29105_sound⟩
def t29106 : Card gx false := ⟨Group355.side29106,Group355.side29106_sound⟩
def t29107 : Card gx false := ⟨Group355.side29107,Group355.side29107_sound⟩
def t29108 : Card gx false := ⟨Group355.side29108,Group355.side29108_sound⟩
def t29109 : Card gx false := ⟨Group355.side29109,Group355.side29109_sound⟩
def t29110 : Card gx false := ⟨Group355.side29110,Group355.side29110_sound⟩
def t29111 : Card gx false := ⟨Group355.side29111,Group355.side29111_sound⟩
def t29112 : Card gx false := ⟨Group355.side29112,Group355.side29112_sound⟩
def t29113 : Card gx false := ⟨Group355.side29113,Group355.side29113_sound⟩
def t29114 : Card gx false := ⟨Group355.side29114,Group355.side29114_sound⟩
def t29115 : Card gx false := ⟨Group355.side29115,Group355.side29115_sound⟩
def t29116 : Card gx false := ⟨Group355.side29116,Group355.side29116_sound⟩
def t29117 : Card gx false := ⟨Group355.side29117,Group355.side29117_sound⟩
def t29118 : Card gx false := ⟨Group355.side29118,Group355.side29118_sound⟩
def t29119 : Card gx false := ⟨Group355.side29119,Group355.side29119_sound⟩
def t29120 : Card gx false := ⟨Group355.side29120,Group355.side29120_sound⟩
def t26464 : Card gy true := ⟨Group329.side26464,Group329.side26464_sound⟩
def t29121 : Card gx false := ⟨Group355.side29121,Group355.side29121_sound⟩
def t29122 : Card gx false := ⟨Group355.side29122,Group355.side29122_sound⟩
def t29123 : Card gx false := ⟨Group355.side29123,Group355.side29123_sound⟩
def t29124 : Card gx false := ⟨Group355.side29124,Group355.side29124_sound⟩
def t29125 : Card gx false := ⟨Group355.side29125,Group355.side29125_sound⟩
def t26470 : Card gy true := ⟨Group329.side26470,Group329.side26470_sound⟩
def t29126 : Card gx false := ⟨Group355.side29126,Group355.side29126_sound⟩
def t29127 : Card gx false := ⟨Group355.side29127,Group355.side29127_sound⟩
def t29128 : Card gx false := ⟨Group355.side29128,Group355.side29128_sound⟩
def t29129 : Card gx false := ⟨Group355.side29129,Group355.side29129_sound⟩
def t29130 : Card gx false := ⟨Group355.side29130,Group355.side29130_sound⟩
def t29131 : Card gx false := ⟨Group355.side29131,Group355.side29131_sound⟩
def t29132 : Card gx false := ⟨Group355.side29132,Group355.side29132_sound⟩
def t29133 : Card gx false := ⟨Group355.side29133,Group355.side29133_sound⟩
def t29134 : Card gx false := ⟨Group355.side29134,Group355.side29134_sound⟩
def t29135 : Card gx false := ⟨Group355.side29135,Group355.side29135_sound⟩
def t29136 : Card gx false := ⟨Group355.side29136,Group355.side29136_sound⟩
def t29137 : Card gx false := ⟨Group355.side29137,Group355.side29137_sound⟩
def t29138 : Card gx false := ⟨Group355.side29138,Group355.side29138_sound⟩
def t29139 : Card gx false := ⟨Group355.side29139,Group355.side29139_sound⟩
def t29140 : Card gx false := ⟨Group355.side29140,Group355.side29140_sound⟩
def t29141 : Card gx false := ⟨Group355.side29141,Group355.side29141_sound⟩
def t29142 : Card gx false := ⟨Group355.side29142,Group355.side29142_sound⟩
def t29143 : Card gx false := ⟨Group355.side29143,Group355.side29143_sound⟩
def t29144 : Card gx false := ⟨Group355.side29144,Group355.side29144_sound⟩
def t26536 : Card gy true := ⟨Group330.side26536,Group330.side26536_sound⟩
def t26537 : Card gy true := ⟨Group330.side26537,Group330.side26537_sound⟩
def t29145 : Card gx false := ⟨Group355.side29145,Group355.side29145_sound⟩
def t29146 : Card gx false := ⟨Group355.side29146,Group355.side29146_sound⟩
def t29147 : Card gx false := ⟨Group355.side29147,Group355.side29147_sound⟩
def t29148 : Card gx false := ⟨Group355.side29148,Group355.side29148_sound⟩
def t29149 : Card gx false := ⟨Group355.side29149,Group355.side29149_sound⟩
def t29150 : Card gx false := ⟨Group355.side29150,Group355.side29150_sound⟩
def t29151 : Card gx false := ⟨Group355.side29151,Group355.side29151_sound⟩
def t29152 : Card gx false := ⟨Group355.side29152,Group355.side29152_sound⟩
def t29153 : Card gx false := ⟨Group355.side29153,Group355.side29153_sound⟩
def t29154 : Card gx false := ⟨Group355.side29154,Group355.side29154_sound⟩
def t29155 : Card gx false := ⟨Group355.side29155,Group355.side29155_sound⟩
def t29156 : Card gx false := ⟨Group355.side29156,Group355.side29156_sound⟩
def t29157 : Card gx false := ⟨Group355.side29157,Group355.side29157_sound⟩
def t29158 : Card gx false := ⟨Group355.side29158,Group355.side29158_sound⟩
def t29159 : Card gx false := ⟨Group355.side29159,Group355.side29159_sound⟩
def t29160 : Card gx false := ⟨Group355.side29160,Group355.side29160_sound⟩
def t29161 : Card gx false := ⟨Group355.side29161,Group355.side29161_sound⟩
def t29162 : Card gx false := ⟨Group355.side29162,Group355.side29162_sound⟩
def t29163 : Card gy true := ⟨Group355.side29163,Group355.side29163_sound⟩
def t29164 : Card gx false := ⟨Group355.side29164,Group355.side29164_sound⟩
def t29165 : Card gx false := ⟨Group355.side29165,Group355.side29165_sound⟩
def t29166 : Card gx false := ⟨Group355.side29166,Group355.side29166_sound⟩
def t29167 : Card gx false := ⟨Group355.side29167,Group355.side29167_sound⟩
def t29168 : Card gx false := ⟨Group355.side29168,Group355.side29168_sound⟩
def t29169 : Card gx false := ⟨Group355.side29169,Group355.side29169_sound⟩
def t29170 : Card gx false := ⟨Group355.side29170,Group355.side29170_sound⟩
def t29171 : Card gx false := ⟨Group355.side29171,Group355.side29171_sound⟩
def t29172 : Card gx false := ⟨Group355.side29172,Group355.side29172_sound⟩
def t29173 : Card gx false := ⟨Group355.side29173,Group355.side29173_sound⟩
def t26515 : Card gy true := ⟨Group329.side26515,Group329.side26515_sound⟩
def t29174 : Card gx false := ⟨Group355.side29174,Group355.side29174_sound⟩
def t29175 : Card gx false := ⟨Group355.side29175,Group355.side29175_sound⟩
def t29176 : Card gx false := ⟨Group355.side29176,Group355.side29176_sound⟩
def t29177 : Card gx false := ⟨Group355.side29177,Group355.side29177_sound⟩
def t29178 : Card gx false := ⟨Group355.side29178,Group355.side29178_sound⟩
def t29179 : Card gy true := ⟨Group355.side29179,Group355.side29179_sound⟩
def t29180 : Card gy true := ⟨Group355.side29180,Group355.side29180_sound⟩
def t29181 : Card gx false := ⟨Group355.side29181,Group355.side29181_sound⟩
def t29182 : Card gx false := ⟨Group355.side29182,Group355.side29182_sound⟩
def t29183 : Card gx false := ⟨Group355.side29183,Group355.side29183_sound⟩
def t29184 : Card gx false := ⟨Group355.side29184,Group355.side29184_sound⟩
def t29185 : Card gy true := ⟨Group355.side29185,Group355.side29185_sound⟩
def t29186 : Card gy true := ⟨Group355.side29186,Group355.side29186_sound⟩
def t29187 : Card gx false := ⟨Group355.side29187,Group355.side29187_sound⟩
def t29188 : Card gx false := ⟨Group355.side29188,Group355.side29188_sound⟩
def t29189 : Card gx false := ⟨Group355.side29189,Group355.side29189_sound⟩
def t29190 : Card gx false := ⟨Group355.side29190,Group355.side29190_sound⟩
def t29191 : Card gx false := ⟨Group355.side29191,Group355.side29191_sound⟩
def t29192 : Card gx false := ⟨Group356.side29192,Group356.side29192_sound⟩
def t29193 : Card gx false := ⟨Group356.side29193,Group356.side29193_sound⟩
def t29194 : Card gx false := ⟨Group356.side29194,Group356.side29194_sound⟩
def t29195 : Card gx false := ⟨Group356.side29195,Group356.side29195_sound⟩
def t29196 : Card gy true := ⟨Group356.side29196,Group356.side29196_sound⟩
def t29197 : Card gy true := ⟨Group356.side29197,Group356.side29197_sound⟩
def t29198 : Card gx false := ⟨Group356.side29198,Group356.side29198_sound⟩
def t29199 : Card gy true := ⟨Group356.side29199,Group356.side29199_sound⟩
def t29200 : Card gy true := ⟨Group356.side29200,Group356.side29200_sound⟩
def t29201 : Card gx false := ⟨Group356.side29201,Group356.side29201_sound⟩
def t29202 : Card gx false := ⟨Group356.side29202,Group356.side29202_sound⟩
def t29203 : Card gx false := ⟨Group356.side29203,Group356.side29203_sound⟩
def t29204 : Card gx false := ⟨Group356.side29204,Group356.side29204_sound⟩
def t29205 : Card gx false := ⟨Group356.side29205,Group356.side29205_sound⟩
def t29206 : Card gx false := ⟨Group356.side29206,Group356.side29206_sound⟩
def t29207 : Card gx false := ⟨Group356.side29207,Group356.side29207_sound⟩
def t29208 : Card gx false := ⟨Group356.side29208,Group356.side29208_sound⟩
def t29209 : Card gx false := ⟨Group356.side29209,Group356.side29209_sound⟩
def t29210 : Card gx false := ⟨Group356.side29210,Group356.side29210_sound⟩
def t29211 : Card gx false := ⟨Group356.side29211,Group356.side29211_sound⟩
def t29212 : Card gx false := ⟨Group356.side29212,Group356.side29212_sound⟩
def t29213 : Card gx false := ⟨Group356.side29213,Group356.side29213_sound⟩
def t29214 : Card gx false := ⟨Group356.side29214,Group356.side29214_sound⟩
def t29215 : Card gx false := ⟨Group356.side29215,Group356.side29215_sound⟩
def t29216 : Card gx false := ⟨Group356.side29216,Group356.side29216_sound⟩
def t29217 : Card gx false := ⟨Group356.side29217,Group356.side29217_sound⟩
def t29218 : Card gx false := ⟨Group356.side29218,Group356.side29218_sound⟩
def t29219 : Card gx false := ⟨Group356.side29219,Group356.side29219_sound⟩
def t29220 : Card gx false := ⟨Group356.side29220,Group356.side29220_sound⟩
def t29221 : Card gx false := ⟨Group356.side29221,Group356.side29221_sound⟩
def t29222 : Card gx false := ⟨Group356.side29222,Group356.side29222_sound⟩
def t29223 : Card gx false := ⟨Group356.side29223,Group356.side29223_sound⟩
def t29224 : Card gx false := ⟨Group356.side29224,Group356.side29224_sound⟩
def t29225 : Card gx false := ⟨Group356.side29225,Group356.side29225_sound⟩
def t29226 : Card gx false := ⟨Group356.side29226,Group356.side29226_sound⟩
def t29227 : Card gy true := ⟨Group356.side29227,Group356.side29227_sound⟩
def t29228 : Card gy true := ⟨Group356.side29228,Group356.side29228_sound⟩
def t29229 : Card gy true := ⟨Group356.side29229,Group356.side29229_sound⟩
def t29230 : Card gy true := ⟨Group356.side29230,Group356.side29230_sound⟩
def t29231 : Card gy true := ⟨Group356.side29231,Group356.side29231_sound⟩
def t29232 : Card gy true := ⟨Group356.side29232,Group356.side29232_sound⟩
def t29233 : Card gy true := ⟨Group356.side29233,Group356.side29233_sound⟩
def t29234 : Card gy true := ⟨Group356.side29234,Group356.side29234_sound⟩
def t29235 : Card gy true := ⟨Group356.side29235,Group356.side29235_sound⟩
def t29236 : Card gy true := ⟨Group356.side29236,Group356.side29236_sound⟩
def t29237 : Card gx false := ⟨Group356.side29237,Group356.side29237_sound⟩
def t29238 : Card gx false := ⟨Group356.side29238,Group356.side29238_sound⟩
def t26556 : Card gy true := ⟨Group330.side26556,Group330.side26556_sound⟩
def t29239 : Card gx false := ⟨Group356.side29239,Group356.side29239_sound⟩
def t29240 : Card gx false := ⟨Group356.side29240,Group356.side29240_sound⟩
def t29241 : Card gx false := ⟨Group356.side29241,Group356.side29241_sound⟩
def t29242 : Card gx false := ⟨Group356.side29242,Group356.side29242_sound⟩
def t29243 : Card gx false := ⟨Group356.side29243,Group356.side29243_sound⟩
def t29244 : Card gx false := ⟨Group356.side29244,Group356.side29244_sound⟩
def t29245 : Card gx false := ⟨Group356.side29245,Group356.side29245_sound⟩
def t29246 : Card gx false := ⟨Group356.side29246,Group356.side29246_sound⟩
def t29247 : Card gx false := ⟨Group356.side29247,Group356.side29247_sound⟩
def t29248 : Card gx false := ⟨Group356.side29248,Group356.side29248_sound⟩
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
def t26582 : Card gy true := ⟨Group330.side26582,Group330.side26582_sound⟩
def t26583 : Card gy true := ⟨Group330.side26583,Group330.side26583_sound⟩
def t29261 : Card gx false := ⟨Group356.side29261,Group356.side29261_sound⟩
def t29262 : Card gx false := ⟨Group356.side29262,Group356.side29262_sound⟩
def t29263 : Card gx false := ⟨Group356.side29263,Group356.side29263_sound⟩
def t29264 : Card gx false := ⟨Group356.side29264,Group356.side29264_sound⟩
def t29265 : Card gx false := ⟨Group356.side29265,Group356.side29265_sound⟩
def t29266 : Card gx false := ⟨Group356.side29266,Group356.side29266_sound⟩
def t29267 : Card gx false := ⟨Group356.side29267,Group356.side29267_sound⟩
def t29268 : Card gx false := ⟨Group356.side29268,Group356.side29268_sound⟩
def t29269 : Card gx false := ⟨Group356.side29269,Group356.side29269_sound⟩
def t29270 : Card gx false := ⟨Group356.side29270,Group356.side29270_sound⟩
def t29271 : Card gx false := ⟨Group356.side29271,Group356.side29271_sound⟩
def t29272 : Card gx false := ⟨Group356.side29272,Group356.side29272_sound⟩
def t29273 : Card gx false := ⟨Group356.side29273,Group356.side29273_sound⟩
def t29274 : Card gx false := ⟨Group356.side29274,Group356.side29274_sound⟩
def t29275 : Card gx false := ⟨Group356.side29275,Group356.side29275_sound⟩
def t29276 : Card gx false := ⟨Group356.side29276,Group356.side29276_sound⟩
def t29277 : Card gx false := ⟨Group356.side29277,Group356.side29277_sound⟩
def t29278 : Card gx false := ⟨Group356.side29278,Group356.side29278_sound⟩
def t29279 : Card gx false := ⟨Group356.side29279,Group356.side29279_sound⟩
def t29280 : Card gx false := ⟨Group356.side29280,Group356.side29280_sound⟩
def t29281 : Card gx false := ⟨Group356.side29281,Group356.side29281_sound⟩
def t29282 : Card gx false := ⟨Group356.side29282,Group356.side29282_sound⟩
def t29283 : Card gx false := ⟨Group356.side29283,Group356.side29283_sound⟩
def t29284 : Card gx false := ⟨Group356.side29284,Group356.side29284_sound⟩
def t29285 : Card gx false := ⟨Group356.side29285,Group356.side29285_sound⟩
def t29286 : Card gx false := ⟨Group356.side29286,Group356.side29286_sound⟩
def t29287 : Card gx false := ⟨Group356.side29287,Group356.side29287_sound⟩
def t29288 : Card gx false := ⟨Group356.side29288,Group356.side29288_sound⟩
def t29289 : Card gx false := ⟨Group356.side29289,Group356.side29289_sound⟩
def t29290 : Card gx false := ⟨Group356.side29290,Group356.side29290_sound⟩
def t29291 : Card gx false := ⟨Group356.side29291,Group356.side29291_sound⟩
def t29292 : Card gx false := ⟨Group356.side29292,Group356.side29292_sound⟩
def t29293 : Card gx false := ⟨Group356.side29293,Group356.side29293_sound⟩
def t29294 : Card gx false := ⟨Group356.side29294,Group356.side29294_sound⟩
def t29295 : Card gx false := ⟨Group356.side29295,Group356.side29295_sound⟩
def t29296 : Card gx false := ⟨Group356.side29296,Group356.side29296_sound⟩
def t29297 : Card gx false := ⟨Group356.side29297,Group356.side29297_sound⟩
def t29298 : Card gx false := ⟨Group356.side29298,Group356.side29298_sound⟩
def t29299 : Card gx false := ⟨Group356.side29299,Group356.side29299_sound⟩
def t29300 : Card gx false := ⟨Group356.side29300,Group356.side29300_sound⟩
def t29301 : Card gx false := ⟨Group356.side29301,Group356.side29301_sound⟩
def t29302 : Card gx false := ⟨Group356.side29302,Group356.side29302_sound⟩
def t29303 : Card gx false := ⟨Group356.side29303,Group356.side29303_sound⟩
def t29304 : Card gx false := ⟨Group357.side29304,Group357.side29304_sound⟩
def t29305 : Card gx false := ⟨Group357.side29305,Group357.side29305_sound⟩
def t26274 : Card gy true := ⟨Group327.side26274,Group327.side26274_sound⟩
def t26275 : Card gy true := ⟨Group327.side26275,Group327.side26275_sound⟩
def t29306 : Card gx false := ⟨Group357.side29306,Group357.side29306_sound⟩
def t29307 : Card gx false := ⟨Group357.side29307,Group357.side29307_sound⟩
def t29308 : Card gx false := ⟨Group357.side29308,Group357.side29308_sound⟩
def t29309 : Card gx false := ⟨Group357.side29309,Group357.side29309_sound⟩
def t29310 : Card gx false := ⟨Group357.side29310,Group357.side29310_sound⟩
def t29311 : Card gx false := ⟨Group357.side29311,Group357.side29311_sound⟩
def t29312 : Card gx false := ⟨Group357.side29312,Group357.side29312_sound⟩
def t29313 : Card gx false := ⟨Group357.side29313,Group357.side29313_sound⟩
def t29314 : Card gx false := ⟨Group357.side29314,Group357.side29314_sound⟩
def t29315 : Card gx false := ⟨Group357.side29315,Group357.side29315_sound⟩
def t29316 : Card gx false := ⟨Group357.side29316,Group357.side29316_sound⟩
def t29317 : Card gx false := ⟨Group357.side29317,Group357.side29317_sound⟩
def t26639 : Card gy true := ⟨Group330.side26639,Group330.side26639_sound⟩
def t26640 : Card gy true := ⟨Group330.side26640,Group330.side26640_sound⟩
def t29318 : Card gx false := ⟨Group357.side29318,Group357.side29318_sound⟩
def t29319 : Card gx false := ⟨Group357.side29319,Group357.side29319_sound⟩
def t29320 : Card gx false := ⟨Group357.side29320,Group357.side29320_sound⟩
def t29321 : Card gx false := ⟨Group357.side29321,Group357.side29321_sound⟩
def t29322 : Card gx false := ⟨Group357.side29322,Group357.side29322_sound⟩
def t29323 : Card gx false := ⟨Group357.side29323,Group357.side29323_sound⟩
def t29324 : Card gx false := ⟨Group357.side29324,Group357.side29324_sound⟩
def t29325 : Card gx false := ⟨Group357.side29325,Group357.side29325_sound⟩
def t29326 : Card gx false := ⟨Group357.side29326,Group357.side29326_sound⟩
def t29327 : Card gx false := ⟨Group357.side29327,Group357.side29327_sound⟩
def t29328 : Card gx false := ⟨Group357.side29328,Group357.side29328_sound⟩
def t29329 : Card gx false := ⟨Group357.side29329,Group357.side29329_sound⟩
def t29330 : Card gx false := ⟨Group357.side29330,Group357.side29330_sound⟩
def t29331 : Card gx false := ⟨Group357.side29331,Group357.side29331_sound⟩
def t29332 : Card gx false := ⟨Group357.side29332,Group357.side29332_sound⟩
def t29333 : Card gx false := ⟨Group357.side29333,Group357.side29333_sound⟩
def t29334 : Card gx false := ⟨Group357.side29334,Group357.side29334_sound⟩
def t29335 : Card gx false := ⟨Group357.side29335,Group357.side29335_sound⟩
def t29336 : Card gx false := ⟨Group357.side29336,Group357.side29336_sound⟩
def t29337 : Card gx false := ⟨Group357.side29337,Group357.side29337_sound⟩
def t29338 : Card gx false := ⟨Group357.side29338,Group357.side29338_sound⟩
def t29339 : Card gx false := ⟨Group357.side29339,Group357.side29339_sound⟩
def t29340 : Card gx false := ⟨Group357.side29340,Group357.side29340_sound⟩
def t29341 : Card gx false := ⟨Group357.side29341,Group357.side29341_sound⟩
def t29342 : Card gx false := ⟨Group357.side29342,Group357.side29342_sound⟩
def t29343 : Card gx false := ⟨Group357.side29343,Group357.side29343_sound⟩
def t29344 : Card gx false := ⟨Group357.side29344,Group357.side29344_sound⟩
def t29345 : Card gx false := ⟨Group357.side29345,Group357.side29345_sound⟩
def t29346 : Card gx false := ⟨Group357.side29346,Group357.side29346_sound⟩
def t29347 : Card gx false := ⟨Group357.side29347,Group357.side29347_sound⟩
def t29348 : Card gx false := ⟨Group357.side29348,Group357.side29348_sound⟩
def t29349 : Card gx false := ⟨Group357.side29349,Group357.side29349_sound⟩
def t26659 : Card gy true := ⟨Group331.side26659,Group331.side26659_sound⟩
def t26660 : Card gy true := ⟨Group331.side26660,Group331.side26660_sound⟩
def t29350 : Card gx false := ⟨Group357.side29350,Group357.side29350_sound⟩
def t29351 : Card gx false := ⟨Group357.side29351,Group357.side29351_sound⟩
def t29352 : Card gx false := ⟨Group357.side29352,Group357.side29352_sound⟩
def t29353 : Card gx false := ⟨Group357.side29353,Group357.side29353_sound⟩
def t29354 : Card gx false := ⟨Group357.side29354,Group357.side29354_sound⟩
def t29355 : Card gx false := ⟨Group357.side29355,Group357.side29355_sound⟩
def t29356 : Card gx false := ⟨Group357.side29356,Group357.side29356_sound⟩
def t29357 : Card gx false := ⟨Group357.side29357,Group357.side29357_sound⟩
def t29358 : Card gx false := ⟨Group357.side29358,Group357.side29358_sound⟩
def t29359 : Card gx false := ⟨Group357.side29359,Group357.side29359_sound⟩
def t29360 : Card gx false := ⟨Group357.side29360,Group357.side29360_sound⟩
def t29361 : Card gx false := ⟨Group357.side29361,Group357.side29361_sound⟩
def t29362 : Card gx false := ⟨Group357.side29362,Group357.side29362_sound⟩
def t29363 : Card gy true := ⟨Group357.side29363,Group357.side29363_sound⟩
def t29364 : Card gy true := ⟨Group357.side29364,Group357.side29364_sound⟩
def t29365 : Card gy true := ⟨Group357.side29365,Group357.side29365_sound⟩
def t29366 : Card gy true := ⟨Group357.side29366,Group357.side29366_sound⟩
def t29367 : Card gx false := ⟨Group357.side29367,Group357.side29367_sound⟩
def t29368 : Card gx false := ⟨Group357.side29368,Group357.side29368_sound⟩
def t29369 : Card gx false := ⟨Group357.side29369,Group357.side29369_sound⟩
def t29370 : Card gx false := ⟨Group357.side29370,Group357.side29370_sound⟩
def t29371 : Card gy true := ⟨Group357.side29371,Group357.side29371_sound⟩
def t29372 : Card gy true := ⟨Group357.side29372,Group357.side29372_sound⟩
def t29373 : Card gx false := ⟨Group357.side29373,Group357.side29373_sound⟩
def t29374 : Card gx false := ⟨Group357.side29374,Group357.side29374_sound⟩
def t29375 : Card gx false := ⟨Group358.side29375,Group358.side29375_sound⟩
def t29376 : Card gx false := ⟨Group358.side29376,Group358.side29376_sound⟩
def t29377 : Card gy true := ⟨Group358.side29377,Group358.side29377_sound⟩
def t29378 : Card gy true := ⟨Group358.side29378,Group358.side29378_sound⟩
def t29379 : Card gx false := ⟨Group358.side29379,Group358.side29379_sound⟩
def t29380 : Card gy true := ⟨Group358.side29380,Group358.side29380_sound⟩
def t29381 : Card gy true := ⟨Group358.side29381,Group358.side29381_sound⟩
def t29382 : Card gx false := ⟨Group358.side29382,Group358.side29382_sound⟩
def t29383 : Card gx false := ⟨Group358.side29383,Group358.side29383_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t28856 t26155)
(.right false 309375000000000000000000000
(.stop 95 t28856 t26156)
(.left false 125000000000000000000000000
(.stop 63 t28857 t26158)
(.stop 95 t28858 t26158))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t28859 t26155)
(.right false 103125000000000000000000000
(.stop 63 t28860 t26192)
(.stop 95 t28860 t26193)))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28862 t26156)
(.stop 63 t28861 t26156))
(.right true 213750000000000000000000000
(.stop 63 t28859 t26163)
(.left true 213750000000000000000000000
(.stop 63 t28862 t26162)
(.stop 95 t28861 t26162))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28864 t26156)
(.right true 213750000000000000000000000
(.stop 63 t28863 t26200)
(.stop 95 t28863 t26199)))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28864 t26163)
(.stop 95 t28863 t26163))
(.left true 213750000000000000000000000
(.stop 95 t28864 t26162)
(.stop 95 t28863 t26162)))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28857 t26166)
(.right true 213750000000000000000000000
(.stop 63 t28857 t26168)
(.stop 63 t28857 t26167)))
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28858 t26173)
(.stop 63 t28858 t26168))
(.right false 515625000000000000000000000
(.stop 95 t28858 t26169)
(.left false 187500000000000000000000000
(.stop 63 t28865 t26167)
(.stop 95 t28866 t26167)))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28859 t26173)
(.left true 213750000000000000000000000
(.stop 63 t28862 t26168)
(.stop 95 t28861 t26168)))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28862 t26169)
(.stop 95 t28861 t26169))
(.left true 213750000000000000000000000
(.stop 95 t28862 t26167)
(.left false 312500000000000000000000000
(.stop 95 t28867 t26167)
(.stop 95 t28868 t26167)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28860 t26175)
(.left true 213750000000000000000000000
(.stop 95 t28864 t26174)
(.stop 159 t28863 t26174)))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28864 t26169)
(.stop 127 t28863 t26169))
(.left true 213750000000000000000000000
(.stop 127 t28864 t26167)
(.left false 437500000000000000000000000
(.stop 95 t28869 t26167)
(.stop 95 t28870 t26167)))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28857 t26178)
(.right false 721875000000000000000000000
(.stop 95 t28857 t26176)
(.stop 95 t28857 t26177)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t28858 t26186)
(.stop 63 t28858 t26185))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t28865 t26176)
(.stop 95 t28866 t26176))
(.left false 187500000000000000000000000
(.stop 95 t28865 t26177)
(.stop 95 t28866 t26177)))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28859 t26186)
(.left true 213750000000000000000000000
(.stop 63 t28862 t26185)
(.stop 95 t28861 t26185)))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28872 t26176)
(.stop 95 t28871 t26176))
(.left true 124687500000000000000000000
(.stop 95 t28872 t26177)
(.stop 95 t28871 t26177)))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t28867 t26176)
(.stop 95 t28868 t26176))
(.left false 312500000000000000000000000
(.stop 95 t28867 t26177)
(.stop 95 t28868 t26177)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28860 t26186)
(.left true 213750000000000000000000000
(.stop 95 t28864 t26185)
(.stop 95 t28863 t26185)))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28874 t26176)
(.stop 95 t28873 t26176))
(.left true 124687500000000000000000000
(.stop 95 t28874 t26177)
(.stop 95 t28873 t26177)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t28869 t26176)
(.stop 127 t28870 t26176))
(.left false 437500000000000000000000000
(.stop 127 t28869 t26177)
(.stop 127 t28870 t26177)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t28875 t26192)
(.left true 213750000000000000000000000
(.stop 63 t28877 t26193)
(.stop 95 t28876 t26193)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28879 t26192)
(.stop 63 t28878 t26192))
(.left true 213750000000000000000000000
(.stop 63 t28879 t26193)
(.stop 95 t28878 t26193))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28877 t26156)
(.right true 213750000000000000000000000
(.stop 95 t28876 t26200)
(.stop 95 t28876 t26199)))
(.left true 213750000000000000000000000
(.stop 95 t28879 t26156)
(.right true 213750000000000000000000000
(.stop 95 t28878 t26200)
(.stop 95 t28878 t26199))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28877 t26163)
(.stop 95 t28877 t26162))
(.right true 213750000000000000000000000
(.stop 63 t28879 t26163)
(.stop 95 t28879 t26162)))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28876 t26163)
(.stop 127 t28876 t26162))
(.right true 213750000000000000000000000
(.stop 95 t28878 t26163)
(.right false 360937500000000000000000000
(.stop 95 t28878 t26532)
(.stop 95 t28878 t26533)))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28881 t26192)
(.stop 63 t28880 t26192))
(.left true 213750000000000000000000000
(.stop 63 t28881 t26193)
(.stop 127 t28880 t26193)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28883 t26192)
(.stop 63 t28882 t26192))
(.left true 213750000000000000000000000
(.stop 63 t28883 t26193)
(.right true 213750000000000000000000000
(.stop 95 t28882 t28885)
(.stop 95 t28882 t28884)))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28887 t26156)
(.stop 95 t28886 t26156))
(.left true 124687500000000000000000000
(.stop 63 t28889 t26156)
(.stop 95 t28888 t26156)))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28880 t26200)
(.right false 257812500000000000000000000
(.stop 95 t28880 t26534)
(.stop 95 t28880 t26535)))
(.right true 213750000000000000000000000
(.stop 95 t28882 t26200)
(.right false 257812500000000000000000000
(.stop 95 t28882 t26534)
(.stop 95 t28882 t26535)))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28881 t26163)
(.stop 95 t28881 t26162))
(.right true 213750000000000000000000000
(.stop 63 t28883 t26163)
(.stop 95 t28883 t26162)))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t28880 t26163)
(.stop 159 t28882 t26163))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t28880 t26532)
(.stop 127 t28880 t26533))
(.right false 360937500000000000000000000
(.stop 95 t28882 t26532)
(.stop 127 t28882 t26533))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28877 t26173)
(.stop 95 t28877 t26168))
(.right true 124687500000000000000000000
(.stop 95 t28876 t26175)
(.right false 515625000000000000000000000
(.stop 95 t28876 t26436)
(.stop 95 t28876 t26437))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28879 t26173)
(.stop 95 t28879 t26168))
(.right true 124687500000000000000000000
(.stop 95 t28878 t26175)
(.right false 515625000000000000000000000
(.stop 95 t28878 t26436)
(.stop 95 t28878 t26437)))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t28877 t26169)
(.stop 127 t28879 t26169))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28893 t26167)
(.stop 95 t28892 t26167))
(.left true 124687500000000000000000000
(.stop 63 t28895 t26167)
(.stop 95 t28894 t26167))))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t28876 t26222)
(.stop 127 t28876 t26221))
(.right true 267187500000000000000000000
(.stop 127 t28876 t26208)
(.stop 159 t28876 t26207)))
(.right false 515625000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28878 t26222)
(.left true 267187500000000000000000000
(.stop 95 t28891 t26221)
(.stop 127 t28890 t26221)))
(.right true 267187500000000000000000000
(.stop 127 t28878 t26208)
(.left true 267187500000000000000000000
(.stop 95 t28891 t26207)
(.stop 127 t28890 t26207)))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28877 t26186)
(.stop 95 t28877 t26185))
(.right true 124687500000000000000000000
(.stop 63 t28879 t26186)
(.stop 95 t28879 t26185)))
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28876 t26186)
(.stop 95 t28876 t26185))
(.right true 124687500000000000000000000
(.stop 95 t28878 t26186)
(.stop 95 t28878 t26185))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t28898 t26176)
(.left false 625000000000000000000000000
(.stop 95 t28893 t26177)
(.stop 95 t28895 t26177)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28892 t26176)
(.stop 95 t28892 t26177))
(.right false 721875000000000000000000000
(.stop 95 t28894 t26176)
(.stop 95 t28894 t26177))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28876 t26212)
(.left true 267187500000000000000000000
(.stop 127 t28897 t26211)
(.stop 127 t28896 t26211)))
(.right true 267187500000000000000000000
(.stop 127 t28876 t26216)
(.left true 267187500000000000000000000
(.stop 127 t28897 t26214)
(.stop 127 t28896 t26214))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t28878 t26212)
(.left true 267187500000000000000000000
(.stop 95 t28891 t26211)
(.stop 127 t28890 t26211)))
(.right true 267187500000000000000000000
(.stop 95 t28878 t26216)
(.left true 267187500000000000000000000
(.stop 95 t28891 t26214)
(.stop 127 t28890 t26214))))))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28881 t26173)
(.stop 95 t28881 t26168))
(.right true 124687500000000000000000000
(.stop 63 t28883 t26175)
(.right false 515625000000000000000000000
(.stop 63 t28883 t26436)
(.stop 95 t28883 t26437))))
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28880 t26175)
(.right false 515625000000000000000000000
(.stop 95 t28880 t26436)
(.stop 95 t28880 t26437)))
(.right true 124687500000000000000000000
(.stop 95 t28882 t26175)
(.right false 515625000000000000000000000
(.stop 95 t28882 t26436)
(.stop 95 t28882 t26437)))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28887 t26169)
(.stop 95 t28886 t26169))
(.left true 124687500000000000000000000
(.stop 63 t28889 t26169)
(.stop 95 t28888 t26169)))
(.left true 124687500000000000000000000
(.stop 95 t28903 t26167)
(.left false 875000000000000000000000000
(.stop 95 t28886 t26167)
(.stop 95 t28888 t26167))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28880 t26222)
(.left true 267187500000000000000000000
(.stop 95 t28900 t26221)
(.stop 127 t28899 t26221)))
(.right true 267187500000000000000000000
(.stop 127 t28882 t26222)
(.left true 267187500000000000000000000
(.stop 95 t28902 t26221)
(.stop 127 t28901 t26221))))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28880 t26208)
(.left true 267187500000000000000000000
(.stop 95 t28900 t26207)
(.stop 127 t28899 t26207)))
(.right true 267187500000000000000000000
(.stop 95 t28882 t26208)
(.left true 267187500000000000000000000
(.stop 95 t28902 t26207)
(.stop 127 t28901 t26207)))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t28881 t26186)
(.stop 95 t28881 t26185))
(.right true 124687500000000000000000000
(.stop 63 t28883 t26186)
(.stop 95 t28883 t26185)))
(.right true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t28880 t26186)
(.stop 95 t28882 t26186))
(.left false 875000000000000000000000000
(.stop 127 t28880 t26185)
(.stop 127 t28882 t26185))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t28887 t26176)
(.stop 95 t28889 t26176))
(.left false 875000000000000000000000000
(.stop 95 t28887 t26177)
(.stop 95 t28889 t26177)))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28886 t26176)
(.stop 95 t28886 t26177))
(.right false 721875000000000000000000000
(.stop 95 t28888 t26176)
(.stop 95 t28888 t26177))))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28880 t26212)
(.stop 95 t28880 t26216))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t28900 t26211)
(.stop 127 t28899 t26211))
(.left true 267187500000000000000000000
(.stop 95 t28900 t26214)
(.stop 127 t28899 t26214))))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t28882 t26212)
(.stop 95 t28882 t26216))
(.left true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28902 t26211)
(.stop 95 t28902 t26214))
(.right false 721875000000000000000000000
(.stop 127 t28901 t26211)
(.stop 95 t28901 t26214)))))))))))

theorem tree11_ok : Route.test 92 359 61374882025406 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t28856 t26233)
(.right false 309375000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t28857 t26234)
(.stop 63 t28858 t26234))
(.left false 125000000000000000000000000
(.stop 63 t28857 t26235)
(.left false 187500000000000000000000000
(.stop 63 t28865 t26235)
(.stop 95 t28866 t26235)))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.right false 103125000000000000000000000
(.stop 47 t28859 t26236)
(.stop 63 t28859 t26237))
(.right false 103125000000000000000000000
(.stop 63 t28860 t26236)
(.left true 213750000000000000000000000
(.stop 63 t28864 t26237)
(.stop 63 t28863 t26237))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28862 t26234)
(.stop 95 t28861 t26234))
(.left true 213750000000000000000000000
(.stop 95 t28862 t26235)
(.left false 312500000000000000000000000
(.stop 95 t28867 t26235)
(.stop 127 t28868 t26235))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28864 t26234)
(.right false 257812500000000000000000000
(.stop 95 t28863 t26334)
(.stop 95 t28863 t26335)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28874 t26235)
(.stop 95 t28873 t26235))
(.right false 360937500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t28869 t26238)
(.stop 95 t28870 t26238))
(.left false 437500000000000000000000000
(.stop 95 t28869 t26239)
(.stop 127 t28870 t26239))))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28857 t26240)
(.left false 62500000000000000000000000
(.stop 95 t28904 t26242)
(.stop 95 t28905 t26242)))
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t28865 t26240)
(.left true 213750000000000000000000000
(.stop 95 t28907 t26240)
(.stop 95 t28906 t26240)))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t28865 t26244)
(.left true 213750000000000000000000000
(.stop 95 t28909 t26245)
(.stop 95 t28908 t26245)))
(.left true 213750000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t28907 t26244)
(.stop 95 t28907 t26245))
(.right false 567187500000000000000000000
(.stop 95 t28906 t26244)
(.stop 159 t28906 t26245))))))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28872 t26240)
(.left false 312500000000000000000000000
(.stop 95 t28910 t26240)
(.stop 95 t28911 t26240)))
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t28867 t26336)
(.stop 95 t28867 t26337))
(.right false 464062500000000000000000000
(.stop 95 t28868 t26336)
(.stop 127 t28868 t26337))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28872 t26242)
(.left false 312500000000000000000000000
(.stop 127 t28910 t26242)
(.stop 127 t28911 t26242)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t28867 t26244)
(.left false 281250000000000000000000000
(.stop 127 t28912 t26245)
(.stop 127 t28913 t26245)))
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t28915 t26244)
(.stop 127 t28914 t26244))
(.left true 267187500000000000000000000
(.stop 127 t28915 t26245)
(.stop 191 t28914 t26245))))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28874 t26240)
(.right false 464062500000000000000000000
(.stop 95 t28873 t26336)
(.stop 95 t28873 t26337)))
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t28869 t26336)
(.stop 159 t28869 t26337))
(.right false 464062500000000000000000000
(.stop 191 t28870 t26336)
(.left true 267187500000000000000000000
(.stop 127 t28917 t26337)
(.stop 159 t28916 t26337)))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28874 t26242)
(.left false 437500000000000000000000000
(.stop 159 t28920 t26242)
(.stop 127 t28921 t26242)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t28919 t26244)
(.stop 159 t28918 t26244))
(.left true 267187500000000000000000000
(.stop 127 t28919 t26245)
(.stop 159 t28918 t26245)))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t28917 t26244)
(.stop 127 t28917 t26245))
(.right false 567187500000000000000000000
(.stop 159 t28916 t26244)
(.stop 159 t28916 t26245))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t28904 t26254)
(.stop 95 t28904 t26255))
(.right false 670312500000000000000000000
(.stop 95 t28905 t26254)
(.left true 213750000000000000000000000
(.stop 95 t28923 t26255)
(.stop 127 t28922 t26255))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t28904 t26259)
(.left false 31250000000000000000000000
(.stop 95 t28924 t26261)
(.stop 95 t28925 t26261)))
(.right false 773437500000000000000000000
(.left true 213750000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t28928 t26259)
(.stop 95 t28929 t26259))
(.left false 93750000000000000000000000
(.stop 95 t28926 t26259)
(.right true 298750000000000000000000000
(.stop 63 t28927 t26287)
(.stop 127 t28927 t26288))))
(.left true 213750000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t28928 t26261)
(.left true 124687500000000000000000000
(.stop 95 t28931 t26261)
(.stop 95 t28930 t26261)))
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t28926 t26262)
(.stop 127 t28926 t26303))
(.right true 298750000000000000000000000
(.stop 63 t28927 t26262)
(.right false 799218750000000000000000000
(.stop 127 t28927 t26263)
(.right true 315937500000000000000000000
(.stop 95 t28927 t26264)
(.stop 127 t28927 t26265)))))))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t28909 t26254)
(.left true 124687500000000000000000000
(.stop 95 t28937 t26255)
(.stop 95 t28936 t26255)))
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t28932 t26254)
(.stop 95 t28933 t26254))
(.left false 156250000000000000000000000
(.stop 127 t28932 t26255)
(.right true 298750000000000000000000000
(.stop 95 t28933 t28934)
(.stop 159 t28933 t28935)))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28943 t26285)
(.right false 670312500000000000000000000
(.stop 95 t28942 t26254)
(.stop 127 t28942 t26255)))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t28938 t26254)
(.stop 159 t28939 t26254))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28938 t28934)
(.right false 696093750000000000000000000
(.stop 127 t28938 t28940)
(.stop 127 t28938 t28941)))
(.right true 298750000000000000000000000
(.stop 95 t28939 t28934)
(.right false 696093750000000000000000000
(.stop 127 t28939 t28940)
(.stop 255 t28939 t28941)))))))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 773437500000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28937 t26259)
(.stop 127 t28936 t26259))
(.left true 124687500000000000000000000
(.stop 95 t28937 t26261)
(.left false 156250000000000000000000000
(.stop 127 t28958 t26261)
(.stop 127 t28959 t26261))))
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28932 t26287)
(.right false 747656250000000000000000000
(.stop 127 t28932 t28944)
(.stop 159 t28932 t28945)))
(.right true 298750000000000000000000000
(.stop 95 t28933 t26287)
(.right false 747656250000000000000000000
(.stop 159 t28933 t28944)
(.right true 315937500000000000000000000
(.stop 95 t28933 t28946)
(.left false 171875000000000000000000000
(.stop 127 t28947 t28948)
(.stop 127 t28949 t28948))))))
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28932 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t28932 t26293)
(.left false 140625000000000000000000000
(.stop 127 t28950 t26294)
(.stop 127 t28951 t26294)))
(.right true 315937500000000000000000000
(.stop 95 t28932 t26264)
(.left false 140625000000000000000000000
(.stop 127 t28950 t26265)
(.left true 267187500000000000000000000
(.stop 127 t28953 t26265)
(.stop 127 t28952 t26265))))))
(.right true 298750000000000000000000000
(.stop 95 t28933 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t28933 t26293)
(.left false 171875000000000000000000000
(.stop 159 t28947 t26294)
(.left true 267187500000000000000000000
(.stop 127 t28955 t26294)
(.stop 127 t28954 t26294))))
(.right true 315937500000000000000000000
(.stop 95 t28933 t26264)
(.left false 171875000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t28957 t26265)
(.stop 159 t28956 t26265))
(.left true 267187500000000000000000000
(.stop 127 t28955 t26265)
(.stop 159 t28954 t26265)))))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t28943 t26259)
(.stop 95 t28943 t26261))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t28968 t26259)
(.stop 127 t28969 t26259))
(.left false 218750000000000000000000000
(.stop 127 t28968 t26261)
(.stop 127 t28969 t26261))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28938 t26287)
(.right false 747656250000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t28938 t28960)
(.stop 127 t28938 t28961))
(.right true 315937500000000000000000000
(.stop 95 t28938 t28946)
(.left true 267187500000000000000000000
(.stop 127 t28963 t28948)
(.stop 159 t28962 t28948)))))
(.right true 298750000000000000000000000
(.stop 95 t28939 t26287)
(.left true 267187500000000000000000000
(.right false 747656250000000000000000000
(.stop 127 t28965 t28944)
(.stop 127 t28965 t28945))
(.right false 747656250000000000000000000
(.stop 159 t28964 t28944)
(.right true 315937500000000000000000000
(.stop 95 t28964 t28946)
(.stop 159 t28964 t28948))))))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28938 t26262)
(.right false 799218750000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t28963 t26263)
(.right true 315937500000000000000000000
(.stop 95 t28962 t26293)
(.left false 203125000000000000000000000
(.stop 127 t28966 t26294)
(.stop 127 t28967 t26294))))
(.left true 267187500000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t28963 t26264)
(.stop 127 t28963 t26265))
(.right true 315937500000000000000000000
(.stop 95 t28962 t26264)
(.left false 203125000000000000000000000
(.stop 159 t28966 t26265)
(.stop 159 t28967 t26265))))))
(.right true 298750000000000000000000000
(.stop 95 t28939 t26262)
(.left true 267187500000000000000000000
(.right false 799218750000000000000000000
(.stop 159 t28965 t26263)
(.stop 159 t28965 t26276))
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t28964 t26293)
(.stop 159 t28964 t26294))
(.right true 315937500000000000000000000
(.stop 95 t28964 t26264)
(.stop 159 t28964 t26265)))))))))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t28872 t26254)
(.left false 312500000000000000000000000
(.stop 95 t28980 t26255)
(.stop 95 t28981 t26255)))
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t28910 t26254)
(.stop 127 t28910 t26255))
(.right false 670312500000000000000000000
(.stop 127 t28911 t26254)
(.stop 127 t28911 t26255))))
(.left true 124687500000000000000000000
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t28980 t26259)
(.stop 95 t28980 t26261))
(.right false 773437500000000000000000000
(.stop 95 t28981 t26259)
(.stop 95 t28981 t26261)))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t28910 t26259)
(.left true 173671875000000000000000000
(.stop 95 t28983 t26261)
(.stop 127 t28982 t26261)))
(.right false 773437500000000000000000000
(.stop 127 t28911 t26259)
(.stop 127 t28911 t26261)))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28912 t28970)
(.stop 159 t28912 t28971))
(.left true 267187500000000000000000000
(.stop 127 t28973 t26254)
(.stop 159 t28972 t26254)))
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t28975 t26255)
(.right true 298750000000000000000000000
(.stop 95 t28974 t28934)
(.stop 159 t28974 t28935)))
(.left true 267187500000000000000000000
(.stop 127 t28973 t26255)
(.stop 191 t28972 t26255))))
(.right false 670312500000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t28915 t26254)
(.left false 343750000000000000000000000
(.stop 159 t28976 t26254)
(.stop 159 t28977 t26254)))
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t28978 t26255)
(.stop 127 t28979 t26255))
(.left false 343750000000000000000000000
(.stop 159 t28976 t26255)
(.stop 159 t28977 t26255)))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28975 t26287)
(.stop 159 t28975 t26288))
(.right true 298750000000000000000000000
(.stop 95 t28974 t26287)
(.right false 747656250000000000000000000
(.stop 159 t28974 t28944)
(.stop 159 t28974 t28945))))
(.left true 267187500000000000000000000
(.stop 159 t28973 t26259)
(.stop 191 t28972 t26259)))
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28975 t26262)
(.stop 159 t28975 t26303))
(.right true 298750000000000000000000000
(.stop 95 t28974 t26262)
(.right false 799218750000000000000000000
(.stop 159 t28974 t26263)
(.stop 159 t28974 t26276))))
(.left true 267187500000000000000000000
(.stop 159 t28973 t26261)
(.stop 191 t28972 t26261))))
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t28978 t26259)
(.stop 127 t28979 t26259))
(.left false 343750000000000000000000000
(.stop 127 t28978 t26261)
(.stop 127 t28979 t26261)))
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t28976 t26259)
(.stop 159 t28977 t26259))
(.left false 343750000000000000000000000
(.stop 159 t28976 t26261)
(.stop 127 t28977 t26261)))))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t28985 t26285)
(.stop 127 t28984 t26285))
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t28920 t26254)
(.stop 127 t28920 t26255))
(.stop 159 t28921 t26285)))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t28985 t26259)
(.stop 95 t28985 t26261))
(.right false 773437500000000000000000000
(.stop 95 t28984 t26259)
(.stop 127 t28984 t26261)))
(.left false 437500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t28920 t26259)
(.stop 127 t28920 t26261))
(.right false 773437500000000000000000000
(.stop 127 t28921 t26259)
(.stop 127 t28921 t26261)))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t28919 t26254)
(.stop 159 t28919 t26255))
(.right false 670312500000000000000000000
(.stop 191 t28918 t26254)
(.stop 191 t28918 t26255)))
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t28917 t26254)
(.stop 127 t28917 t26255))
(.right false 670312500000000000000000000
(.stop 159 t28916 t26254)
(.stop 159 t28916 t26255))))
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t28919 t26259)
(.stop 159 t28919 t26261))
(.right false 773437500000000000000000000
(.stop 159 t28918 t26259)
(.stop 159 t28918 t26261)))
(.left true 267187500000000000000000000
(.stop 255 t28917 t26327)
(.stop 191 t28916 t26327)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t28875 t26236)
(.left true 213750000000000000000000000
(.stop 63 t28877 t26237)
(.right false 154687500000000000000000000
(.stop 63 t28876 t28986)
(.stop 95 t28876 t28987))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28879 t26236)
(.stop 95 t28878 t26236))
(.left true 213750000000000000000000000
(.stop 63 t28879 t26237)
(.right false 154687500000000000000000000
(.stop 95 t28878 t28986)
(.stop 127 t28878 t28987)))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28877 t26234)
(.right false 257812500000000000000000000
(.stop 127 t28876 t26334)
(.left false 562500000000000000000000000
(.stop 95 t28988 t26335)
(.stop 127 t28989 t26335))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28895 t26234)
(.stop 95 t28894 t26234))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28990 t26334)
(.stop 127 t28991 t26334))
(.left false 687500000000000000000000000
(.stop 319 t28990 t26335)
(.left true 267187500000000000000000000
(.stop 95 t28993 t26335)
(.stop 159 t28992 t26335))))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28893 t26235)
(.stop 127 t28892 t26235))
(.left true 124687500000000000000000000
(.stop 63 t28895 t26235)
(.stop 127 t28894 t26235)))
(.left false 625000000000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t28988 t26238)
(.left true 267187500000000000000000000
(.stop 95 t28995 t26238)
(.stop 127 t28994 t26238)))
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t28997 t26239)
(.stop 127 t28996 t26239))
(.left true 267187500000000000000000000
(.stop 127 t28995 t26239)
(.stop 159 t28994 t26239))))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t28999 t26238)
(.stop 159 t28998 t26238))
(.left true 267187500000000000000000000
(.stop 127 t28993 t26238)
(.stop 255 t28992 t26238)))
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28999 t26239)
(.stop 127 t28993 t26239))
(.left false 687500000000000000000000000
(.stop 191 t28998 t26239)
(.right true 298750000000000000000000000
(.stop 95 t28992 t29000)
(.stop 191 t28992 t29001)))))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28881 t26236)
(.stop 95 t28880 t26236))
(.left true 213750000000000000000000000
(.stop 63 t28881 t26237)
(.right false 154687500000000000000000000
(.stop 95 t28880 t28986)
(.left false 812500000000000000000000000
(.stop 95 t29002 t28987)
(.stop 95 t29003 t28987)))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28883 t26236)
(.right false 51562500000000000000000000
(.stop 95 t28882 t29004)
(.stop 95 t28882 t29005)))
(.left true 213750000000000000000000000
(.stop 95 t28883 t26237)
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29006 t28986)
(.stop 95 t29007 t28986))
(.left false 937500000000000000000000000
(.stop 127 t29006 t28987)
(.stop 127 t29007 t28987))))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28887 t26234)
(.stop 95 t28886 t26234))
(.left true 124687500000000000000000000
(.stop 63 t28889 t26234)
(.stop 95 t28888 t26234)))
(.left false 875000000000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.right false 232031250000000000000000000
(.stop 95 t29002 t29008)
(.stop 127 t29002 t29009))
(.left true 267187500000000000000000000
(.stop 95 t29011 t26334)
(.stop 127 t29010 t26334)))
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t29013 t26335)
(.stop 255 t29012 t26335))
(.left true 267187500000000000000000000
(.stop 95 t29011 t26335)
(.right false 283593750000000000000000000
(.stop 127 t29010 t29014)
(.stop 127 t29010 t29015)))))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t29017 t26334)
(.stop 159 t29016 t26334))
(.left true 267187500000000000000000000
(.stop 95 t29019 t26334)
(.stop 159 t29018 t26334)))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t29017 t26335)
(.right false 283593750000000000000000000
(.stop 127 t29016 t29014)
(.stop 159 t29016 t29015)))
(.left true 267187500000000000000000000
(.stop 127 t29019 t26335)
(.right false 283593750000000000000000000
(.stop 127 t29018 t29014)
(.stop 159 t29018 t29015)))))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t28887 t26235)
(.right false 360937500000000000000000000
(.stop 95 t28886 t26238)
(.stop 95 t28886 t26239)))
(.left true 124687500000000000000000000
(.stop 63 t28889 t26235)
(.right false 360937500000000000000000000
(.stop 95 t28888 t26238)
(.stop 95 t28888 t26239))))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t29013 t26238)
(.right true 298750000000000000000000000
(.stop 95 t29012 t29020)
(.stop 159 t29012 t29021)))
(.left true 267187500000000000000000000
(.stop 127 t29011 t26238)
(.right true 298750000000000000000000000
(.stop 95 t29010 t29020)
(.stop 191 t29010 t29021))))
(.left true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29013 t26239)
(.stop 159 t29011 t26239))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29012 t29000)
(.stop 191 t29012 t29001))
(.right true 298750000000000000000000000
(.stop 95 t29010 t29000)
(.stop 255 t29010 t29001)))))
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t29017 t26238)
(.right true 298750000000000000000000000
(.stop 95 t29016 t29020)
(.stop 255 t29016 t29021)))
(.left true 267187500000000000000000000
(.stop 127 t29019 t26238)
(.right true 298750000000000000000000000
(.stop 95 t29018 t29020)
(.stop 255 t29018 t29021))))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29017 t26239)
(.stop 159 t29019 t26239))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29016 t29000)
(.stop 255 t29016 t29001))
(.right true 298750000000000000000000000
(.stop 95 t29018 t29000)
(.stop 255 t29018 t29001))))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28893 t26240)
(.right false 464062500000000000000000000
(.stop 95 t28892 t26336)
(.stop 127 t28892 t26337)))
(.left true 124687500000000000000000000
(.stop 95 t28895 t26240)
(.right false 464062500000000000000000000
(.stop 95 t28894 t26336)
(.stop 127 t28894 t26337))))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28893 t26242)
(.right false 567187500000000000000000000
(.stop 127 t28892 t26244)
(.stop 127 t28892 t26245)))
(.left true 124687500000000000000000000
(.stop 95 t28895 t26242)
(.right false 567187500000000000000000000
(.stop 127 t28894 t26244)
(.stop 127 t28894 t26245)))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.right false 464062500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t28997 t26336)
(.stop 159 t28996 t26336))
(.left true 267187500000000000000000000
(.stop 127 t28995 t26336)
(.stop 191 t28994 t26336)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t28997 t26337)
(.stop 127 t28995 t26337))
(.left false 562500000000000000000000000
(.stop 159 t28996 t26337)
(.stop 191 t28994 t26337))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28999 t26336)
(.stop 159 t28993 t26336))
(.left false 687500000000000000000000000
(.stop 159 t28999 t26337)
(.stop 159 t28993 t26337)))
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t28998 t26336)
(.right true 298750000000000000000000000
(.stop 95 t28992 t29022)
(.stop 191 t28992 t29023)))
(.left false 687500000000000000000000000
(.stop 191 t28998 t26337)
(.stop 191 t28992 t26337)))))
(.left false 625000000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t28997 t26244)
(.stop 127 t28997 t26245))
(.right false 567187500000000000000000000
(.stop 127 t28995 t26244)
(.stop 127 t28995 t26245)))
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t28996 t26244)
(.stop 159 t28996 t26245))
(.right false 567187500000000000000000000
(.stop 159 t28994 t26244)
(.stop 159 t28994 t26245))))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t28999 t26244)
(.stop 127 t28993 t26244))
(.left false 687500000000000000000000000
(.stop 127 t28999 t26245)
(.stop 127 t28993 t26245)))
(.right false 567187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t28998 t26244)
(.stop 159 t28992 t26244))
(.left false 687500000000000000000000000
(.stop 159 t28998 t26245)
(.stop 159 t28992 t26245)))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29033 t26285)
(.stop 95 t29032 t26285))
(.left true 66796875000000000000000000
(.stop 95 t29035 t26285)
(.stop 95 t29034 t26285)))
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29033 t26259)
(.stop 95 t29033 t26261))
(.stop 127 t29032 t26327))
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29035 t26259)
(.stop 95 t29035 t26261))
(.stop 127 t29034 t26327))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29026 t26285)
(.stop 127 t29027 t26285))
(.left true 173671875000000000000000000
(.stop 127 t29029 t26327)
(.stop 159 t29028 t26327)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 127 t29031 t26285)
(.stop 127 t29030 t26285))
(.left true 173671875000000000000000000
(.stop 127 t29031 t26327)
(.stop 127 t29030 t26327)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t28997 t26285)
(.stop 255 t28995 t26285))
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t28996 t26254)
(.stop 159 t28996 t26255))
(.stop 255 t28994 t26285)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t28997 t26327)
(.stop 159 t28995 t26327))
(.left false 562500000000000000000000000
(.stop 159 t28996 t26327)
(.stop 159 t28994 t26327))))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 159 t29025 t26285)
(.stop 255 t29024 t26285))
(.left false 687500000000000000000000000
(.stop 191 t28998 t26285)
(.stop 191 t28992 t26285)))
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t29025 t26327)
(.stop 159 t29024 t26327))
(.stop 255 t28890 t26327))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t28887 t26240)
(.right false 464062500000000000000000000
(.stop 95 t28886 t26336)
(.stop 127 t28886 t26337)))
(.left true 124687500000000000000000000
(.stop 95 t28889 t26240)
(.right false 464062500000000000000000000
(.stop 95 t28888 t26336)
(.stop 127 t28888 t26337))))
(.left true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t28887 t26242)
(.stop 95 t28889 t26242))
(.left false 875000000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t29037 t26242)
(.stop 127 t29036 t26242))
(.left true 173671875000000000000000000
(.stop 95 t29039 t26242)
(.stop 127 t29038 t26242)))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29013 t26336)
(.stop 159 t29011 t26336))
(.left false 812500000000000000000000000
(.stop 159 t29013 t26337)
(.stop 159 t29011 t26337)))
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29012 t29022)
(.stop 191 t29012 t29023))
(.right true 298750000000000000000000000
(.stop 95 t29010 t29022)
(.stop 191 t29010 t29023)))
(.left false 812500000000000000000000000
(.stop 191 t29012 t26337)
(.stop 191 t29010 t26337))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29017 t26336)
(.stop 159 t29019 t26336))
(.left false 937500000000000000000000000
(.stop 159 t29017 t26337)
(.stop 127 t29019 t26337)))
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29016 t29022)
(.stop 191 t29016 t29023))
(.stop 255 t29018 t26336))
(.left false 937500000000000000000000000
(.stop 191 t29016 t26337)
(.stop 191 t29018 t26337)))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29013 t26244)
(.stop 127 t29011 t26244))
(.stop 191 t28900 t26245))
(.right false 567187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29012 t26244)
(.stop 159 t29010 t26244))
(.stop 255 t28899 t26245)))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t28902 t26244)
(.stop 191 t28902 t26245))
(.right false 567187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29016 t26244)
(.stop 159 t29018 t26244))
(.stop 191 t28901 t26245))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t29045 t26285)
(.stop 95 t29044 t26285))
(.left true 66796875000000000000000000
(.stop 95 t29047 t26285)
(.stop 95 t29046 t26285)))
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29045 t26259)
(.stop 95 t29045 t26261))
(.stop 95 t29044 t26327))
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t29047 t26259)
(.stop 95 t29047 t26261))
(.stop 95 t29046 t26327))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t29037 t26285)
(.stop 127 t29036 t26285))
(.left true 173671875000000000000000000
(.stop 127 t29037 t26327)
(.stop 127 t29036 t26327)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t29039 t26285)
(.stop 127 t29038 t26285))
(.left true 173671875000000000000000000
(.stop 95 t29039 t26327)
(.stop 127 t29038 t26327)))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 159 t29041 t26285)
(.stop 159 t29040 t26285))
(.right false 670312500000000000000000000
(.stop 191 t28899 t26254)
(.stop 159 t28899 t26255)))
(.left true 267187500000000000000000000
(.stop 255 t28900 t26327)
(.stop 159 t28899 t26327)))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t29043 t26285)
(.stop 159 t29042 t26285))
(.right false 670312500000000000000000000
(.stop 159 t28901 t26254)
(.stop 159 t28901 t26255)))
(.left true 267187500000000000000000000
(.stop 191 t28902 t26327)
(.stop 159 t28901 t26327)))))))))

theorem tree10_ok : Route.test 92 359 61374882025406 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t29048 t26155)
(.left true 358671875000000000000000000
(.stop 47 t29049 t26155)
(.stop 47 t29050 t26155)))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t29051 t26156)
(.stop 63 t29051 t26158))
(.right false 309375000000000000000000000
(.stop 47 t29052 t26156)
(.stop 63 t29052 t26158)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29049 t26156)
(.stop 95 t29049 t26158))
(.right false 309375000000000000000000000
(.stop 63 t29050 t26156)
(.left true 450761718750000000000000000
(.stop 63 t29053 t26158)
(.stop 47 t29054 t26158))))))
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29055 t26155)
(.stop 47 t29055 t26379))
(.right false 206250000000000000000000000
(.stop 47 t29056 t26155)
(.stop 63 t29056 t26379)))
(.stop 63 t29057 t26382)))
(.left true 579687500000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29058 t26155)
(.left true 450761718750000000000000000
(.stop 63 t29059 t26155)
(.stop 47 t29060 t26155)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 95 t29058 t26156)
(.right true 213750000000000000000000000
(.stop 63 t29058 t26163)
(.stop 95 t29058 t26162)))
(.right false 309375000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29059 t26156)
(.stop 63 t29060 t26156))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t29061 t26158)
(.stop 95 t29062 t26158))
(.stop 95 t29060 t26158)))))
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29063 t26192)
(.stop 63 t29063 t26193))
(.right false 103125000000000000000000000
(.stop 63 t29064 t26192)
(.left true 450761718750000000000000000
(.stop 63 t29065 t26193)
(.stop 63 t29066 t26193))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29063 t26200)
(.stop 95 t29063 t26199))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29067 t26156)
(.stop 95 t29068 t26156))
(.stop 95 t29066 t26156)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29063 t26163)
(.left false 437500000000000000000000000
(.stop 95 t29069 t26162)
(.stop 95 t29070 t26162)))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29065 t26163)
(.left false 437500000000000000000000000
(.stop 95 t29067 t26162)
(.stop 95 t29068 t26162)))
(.left false 437500000000000000000000000
(.stop 63 t29071 t26158)
(.right true 213750000000000000000000000
(.stop 63 t29072 t26163)
(.stop 95 t29072 t26162))))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29073 t26155)
(.left true 745449218750000000000000000
(.stop 63 t29074 t26379)
(.stop 47 t29075 t26379)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29076 t26155)
(.stop 47 t29077 t26155))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29076 t26156)
(.stop 63 t29076 t26158))
(.stop 47 t29077 t26379))))
(.left false 375000000000000000000000000
(.stop 47 t29078 t26382)
(.stop 47 t29079 t26382)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29051 t26166)
(.right true 213750000000000000000000000
(.stop 63 t29051 t26168)
(.stop 63 t29051 t26167)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29080 t26166)
(.stop 47 t29081 t26166))
(.left true 450761718750000000000000000
(.stop 95 t29080 t26406)
(.stop 63 t29081 t26406))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 127 t29049 t26170)
(.right false 515625000000000000000000000
(.stop 95 t29049 t26169)
(.left false 187500000000000000000000000
(.stop 63 t29082 t26167)
(.stop 95 t29083 t26167))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29053 t26173)
(.stop 63 t29053 t26169))
(.stop 63 t29054 t26166))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29053 t26168)
(.stop 127 t29053 t26167))
(.left false 187500000000000000000000000
(.stop 63 t29084 t26406)
(.stop 63 t29085 t26406))))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t29051 t26178)
(.right false 721875000000000000000000000
(.stop 95 t29051 t26176)
(.stop 95 t29051 t26177)))
(.right true 213750000000000000000000000
(.stop 95 t29052 t26178)
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29080 t26176)
(.stop 63 t29081 t26176))
(.left true 450761718750000000000000000
(.stop 95 t29080 t26177)
(.stop 63 t29081 t26177)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t29049 t26186)
(.stop 95 t29049 t26185))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29082 t26176)
(.stop 95 t29083 t26176))
(.left false 187500000000000000000000000
(.stop 95 t29082 t26177)
(.stop 95 t29083 t26177))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29053 t26514)
(.stop 63 t29053 t26458))
(.stop 63 t29054 t26178))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t29086 t26176)
(.stop 95 t29087 t26176))
(.left false 187500000000000000000000000
(.stop 95 t29086 t26177)
(.stop 95 t29087 t26177)))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t29084 t26176)
(.stop 63 t29085 t26176))
(.left false 187500000000000000000000000
(.stop 63 t29084 t26177)
(.stop 95 t29085 t26177))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29088 t26418)
(.stop 47 t29089 t26418))
(.left true 745449218750000000000000000
(.stop 63 t29090 t26418)
(.stop 47 t29091 t26418)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t29088 t26422)
(.stop 47 t29088 t26423))
(.stop 47 t29089 t26424))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29090 t26422)
(.left false 187500000000000000000000000
(.stop 47 t29092 t26423)
(.stop 63 t29093 t26423)))
(.stop 47 t29091 t26424))))
(.right false 618750000000000000000000000
(.stop 63 t29057 t26418)
(.left false 125000000000000000000000000
(.stop 47 t29094 t26424)
(.stop 47 t29095 t26424)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29058 t26173)
(.stop 95 t29058 t26168))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t29096 t26169)
(.stop 95 t29097 t26169))
(.left false 312500000000000000000000000
(.stop 95 t29096 t26167)
(.stop 95 t29097 t26167))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29059 t26173)
(.stop 95 t29059 t26168))
(.right false 515625000000000000000000000
(.stop 63 t29060 t26173)
(.stop 63 t29060 t26168)))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29061 t26169)
(.stop 63 t29098 t26169))
(.left true 450761718750000000000000000
(.stop 95 t29062 t26169)
(.stop 63 t29099 t26169)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29061 t26167)
(.stop 63 t29098 t26167))
(.left true 450761718750000000000000000
(.stop 95 t29062 t26167)
(.stop 95 t29099 t26167))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29063 t26175)
(.right false 515625000000000000000000000
(.stop 95 t29063 t26436)
(.stop 95 t29063 t26437)))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29065 t26173)
(.right true 124687500000000000000000000
(.stop 63 t29065 t29100)
(.stop 95 t29065 t26437)))
(.right false 515625000000000000000000000
(.stop 95 t29066 t26173)
(.left false 437500000000000000000000000
(.stop 63 t29071 t26168)
(.stop 95 t29072 t26168)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29069 t26169)
(.stop 127 t29070 t26169))
(.left false 437500000000000000000000000
(.stop 127 t29069 t26167)
(.stop 159 t29070 t26167)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29067 t26169)
(.stop 95 t29068 t26169))
(.left false 437500000000000000000000000
(.stop 95 t29071 t26169)
(.stop 95 t29072 t26169)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29067 t26167)
(.stop 127 t29068 t26167))
(.left false 437500000000000000000000000
(.stop 95 t29071 t26167)
(.stop 95 t29072 t26167)))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29058 t26186)
(.right false 721875000000000000000000000
(.stop 95 t29058 t26450)
(.stop 95 t29058 t26451)))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29096 t26176)
(.stop 159 t29096 t26177))
(.right false 721875000000000000000000000
(.stop 159 t29097 t26176)
(.right true 267187500000000000000000000
(.stop 95 t29097 t26216)
(.stop 127 t29097 t26214)))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29061 t26178)
(.stop 63 t29098 t26178))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29062 t26186)
(.stop 95 t29062 t26185))
(.stop 127 t29099 t26178)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29061 t26176)
(.stop 127 t29061 t26177))
(.right false 721875000000000000000000000
(.stop 95 t29098 t26176)
(.stop 95 t29098 t26177)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29062 t26176)
(.left true 400112304687500000000000000
(.stop 127 t29101 t26177)
(.stop 95 t29102 t26177)))
(.right false 721875000000000000000000000
(.stop 95 t29099 t26176)
(.left true 510620117187500000000000000
(.stop 95 t29103 t26177)
(.stop 95 t29104 t26177)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29063 t26186)
(.right false 721875000000000000000000000
(.stop 95 t29063 t26450)
(.stop 95 t29063 t26451)))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29065 t26186)
(.right false 721875000000000000000000000
(.stop 95 t29065 t26450)
(.stop 95 t29065 t26451)))
(.right true 124687500000000000000000000
(.stop 63 t29066 t26186)
(.left false 437500000000000000000000000
(.stop 95 t29071 t26185)
(.stop 95 t29072 t26185)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29069 t26212)
(.stop 127 t29069 t26211))
(.right true 267187500000000000000000000
(.stop 95 t29070 t26212)
(.stop 127 t29070 t26211)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29069 t26216)
(.stop 159 t29069 t26214))
(.right true 267187500000000000000000000
(.stop 127 t29070 t26216)
(.stop 159 t29070 t26214))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29067 t26212)
(.stop 127 t29067 t26211))
(.right true 267187500000000000000000000
(.stop 95 t29068 t26212)
(.stop 159 t29068 t26211)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29067 t26216)
(.stop 191 t29067 t26214))
(.right true 267187500000000000000000000
(.stop 127 t29068 t26216)
(.left true 400112304687500000000000000
(.stop 127 t29105 t26214)
(.stop 127 t29106 t26214)))))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29107 t26176)
(.stop 95 t29108 t26176))
(.left true 510620117187500000000000000
(.stop 127 t29107 t26177)
(.stop 95 t29108 t26177)))
(.right false 721875000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29109 t26176)
(.stop 95 t29110 t26176))
(.left true 510620117187500000000000000
(.stop 159 t29109 t26177)
(.stop 95 t29110 t26177)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29074 t26166)
(.left false 312500000000000000000000000
(.stop 47 t29111 t26406)
(.stop 63 t29112 t26406)))
(.stop 47 t29075 t26418))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29113 t26166)
(.stop 63 t29114 t26166))
(.left false 437500000000000000000000000
(.stop 63 t29113 t26406)
(.right true 213750000000000000000000000
(.stop 63 t29114 t26168)
(.stop 63 t29114 t26167))))
(.stop 63 t29077 t26418)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29111 t26422)
(.stop 95 t29111 t26423))
(.right false 721875000000000000000000000
(.stop 63 t29112 t26422)
(.right true 213750000000000000000000000
(.stop 47 t29112 t26458)
(.stop 63 t29112 t26177))))
(.stop 63 t29075 t26424))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29113 t26178)
(.stop 127 t29114 t26178))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29113 t26176)
(.stop 95 t29113 t26177))
(.right false 721875000000000000000000000
(.stop 95 t29114 t26176)
(.stop 95 t29114 t26177))))
(.left false 437500000000000000000000000
(.stop 63 t29115 t26424)
(.stop 95 t29116 t26424)))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t29078 t26418)
(.stop 47 t29078 t26424))
(.right false 618750000000000000000000000
(.stop 47 t29079 t26418)
(.left true 1187480468750000000000000000
(.stop 47 t29117 t26424)
(.stop 31 t29118 t26424))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t29119 t26382)
(.stop 23 t29120 t26382))
(.left true 2126796875000000000000000000
(.stop 31 t29119 t26464)
(.stop 23 t29120 t26464)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t29121 t26382)
(.left false 375000000000000000000000000
(.stop 23 t29122 t26464)
(.stop 31 t29123 t26464)))
(.right false 412500000000000000000000000
(.stop 23 t29124 t26382)
(.stop 23 t29124 t26464))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t29125 t26470)
(.stop 15 t29126 t26470))
(.left true 3894921875000000000000000000
(.stop 23 t29127 t26470)
(.stop 23 t29128 t26470)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29129 t26192)
(.stop 95 t29129 t26193))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29130 t26192)
(.stop 63 t29131 t26192))
(.left true 450761718750000000000000000
(.stop 95 t29130 t26193)
(.stop 95 t29131 t26193))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t29132 t26192)
(.right true 213750000000000000000000000
(.stop 95 t29132 t28885)
(.stop 95 t29132 t28884)))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29133 t26192)
(.stop 95 t29134 t26192))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t26193)
(.stop 127 t29136 t26193))
(.left false 687500000000000000000000000
(.stop 95 t29137 t26193)
(.stop 95 t29138 t26193))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29129 t26200)
(.right false 257812500000000000000000000
(.stop 95 t29129 t26534)
(.stop 95 t29129 t26535)))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29130 t26200)
(.left false 562500000000000000000000000
(.stop 95 t29139 t26199)
(.stop 95 t29140 t26199)))
(.left false 562500000000000000000000000
(.stop 95 t29141 t26156)
(.right true 213750000000000000000000000
(.stop 63 t29142 t26200)
(.stop 95 t29142 t26199)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 127 t29129 t26163)
(.left false 562500000000000000000000000
(.stop 95 t29143 t26162)
(.stop 127 t29144 t26162)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29130 t26537)
(.stop 95 t29130 t26536))
(.left false 562500000000000000000000000
(.stop 63 t29141 t26163)
(.stop 95 t29142 t26163)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29139 t26162)
(.stop 95 t29140 t26162))
(.left false 562500000000000000000000000
(.stop 95 t29141 t26162)
(.stop 95 t29142 t26162))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 127 t29132 t26200)
(.right false 257812500000000000000000000
(.stop 95 t29132 t26534)
(.stop 95 t29132 t26535)))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t26200)
(.stop 95 t29136 t26200))
(.right false 257812500000000000000000000
(.stop 95 t29133 t26534)
(.stop 127 t29133 t26535)))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29137 t26200)
(.stop 95 t29138 t26200))
(.left false 687500000000000000000000000
(.stop 95 t29137 t26199)
(.stop 127 t29138 t26199)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29132 t26537)
(.stop 95 t29132 t26536))
(.right false 360937500000000000000000000
(.stop 127 t29132 t26532)
(.stop 127 t29132 t26533)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29133 t26537)
(.stop 127 t29133 t26536))
(.left false 687500000000000000000000000
(.stop 95 t29137 t26163)
(.stop 127 t29138 t26163)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29135 t26162)
(.right false 360937500000000000000000000
(.stop 95 t29136 t26532)
(.stop 95 t29136 t26533)))
(.left false 687500000000000000000000000
(.stop 127 t29137 t26162)
(.right false 360937500000000000000000000
(.stop 95 t29138 t26532)
(.stop 95 t29138 t26533)))))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t29145 t26155)
(.stop 47 t29146 t26155))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29147 t26156)
(.stop 63 t29148 t26156))
(.left false 562500000000000000000000000
(.stop 63 t29147 t26158)
(.stop 95 t29148 t26158)))
(.right false 309375000000000000000000000
(.stop 47 t29146 t26156)
(.stop 47 t29146 t26158))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 95 t29149 t26192)
(.left false 687500000000000000000000000
(.stop 63 t29150 t26193)
(.stop 63 t29151 t26193)))
(.stop 63 t29152 t26155))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29150 t26156)
(.right true 213750000000000000000000000
(.stop 63 t29151 t26200)
(.stop 95 t29151 t26199)))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29150 t26163)
(.stop 95 t29151 t26163))
(.left false 687500000000000000000000000
(.stop 95 t29150 t26162)
(.stop 95 t29151 t26162))))
(.right false 309375000000000000000000000
(.stop 63 t29152 t26156)
(.stop 95 t29152 t26158)))))
(.left false 625000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29153 t26382)
(.stop 31 t29154 t26382))
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29155 t26155)
(.stop 47 t29155 t26379))
(.stop 31 t29156 t26382)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29129 t26175)
(.right false 515625000000000000000000000
(.stop 95 t29129 t26436)
(.stop 95 t29129 t26437)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29130 t26175)
(.stop 95 t29131 t26175))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29130 t26436)
(.stop 95 t29131 t26436))
(.left true 450761718750000000000000000
(.stop 95 t29130 t26437)
(.stop 95 t29131 t26437)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29143 t26169)
(.stop 127 t29144 t26169))
(.right true 267187500000000000000000000
(.stop 159 t29129 t26208)
(.left false 562500000000000000000000000
(.stop 127 t29143 t26207)
(.stop 127 t29144 t26207))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29139 t26169)
(.stop 127 t29140 t26169))
(.left false 562500000000000000000000000
(.stop 95 t29141 t26169)
(.stop 127 t29142 t26169)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29139 t26208)
(.stop 127 t29139 t26207))
(.right true 267187500000000000000000000
(.stop 127 t29140 t26208)
(.stop 127 t29140 t26207)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29157 t26167)
(.stop 95 t29158 t26167))
(.left true 510620117187500000000000000
(.stop 95 t29159 t26167)
(.stop 95 t29160 t26167)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29132 t26175)
(.right false 515625000000000000000000000
(.stop 95 t29132 t26436)
(.stop 95 t29132 t26437)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29133 t29163)
(.stop 95 t29133 t29100))
(.left false 687500000000000000000000000
(.stop 95 t29137 t26175)
(.stop 95 t29138 t26175)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t29133 t26436)
(.left false 687500000000000000000000000
(.stop 95 t29137 t26436)
(.stop 95 t29138 t26436)))
(.left true 450761718750000000000000000
(.stop 127 t29133 t26437)
(.stop 127 t29134 t26437)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29132 t26222)
(.left false 687500000000000000000000000
(.stop 127 t29161 t26221)
(.stop 127 t29162 t26221)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29135 t26169)
(.right true 267187500000000000000000000
(.stop 127 t29136 t26222)
(.stop 127 t29136 t26221)))
(.left false 687500000000000000000000000
(.stop 127 t29137 t26169)
(.stop 191 t29138 t26169))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29132 t26208)
(.stop 191 t29132 t26207))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29135 t26208)
(.stop 127 t29136 t26208))
(.left false 687500000000000000000000000
(.stop 127 t29135 t26207)
(.stop 127 t29136 t26207)))
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t29137 t26208)
(.stop 127 t29137 t26207))
(.right true 267187500000000000000000000
(.stop 127 t29138 t26208)
(.stop 127 t29138 t26207))))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29129 t26186)
(.right false 721875000000000000000000000
(.stop 95 t29129 t26450)
(.stop 95 t29129 t26451)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29130 t26186)
(.stop 95 t29131 t26186))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29130 t26450)
(.stop 127 t29130 t26451))
(.right false 721875000000000000000000000
(.stop 127 t29131 t26450)
(.stop 127 t29131 t26451)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t29129 t26212)
(.left false 562500000000000000000000000
(.stop 127 t29143 t26211)
(.stop 127 t29144 t26211)))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29143 t26216)
(.stop 127 t29144 t26216))
(.left false 562500000000000000000000000
(.stop 127 t29143 t26214)
(.stop 127 t29144 t26214))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29139 t26212)
(.stop 159 t29139 t26211))
(.right true 267187500000000000000000000
(.stop 127 t29140 t26212)
(.stop 159 t29140 t26211)))
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29139 t26216)
(.left true 400112304687500000000000000
(.stop 127 t29164 t26214)
(.stop 127 t29165 t26214)))
(.right true 267187500000000000000000000
(.stop 127 t29140 t26216)
(.stop 159 t29140 t26214))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29157 t26176)
(.stop 95 t29158 t26176))
(.left true 510620117187500000000000000
(.stop 127 t29159 t26176)
(.stop 95 t29160 t26176)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.right true 267187500000000000000000000
(.stop 95 t29157 t26216)
(.stop 127 t29157 t26214))
(.stop 127 t29158 t26177))
(.right true 267187500000000000000000000
(.stop 127 t29142 t26216)
(.stop 159 t29142 t26214)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29132 t26186)
(.right false 721875000000000000000000000
(.stop 95 t29132 t26450)
(.stop 95 t29132 t26451)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t26186)
(.stop 95 t29136 t26186))
(.left false 687500000000000000000000000
(.stop 95 t29137 t26186)
(.stop 95 t29138 t26186)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29133 t26450)
(.stop 127 t29133 t26451))
(.right false 721875000000000000000000000
(.stop 127 t29134 t26450)
(.stop 159 t29134 t26451)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29132 t26212)
(.stop 159 t29132 t26211))
(.right true 267187500000000000000000000
(.stop 127 t29132 t26216)
(.stop 159 t29132 t26214)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29135 t26212)
(.stop 127 t29136 t26212))
(.left false 687500000000000000000000000
(.stop 127 t29135 t26211)
(.stop 127 t29136 t26211)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29135 t26216)
(.stop 127 t29136 t26216))
(.left false 687500000000000000000000000
(.stop 159 t29135 t26214)
(.stop 127 t29136 t26214))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29137 t26212)
(.stop 127 t29137 t26211))
(.right true 267187500000000000000000000
(.stop 127 t29138 t26212)
(.stop 127 t29138 t26211)))
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29137 t26216)
(.stop 159 t29137 t26214))
(.right true 267187500000000000000000000
(.stop 127 t29138 t26216)
(.stop 159 t29138 t26214)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29147 t26173)
(.stop 63 t29148 t26173))
(.left false 562500000000000000000000000
(.stop 63 t29147 t26168)
(.stop 95 t29148 t26168)))
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29147 t26169)
(.stop 95 t29148 t26169))
(.left false 562500000000000000000000000
(.stop 95 t29147 t26167)
(.stop 95 t29148 t26167))))
(.right false 515625000000000000000000000
(.stop 63 t29146 t26166)
(.left false 562500000000000000000000000
(.stop 47 t29166 t26406)
(.stop 63 t29167 t26406))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29150 t26173)
(.stop 95 t29151 t26173))
(.left false 687500000000000000000000000
(.stop 95 t29150 t26168)
(.stop 127 t29151 t26168)))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29150 t26169)
(.stop 95 t29151 t26169))
(.left false 687500000000000000000000000
(.stop 95 t29150 t26167)
(.stop 127 t29151 t26167))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29168 t26170)
(.stop 63 t29169 t26170))
(.right false 515625000000000000000000000
(.stop 95 t29152 t26169)
(.stop 95 t29152 t26167)))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t29147 t26514)
(.stop 95 t29147 t26458))
(.right true 124687500000000000000000000
(.stop 63 t29148 t26186)
(.stop 95 t29148 t26185)))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29147 t26176)
(.left true 657963867187500000000000000
(.stop 95 t29170 t26177)
(.stop 63 t29171 t26177)))
(.right false 721875000000000000000000000
(.stop 127 t29148 t26176)
(.left true 657963867187500000000000000
(.stop 95 t29172 t26177)
(.stop 63 t29173 t26177)))))
(.right true 213750000000000000000000000
(.stop 95 t29146 t26178)
(.left false 562500000000000000000000000
(.stop 63 t29166 t26515)
(.stop 95 t29167 t26515))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29150 t26186)
(.stop 95 t29151 t26186))
(.left false 687500000000000000000000000
(.stop 159 t29150 t26185)
(.right false 721875000000000000000000000
(.stop 95 t29151 t26450)
(.stop 95 t29151 t26451))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29174 t26176)
(.stop 63 t29175 t26176))
(.left true 657963867187500000000000000
(.stop 95 t29176 t26176)
(.stop 95 t29177 t26176)))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29174 t26177)
(.stop 95 t29175 t26177))
(.left true 657963867187500000000000000
(.stop 95 t29176 t26177)
(.stop 95 t29177 t26177)))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29168 t26178)
(.stop 95 t29169 t26178))
(.left false 687500000000000000000000000
(.stop 95 t29168 t26515)
(.stop 127 t29169 t26515))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29153 t26418)
(.stop 31 t29154 t26418))
(.left true 1187480468750000000000000000
(.stop 47 t29153 t26424)
(.stop 31 t29154 t26424)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29155 t26418)
(.stop 31 t29156 t26418))
(.left true 1187480468750000000000000000
(.stop 63 t29155 t26424)
(.stop 31 t29156 t26424)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t29178 t26192)
(.right true 213750000000000000000000000
(.stop 95 t29178 t28885)
(.right false 154687500000000000000000000
(.stop 95 t29178 t29179)
(.stop 95 t29178 t29180))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t26192)
(.stop 95 t29182 t26192))
(.left false 812500000000000000000000000
(.stop 95 t29183 t26192)
(.stop 95 t29184 t26192)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29181 t28885)
(.stop 95 t29181 t28884))
(.right true 213750000000000000000000000
(.stop 95 t29182 t28885)
(.stop 95 t29182 t28884)))
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29183 t29185)
(.stop 95 t29183 t29186))
(.right true 213750000000000000000000000
(.stop 95 t29184 t28885)
(.stop 127 t29184 t28884))))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29187 t26192)
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29188 t26192)
(.stop 95 t29189 t26192))
(.left false 937500000000000000000000000
(.stop 95 t29190 t26192)
(.left true 510620117187500000000000000
(.stop 95 t29191 t26192)
(.stop 95 t29192 t26192)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29187 t28885)
(.right false 154687500000000000000000000
(.stop 95 t29187 t29179)
(.stop 95 t29187 t29180)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29188 t28885)
(.stop 127 t29188 t28884))
(.right true 213750000000000000000000000
(.stop 127 t29189 t28885)
(.right false 154687500000000000000000000
(.stop 95 t29189 t29179)
(.stop 95 t29189 t29180))))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29193 t28885)
(.stop 95 t29194 t28885))
(.right false 154687500000000000000000000
(.stop 95 t29190 t29179)
(.stop 95 t29190 t29180)))
(.right true 213750000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29191 t28885)
(.stop 95 t29192 t28885))
(.right false 154687500000000000000000000
(.stop 95 t29195 t29179)
(.stop 95 t29195 t29180))))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29178 t29197)
(.stop 95 t29178 t29196))
(.right false 257812500000000000000000000
(.stop 95 t29178 t26534)
(.stop 127 t29178 t26535)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29198 t29197)
(.left false 812500000000000000000000000
(.stop 95 t29181 t29196)
(.stop 95 t29182 t29196)))
(.left false 812500000000000000000000000
(.stop 127 t29183 t26200)
(.right true 124687500000000000000000000
(.stop 95 t29184 t29197)
(.stop 95 t29184 t29196))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t26534)
(.stop 95 t29182 t26534))
(.left false 812500000000000000000000000
(.stop 95 t29181 t26535)
(.stop 95 t29182 t26535)))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29183 t26534)
(.stop 95 t29183 t26535))
(.right false 257812500000000000000000000
(.stop 95 t29184 t26534)
(.stop 95 t29184 t26535))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29178 t26537)
(.stop 95 t29178 t26536))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29198 t26537)
(.left false 812500000000000000000000000
(.stop 95 t29181 t26536)
(.stop 95 t29182 t26536)))
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29183 t26537)
(.stop 95 t29183 t26536))
(.right true 124687500000000000000000000
(.stop 95 t29184 t26537)
(.stop 95 t29184 t26536)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t29178 t26532)
(.stop 127 t29178 t26533))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t26532)
(.stop 95 t29182 t26532))
(.left false 812500000000000000000000000
(.stop 95 t29181 t26533)
(.stop 127 t29182 t26533)))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29183 t26532)
(.stop 95 t29183 t26533))
(.right false 360937500000000000000000000
(.stop 95 t29184 t26532)
(.stop 127 t29184 t26533)))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29187 t29197)
(.stop 95 t29187 t29196))
(.right false 257812500000000000000000000
(.stop 95 t29187 t26534)
(.stop 127 t29187 t26535)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29188 t29197)
(.stop 95 t29188 t29196))
(.right true 124687500000000000000000000
(.stop 95 t29189 t29197)
(.stop 95 t29189 t29196)))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29190 t29197)
(.stop 95 t29190 t29196))
(.right true 124687500000000000000000000
(.stop 95 t29195 t29197)
(.right false 257812500000000000000000000
(.stop 95 t29195 t29199)
(.stop 95 t29195 t29200)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29188 t26534)
(.stop 95 t29189 t26534))
(.left false 937500000000000000000000000
(.stop 95 t29188 t26535)
(.stop 95 t29189 t26535)))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29190 t26534)
(.stop 95 t29190 t26535))
(.right false 257812500000000000000000000
(.stop 95 t29195 t26534)
(.stop 127 t29195 t26535))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29187 t26537)
(.stop 95 t29187 t26536))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29188 t26537)
(.stop 95 t29189 t26537))
(.left false 937500000000000000000000000
(.stop 95 t29188 t26536)
(.stop 95 t29189 t26536)))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29190 t26537)
(.stop 95 t29190 t26536))
(.right true 124687500000000000000000000
(.stop 127 t29195 t26537)
(.stop 127 t29195 t26536)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t29187 t26532)
(.stop 127 t29187 t26533))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29188 t26532)
(.stop 127 t29189 t26532))
(.left false 937500000000000000000000000
(.stop 127 t29188 t26533)
(.stop 127 t29189 t26533)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t29190 t26532)
(.stop 127 t29190 t26533))
(.right false 360937500000000000000000000
(.stop 127 t29195 t26532)
(.stop 127 t29195 t26533)))))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29201 t26192)
(.stop 95 t29202 t26192))
(.left false 812500000000000000000000000
(.stop 95 t29201 t26193)
(.left true 657963867187500000000000000
(.stop 95 t29203 t26193)
(.stop 63 t29204 t26193))))
(.left false 812500000000000000000000000
(.stop 63 t29205 t26155)
(.stop 95 t29206 t26155)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29201 t26200)
(.stop 95 t29201 t26199))
(.right true 213750000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29203 t26200)
(.stop 63 t29204 t26200))
(.left true 657963867187500000000000000
(.stop 95 t29203 t26199)
(.stop 63 t29204 t26199))))
(.left false 812500000000000000000000000
(.stop 63 t29205 t26156)
(.stop 63 t29206 t26156)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29201 t26163)
(.right true 124687500000000000000000000
(.stop 95 t29202 t26537)
(.stop 95 t29202 t26536)))
(.left false 812500000000000000000000000
(.stop 127 t29201 t26162)
(.left true 657963867187500000000000000
(.stop 95 t29203 t26162)
(.stop 95 t29204 t26162))))
(.left false 812500000000000000000000000
(.stop 63 t29205 t26158)
(.stop 95 t29206 t26158)))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29207 t26192)
(.stop 63 t29208 t26192))
(.left true 657963867187500000000000000
(.stop 95 t29209 t26192)
(.stop 63 t29210 t26192)))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.stop 95 t29207 t29185)
(.stop 95 t29207 t29186))
(.stop 95 t29208 t26193))
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.stop 95 t29209 t29185)
(.stop 95 t29209 t29186))
(.stop 127 t29210 t26193))))
(.left false 937500000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29211 t26192)
(.stop 63 t29211 t26193))
(.right false 103125000000000000000000000
(.stop 63 t29212 t26192)
(.left true 842143554687500000000000000
(.stop 63 t29213 t26193)
(.stop 63 t29214 t26193)))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29207 t26200)
(.stop 95 t29208 t26200))
(.right false 257812500000000000000000000
(.stop 95 t29215 t26534)
(.stop 95 t29215 t26535)))
(.right true 213750000000000000000000000
(.left true 657963867187500000000000000
(.right true 124687500000000000000000000
(.stop 95 t29209 t29197)
(.stop 95 t29209 t29196))
(.stop 127 t29210 t26200))
(.right false 257812500000000000000000000
(.stop 127 t29216 t26534)
(.stop 127 t29216 t26535))))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t29217 t26156)
(.stop 47 t29218 t26156))
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t29213 t26200)
(.stop 63 t29214 t26200))
(.stop 95 t29212 t26199))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29215 t26537)
(.stop 127 t29215 t26536))
(.right true 124687500000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29209 t26537)
(.stop 95 t29210 t26537))
(.left true 657963867187500000000000000
(.stop 95 t29209 t26536)
(.stop 95 t29210 t26536))))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29207 t26162)
(.stop 95 t29208 t26162))
(.left true 657963867187500000000000000
(.stop 127 t29209 t26162)
(.stop 95 t29210 t26162))))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29211 t26163)
(.stop 95 t29211 t26162))
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29213 t26163)
(.stop 63 t29214 t26163))
(.stop 95 t29212 t26162)))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29219 t26155)
(.stop 31 t29220 t26155))
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t29221 t26379)
(.stop 47 t29222 t26379))
(.stop 31 t29220 t26379)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t29223 t26155)
(.stop 47 t29224 t26155))
(.stop 47 t29225 t26155))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t26379)
(.right false 309375000000000000000000000
(.stop 47 t29224 t26156)
(.stop 63 t29224 t26158)))
(.stop 47 t29225 t26379))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29178 t29163)
(.stop 95 t29178 t29100))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29198 t29163)
(.stop 95 t29198 t29100))
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29183 t29163)
(.stop 95 t29183 t29100))
(.right false 515625000000000000000000000
(.stop 95 t29184 t29163)
(.stop 95 t29184 t29100)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29178 t26436)
(.stop 95 t29178 t26437))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t29198 t26436)
(.left false 812500000000000000000000000
(.stop 95 t29183 t26436)
(.stop 95 t29184 t26436)))
(.left true 450761718750000000000000000
(.stop 127 t29198 t26437)
(.left false 812500000000000000000000000
(.stop 95 t29183 t26437)
(.stop 95 t29184 t26437))))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29187 t29163)
(.stop 95 t29187 t29100))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29188 t29163)
(.stop 95 t29189 t29163))
(.left false 937500000000000000000000000
(.stop 95 t29188 t29100)
(.stop 95 t29189 t29100)))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29190 t29163)
(.stop 95 t29190 t29100))
(.right false 515625000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t29191 t29163)
(.stop 95 t29192 t29163))
(.right true 66796875000000000000000000
(.stop 95 t29195 t29228)
(.stop 95 t29195 t29227))))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29187 t26436)
(.stop 95 t29187 t26437))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29188 t26436)
(.stop 95 t29189 t26436))
(.left false 937500000000000000000000000
(.stop 95 t29190 t26436)
(.stop 127 t29195 t26436)))
(.left true 450761718750000000000000000
(.stop 191 t29226 t26437)
(.left false 937500000000000000000000000
(.stop 95 t29190 t26437)
(.stop 127 t29195 t26437)))))))
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29178 t26222)
(.stop 191 t29178 t26221))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t26222)
(.stop 127 t29182 t26222))
(.left false 812500000000000000000000000
(.stop 127 t29181 t26221)
(.stop 127 t29182 t26221)))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29183 t26222)
(.stop 127 t29183 t26221))
(.right true 267187500000000000000000000
(.stop 127 t29184 t26222)
(.stop 127 t29184 t26221)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29178 t26208)
(.stop 159 t29178 t26207))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29181 t26208)
(.stop 127 t29182 t26208))
(.left false 812500000000000000000000000
(.stop 127 t29181 t26207)
(.stop 127 t29182 t26207)))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29183 t26208)
(.stop 127 t29183 t26207))
(.right true 267187500000000000000000000
(.stop 127 t29184 t26208)
(.stop 127 t29184 t26207))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29187 t26222)
(.stop 159 t29187 t26221))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29188 t26222)
(.stop 127 t29189 t26222))
(.left false 937500000000000000000000000
(.stop 127 t29188 t26221)
(.stop 127 t29189 t26221)))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29190 t26222)
(.stop 127 t29190 t26221))
(.right true 267187500000000000000000000
(.stop 127 t29195 t26222)
(.stop 127 t29195 t26221)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29187 t26208)
(.stop 127 t29187 t26207))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 255 t29226 t26208)
(.stop 191 t29226 t26207))
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29190 t26208)
(.stop 127 t29195 t26208))
(.left false 937500000000000000000000000
(.stop 127 t29190 t26207)
(.stop 127 t29195 t26207))))))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t29178 t26186)
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t26186)
(.right false 721875000000000000000000000
(.stop 95 t29182 t29229)
(.stop 95 t29182 t29230)))
(.left false 812500000000000000000000000
(.stop 95 t29183 t26186)
(.right false 721875000000000000000000000
(.stop 95 t29184 t29229)
(.stop 95 t29184 t29230)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29178 t26450)
(.stop 95 t29178 t26451))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29198 t26450)
(.stop 127 t29198 t26451))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29183 t26450)
(.stop 95 t29184 t26450))
(.left false 812500000000000000000000000
(.stop 95 t29183 t26451)
(.stop 95 t29184 t26451))))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29187 t29232)
(.stop 95 t29187 t29231))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29188 t29229)
(.stop 95 t29188 t29230))
(.right false 721875000000000000000000000
(.stop 95 t29189 t29229)
(.stop 95 t29189 t29230)))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29190 t29229)
(.stop 95 t29190 t29230))
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t29195 t29234)
(.stop 95 t29195 t29233))
(.right true 66796875000000000000000000
(.stop 95 t29195 t29236)
(.stop 95 t29195 t29235))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29187 t26450)
(.stop 95 t29187 t26451))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 159 t29226 t26450)
(.stop 127 t29226 t26451))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29190 t26450)
(.stop 127 t29195 t26450))
(.left false 937500000000000000000000000
(.stop 95 t29190 t26451)
(.stop 127 t29195 t26451)))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29178 t26212)
(.stop 127 t29178 t26216))
(.right false 721875000000000000000000000
(.stop 127 t29178 t26211)
(.stop 127 t29178 t26214)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t29198 t26212)
(.left false 812500000000000000000000000
(.stop 127 t29181 t26211)
(.stop 127 t29182 t26211)))
(.right true 267187500000000000000000000
(.stop 255 t29198 t26216)
(.left false 812500000000000000000000000
(.stop 127 t29181 t26214)
(.stop 127 t29182 t26214))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29183 t26212)
(.stop 127 t29184 t26212))
(.left false 812500000000000000000000000
(.stop 127 t29183 t26211)
(.stop 127 t29184 t26211)))
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29183 t26216)
(.stop 127 t29184 t26216))
(.left false 812500000000000000000000000
(.stop 159 t29183 t26214)
(.stop 127 t29184 t26214))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t29187 t26212)
(.stop 127 t29187 t26216))
(.right false 721875000000000000000000000
(.stop 127 t29187 t26211)
(.stop 127 t29187 t26214)))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t29226 t26212)
(.left false 937500000000000000000000000
(.stop 127 t29190 t26212)
(.stop 127 t29195 t26212)))
(.left true 450761718750000000000000000
(.stop 159 t29226 t26216)
(.left false 937500000000000000000000000
(.stop 127 t29190 t26216)
(.stop 127 t29195 t26216))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 159 t29226 t26211)
(.stop 159 t29226 t26214))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29190 t26211)
(.stop 127 t29195 t26211))
(.left false 937500000000000000000000000
(.stop 127 t29190 t26214)
(.stop 127 t29195 t26214)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29201 t26175)
(.right false 515625000000000000000000000
(.stop 95 t29202 t29163)
(.stop 95 t29202 t29100)))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29201 t26436)
(.stop 95 t29202 t26436))
(.left false 812500000000000000000000000
(.stop 95 t29201 t26437)
(.stop 95 t29202 t26437))))
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t29205 t26173)
(.stop 63 t29205 t26168))
(.right false 515625000000000000000000000
(.stop 63 t29206 t26173)
(.stop 95 t29206 t26168))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29201 t26169)
(.left true 657963867187500000000000000
(.stop 95 t29203 t26169)
(.stop 95 t29204 t26169)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29237 t26167)
(.stop 95 t29238 t26167))
(.left true 657963867187500000000000000
(.stop 127 t29203 t26167)
(.stop 95 t29204 t26167))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29205 t26169)
(.stop 95 t29206 t26169))
(.left false 812500000000000000000000000
(.stop 63 t29205 t26167)
(.stop 95 t29206 t26167)))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29215 t29163)
(.stop 127 t29215 t29100))
(.right false 515625000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29209 t29163)
(.stop 95 t29210 t29163))
(.left true 657963867187500000000000000
(.stop 95 t29209 t29100)
(.stop 95 t29210 t29100))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29215 t26436)
(.left true 657963867187500000000000000
(.stop 95 t29209 t26436)
(.stop 95 t29210 t26436)))
(.left false 937500000000000000000000000
(.stop 127 t29215 t26437)
(.stop 127 t29216 t26437))))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t29211 t26173)
(.right true 124687500000000000000000000
(.stop 63 t29211 t29100)
(.stop 95 t29211 t26437)))
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29213 t26175)
(.stop 63 t29214 t26175))
(.right false 515625000000000000000000000
(.stop 95 t29212 t26436)
(.stop 95 t29212 t26437)))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29207 t26169)
(.stop 95 t29208 t26169))
(.left true 657963867187500000000000000
(.stop 127 t29209 t26169)
(.stop 95 t29210 t26169)))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29207 t26167)
(.stop 95 t29208 t26167))
(.right true 267187500000000000000000000
(.stop 127 t29216 t26208)
(.stop 127 t29216 t26207))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29211 t26169)
(.stop 95 t29212 t26169))
(.left false 937500000000000000000000000
(.stop 95 t29211 t26167)
(.stop 95 t29212 t26167))))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29201 t26186)
(.right false 721875000000000000000000000
(.stop 95 t29202 t29229)
(.stop 95 t29202 t29230)))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29201 t26450)
(.stop 95 t29201 t26451))
(.right false 721875000000000000000000000
(.stop 95 t29202 t26450)
(.stop 95 t29202 t26451))))
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t29205 t26186)
(.stop 95 t29205 t26185))
(.right true 124687500000000000000000000
(.stop 63 t29206 t26186)
(.stop 95 t29206 t26185))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29237 t26176)
(.stop 95 t29238 t26176))
(.right true 267187500000000000000000000
(.stop 127 t29202 t26212)
(.stop 127 t29202 t26211)))
(.left false 812500000000000000000000000
(.left true 657963867187500000000000000
(.stop 127 t29237 t26177)
(.stop 95 t29238 t26177))
(.right true 267187500000000000000000000
(.stop 127 t29202 t26216)
(.stop 127 t29202 t26214))))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29205 t26176)
(.stop 95 t29205 t26177))
(.right false 721875000000000000000000000
(.stop 95 t29206 t26176)
(.stop 95 t29206 t26177)))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29207 t29229)
(.stop 95 t29208 t29229))
(.left true 657963867187500000000000000
(.stop 95 t29207 t29230)
(.stop 95 t29208 t29230)))
(.right false 721875000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29209 t29229)
(.stop 95 t29210 t29229))
(.left true 657963867187500000000000000
(.stop 95 t29209 t29230)
(.stop 95 t29210 t29230))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29215 t26450)
(.stop 95 t29215 t26451))
(.right false 721875000000000000000000000
(.stop 127 t29216 t26450)
(.stop 127 t29216 t26451))))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t29211 t26186)
(.stop 127 t29211 t26185))
(.right true 124687500000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t29213 t26186)
(.stop 63 t29214 t26186))
(.right false 721875000000000000000000000
(.stop 95 t29212 t26450)
(.stop 95 t29212 t26451)))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t29215 t26212)
(.stop 127 t29215 t26211))
(.right true 267187500000000000000000000
(.stop 127 t29216 t26212)
(.stop 127 t29216 t26211)))
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29215 t26216)
(.stop 127 t29216 t26216))
(.left false 937500000000000000000000000
(.stop 127 t29215 t26214)
(.stop 95 t29216 t26214))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t29211 t26176)
(.stop 95 t29211 t26177))
(.right false 721875000000000000000000000
(.stop 95 t29212 t26176)
(.stop 127 t29212 t26177)))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t29221 t26418)
(.stop 63 t29222 t26418))
(.stop 47 t29220 t26418))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t29219 t26178)
(.stop 63 t29219 t26515))
(.stop 47 t29220 t26424)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t26170)
(.stop 95 t29224 t26170))
(.left false 937500000000000000000000000
(.stop 63 t29223 t26556)
(.stop 63 t29224 t26556)))
(.stop 63 t29225 t26418))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t26178)
(.stop 95 t29224 t26178))
(.left false 937500000000000000000000000
(.stop 63 t29223 t26515)
(.stop 63 t29224 t26515)))
(.left false 937500000000000000000000000
(.stop 47 t29239 t26424)
(.stop 47 t29240 t26424)))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29241 t26382)
(.stop 31 t29242 t26382))
(.left false 625000000000000000000000000
(.stop 31 t29241 t26464)
(.right false 618750000000000000000000000
(.stop 31 t29242 t26418)
(.stop 31 t29242 t26424))))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29243 t26382)
(.stop 23 t29244 t26382))
(.left false 625000000000000000000000000
(.stop 23 t29243 t26464)
(.stop 23 t29244 t26464))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29245 t26470)
(.stop 23 t29246 t26470))
(.left false 625000000000000000000000000
(.stop 15 t29247 t26470)
(.stop 15 t29248 t26470))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 47 t29249 t26382)
(.right false 618750000000000000000000000
(.stop 31 t29249 t26418)
(.stop 47 t29249 t26424)))
(.right false 412500000000000000000000000
(.stop 23 t29250 t26382)
(.stop 23 t29250 t26464)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29251 t26382)
(.stop 23 t29252 t26382))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29251 t26418)
(.stop 23 t29252 t26418))
(.left true 1776855468750000000000000000
(.stop 31 t29251 t26424)
(.stop 23 t29252 t26424))))
(.right false 412500000000000000000000000
(.stop 23 t29253 t26382)
(.left true 2513574218750000000000000000
(.stop 23 t29254 t26464)
(.stop 15 t29255 t26464)))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t29256 t26382)
(.stop 15 t29256 t26464))
(.stop 23 t29257 t26470))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29258 t26382)
(.stop 23 t29258 t26464))
(.left true 4429042968750000000000000000
(.stop 15 t29259 t26470)
(.stop 15 t29260 t26470))))))))

theorem tree01_ok : Route.test 92 359 61374882025406 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t29048 t26233)
(.left true 358671875000000000000000000
(.stop 63 t29049 t26233)
(.stop 47 t29050 t26233)))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29048 t26234)
(.left true 358671875000000000000000000
(.stop 63 t29051 t26235)
(.stop 63 t29052 t26235)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t29049 t26234)
(.stop 63 t29050 t26234))
(.left true 358671875000000000000000000
(.stop 127 t29049 t26235)
(.left true 450761718750000000000000000
(.stop 63 t29053 t26235)
(.stop 47 t29054 t26235))))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t29055 t26233)
(.stop 47 t29056 t26233))
(.left false 125000000000000000000000000
(.stop 47 t29055 t26582)
(.stop 47 t29056 t26582)))
(.left false 125000000000000000000000000
(.stop 31 t29094 t26583)
(.stop 31 t29095 t26583))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29058 t26233)
(.right false 103125000000000000000000000
(.stop 47 t29261 t26236)
(.stop 63 t29261 t26237)))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29063 t26236)
(.stop 95 t29063 t26237))
(.right false 103125000000000000000000000
(.stop 63 t29064 t26236)
(.left true 450761718750000000000000000
(.stop 63 t29065 t26237)
(.stop 63 t29066 t26237)))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t29058 t26234)
(.left true 450761718750000000000000000
(.stop 63 t29059 t26234)
(.stop 47 t29060 t26234)))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t29096 t26235)
(.stop 159 t29097 t26235))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t29061 t26235)
(.stop 95 t29062 t26235))
(.stop 63 t29060 t26235))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29063 t26334)
(.left false 437500000000000000000000000
(.stop 95 t29069 t26335)
(.stop 95 t29070 t26335)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29067 t26234)
(.stop 95 t29068 t26234))
(.stop 95 t29066 t26234)))
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29069 t26238)
(.stop 127 t29069 t26239))
(.right false 360937500000000000000000000
(.stop 95 t29070 t26238)
(.stop 127 t29070 t26239)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t29067 t26235)
(.stop 127 t29068 t26235))
(.left false 437500000000000000000000000
(.stop 63 t29071 t26235)
(.stop 95 t29072 t26235)))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29073 t26233)
(.left true 745449218750000000000000000
(.stop 47 t29074 t26582)
(.stop 47 t29075 t26582)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t29076 t26233)
(.stop 47 t29077 t26233))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t29076 t26234)
(.stop 63 t29076 t26235))
(.stop 47 t29077 t26582))))
(.left false 375000000000000000000000000
(.stop 47 t29078 t26583)
(.left true 1187480468750000000000000000
(.stop 47 t29117 t26583)
(.stop 31 t29118 t26583))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29051 t26240)
(.left false 62500000000000000000000000
(.stop 95 t29262 t26242)
(.right false 567187500000000000000000000
(.stop 95 t29263 t26244)
(.stop 95 t29263 t26245))))
(.right false 515625000000000000000000000
(.stop 95 t29052 t26240)
(.left true 450761718750000000000000000
(.stop 63 t29080 t26242)
(.stop 47 t29081 t26242))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29082 t26240)
(.right false 464062500000000000000000000
(.stop 95 t29083 t26336)
(.stop 95 t29083 t26337)))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t29082 t26244)
(.left false 156250000000000000000000000
(.stop 95 t29264 t26245)
(.stop 95 t29265 t26245)))
(.right false 567187500000000000000000000
(.stop 159 t29083 t26244)
(.left false 218750000000000000000000000
(.stop 127 t29266 t26245)
(.stop 255 t29267 t26245)))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29053 t26240)
(.stop 63 t29054 t26240))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 95 t29086 t26242)
(.stop 95 t29087 t26242))
(.stop 63 t29054 t26242)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29262 t26254)
(.stop 95 t29262 t26255))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t29268 t26254)
(.stop 95 t29269 t26254))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t29270 t26255)
(.stop 95 t29271 t26255))
(.stop 95 t29269 t26255))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t29272 t26259)
(.stop 95 t29273 t26259))
(.left true 303417968750000000000000000
(.left false 31250000000000000000000000
(.stop 95 t29274 t26261)
(.stop 95 t29275 t26261))
(.left false 31250000000000000000000000
(.stop 95 t29276 t26261)
(.stop 95 t29277 t26261))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t29270 t26259)
(.right true 298750000000000000000000000
(.stop 63 t29271 t26287)
(.stop 127 t29271 t26288)))
(.left false 93750000000000000000000000
(.stop 95 t29278 t26259)
(.stop 127 t29279 t26259)))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t29270 t26262)
(.stop 127 t29270 t26303))
(.right true 298750000000000000000000000
(.stop 95 t29271 t26262)
(.right false 799218750000000000000000000
(.stop 127 t29271 t26263)
(.right true 315937500000000000000000000
(.stop 95 t29271 t26264)
(.stop 127 t29271 t26265)))))
(.left false 93750000000000000000000000
(.left true 326440429687500000000000000
(.stop 95 t29280 t26261)
(.stop 95 t29281 t26261))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t29282 t26262)
(.stop 127 t29282 t26303))
(.stop 95 t29283 t26261)))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 63 t29284 t26285)
(.stop 95 t29285 t26285))
(.stop 63 t29081 t26285))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 95 t29284 t26327)
(.right false 773437500000000000000000000
(.stop 95 t29285 t26259)
(.stop 95 t29285 t26261)))
(.stop 63 t29081 t26327))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 127 t29264 t26254)
(.left true 303417968750000000000000000
(.stop 95 t29286 t26254)
(.stop 95 t29287 t26254)))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29288 t26255)
(.stop 95 t29289 t26255))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29286 t28934)
(.stop 127 t29286 t28935))
(.left true 326440429687500000000000000
(.stop 95 t29290 t26255)
(.stop 95 t29291 t26255)))))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29292 t26254)
(.stop 127 t29293 t26254))
(.left true 303417968750000000000000000
(.stop 127 t29294 t26254)
(.stop 127 t29295 t26254)))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29292 t28934)
(.stop 255 t29292 t28935))
(.left true 326440429687500000000000000
(.stop 127 t29296 t26255)
(.stop 95 t29297 t26255)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29294 t28934)
(.right false 696093750000000000000000000
(.stop 127 t29294 t28940)
(.stop 127 t29294 t28941)))
(.left true 326440429687500000000000000
(.stop 159 t29298 t26255)
(.stop 127 t29299 t26255))))))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29288 t26287)
(.right false 747656250000000000000000000
(.stop 127 t29288 t28944)
(.stop 127 t29288 t28945)))
(.left true 326440429687500000000000000
(.stop 127 t29300 t26259)
(.stop 95 t29301 t26259)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29286 t26287)
(.right false 747656250000000000000000000
(.stop 127 t29286 t28944)
(.right true 315937500000000000000000000
(.stop 95 t29286 t28946)
(.stop 159 t29286 t28948))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29290 t26287)
(.right false 747656250000000000000000000
(.stop 95 t29290 t28944)
(.stop 127 t29290 t28945)))
(.stop 95 t29291 t26259))))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29288 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29288 t26293)
(.left false 140625000000000000000000000
(.stop 127 t29302 t26294)
(.stop 127 t29303 t26294)))
(.right true 315937500000000000000000000
(.stop 95 t29288 t26264)
(.left false 140625000000000000000000000
(.stop 127 t29302 t26265)
(.stop 159 t29303 t26265)))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29300 t26262)
(.right false 799218750000000000000000000
(.stop 127 t29300 t26263)
(.right true 315937500000000000000000000
(.stop 95 t29300 t26264)
(.stop 127 t29300 t26265))))
(.stop 127 t29301 t26261)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29286 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29286 t26293)
(.left false 171875000000000000000000000
(.stop 127 t29304 t26294)
(.stop 127 t29305 t26294)))
(.right true 315937500000000000000000000
(.stop 95 t29286 t26264)
(.left false 171875000000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t29304 t26274)
(.stop 159 t29304 t26275))
(.right true 327109375000000000000000000
(.stop 95 t29305 t26274)
(.stop 159 t29305 t26275))))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29290 t26262)
(.right false 799218750000000000000000000
(.stop 191 t29290 t26263)
(.right true 315937500000000000000000000
(.stop 95 t29290 t26264)
(.left false 171875000000000000000000000
(.stop 127 t29306 t26265)
(.stop 127 t29307 t26265)))))
(.right true 298750000000000000000000000
(.stop 95 t29291 t26262)
(.stop 159 t29291 t26303))))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29292 t26287)
(.right false 747656250000000000000000000
(.stop 159 t29292 t28944)
(.right true 315937500000000000000000000
(.stop 95 t29292 t28946)
(.stop 159 t29292 t28948))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29296 t26287)
(.right false 747656250000000000000000000
(.stop 127 t29296 t28944)
(.stop 127 t29296 t28945)))
(.stop 127 t29297 t26259)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29294 t26287)
(.right false 747656250000000000000000000
(.stop 191 t29294 t28944)
(.right true 315937500000000000000000000
(.stop 95 t29294 t28946)
(.stop 159 t29294 t28948))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29298 t26287)
(.right false 747656250000000000000000000
(.stop 127 t29298 t28944)
(.stop 159 t29298 t28945)))
(.stop 159 t29299 t26259))))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29292 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29292 t26293)
(.left false 203125000000000000000000000
(.stop 159 t29308 t26294)
(.stop 159 t29309 t26294)))
(.right true 315937500000000000000000000
(.stop 95 t29292 t26264)
(.left false 203125000000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t29308 t26274)
(.stop 159 t29308 t26275))
(.stop 159 t29309 t26265)))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29296 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29296 t26293)
(.stop 127 t29296 t26294))
(.right true 315937500000000000000000000
(.stop 95 t29296 t26264)
(.left false 203125000000000000000000000
(.stop 127 t29310 t26265)
(.stop 127 t29311 t26265)))))
(.right true 298750000000000000000000000
(.stop 95 t29297 t26262)
(.right false 799218750000000000000000000
(.stop 127 t29297 t26263)
(.stop 127 t29297 t26276)))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29294 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29294 t26293)
(.stop 191 t29294 t26294))
(.right true 315937500000000000000000000
(.stop 95 t29294 t26264)
(.stop 255 t29294 t26265))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29298 t26262)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t29298 t26293)
(.stop 159 t29298 t26294))
(.right true 315937500000000000000000000
(.stop 95 t29298 t26264)
(.stop 255 t29298 t26265))))
(.right true 298750000000000000000000000
(.stop 95 t29299 t26262)
(.right false 799218750000000000000000000
(.stop 127 t29299 t26263)
(.stop 159 t29299 t26276)))))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t29086 t26254)
(.stop 95 t29086 t26255))
(.right false 670312500000000000000000000
(.stop 95 t29087 t26254)
(.left true 400112304687500000000000000
(.stop 95 t29312 t26255)
(.stop 95 t29313 t26255))))
(.left false 187500000000000000000000000
(.stop 63 t29084 t26285)
(.stop 63 t29085 t26285)))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t29314 t26259)
(.stop 63 t29315 t26259))
(.left true 400112304687500000000000000
(.stop 127 t29314 t26261)
(.stop 95 t29315 t26261)))
(.right false 773437500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29312 t26259)
(.stop 95 t29313 t26259))
(.left true 400112304687500000000000000
(.left false 218750000000000000000000000
(.stop 95 t29316 t26261)
(.stop 127 t29317 t26261))
(.stop 95 t29313 t26261))))
(.left false 187500000000000000000000000
(.stop 63 t29084 t26327)
(.stop 95 t29085 t26327)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t29055 t26639)
(.left true 745449218750000000000000000
(.stop 63 t29090 t26639)
(.stop 47 t29091 t26639)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t29088 t26640)
(.stop 47 t29089 t26640))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t29090 t26285)
(.stop 63 t29090 t26327))
(.stop 47 t29091 t26640))))
(.right false 618750000000000000000000000
(.stop 47 t29057 t26639)
(.left false 125000000000000000000000000
(.stop 47 t29094 t26640)
(.stop 47 t29095 t26640)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t29096 t26336)
(.stop 127 t29096 t26337))
(.right false 464062500000000000000000000
(.stop 127 t29097 t26336)
(.stop 159 t29097 t26337)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29318 t26244)
(.stop 127 t29319 t26244))
(.left true 303417968750000000000000000
(.stop 159 t29318 t26245)
(.left false 281250000000000000000000000
(.stop 127 t29320 t26245)
(.stop 127 t29321 t26245))))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t29322 t26244)
(.stop 127 t29323 t26244))
(.left true 303417968750000000000000000
(.stop 255 t29322 t26245)
(.left false 343750000000000000000000000
(.stop 127 t29324 t26245)
(.stop 127 t29325 t26245))))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t29061 t26240)
(.stop 63 t29098 t26240))
(.left true 450761718750000000000000000
(.stop 95 t29062 t26240)
(.stop 63 t29099 t26240)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 567187500000000000000000000
(.stop 95 t29061 t26244)
(.stop 95 t29061 t26245))
(.stop 63 t29098 t26242))
(.left true 450761718750000000000000000
(.right false 567187500000000000000000000
(.stop 95 t29062 t26244)
(.stop 127 t29062 t26245))
(.stop 95 t29099 t26242)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t29069 t26336)
(.stop 255 t29069 t26337))
(.right false 464062500000000000000000000
(.stop 191 t29070 t26336)
(.left true 303417968750000000000000000
(.stop 159 t29326 t26337)
(.stop 159 t29327 t26337))))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29328 t26244)
(.stop 159 t29329 t26244))
(.left true 303417968750000000000000000
(.stop 159 t29328 t26245)
(.stop 255 t29329 t26245)))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29326 t26244)
(.stop 159 t29327 t26244))
(.left true 303417968750000000000000000
(.stop 159 t29326 t26245)
(.stop 159 t29327 t26245)))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 127 t29067 t26240)
(.stop 191 t29068 t26240))
(.left false 437500000000000000000000000
(.stop 95 t29071 t26240)
(.stop 95 t29072 t26240)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29067 t26244)
(.stop 127 t29067 t26245))
(.right false 567187500000000000000000000
(.stop 127 t29068 t26244)
(.stop 159 t29068 t26245)))
(.left false 437500000000000000000000000
(.stop 95 t29071 t26242)
(.stop 127 t29072 t26242))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29330 t26254)
(.stop 159 t29320 t26254))
(.left true 303417968750000000000000000
(.stop 159 t29331 t26254)
(.stop 159 t29321 t26254)))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29330 t28934)
(.stop 191 t29330 t28935))
(.left true 326440429687500000000000000
(.stop 159 t29332 t26255)
(.stop 127 t29333 t26255)))
(.left true 303417968750000000000000000
(.stop 191 t29331 t26255)
(.left true 326440429687500000000000000
(.stop 159 t29334 t26255)
(.stop 127 t29335 t26255)))))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 159 t29336 t26254)
(.stop 159 t29337 t26254))
(.left false 343750000000000000000000000
(.stop 159 t29324 t26254)
(.stop 159 t29325 t26254)))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 159 t29336 t26255)
(.stop 159 t29337 t26255))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t29338 t26255)
(.stop 127 t29339 t26255))
(.stop 159 t29325 t26255)))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29330 t26287)
(.right false 747656250000000000000000000
(.stop 159 t29330 t28944)
(.stop 159 t29330 t28945)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29332 t26287)
(.right false 747656250000000000000000000
(.stop 127 t29332 t28944)
(.stop 159 t29332 t28945)))
(.stop 159 t29333 t26259)))
(.left true 303417968750000000000000000
(.stop 255 t29331 t26259)
(.left true 326440429687500000000000000
(.stop 255 t29334 t26259)
(.stop 159 t29335 t26259))))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29330 t26262)
(.right false 799218750000000000000000000
(.stop 191 t29330 t26263)
(.stop 191 t29330 t26276)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29332 t26262)
(.right false 799218750000000000000000000
(.stop 159 t29332 t26263)
(.stop 191 t29332 t26276)))
(.right true 298750000000000000000000000
(.stop 95 t29333 t26262)
(.right false 799218750000000000000000000
(.stop 127 t29333 t26263)
(.stop 159 t29333 t26276)))))
(.left true 303417968750000000000000000
(.stop 255 t29331 t26261)
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t29334 t26262)
(.stop 191 t29334 t26303))
(.right true 298750000000000000000000000
(.stop 95 t29335 t26262)
(.stop 191 t29335 t26303))))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 159 t29336 t26259)
(.stop 159 t29337 t26259))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t29338 t26259)
(.stop 159 t29339 t26259))
(.stop 191 t29325 t26259)))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 159 t29336 t26261)
(.stop 159 t29337 t26261))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t29338 t26261)
(.stop 159 t29339 t26261))
(.stop 191 t29325 t26261))))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right false 670312500000000000000000000
(.stop 127 t29061 t26254)
(.left true 400112304687500000000000000
(.stop 127 t29340 t26255)
(.stop 95 t29341 t26255)))
(.stop 95 t29098 t26285))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 191 t29340 t26259)
(.left false 281250000000000000000000000
(.stop 127 t29342 t26261)
(.stop 127 t29343 t26261)))
(.right false 773437500000000000000000000
(.stop 95 t29341 t26259)
(.stop 95 t29341 t26261)))
(.stop 127 t29098 t26327)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 670312500000000000000000000
(.stop 127 t29101 t26254)
(.stop 127 t29101 t26255))
(.stop 127 t29102 t26285))
(.stop 95 t29099 t26285))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t29344 t26259)
(.stop 127 t29345 t26259))
(.left false 343750000000000000000000000
(.stop 127 t29344 t26261)
(.stop 127 t29345 t26261)))
(.right false 773437500000000000000000000
(.stop 95 t29102 t26259)
(.stop 127 t29102 t26261)))
(.left true 510620117187500000000000000
(.stop 95 t29103 t26327)
(.stop 95 t29104 t26327))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t29328 t26254)
(.left false 406250000000000000000000000
(.stop 159 t29346 t26254)
(.stop 159 t29347 t26254)))
(.left true 303417968750000000000000000
(.stop 191 t29328 t26255)
(.left false 406250000000000000000000000
(.stop 159 t29346 t26255)
(.stop 159 t29347 t26255))))
(.right false 670312500000000000000000000
(.stop 319 t29070 t26254)
(.stop 359 t29070 t26255)))
(.left false 437500000000000000000000000
(.left true 303417968750000000000000000
(.right false 773437500000000000000000000
(.stop 191 t29328 t26259)
(.stop 191 t29328 t26261))
(.right false 773437500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t29346 t26259)
(.stop 159 t29347 t26259))
(.left false 406250000000000000000000000
(.stop 159 t29346 t26261)
(.stop 159 t29347 t26261))))
(.left true 303417968750000000000000000
(.stop 191 t29326 t26327)
(.right false 773437500000000000000000000
(.stop 191 t29327 t26259)
(.stop 191 t29327 t26261)))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.right false 670312500000000000000000000
(.stop 127 t29348 t26254)
(.stop 159 t29348 t26255))
(.stop 127 t29349 t26285))
(.left true 400112304687500000000000000
(.stop 191 t29105 t26285)
(.stop 127 t29106 t26285)))
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 159 t29348 t26259)
(.stop 191 t29348 t26261))
(.right false 773437500000000000000000000
(.stop 127 t29349 t26259)
(.stop 127 t29349 t26261)))
(.left true 400112304687500000000000000
(.stop 255 t29105 t26327)
(.stop 191 t29106 t26327))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t29071 t26285)
(.left true 510620117187500000000000000
(.stop 95 t29109 t26285)
(.stop 95 t29110 t26285)))
(.left false 437500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29107 t26327)
(.stop 95 t29108 t26327))
(.left true 510620117187500000000000000
(.stop 127 t29109 t26327)
(.stop 95 t29110 t26327))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t29074 t26240)
(.stop 63 t29074 t26242))
(.stop 47 t29075 t26639))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t29076 t26240)
(.left false 437500000000000000000000000
(.stop 63 t29113 t26242)
(.stop 63 t29114 t26242)))
(.stop 63 t29077 t26639)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t29111 t26285)
(.stop 63 t29112 t26285))
(.left false 312500000000000000000000000
(.stop 63 t29111 t26327)
(.stop 63 t29112 t26327)))
(.stop 47 t29075 t26640))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t29113 t26285)
(.stop 95 t29114 t26285))
(.left false 437500000000000000000000000
(.stop 95 t29113 t26327)
(.stop 95 t29114 t26327)))
(.left false 437500000000000000000000000
(.stop 47 t29115 t26640)
(.stop 63 t29116 t26640)))))
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t29078 t26639)
(.stop 47 t29079 t26639))
(.left false 375000000000000000000000000
(.stop 47 t29078 t26640)
(.stop 63 t29079 t26640)))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t29119 t26583)
(.stop 23 t29120 t26583))
(.left true 2126796875000000000000000000
(.stop 31 t29119 t26659)
(.stop 23 t29120 t26659)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t29121 t26583)
(.stop 23 t29124 t26583))
(.left true 2126796875000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t29122 t26659)
(.stop 31 t29123 t26659))
(.stop 23 t29124 t26659))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t29125 t26660)
(.stop 23 t29126 t26660))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t29127 t26583)
(.stop 15 t29127 t26659))
(.stop 23 t29128 t26660)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29129 t26236)
(.right false 154687500000000000000000000
(.stop 63 t29129 t28986)
(.stop 95 t29129 t28987)))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t29130 t26236)
(.stop 63 t29131 t26236))
(.left true 450761718750000000000000000
(.stop 95 t29130 t26237)
(.stop 95 t29131 t26237))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t29132 t26236)
(.left true 450761718750000000000000000
(.stop 95 t29133 t26236)
(.stop 95 t29134 t26236)))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29132 t28986)
(.left false 687500000000000000000000000
(.stop 95 t29161 t28987)
(.stop 95 t29162 t28987)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t26237)
(.stop 95 t29136 t26237))
(.left false 687500000000000000000000000
(.stop 95 t29137 t26237)
(.stop 95 t29138 t26237))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29143 t26334)
(.stop 95 t29144 t26334))
(.left false 562500000000000000000000000
(.stop 95 t29143 t26335)
(.stop 127 t29144 t26335)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29130 t26334)
(.left false 562500000000000000000000000
(.stop 95 t29139 t26335)
(.stop 95 t29140 t26335)))
(.left false 562500000000000000000000000
(.stop 63 t29141 t26234)
(.stop 95 t29142 t26234))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t29143 t26238)
(.left true 303417968750000000000000000
(.stop 127 t29350 t26238)
(.stop 127 t29351 t26238)))
(.left false 562500000000000000000000000
(.stop 255 t29143 t26239)
(.left true 303417968750000000000000000
(.stop 159 t29350 t26239)
(.stop 159 t29351 t26239))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29139 t26238)
(.stop 95 t29139 t26239))
(.right false 360937500000000000000000000
(.stop 95 t29140 t26238)
(.stop 127 t29140 t26239)))
(.left false 562500000000000000000000000
(.stop 95 t29141 t26235)
(.stop 95 t29142 t26235)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29161 t26334)
(.stop 127 t29162 t26334))
(.left false 687500000000000000000000000
(.stop 191 t29161 t26335)
(.right false 283593750000000000000000000
(.stop 127 t29162 t29014)
(.stop 159 t29162 t29015))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29135 t26334)
(.stop 95 t29136 t26334))
(.left false 687500000000000000000000000
(.stop 95 t29135 t26335)
(.stop 127 t29136 t26335)))
(.left false 687500000000000000000000000
(.stop 95 t29137 t26234)
(.right false 257812500000000000000000000
(.stop 95 t29138 t26334)
(.stop 95 t29138 t26335)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29352 t26238)
(.stop 159 t29353 t26238))
(.right true 298750000000000000000000000
(.stop 95 t29162 t29020)
(.left true 303417968750000000000000000
(.stop 159 t29354 t29021)
(.stop 159 t29355 t29021))))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t29352 t26239)
(.stop 191 t29353 t26239))
(.right true 298750000000000000000000000
(.stop 95 t29162 t29000)
(.left true 303417968750000000000000000
(.stop 191 t29354 t29001)
(.stop 191 t29355 t29001)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29135 t26238)
(.stop 127 t29136 t26238))
(.left false 687500000000000000000000000
(.stop 127 t29135 t26239)
(.stop 159 t29136 t26239)))
(.left false 687500000000000000000000000
(.stop 127 t29137 t26235)
(.right false 360937500000000000000000000
(.stop 95 t29138 t26238)
(.stop 95 t29138 t26239))))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29145 t26236)
(.stop 63 t29145 t26237))
(.stop 47 t29146 t26233))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 95 t29145 t26234)
(.left false 562500000000000000000000000
(.stop 63 t29147 t26235)
(.stop 63 t29148 t26235)))
(.stop 63 t29146 t26582)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 95 t29149 t26236)
(.left false 687500000000000000000000000
(.stop 63 t29150 t26237)
(.stop 63 t29151 t26237)))
(.stop 63 t29152 t26233))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 687500000000000000000000000
(.stop 63 t29150 t26234)
(.stop 95 t29151 t26234))
(.stop 63 t29152 t26234))
(.left true 745449218750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29150 t26235)
(.stop 95 t29151 t26235))
(.stop 63 t29152 t26235)))))
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t29356 t26233)
(.stop 47 t29356 t26582))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29155 t26233)
(.stop 31 t29156 t26233))
(.left true 1187480468750000000000000000
(.stop 47 t29155 t26582)
(.stop 31 t29156 t26582))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29357 t26336)
(.stop 159 t29358 t26336))
(.left true 303417968750000000000000000
(.stop 159 t29357 t26337)
(.stop 159 t29358 t26337)))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t29350 t26336)
(.stop 159 t29351 t26336))
(.left true 303417968750000000000000000
(.stop 191 t29350 t26337)
(.stop 159 t29351 t26337))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29139 t26336)
(.stop 127 t29139 t26337))
(.right false 464062500000000000000000000
(.stop 127 t29140 t26336)
(.stop 127 t29140 t26337)))
(.left false 562500000000000000000000000
(.stop 95 t29141 t26240)
(.stop 127 t29142 t26240))))
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29357 t26244)
(.stop 159 t29358 t26244))
(.stop 255 t29143 t26245))
(.right false 567187500000000000000000000
(.stop 255 t29144 t26244)
(.stop 191 t29144 t26245)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29139 t26244)
(.stop 159 t29139 t26245))
(.right false 567187500000000000000000000
(.stop 127 t29140 t26244)
(.stop 159 t29140 t26245)))
(.left false 562500000000000000000000000
(.stop 127 t29141 t26242)
(.stop 127 t29142 t26242)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t29352 t26336)
(.stop 191 t29353 t26336))
(.left true 303417968750000000000000000
(.stop 255 t29354 t26336)
(.stop 255 t29355 t26336)))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t29352 t26337)
(.stop 191 t29353 t26337))
(.left true 303417968750000000000000000
(.stop 191 t29354 t26337)
(.stop 191 t29355 t26337))))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29135 t26336)
(.stop 127 t29135 t26337))
(.right false 464062500000000000000000000
(.stop 159 t29136 t26336)
(.stop 159 t29136 t26337)))
(.left false 687500000000000000000000000
(.stop 127 t29137 t26240)
(.stop 159 t29138 t26240))))
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 255 t29161 t26244)
(.stop 159 t29161 t26245))
(.right false 567187500000000000000000000
(.stop 191 t29162 t26244)
(.stop 159 t29162 t26245)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t29135 t26244)
(.stop 127 t29135 t26245))
(.right false 567187500000000000000000000
(.stop 127 t29136 t26244)
(.stop 127 t29136 t26245)))
(.left false 687500000000000000000000000
(.stop 127 t29137 t26242)
(.stop 127 t29138 t26242))))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 191 t29143 t26254)
(.stop 191 t29143 t26255))
(.stop 319 t29144 t26285))
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t29357 t26327)
(.stop 255 t29358 t26327))
(.stop 191 t29144 t26327)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t29164 t26285)
(.stop 127 t29165 t26285))
(.stop 191 t29140 t26285))
(.left false 562500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t29164 t26327)
(.stop 127 t29165 t26327))
(.stop 191 t29140 t26327)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29157 t26285)
(.stop 95 t29158 t26285))
(.stop 159 t29142 t26285))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t29157 t26327)
(.stop 127 t29158 t26327))
(.stop 255 t29142 t26327)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t29161 t26285)
(.stop 191 t29162 t26285))
(.left false 687500000000000000000000000
(.stop 159 t29161 t26327)
(.stop 159 t29162 t26327)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29135 t26285)
(.stop 159 t29136 t26285))
(.left false 687500000000000000000000000
(.stop 159 t29135 t26327)
(.stop 127 t29136 t26327)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t29137 t26285)
(.stop 159 t29138 t26285))
(.left false 687500000000000000000000000
(.stop 191 t29137 t26327)
(.stop 159 t29138 t26327)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t29147 t26240)
(.stop 95 t29148 t26240))
(.left false 562500000000000000000000000
(.stop 95 t29147 t26242)
(.stop 95 t29148 t26242)))
(.right false 515625000000000000000000000
(.stop 63 t29146 t26240)
(.stop 63 t29146 t26242)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t29150 t26240)
(.stop 95 t29151 t26240))
(.left false 687500000000000000000000000
(.stop 95 t29150 t26242)
(.stop 127 t29151 t26242)))
(.right false 515625000000000000000000000
(.stop 95 t29152 t26240)
(.stop 95 t29152 t26242))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t29147 t26285)
(.stop 127 t29148 t26285))
(.left false 562500000000000000000000000
(.stop 127 t29147 t26327)
(.stop 191 t29148 t26327)))
(.right false 721875000000000000000000000
(.stop 63 t29146 t26285)
(.stop 95 t29146 t26327)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t29150 t26285)
(.stop 127 t29151 t26285))
(.left false 687500000000000000000000000
(.stop 191 t29150 t26327)
(.stop 159 t29151 t26327)))
(.right false 721875000000000000000000000
(.stop 95 t29152 t26285)
(.stop 127 t29152 t26327)))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29153 t26639)
(.stop 31 t29154 t26639))
(.left true 1187480468750000000000000000
(.stop 47 t29153 t26640)
(.stop 31 t29154 t26640)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29155 t26639)
(.stop 31 t29156 t26639))
(.left true 1187480468750000000000000000
(.stop 47 t29155 t26640)
(.stop 31 t29156 t26640)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29359 t26236)
(.stop 95 t29360 t26236))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t26236)
(.stop 95 t29182 t26236))
(.left false 812500000000000000000000000
(.stop 95 t29183 t26236)
(.stop 95 t29184 t26236))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29359 t28986)
(.stop 95 t29360 t28986))
(.left false 812500000000000000000000000
(.stop 95 t29359 t28987)
(.stop 95 t29360 t28987)))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t28986)
(.stop 95 t29182 t28986))
(.left false 812500000000000000000000000
(.stop 95 t29181 t28987)
(.stop 95 t29182 t28987)))
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29183 t28986)
(.stop 95 t29183 t28987))
(.right false 154687500000000000000000000
(.stop 95 t29184 t28986)
(.stop 95 t29184 t28987))))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29361 t26236)
(.stop 95 t29362 t26236))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29188 t26236)
(.stop 127 t29189 t26236))
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t29190 t29004)
(.stop 95 t29190 t29005))
(.right false 51562500000000000000000000
(.stop 95 t29195 t29004)
(.stop 95 t29195 t29005)))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29361 t28986)
(.stop 95 t29362 t28986))
(.left false 937500000000000000000000000
(.stop 127 t29361 t28987)
(.stop 127 t29362 t28987)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29188 t28986)
(.stop 95 t29188 t28987))
(.right false 154687500000000000000000000
(.stop 95 t29189 t28986)
(.stop 127 t29189 t28987)))
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t29190 t28986)
(.stop 95 t29190 t28987))
(.right false 154687500000000000000000000
(.stop 95 t29195 t28986)
(.stop 95 t29195 t28987)))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.right false 232031250000000000000000000
(.stop 95 t29359 t29008)
(.stop 127 t29359 t29009))
(.right false 232031250000000000000000000
(.stop 127 t29360 t29008)
(.stop 127 t29360 t29009)))
(.left false 812500000000000000000000000
(.right false 283593750000000000000000000
(.stop 159 t29359 t29014)
(.stop 255 t29359 t29015))
(.right false 283593750000000000000000000
(.stop 191 t29360 t29014)
(.right true 298750000000000000000000000
(.stop 95 t29360 t29363)
(.stop 159 t29360 t29364)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t29181 t26334)
(.stop 127 t29182 t26334))
(.left false 812500000000000000000000000
(.stop 127 t29181 t26335)
(.stop 159 t29182 t26335)))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29183 t26334)
(.stop 95 t29183 t26335))
(.right false 257812500000000000000000000
(.stop 95 t29184 t26334)
(.stop 95 t29184 t26335)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29359 t29020)
(.right false 335156250000000000000000000
(.stop 159 t29359 t29365)
(.stop 191 t29359 t29366)))
(.right true 298750000000000000000000000
(.stop 95 t29360 t29020)
(.right false 335156250000000000000000000
(.stop 191 t29360 t29365)
(.stop 191 t29360 t29366))))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29359 t29000)
(.left true 303417968750000000000000000
(.stop 191 t29367 t29001)
(.stop 191 t29368 t29001)))
(.right true 298750000000000000000000000
(.stop 127 t29360 t29000)
(.left true 303417968750000000000000000
(.stop 255 t29369 t29001)
(.stop 255 t29370 t29001)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t26238)
(.stop 255 t29182 t26238))
(.left false 812500000000000000000000000
(.stop 159 t29181 t26239)
(.stop 191 t29182 t26239)))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29183 t26238)
(.stop 95 t29183 t26239))
(.right false 360937500000000000000000000
(.stop 95 t29184 t26238)
(.stop 127 t29184 t26239))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.right false 232031250000000000000000000
(.stop 127 t29361 t29008)
(.stop 159 t29361 t29009))
(.right false 232031250000000000000000000
(.stop 127 t29362 t29008)
(.stop 159 t29362 t29009)))
(.left false 937500000000000000000000000
(.right false 283593750000000000000000000
(.stop 255 t29361 t29014)
(.right true 298750000000000000000000000
(.stop 95 t29361 t29363)
(.stop 159 t29361 t29364)))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29362 t29371)
(.stop 159 t29362 t29372))
(.right true 298750000000000000000000000
(.stop 95 t29362 t29363)
(.stop 159 t29362 t29364)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29188 t26334)
(.left true 400112304687500000000000000
(.stop 127 t29373 t26334)
(.stop 95 t29374 t26334)))
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t29375 t26335)
(.stop 95 t29376 t26335))
(.left true 400112304687500000000000000
(.stop 127 t29373 t26335)
(.stop 127 t29374 t26335))))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t29190 t26334)
(.stop 127 t29190 t26335))
(.right false 257812500000000000000000000
(.stop 127 t29195 t26334)
(.stop 127 t29195 t26335)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t29361 t29020)
(.right false 335156250000000000000000000
(.stop 191 t29361 t29365)
(.stop 255 t29361 t29366)))
(.right true 298750000000000000000000000
(.stop 95 t29362 t29020)
(.right false 335156250000000000000000000
(.stop 191 t29362 t29365)
(.stop 191 t29362 t29366))))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t29361 t29000)
(.right false 386718750000000000000000000
(.stop 255 t29361 t29377)
(.stop 191 t29361 t29378)))
(.right true 298750000000000000000000000
(.stop 95 t29362 t29000)
(.right false 386718750000000000000000000
(.stop 191 t29362 t29377)
(.stop 191 t29362 t29378)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t29375 t26238)
(.stop 127 t29376 t26238))
(.left true 400112304687500000000000000
(.stop 159 t29373 t26238)
(.stop 127 t29374 t26238)))
(.left false 937500000000000000000000000
(.stop 255 t29188 t26239)
(.stop 255 t29189 t26239)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t29190 t26238)
(.stop 127 t29190 t26239))
(.right false 360937500000000000000000000
(.stop 127 t29195 t26238)
(.stop 127 t29195 t26239))))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29201 t26236)
(.stop 95 t29202 t26236))
(.left false 812500000000000000000000000
(.stop 95 t29201 t26237)
(.left true 657963867187500000000000000
(.stop 95 t29203 t26237)
(.stop 63 t29204 t26237))))
(.left false 812500000000000000000000000
(.stop 63 t29205 t26233)
(.stop 95 t29206 t26233)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29201 t26234)
(.right false 257812500000000000000000000
(.stop 95 t29202 t26334)
(.stop 95 t29202 t26335)))
(.left false 812500000000000000000000000
(.stop 63 t29205 t26234)
(.stop 63 t29206 t26234)))
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29201 t26235)
(.left true 657963867187500000000000000
(.stop 95 t29203 t26235)
(.stop 95 t29204 t26235)))
(.left false 812500000000000000000000000
(.stop 63 t29205 t26235)
(.stop 63 t29206 t26235)))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29207 t26236)
(.stop 63 t29208 t26236))
(.left true 657963867187500000000000000
(.stop 95 t29209 t26236)
(.stop 95 t29210 t26236)))
(.left false 937500000000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29207 t26237)
(.stop 95 t29208 t26237))
(.left true 657963867187500000000000000
(.right false 154687500000000000000000000
(.stop 95 t29209 t28986)
(.stop 95 t29209 t28987))
(.stop 95 t29210 t26237))))
(.left false 937500000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t29211 t26236)
(.stop 63 t29211 t26237))
(.right false 103125000000000000000000000
(.stop 95 t29212 t26236)
(.stop 95 t29212 t26237))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 127 t29215 t26334)
(.stop 127 t29215 t26335))
(.right false 257812500000000000000000000
(.left true 657963867187500000000000000
(.stop 95 t29209 t26334)
(.stop 95 t29210 t26334))
(.stop 127 t29216 t26335)))
(.left false 937500000000000000000000000
(.stop 95 t29211 t26234)
(.stop 95 t29212 t26234)))
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t29215 t26238)
(.stop 95 t29215 t26239))
(.right false 360937500000000000000000000
(.stop 127 t29216 t26238)
(.stop 95 t29216 t26239)))
(.left false 937500000000000000000000000
(.stop 95 t29211 t26235)
(.stop 95 t29212 t26235))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t29219 t26233)
(.stop 31 t29220 t26233))
(.left true 1187480468750000000000000000
(.stop 63 t29219 t26582)
(.stop 31 t29220 t26582)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t29223 t26233)
(.stop 47 t29224 t26233))
(.stop 47 t29225 t26233))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t29379 t26234)
(.stop 63 t29379 t26235))
(.stop 47 t29225 t26582))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t29359 t29022)
(.left true 303417968750000000000000000
(.stop 191 t29367 t29023)
(.stop 191 t29368 t29023)))
(.right true 298750000000000000000000000
(.stop 127 t29360 t29022)
(.left true 303417968750000000000000000
(.stop 191 t29369 t29023)
(.stop 191 t29370 t29023))))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t29359 t29380)
(.stop 255 t29359 t29381))
(.stop 319 t29360 t26337)))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t26336)
(.stop 159 t29182 t26336))
(.left false 812500000000000000000000000
(.stop 159 t29181 t26337)
(.stop 159 t29182 t26337)))
(.left false 812500000000000000000000000
(.stop 159 t29183 t26240)
(.stop 191 t29184 t26240))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t29359 t26244)
(.stop 191 t29360 t26244))
(.left false 812500000000000000000000000
(.stop 159 t29359 t26245)
(.stop 159 t29360 t26245)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t29181 t26244)
(.stop 127 t29181 t26245))
(.stop 255 t29182 t26242))
(.left false 812500000000000000000000000
(.stop 127 t29183 t26242)
(.stop 127 t29184 t26242)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t29361 t29022)
(.stop 319 t29361 t29023))
(.right true 298750000000000000000000000
(.stop 127 t29362 t29022)
(.stop 255 t29362 t29023)))
(.left false 937500000000000000000000000
(.stop 255 t29361 t26337)
(.stop 255 t29362 t26337)))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29188 t26336)
(.stop 159 t29189 t26336))
(.left false 937500000000000000000000000
(.stop 159 t29188 t26337)
(.stop 159 t29189 t26337)))
(.left false 937500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t29190 t26336)
(.stop 127 t29190 t26337))
(.right false 464062500000000000000000000
(.stop 127 t29195 t26336)
(.stop 127 t29195 t26337)))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29361 t26244)
(.stop 159 t29362 t26244))
(.stop 255 t29187 t26245))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 191 t29188 t26242)
(.stop 191 t29189 t26242))
(.left false 937500000000000000000000000
(.stop 127 t29190 t26242)
(.stop 127 t29195 t26242))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29359 t26285)
(.stop 159 t29360 t26285))
(.stop 159 t29178 t26327))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 159 t29181 t26285)
(.stop 127 t29182 t26285))
(.left false 812500000000000000000000000
(.stop 159 t29183 t26285)
(.stop 127 t29184 t26285)))
(.left true 450761718750000000000000000
(.stop 191 t29198 t26327)
(.left false 812500000000000000000000000
(.stop 159 t29183 t26327)
(.stop 127 t29184 t26327)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t29361 t26285)
(.stop 159 t29362 t26285))
(.stop 159 t29187 t26327))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 191 t29226 t26285)
(.left false 937500000000000000000000000
(.stop 127 t29190 t26285)
(.stop 127 t29195 t26285)))
(.left true 450761718750000000000000000
(.stop 127 t29226 t26327)
(.left false 937500000000000000000000000
(.stop 127 t29190 t26327)
(.stop 127 t29195 t26327)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29201 t26240)
(.stop 127 t29202 t26240))
(.left false 812500000000000000000000000
(.stop 127 t29201 t26242)
(.stop 127 t29202 t26242)))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29205 t26240)
(.stop 95 t29206 t26240))
(.left false 812500000000000000000000000
(.stop 63 t29205 t26242)
(.stop 95 t29206 t26242))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29215 t26240)
(.stop 127 t29216 t26240))
(.left false 937500000000000000000000000
(.stop 127 t29215 t26242)
(.stop 127 t29216 t26242)))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29211 t26240)
(.stop 95 t29212 t26240))
(.left false 937500000000000000000000000
(.stop 95 t29211 t26242)
(.stop 95 t29212 t26242)))))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t29201 t26285)
(.stop 127 t29202 t26285))
(.left false 812500000000000000000000000
(.stop 127 t29201 t26327)
(.stop 127 t29202 t26327)))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t29205 t26285)
(.stop 95 t29206 t26285))
(.left false 812500000000000000000000000
(.stop 95 t29205 t26327)
(.stop 95 t29206 t26327))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t29215 t26285)
(.stop 95 t29216 t26285))
(.left false 937500000000000000000000000
(.stop 127 t29215 t26327)
(.stop 95 t29216 t26327)))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t29211 t26285)
(.stop 95 t29212 t26285))
(.left false 937500000000000000000000000
(.stop 95 t29211 t26327)
(.stop 95 t29212 t26327))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t29219 t26639)
(.stop 47 t29220 t26639))
(.left true 1187480468750000000000000000
(.stop 63 t29219 t26640)
(.stop 47 t29220 t26640)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t26639)
(.stop 63 t29224 t26639))
(.stop 47 t29225 t26639))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t29223 t26640)
(.stop 63 t29224 t26640))
(.stop 47 t29225 t26640))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29241 t26583)
(.stop 31 t29242 t26583))
(.left false 625000000000000000000000000
(.stop 31 t29241 t26659)
(.stop 47 t29242 t26659)))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29243 t26583)
(.stop 23 t29244 t26583))
(.left false 625000000000000000000000000
(.stop 23 t29243 t26659)
(.stop 23 t29244 t26659))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t29245 t26660)
(.stop 23 t29246 t26660))
(.left false 625000000000000000000000000
(.stop 15 t29247 t26660)
(.stop 15 t29248 t26660))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 47 t29249 t26583)
(.right false 618750000000000000000000000
(.stop 31 t29249 t26639)
(.stop 31 t29249 t26640)))
(.right false 412500000000000000000000000
(.stop 23 t29250 t26583)
(.stop 23 t29250 t26659)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t29251 t26583)
(.stop 23 t29252 t26583))
(.right false 618750000000000000000000000
(.stop 47 t29382 t26639)
(.stop 47 t29382 t26640)))
(.right false 412500000000000000000000000
(.stop 31 t29253 t26583)
(.stop 31 t29253 t26659))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t29256 t26583)
(.stop 15 t29256 t26659))
(.right false 412500000000000000000000000
(.stop 15 t29257 t26583)
(.stop 15 t29257 t26659)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t29258 t26583)
(.stop 23 t29258 t26659))
(.right false 412500000000000000000000000
(.stop 23 t29383 t26583)
(.stop 15 t29383 t26659))))))))

theorem tree00_ok : Route.test 92 359 61374882025406 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R056
