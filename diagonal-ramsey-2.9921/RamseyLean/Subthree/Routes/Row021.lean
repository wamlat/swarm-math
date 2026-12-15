import Subthree.CheckedTree
import Subthree.Sides.Part107
import Subthree.Sides.Part108
import Subthree.Sides.Part109
import Subthree.Sides.Part110
import Subthree.Sides.Part111
import Subthree.Sides.Part112
import Subthree.Sides.Part113
import Subthree.Sides.Part114
import Subthree.Sides.Part115
import Subthree.Sides.Part116
import Subthree.Sides.Part117

/-! All 4107 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R021
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,14,7,-3,87850044,61818978372022⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,0,30⟩
def gy : Grid := ⟨140,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,55000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨55000000000000000000000000,0,0,55000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,55000000000000000000000000,0,140000000000000000000000000,0,530000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨55000000000000000000000000,0,0,55000000000000000000000000,0,530000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t07931 : Card gx false := ⟨Group107.side07931,Group107.side07931_sound⟩
def t07932 : Card gy true := ⟨Group107.side07932,Group107.side07932_sound⟩
def t07933 : Card gx false := ⟨Group107.side07933,Group107.side07933_sound⟩
def t07934 : Card gy true := ⟨Group107.side07934,Group107.side07934_sound⟩
def t07935 : Card gy true := ⟨Group107.side07935,Group107.side07935_sound⟩
def t07936 : Card gx false := ⟨Group107.side07936,Group107.side07936_sound⟩
def t07937 : Card gy true := ⟨Group107.side07937,Group107.side07937_sound⟩
def t07938 : Card gx false := ⟨Group107.side07938,Group107.side07938_sound⟩
def t07939 : Card gx false := ⟨Group107.side07939,Group107.side07939_sound⟩
def t07940 : Card gy true := ⟨Group107.side07940,Group107.side07940_sound⟩
def t07941 : Card gx false := ⟨Group107.side07941,Group107.side07941_sound⟩
def t07942 : Card gy true := ⟨Group107.side07942,Group107.side07942_sound⟩
def t07943 : Card gx false := ⟨Group107.side07943,Group107.side07943_sound⟩
def t07944 : Card gx false := ⟨Group107.side07944,Group107.side07944_sound⟩
def t07945 : Card gx false := ⟨Group107.side07945,Group107.side07945_sound⟩
def t07946 : Card gy true := ⟨Group107.side07946,Group107.side07946_sound⟩
def t07947 : Card gy true := ⟨Group107.side07947,Group107.side07947_sound⟩
def t07948 : Card gy true := ⟨Group107.side07948,Group107.side07948_sound⟩
def t07949 : Card gy true := ⟨Group107.side07949,Group107.side07949_sound⟩
def t07950 : Card gy true := ⟨Group107.side07950,Group107.side07950_sound⟩
def t07951 : Card gy true := ⟨Group107.side07951,Group107.side07951_sound⟩
def t07952 : Card gy true := ⟨Group107.side07952,Group107.side07952_sound⟩
def t07953 : Card gy true := ⟨Group107.side07953,Group107.side07953_sound⟩
def t07954 : Card gy true := ⟨Group107.side07954,Group107.side07954_sound⟩
def t07955 : Card gy true := ⟨Group107.side07955,Group107.side07955_sound⟩
def t07956 : Card gy true := ⟨Group107.side07956,Group107.side07956_sound⟩
def t07957 : Card gy true := ⟨Group107.side07957,Group107.side07957_sound⟩
def t07958 : Card gy true := ⟨Group107.side07958,Group107.side07958_sound⟩
def t07959 : Card gy true := ⟨Group107.side07959,Group107.side07959_sound⟩
def t07960 : Card gy true := ⟨Group107.side07960,Group107.side07960_sound⟩
def t07961 : Card gx false := ⟨Group107.side07961,Group107.side07961_sound⟩
def t07962 : Card gy true := ⟨Group107.side07962,Group107.side07962_sound⟩
def t07963 : Card gx false := ⟨Group107.side07963,Group107.side07963_sound⟩
def t07964 : Card gy true := ⟨Group107.side07964,Group107.side07964_sound⟩
def t07965 : Card gy true := ⟨Group107.side07965,Group107.side07965_sound⟩
def t07966 : Card gx false := ⟨Group107.side07966,Group107.side07966_sound⟩
def t07967 : Card gx false := ⟨Group107.side07967,Group107.side07967_sound⟩
def t07968 : Card gy true := ⟨Group107.side07968,Group107.side07968_sound⟩
def t07969 : Card gy true := ⟨Group107.side07969,Group107.side07969_sound⟩
def t07970 : Card gy true := ⟨Group107.side07970,Group107.side07970_sound⟩
def t07971 : Card gx false := ⟨Group107.side07971,Group107.side07971_sound⟩
def t07972 : Card gx false := ⟨Group107.side07972,Group107.side07972_sound⟩
def t07973 : Card gy true := ⟨Group107.side07973,Group107.side07973_sound⟩
def t07974 : Card gy true := ⟨Group107.side07974,Group107.side07974_sound⟩
def t07975 : Card gx false := ⟨Group107.side07975,Group107.side07975_sound⟩
def t07976 : Card gx false := ⟨Group107.side07976,Group107.side07976_sound⟩
def t07977 : Card gx false := ⟨Group107.side07977,Group107.side07977_sound⟩
def t07978 : Card gx false := ⟨Group107.side07978,Group107.side07978_sound⟩
def t07979 : Card gy true := ⟨Group107.side07979,Group107.side07979_sound⟩
def t07980 : Card gy true := ⟨Group107.side07980,Group107.side07980_sound⟩
def t07981 : Card gx false := ⟨Group107.side07981,Group107.side07981_sound⟩
def t07982 : Card gx false := ⟨Group107.side07982,Group107.side07982_sound⟩
def t07983 : Card gx false := ⟨Group107.side07983,Group107.side07983_sound⟩
def t07984 : Card gx false := ⟨Group107.side07984,Group107.side07984_sound⟩
def t07985 : Card gx false := ⟨Group107.side07985,Group107.side07985_sound⟩
def t07986 : Card gx false := ⟨Group107.side07986,Group107.side07986_sound⟩
def t07987 : Card gx false := ⟨Group108.side07987,Group108.side07987_sound⟩
def t07988 : Card gx false := ⟨Group108.side07988,Group108.side07988_sound⟩
def t07989 : Card gx false := ⟨Group108.side07989,Group108.side07989_sound⟩
def t07990 : Card gx false := ⟨Group108.side07990,Group108.side07990_sound⟩
def t07991 : Card gx false := ⟨Group108.side07991,Group108.side07991_sound⟩
def t07992 : Card gx false := ⟨Group108.side07992,Group108.side07992_sound⟩
def t07993 : Card gx false := ⟨Group108.side07993,Group108.side07993_sound⟩
def t07994 : Card gx false := ⟨Group108.side07994,Group108.side07994_sound⟩
def t07995 : Card gx false := ⟨Group108.side07995,Group108.side07995_sound⟩
def t07996 : Card gx false := ⟨Group108.side07996,Group108.side07996_sound⟩
def t07997 : Card gx false := ⟨Group108.side07997,Group108.side07997_sound⟩
def t07998 : Card gx false := ⟨Group108.side07998,Group108.side07998_sound⟩
def t07999 : Card gx false := ⟨Group108.side07999,Group108.side07999_sound⟩
def t08000 : Card gx false := ⟨Group108.side08000,Group108.side08000_sound⟩
def t08001 : Card gx false := ⟨Group108.side08001,Group108.side08001_sound⟩
def t08002 : Card gy true := ⟨Group108.side08002,Group108.side08002_sound⟩
def t08003 : Card gx false := ⟨Group108.side08003,Group108.side08003_sound⟩
def t08004 : Card gx false := ⟨Group108.side08004,Group108.side08004_sound⟩
def t08005 : Card gx false := ⟨Group108.side08005,Group108.side08005_sound⟩
def t08006 : Card gx false := ⟨Group108.side08006,Group108.side08006_sound⟩
def t08007 : Card gx false := ⟨Group108.side08007,Group108.side08007_sound⟩
def t08008 : Card gx false := ⟨Group108.side08008,Group108.side08008_sound⟩
def t08009 : Card gx false := ⟨Group108.side08009,Group108.side08009_sound⟩
def t08010 : Card gy true := ⟨Group108.side08010,Group108.side08010_sound⟩
def t08011 : Card gy true := ⟨Group108.side08011,Group108.side08011_sound⟩
def t08012 : Card gx false := ⟨Group108.side08012,Group108.side08012_sound⟩
def t08013 : Card gx false := ⟨Group108.side08013,Group108.side08013_sound⟩
def t08014 : Card gx false := ⟨Group108.side08014,Group108.side08014_sound⟩
def t08015 : Card gx false := ⟨Group108.side08015,Group108.side08015_sound⟩
def t08016 : Card gx false := ⟨Group108.side08016,Group108.side08016_sound⟩
def t08017 : Card gx false := ⟨Group108.side08017,Group108.side08017_sound⟩
def t08018 : Card gx false := ⟨Group108.side08018,Group108.side08018_sound⟩
def t08019 : Card gx false := ⟨Group108.side08019,Group108.side08019_sound⟩
def t08020 : Card gx false := ⟨Group108.side08020,Group108.side08020_sound⟩
def t08021 : Card gx false := ⟨Group108.side08021,Group108.side08021_sound⟩
def t08022 : Card gx false := ⟨Group108.side08022,Group108.side08022_sound⟩
def t08023 : Card gx false := ⟨Group108.side08023,Group108.side08023_sound⟩
def t08024 : Card gx false := ⟨Group108.side08024,Group108.side08024_sound⟩
def t08025 : Card gx false := ⟨Group108.side08025,Group108.side08025_sound⟩
def t08026 : Card gx false := ⟨Group108.side08026,Group108.side08026_sound⟩
def t08027 : Card gx false := ⟨Group108.side08027,Group108.side08027_sound⟩
def t08028 : Card gx false := ⟨Group108.side08028,Group108.side08028_sound⟩
def t08029 : Card gx false := ⟨Group108.side08029,Group108.side08029_sound⟩
def t08030 : Card gx false := ⟨Group108.side08030,Group108.side08030_sound⟩
def t08031 : Card gx false := ⟨Group108.side08031,Group108.side08031_sound⟩
def t08032 : Card gx false := ⟨Group108.side08032,Group108.side08032_sound⟩
def t08033 : Card gx false := ⟨Group108.side08033,Group108.side08033_sound⟩
def t08034 : Card gx false := ⟨Group108.side08034,Group108.side08034_sound⟩
def t08035 : Card gx false := ⟨Group108.side08035,Group108.side08035_sound⟩
def t08036 : Card gx false := ⟨Group108.side08036,Group108.side08036_sound⟩
def t08037 : Card gx false := ⟨Group108.side08037,Group108.side08037_sound⟩
def t08038 : Card gx false := ⟨Group108.side08038,Group108.side08038_sound⟩
def t08039 : Card gx false := ⟨Group108.side08039,Group108.side08039_sound⟩
def t08040 : Card gx false := ⟨Group108.side08040,Group108.side08040_sound⟩
def t08041 : Card gx false := ⟨Group108.side08041,Group108.side08041_sound⟩
def t08042 : Card gx false := ⟨Group108.side08042,Group108.side08042_sound⟩
def t08043 : Card gx false := ⟨Group108.side08043,Group108.side08043_sound⟩
def t08044 : Card gx false := ⟨Group108.side08044,Group108.side08044_sound⟩
def t08045 : Card gx false := ⟨Group108.side08045,Group108.side08045_sound⟩
def t08046 : Card gx false := ⟨Group108.side08046,Group108.side08046_sound⟩
def t08047 : Card gx false := ⟨Group108.side08047,Group108.side08047_sound⟩
def t08048 : Card gx false := ⟨Group108.side08048,Group108.side08048_sound⟩
def t08049 : Card gx false := ⟨Group108.side08049,Group108.side08049_sound⟩
def t08050 : Card gx false := ⟨Group108.side08050,Group108.side08050_sound⟩
def t08051 : Card gx false := ⟨Group108.side08051,Group108.side08051_sound⟩
def t08052 : Card gx false := ⟨Group108.side08052,Group108.side08052_sound⟩
def t08053 : Card gx false := ⟨Group108.side08053,Group108.side08053_sound⟩
def t08054 : Card gx false := ⟨Group108.side08054,Group108.side08054_sound⟩
def t08055 : Card gx false := ⟨Group108.side08055,Group108.side08055_sound⟩
def t08056 : Card gx false := ⟨Group108.side08056,Group108.side08056_sound⟩
def t08057 : Card gx false := ⟨Group108.side08057,Group108.side08057_sound⟩
def t08058 : Card gx false := ⟨Group108.side08058,Group108.side08058_sound⟩
def t08059 : Card gx false := ⟨Group108.side08059,Group108.side08059_sound⟩
def t08060 : Card gx false := ⟨Group108.side08060,Group108.side08060_sound⟩
def t08061 : Card gx false := ⟨Group108.side08061,Group108.side08061_sound⟩
def t08062 : Card gx false := ⟨Group108.side08062,Group108.side08062_sound⟩
def t08063 : Card gx false := ⟨Group108.side08063,Group108.side08063_sound⟩
def t08064 : Card gx false := ⟨Group108.side08064,Group108.side08064_sound⟩
def t08065 : Card gx false := ⟨Group108.side08065,Group108.side08065_sound⟩
def t08066 : Card gx false := ⟨Group108.side08066,Group108.side08066_sound⟩
def t08067 : Card gx false := ⟨Group108.side08067,Group108.side08067_sound⟩
def t08068 : Card gy true := ⟨Group108.side08068,Group108.side08068_sound⟩
def t08069 : Card gy true := ⟨Group108.side08069,Group108.side08069_sound⟩
def t08070 : Card gx false := ⟨Group108.side08070,Group108.side08070_sound⟩
def t08071 : Card gx false := ⟨Group108.side08071,Group108.side08071_sound⟩
def t08072 : Card gx false := ⟨Group108.side08072,Group108.side08072_sound⟩
def t08073 : Card gx false := ⟨Group108.side08073,Group108.side08073_sound⟩
def t08074 : Card gx false := ⟨Group108.side08074,Group108.side08074_sound⟩
def t08075 : Card gx false := ⟨Group108.side08075,Group108.side08075_sound⟩
def t08076 : Card gx false := ⟨Group108.side08076,Group108.side08076_sound⟩
def t08077 : Card gx false := ⟨Group108.side08077,Group108.side08077_sound⟩
def t08078 : Card gx false := ⟨Group108.side08078,Group108.side08078_sound⟩
def t08079 : Card gx false := ⟨Group108.side08079,Group108.side08079_sound⟩
def t08080 : Card gx false := ⟨Group108.side08080,Group108.side08080_sound⟩
def t08081 : Card gx false := ⟨Group108.side08081,Group108.side08081_sound⟩
def t08082 : Card gx false := ⟨Group108.side08082,Group108.side08082_sound⟩
def t08083 : Card gx false := ⟨Group108.side08083,Group108.side08083_sound⟩
def t08084 : Card gx false := ⟨Group108.side08084,Group108.side08084_sound⟩
def t08085 : Card gx false := ⟨Group108.side08085,Group108.side08085_sound⟩
def t08086 : Card gx false := ⟨Group108.side08086,Group108.side08086_sound⟩
def t08087 : Card gx false := ⟨Group108.side08087,Group108.side08087_sound⟩
def t08088 : Card gx false := ⟨Group109.side08088,Group109.side08088_sound⟩
def t08089 : Card gx false := ⟨Group109.side08089,Group109.side08089_sound⟩
def t08090 : Card gx false := ⟨Group109.side08090,Group109.side08090_sound⟩
def t08091 : Card gx false := ⟨Group109.side08091,Group109.side08091_sound⟩
def t08092 : Card gx false := ⟨Group109.side08092,Group109.side08092_sound⟩
def t08093 : Card gx false := ⟨Group109.side08093,Group109.side08093_sound⟩
def t08094 : Card gx false := ⟨Group109.side08094,Group109.side08094_sound⟩
def t08095 : Card gx false := ⟨Group109.side08095,Group109.side08095_sound⟩
def t08096 : Card gx false := ⟨Group109.side08096,Group109.side08096_sound⟩
def t08097 : Card gy true := ⟨Group109.side08097,Group109.side08097_sound⟩
def t08098 : Card gy true := ⟨Group109.side08098,Group109.side08098_sound⟩
def t08099 : Card gx false := ⟨Group109.side08099,Group109.side08099_sound⟩
def t08100 : Card gx false := ⟨Group109.side08100,Group109.side08100_sound⟩
def t08101 : Card gx false := ⟨Group109.side08101,Group109.side08101_sound⟩
def t08102 : Card gx false := ⟨Group109.side08102,Group109.side08102_sound⟩
def t08103 : Card gy true := ⟨Group109.side08103,Group109.side08103_sound⟩
def t08104 : Card gy true := ⟨Group109.side08104,Group109.side08104_sound⟩
def t08105 : Card gx false := ⟨Group109.side08105,Group109.side08105_sound⟩
def t08106 : Card gx false := ⟨Group109.side08106,Group109.side08106_sound⟩
def t08107 : Card gx false := ⟨Group109.side08107,Group109.side08107_sound⟩
def t08108 : Card gx false := ⟨Group109.side08108,Group109.side08108_sound⟩
def t08109 : Card gx false := ⟨Group109.side08109,Group109.side08109_sound⟩
def t08110 : Card gx false := ⟨Group109.side08110,Group109.side08110_sound⟩
def t08111 : Card gx false := ⟨Group109.side08111,Group109.side08111_sound⟩
def t08112 : Card gx false := ⟨Group109.side08112,Group109.side08112_sound⟩
def t08113 : Card gx false := ⟨Group109.side08113,Group109.side08113_sound⟩
def t08114 : Card gy true := ⟨Group109.side08114,Group109.side08114_sound⟩
def t08115 : Card gy true := ⟨Group109.side08115,Group109.side08115_sound⟩
def t08116 : Card gy true := ⟨Group109.side08116,Group109.side08116_sound⟩
def t08117 : Card gy true := ⟨Group109.side08117,Group109.side08117_sound⟩
def t08118 : Card gx false := ⟨Group109.side08118,Group109.side08118_sound⟩
def t08119 : Card gx false := ⟨Group109.side08119,Group109.side08119_sound⟩
def t08120 : Card gx false := ⟨Group109.side08120,Group109.side08120_sound⟩
def t08121 : Card gx false := ⟨Group109.side08121,Group109.side08121_sound⟩
def t08122 : Card gx false := ⟨Group109.side08122,Group109.side08122_sound⟩
def t08123 : Card gx false := ⟨Group109.side08123,Group109.side08123_sound⟩
def t08124 : Card gy true := ⟨Group109.side08124,Group109.side08124_sound⟩
def t08125 : Card gy true := ⟨Group109.side08125,Group109.side08125_sound⟩
def t08126 : Card gy true := ⟨Group109.side08126,Group109.side08126_sound⟩
def t08127 : Card gy true := ⟨Group109.side08127,Group109.side08127_sound⟩
def t08128 : Card gx false := ⟨Group109.side08128,Group109.side08128_sound⟩
def t08129 : Card gx false := ⟨Group109.side08129,Group109.side08129_sound⟩
def t08130 : Card gx false := ⟨Group109.side08130,Group109.side08130_sound⟩
def t08131 : Card gx false := ⟨Group109.side08131,Group109.side08131_sound⟩
def t08132 : Card gx false := ⟨Group109.side08132,Group109.side08132_sound⟩
def t08133 : Card gx false := ⟨Group109.side08133,Group109.side08133_sound⟩
def t08134 : Card gy true := ⟨Group109.side08134,Group109.side08134_sound⟩
def t08135 : Card gy true := ⟨Group109.side08135,Group109.side08135_sound⟩
def t08136 : Card gx false := ⟨Group109.side08136,Group109.side08136_sound⟩
def t08137 : Card gx false := ⟨Group109.side08137,Group109.side08137_sound⟩
def t08138 : Card gx false := ⟨Group110.side08138,Group110.side08138_sound⟩
def t08139 : Card gx false := ⟨Group110.side08139,Group110.side08139_sound⟩
def t08140 : Card gy true := ⟨Group110.side08140,Group110.side08140_sound⟩
def t08141 : Card gy true := ⟨Group110.side08141,Group110.side08141_sound⟩
def t08142 : Card gx false := ⟨Group110.side08142,Group110.side08142_sound⟩
def t08143 : Card gx false := ⟨Group110.side08143,Group110.side08143_sound⟩
def t08144 : Card gx false := ⟨Group110.side08144,Group110.side08144_sound⟩
def t08145 : Card gx false := ⟨Group110.side08145,Group110.side08145_sound⟩
def t08146 : Card gy true := ⟨Group110.side08146,Group110.side08146_sound⟩
def t08147 : Card gy true := ⟨Group110.side08147,Group110.side08147_sound⟩
def t08148 : Card gy true := ⟨Group110.side08148,Group110.side08148_sound⟩
def t08149 : Card gy true := ⟨Group110.side08149,Group110.side08149_sound⟩
def t08150 : Card gy true := ⟨Group110.side08150,Group110.side08150_sound⟩
def t08151 : Card gy true := ⟨Group110.side08151,Group110.side08151_sound⟩
def t08152 : Card gx false := ⟨Group110.side08152,Group110.side08152_sound⟩
def t08153 : Card gx false := ⟨Group110.side08153,Group110.side08153_sound⟩
def t08154 : Card gx false := ⟨Group110.side08154,Group110.side08154_sound⟩
def t08155 : Card gx false := ⟨Group110.side08155,Group110.side08155_sound⟩
def t08156 : Card gx false := ⟨Group110.side08156,Group110.side08156_sound⟩
def t08157 : Card gx false := ⟨Group110.side08157,Group110.side08157_sound⟩
def t08158 : Card gx false := ⟨Group110.side08158,Group110.side08158_sound⟩
def t08159 : Card gx false := ⟨Group110.side08159,Group110.side08159_sound⟩
def t08160 : Card gx false := ⟨Group110.side08160,Group110.side08160_sound⟩
def t08161 : Card gx false := ⟨Group110.side08161,Group110.side08161_sound⟩
def t08162 : Card gx false := ⟨Group110.side08162,Group110.side08162_sound⟩
def t08163 : Card gx false := ⟨Group110.side08163,Group110.side08163_sound⟩
def t08164 : Card gx false := ⟨Group110.side08164,Group110.side08164_sound⟩
def t08165 : Card gx false := ⟨Group110.side08165,Group110.side08165_sound⟩
def t08166 : Card gx false := ⟨Group110.side08166,Group110.side08166_sound⟩
def t08167 : Card gx false := ⟨Group110.side08167,Group110.side08167_sound⟩
def t08168 : Card gx false := ⟨Group110.side08168,Group110.side08168_sound⟩
def t08169 : Card gx false := ⟨Group110.side08169,Group110.side08169_sound⟩
def t08170 : Card gx false := ⟨Group110.side08170,Group110.side08170_sound⟩
def t08171 : Card gx false := ⟨Group110.side08171,Group110.side08171_sound⟩
def t08172 : Card gx false := ⟨Group110.side08172,Group110.side08172_sound⟩
def t08173 : Card gx false := ⟨Group110.side08173,Group110.side08173_sound⟩
def t08174 : Card gx false := ⟨Group110.side08174,Group110.side08174_sound⟩
def t08175 : Card gx false := ⟨Group110.side08175,Group110.side08175_sound⟩
def t08176 : Card gx false := ⟨Group110.side08176,Group110.side08176_sound⟩
def t08177 : Card gx false := ⟨Group110.side08177,Group110.side08177_sound⟩
def t08178 : Card gx false := ⟨Group110.side08178,Group110.side08178_sound⟩
def t08179 : Card gx false := ⟨Group110.side08179,Group110.side08179_sound⟩
def t08180 : Card gx false := ⟨Group110.side08180,Group110.side08180_sound⟩
def t08181 : Card gx false := ⟨Group110.side08181,Group110.side08181_sound⟩
def t08182 : Card gx false := ⟨Group110.side08182,Group110.side08182_sound⟩
def t08183 : Card gx false := ⟨Group110.side08183,Group110.side08183_sound⟩
def t08184 : Card gx false := ⟨Group110.side08184,Group110.side08184_sound⟩
def t08185 : Card gx false := ⟨Group110.side08185,Group110.side08185_sound⟩
def t08186 : Card gy true := ⟨Group110.side08186,Group110.side08186_sound⟩
def t08187 : Card gy true := ⟨Group110.side08187,Group110.side08187_sound⟩
def t08188 : Card gx false := ⟨Group110.side08188,Group110.side08188_sound⟩
def t08189 : Card gx false := ⟨Group110.side08189,Group110.side08189_sound⟩
def t08190 : Card gx false := ⟨Group110.side08190,Group110.side08190_sound⟩
def t08191 : Card gx false := ⟨Group110.side08191,Group110.side08191_sound⟩
def t08192 : Card gx false := ⟨Group110.side08192,Group110.side08192_sound⟩
def t08193 : Card gx false := ⟨Group110.side08193,Group110.side08193_sound⟩
def t08194 : Card gx false := ⟨Group110.side08194,Group110.side08194_sound⟩
def t08195 : Card gx false := ⟨Group110.side08195,Group110.side08195_sound⟩
def t08196 : Card gx false := ⟨Group110.side08196,Group110.side08196_sound⟩
def t08197 : Card gx false := ⟨Group110.side08197,Group110.side08197_sound⟩
def t08198 : Card gx false := ⟨Group111.side08198,Group111.side08198_sound⟩
def t08199 : Card gx false := ⟨Group111.side08199,Group111.side08199_sound⟩
def t08200 : Card gy true := ⟨Group111.side08200,Group111.side08200_sound⟩
def t08201 : Card gy true := ⟨Group111.side08201,Group111.side08201_sound⟩
def t08202 : Card gx false := ⟨Group111.side08202,Group111.side08202_sound⟩
def t08203 : Card gx false := ⟨Group111.side08203,Group111.side08203_sound⟩
def t08204 : Card gx false := ⟨Group111.side08204,Group111.side08204_sound⟩
def t08205 : Card gx false := ⟨Group111.side08205,Group111.side08205_sound⟩
def t08206 : Card gx false := ⟨Group111.side08206,Group111.side08206_sound⟩
def t08207 : Card gx false := ⟨Group111.side08207,Group111.side08207_sound⟩
def t08208 : Card gx false := ⟨Group111.side08208,Group111.side08208_sound⟩
def t08209 : Card gx false := ⟨Group111.side08209,Group111.side08209_sound⟩
def t08210 : Card gx false := ⟨Group111.side08210,Group111.side08210_sound⟩
def t08211 : Card gx false := ⟨Group111.side08211,Group111.side08211_sound⟩
def t08212 : Card gx false := ⟨Group111.side08212,Group111.side08212_sound⟩
def t08213 : Card gx false := ⟨Group111.side08213,Group111.side08213_sound⟩
def t08214 : Card gx false := ⟨Group111.side08214,Group111.side08214_sound⟩
def t08215 : Card gx false := ⟨Group111.side08215,Group111.side08215_sound⟩
def t08216 : Card gx false := ⟨Group111.side08216,Group111.side08216_sound⟩
def t08217 : Card gx false := ⟨Group111.side08217,Group111.side08217_sound⟩
def t08218 : Card gx false := ⟨Group111.side08218,Group111.side08218_sound⟩
def t08219 : Card gx false := ⟨Group111.side08219,Group111.side08219_sound⟩
def t08220 : Card gx false := ⟨Group111.side08220,Group111.side08220_sound⟩
def t08221 : Card gx false := ⟨Group111.side08221,Group111.side08221_sound⟩
def t08222 : Card gx false := ⟨Group111.side08222,Group111.side08222_sound⟩
def t08223 : Card gx false := ⟨Group111.side08223,Group111.side08223_sound⟩
def t08224 : Card gx false := ⟨Group111.side08224,Group111.side08224_sound⟩
def t08225 : Card gx false := ⟨Group111.side08225,Group111.side08225_sound⟩
def t08226 : Card gx false := ⟨Group111.side08226,Group111.side08226_sound⟩
def t08227 : Card gx false := ⟨Group111.side08227,Group111.side08227_sound⟩
def t08228 : Card gx false := ⟨Group111.side08228,Group111.side08228_sound⟩
def t08229 : Card gx false := ⟨Group111.side08229,Group111.side08229_sound⟩
def t08230 : Card gx false := ⟨Group111.side08230,Group111.side08230_sound⟩
def t08231 : Card gx false := ⟨Group111.side08231,Group111.side08231_sound⟩
def t08232 : Card gx false := ⟨Group111.side08232,Group111.side08232_sound⟩
def t08233 : Card gx false := ⟨Group111.side08233,Group111.side08233_sound⟩
def t08234 : Card gx false := ⟨Group111.side08234,Group111.side08234_sound⟩
def t08235 : Card gx false := ⟨Group111.side08235,Group111.side08235_sound⟩
def t08236 : Card gx false := ⟨Group111.side08236,Group111.side08236_sound⟩
def t08237 : Card gx false := ⟨Group111.side08237,Group111.side08237_sound⟩
def t08238 : Card gx false := ⟨Group111.side08238,Group111.side08238_sound⟩
def t08239 : Card gx false := ⟨Group111.side08239,Group111.side08239_sound⟩
def t08240 : Card gx false := ⟨Group111.side08240,Group111.side08240_sound⟩
def t08241 : Card gx false := ⟨Group111.side08241,Group111.side08241_sound⟩
def t08242 : Card gx false := ⟨Group111.side08242,Group111.side08242_sound⟩
def t08243 : Card gy true := ⟨Group111.side08243,Group111.side08243_sound⟩
def t08244 : Card gy true := ⟨Group111.side08244,Group111.side08244_sound⟩
def t08245 : Card gx false := ⟨Group111.side08245,Group111.side08245_sound⟩
def t08246 : Card gx false := ⟨Group111.side08246,Group111.side08246_sound⟩
def t08247 : Card gx false := ⟨Group111.side08247,Group111.side08247_sound⟩
def t08248 : Card gy true := ⟨Group112.side08248,Group112.side08248_sound⟩
def t08249 : Card gy true := ⟨Group112.side08249,Group112.side08249_sound⟩
def t08250 : Card gx false := ⟨Group112.side08250,Group112.side08250_sound⟩
def t08251 : Card gx false := ⟨Group112.side08251,Group112.side08251_sound⟩
def t08252 : Card gx false := ⟨Group112.side08252,Group112.side08252_sound⟩
def t08253 : Card gx false := ⟨Group112.side08253,Group112.side08253_sound⟩
def t08254 : Card gx false := ⟨Group112.side08254,Group112.side08254_sound⟩
def t08255 : Card gx false := ⟨Group112.side08255,Group112.side08255_sound⟩
def t08256 : Card gx false := ⟨Group112.side08256,Group112.side08256_sound⟩
def t08257 : Card gx false := ⟨Group112.side08257,Group112.side08257_sound⟩
def t08258 : Card gx false := ⟨Group112.side08258,Group112.side08258_sound⟩
def t08259 : Card gx false := ⟨Group112.side08259,Group112.side08259_sound⟩
def t08260 : Card gx false := ⟨Group112.side08260,Group112.side08260_sound⟩
def t08261 : Card gx false := ⟨Group112.side08261,Group112.side08261_sound⟩
def t08262 : Card gx false := ⟨Group112.side08262,Group112.side08262_sound⟩
def t08263 : Card gx false := ⟨Group112.side08263,Group112.side08263_sound⟩
def t08264 : Card gx false := ⟨Group112.side08264,Group112.side08264_sound⟩
def t08265 : Card gx false := ⟨Group112.side08265,Group112.side08265_sound⟩
def t08266 : Card gx false := ⟨Group112.side08266,Group112.side08266_sound⟩
def t08267 : Card gx false := ⟨Group112.side08267,Group112.side08267_sound⟩
def t08268 : Card gx false := ⟨Group112.side08268,Group112.side08268_sound⟩
def t08269 : Card gx false := ⟨Group112.side08269,Group112.side08269_sound⟩
def t08270 : Card gx false := ⟨Group112.side08270,Group112.side08270_sound⟩
def t08271 : Card gx false := ⟨Group112.side08271,Group112.side08271_sound⟩
def t08272 : Card gx false := ⟨Group112.side08272,Group112.side08272_sound⟩
def t08273 : Card gx false := ⟨Group112.side08273,Group112.side08273_sound⟩
def t08274 : Card gx false := ⟨Group112.side08274,Group112.side08274_sound⟩
def t08275 : Card gy true := ⟨Group112.side08275,Group112.side08275_sound⟩
def t08276 : Card gy true := ⟨Group112.side08276,Group112.side08276_sound⟩
def t08277 : Card gx false := ⟨Group112.side08277,Group112.side08277_sound⟩
def t08278 : Card gx false := ⟨Group112.side08278,Group112.side08278_sound⟩
def t08279 : Card gy true := ⟨Group112.side08279,Group112.side08279_sound⟩
def t08280 : Card gy true := ⟨Group112.side08280,Group112.side08280_sound⟩
def t08281 : Card gx false := ⟨Group112.side08281,Group112.side08281_sound⟩
def t08282 : Card gx false := ⟨Group112.side08282,Group112.side08282_sound⟩
def t08283 : Card gx false := ⟨Group112.side08283,Group112.side08283_sound⟩
def t08284 : Card gx false := ⟨Group112.side08284,Group112.side08284_sound⟩
def t08285 : Card gx false := ⟨Group112.side08285,Group112.side08285_sound⟩
def t08286 : Card gx false := ⟨Group112.side08286,Group112.side08286_sound⟩
def t08287 : Card gx false := ⟨Group112.side08287,Group112.side08287_sound⟩
def t08288 : Card gx false := ⟨Group112.side08288,Group112.side08288_sound⟩
def t08289 : Card gx false := ⟨Group112.side08289,Group112.side08289_sound⟩
def t08290 : Card gx false := ⟨Group112.side08290,Group112.side08290_sound⟩
def t08291 : Card gx false := ⟨Group112.side08291,Group112.side08291_sound⟩
def t08292 : Card gx false := ⟨Group112.side08292,Group112.side08292_sound⟩
def t08293 : Card gx false := ⟨Group112.side08293,Group112.side08293_sound⟩
def t08294 : Card gx false := ⟨Group112.side08294,Group112.side08294_sound⟩
def t08295 : Card gx false := ⟨Group112.side08295,Group112.side08295_sound⟩
def t08296 : Card gx false := ⟨Group113.side08296,Group113.side08296_sound⟩
def t08297 : Card gx false := ⟨Group113.side08297,Group113.side08297_sound⟩
def t08298 : Card gx false := ⟨Group113.side08298,Group113.side08298_sound⟩
def t08299 : Card gx false := ⟨Group113.side08299,Group113.side08299_sound⟩
def t08300 : Card gy true := ⟨Group113.side08300,Group113.side08300_sound⟩
def t08301 : Card gy true := ⟨Group113.side08301,Group113.side08301_sound⟩
def t08302 : Card gx false := ⟨Group113.side08302,Group113.side08302_sound⟩
def t08303 : Card gx false := ⟨Group113.side08303,Group113.side08303_sound⟩
def t08304 : Card gx false := ⟨Group113.side08304,Group113.side08304_sound⟩
def t08305 : Card gx false := ⟨Group113.side08305,Group113.side08305_sound⟩
def t08306 : Card gy true := ⟨Group113.side08306,Group113.side08306_sound⟩
def t08307 : Card gy true := ⟨Group113.side08307,Group113.side08307_sound⟩
def t08308 : Card gx false := ⟨Group113.side08308,Group113.side08308_sound⟩
def t08309 : Card gx false := ⟨Group113.side08309,Group113.side08309_sound⟩
def t08310 : Card gx false := ⟨Group113.side08310,Group113.side08310_sound⟩
def t08311 : Card gx false := ⟨Group113.side08311,Group113.side08311_sound⟩
def t08312 : Card gy true := ⟨Group113.side08312,Group113.side08312_sound⟩
def t08313 : Card gy true := ⟨Group113.side08313,Group113.side08313_sound⟩
def t08314 : Card gx false := ⟨Group113.side08314,Group113.side08314_sound⟩
def t08315 : Card gx false := ⟨Group113.side08315,Group113.side08315_sound⟩
def t08316 : Card gx false := ⟨Group113.side08316,Group113.side08316_sound⟩
def t08317 : Card gx false := ⟨Group113.side08317,Group113.side08317_sound⟩
def t08318 : Card gx false := ⟨Group113.side08318,Group113.side08318_sound⟩
def t08319 : Card gx false := ⟨Group113.side08319,Group113.side08319_sound⟩
def t08320 : Card gx false := ⟨Group113.side08320,Group113.side08320_sound⟩
def t08321 : Card gx false := ⟨Group113.side08321,Group113.side08321_sound⟩
def t08322 : Card gx false := ⟨Group113.side08322,Group113.side08322_sound⟩
def t08323 : Card gx false := ⟨Group113.side08323,Group113.side08323_sound⟩
def t08324 : Card gx false := ⟨Group113.side08324,Group113.side08324_sound⟩
def t08325 : Card gx false := ⟨Group113.side08325,Group113.side08325_sound⟩
def t08326 : Card gx false := ⟨Group113.side08326,Group113.side08326_sound⟩
def t08327 : Card gx false := ⟨Group113.side08327,Group113.side08327_sound⟩
def t08328 : Card gx false := ⟨Group113.side08328,Group113.side08328_sound⟩
def t08329 : Card gx false := ⟨Group113.side08329,Group113.side08329_sound⟩
def t08330 : Card gx false := ⟨Group113.side08330,Group113.side08330_sound⟩
def t08331 : Card gx false := ⟨Group113.side08331,Group113.side08331_sound⟩
def t08332 : Card gx false := ⟨Group113.side08332,Group113.side08332_sound⟩
def t08333 : Card gx false := ⟨Group113.side08333,Group113.side08333_sound⟩
def t08334 : Card gx false := ⟨Group113.side08334,Group113.side08334_sound⟩
def t08335 : Card gx false := ⟨Group113.side08335,Group113.side08335_sound⟩
def t08336 : Card gx false := ⟨Group113.side08336,Group113.side08336_sound⟩
def t08337 : Card gx false := ⟨Group113.side08337,Group113.side08337_sound⟩
def t08338 : Card gx false := ⟨Group113.side08338,Group113.side08338_sound⟩
def t08339 : Card gx false := ⟨Group113.side08339,Group113.side08339_sound⟩
def t08340 : Card gx false := ⟨Group114.side08340,Group114.side08340_sound⟩
def t08341 : Card gx false := ⟨Group114.side08341,Group114.side08341_sound⟩
def t08342 : Card gx false := ⟨Group114.side08342,Group114.side08342_sound⟩
def t08343 : Card gx false := ⟨Group114.side08343,Group114.side08343_sound⟩
def t08344 : Card gx false := ⟨Group114.side08344,Group114.side08344_sound⟩
def t08345 : Card gx false := ⟨Group114.side08345,Group114.side08345_sound⟩
def t08346 : Card gx false := ⟨Group114.side08346,Group114.side08346_sound⟩
def t08347 : Card gx false := ⟨Group114.side08347,Group114.side08347_sound⟩
def t08348 : Card gx false := ⟨Group114.side08348,Group114.side08348_sound⟩
def t08349 : Card gx false := ⟨Group114.side08349,Group114.side08349_sound⟩
def t08350 : Card gx false := ⟨Group114.side08350,Group114.side08350_sound⟩
def t08351 : Card gx false := ⟨Group114.side08351,Group114.side08351_sound⟩
def t08352 : Card gx false := ⟨Group114.side08352,Group114.side08352_sound⟩
def t08353 : Card gx false := ⟨Group114.side08353,Group114.side08353_sound⟩
def t08354 : Card gx false := ⟨Group114.side08354,Group114.side08354_sound⟩
def t08355 : Card gx false := ⟨Group114.side08355,Group114.side08355_sound⟩
def t08356 : Card gx false := ⟨Group114.side08356,Group114.side08356_sound⟩
def t08357 : Card gx false := ⟨Group114.side08357,Group114.side08357_sound⟩
def t08358 : Card gx false := ⟨Group114.side08358,Group114.side08358_sound⟩
def t08359 : Card gx false := ⟨Group114.side08359,Group114.side08359_sound⟩
def t08360 : Card gx false := ⟨Group114.side08360,Group114.side08360_sound⟩
def t08361 : Card gx false := ⟨Group114.side08361,Group114.side08361_sound⟩
def t08362 : Card gx false := ⟨Group114.side08362,Group114.side08362_sound⟩
def t08363 : Card gx false := ⟨Group114.side08363,Group114.side08363_sound⟩
def t08364 : Card gx false := ⟨Group114.side08364,Group114.side08364_sound⟩
def t08365 : Card gx false := ⟨Group114.side08365,Group114.side08365_sound⟩
def t08366 : Card gx false := ⟨Group114.side08366,Group114.side08366_sound⟩
def t08367 : Card gx false := ⟨Group114.side08367,Group114.side08367_sound⟩
def t08368 : Card gy true := ⟨Group114.side08368,Group114.side08368_sound⟩
def t08369 : Card gy true := ⟨Group114.side08369,Group114.side08369_sound⟩
def t08370 : Card gx false := ⟨Group114.side08370,Group114.side08370_sound⟩
def t08371 : Card gx false := ⟨Group114.side08371,Group114.side08371_sound⟩
def t08372 : Card gx false := ⟨Group114.side08372,Group114.side08372_sound⟩
def t08373 : Card gx false := ⟨Group114.side08373,Group114.side08373_sound⟩
def t08374 : Card gx false := ⟨Group114.side08374,Group114.side08374_sound⟩
def t08375 : Card gx false := ⟨Group114.side08375,Group114.side08375_sound⟩
def t08376 : Card gx false := ⟨Group114.side08376,Group114.side08376_sound⟩
def t08377 : Card gx false := ⟨Group114.side08377,Group114.side08377_sound⟩
def t08378 : Card gx false := ⟨Group114.side08378,Group114.side08378_sound⟩
def t08379 : Card gx false := ⟨Group114.side08379,Group114.side08379_sound⟩
def t08380 : Card gx false := ⟨Group114.side08380,Group114.side08380_sound⟩
def t08381 : Card gx false := ⟨Group114.side08381,Group114.side08381_sound⟩
def t08382 : Card gx false := ⟨Group114.side08382,Group114.side08382_sound⟩
def t08383 : Card gx false := ⟨Group114.side08383,Group114.side08383_sound⟩
def t08384 : Card gx false := ⟨Group114.side08384,Group114.side08384_sound⟩
def t08385 : Card gx false := ⟨Group114.side08385,Group114.side08385_sound⟩
def t08386 : Card gx false := ⟨Group114.side08386,Group114.side08386_sound⟩
def t08387 : Card gx false := ⟨Group114.side08387,Group114.side08387_sound⟩
def t08388 : Card gx false := ⟨Group114.side08388,Group114.side08388_sound⟩
def t08389 : Card gx false := ⟨Group114.side08389,Group114.side08389_sound⟩
def t08390 : Card gx false := ⟨Group114.side08390,Group114.side08390_sound⟩
def t08391 : Card gx false := ⟨Group114.side08391,Group114.side08391_sound⟩
def t08392 : Card gx false := ⟨Group114.side08392,Group114.side08392_sound⟩
def t08393 : Card gx false := ⟨Group114.side08393,Group114.side08393_sound⟩
def t08394 : Card gx false := ⟨Group114.side08394,Group114.side08394_sound⟩
def t08395 : Card gx false := ⟨Group114.side08395,Group114.side08395_sound⟩
def t08396 : Card gx false := ⟨Group114.side08396,Group114.side08396_sound⟩
def t08397 : Card gx false := ⟨Group114.side08397,Group114.side08397_sound⟩
def t08398 : Card gx false := ⟨Group114.side08398,Group114.side08398_sound⟩
def t08399 : Card gx false := ⟨Group114.side08399,Group114.side08399_sound⟩
def t08400 : Card gx false := ⟨Group114.side08400,Group114.side08400_sound⟩
def t08401 : Card gx false := ⟨Group114.side08401,Group114.side08401_sound⟩
def t08402 : Card gx false := ⟨Group114.side08402,Group114.side08402_sound⟩
def t08403 : Card gx false := ⟨Group114.side08403,Group114.side08403_sound⟩
def t08404 : Card gx false := ⟨Group114.side08404,Group114.side08404_sound⟩
def t08405 : Card gx false := ⟨Group114.side08405,Group114.side08405_sound⟩
def t08406 : Card gx false := ⟨Group114.side08406,Group114.side08406_sound⟩
def t08407 : Card gx false := ⟨Group114.side08407,Group114.side08407_sound⟩
def t08408 : Card gx false := ⟨Group114.side08408,Group114.side08408_sound⟩
def t08409 : Card gx false := ⟨Group114.side08409,Group114.side08409_sound⟩
def t08410 : Card gx false := ⟨Group114.side08410,Group114.side08410_sound⟩
def t08411 : Card gx false := ⟨Group114.side08411,Group114.side08411_sound⟩
def t08412 : Card gx false := ⟨Group114.side08412,Group114.side08412_sound⟩
def t08413 : Card gx false := ⟨Group114.side08413,Group114.side08413_sound⟩
def t08414 : Card gx false := ⟨Group114.side08414,Group114.side08414_sound⟩
def t08415 : Card gx false := ⟨Group114.side08415,Group114.side08415_sound⟩
def t08416 : Card gy true := ⟨Group114.side08416,Group114.side08416_sound⟩
def t08417 : Card gx false := ⟨Group114.side08417,Group114.side08417_sound⟩
def t08418 : Card gy true := ⟨Group114.side08418,Group114.side08418_sound⟩
def t08419 : Card gx false := ⟨Group114.side08419,Group114.side08419_sound⟩
def t08420 : Card gy true := ⟨Group114.side08420,Group114.side08420_sound⟩
def t08421 : Card gx false := ⟨Group114.side08421,Group114.side08421_sound⟩
def t08422 : Card gx false := ⟨Group114.side08422,Group114.side08422_sound⟩
def t08423 : Card gx false := ⟨Group114.side08423,Group114.side08423_sound⟩
def t08424 : Card gx false := ⟨Group114.side08424,Group114.side08424_sound⟩
def t08425 : Card gx false := ⟨Group114.side08425,Group114.side08425_sound⟩
def t08426 : Card gx false := ⟨Group114.side08426,Group114.side08426_sound⟩
def t08427 : Card gx false := ⟨Group114.side08427,Group114.side08427_sound⟩
def t08428 : Card gx false := ⟨Group114.side08428,Group114.side08428_sound⟩
def t08429 : Card gx false := ⟨Group114.side08429,Group114.side08429_sound⟩
def t08430 : Card gx false := ⟨Group114.side08430,Group114.side08430_sound⟩
def t08431 : Card gx false := ⟨Group114.side08431,Group114.side08431_sound⟩
def t08432 : Card gx false := ⟨Group114.side08432,Group114.side08432_sound⟩
def t08433 : Card gx false := ⟨Group114.side08433,Group114.side08433_sound⟩
def t08434 : Card gx false := ⟨Group114.side08434,Group114.side08434_sound⟩
def t08435 : Card gx false := ⟨Group115.side08435,Group115.side08435_sound⟩
def t08436 : Card gx false := ⟨Group115.side08436,Group115.side08436_sound⟩
def t08437 : Card gx false := ⟨Group115.side08437,Group115.side08437_sound⟩
def t08438 : Card gx false := ⟨Group115.side08438,Group115.side08438_sound⟩
def t08439 : Card gy true := ⟨Group115.side08439,Group115.side08439_sound⟩
def t08440 : Card gx false := ⟨Group115.side08440,Group115.side08440_sound⟩
def t08441 : Card gx false := ⟨Group115.side08441,Group115.side08441_sound⟩
def t08442 : Card gx false := ⟨Group115.side08442,Group115.side08442_sound⟩
def t08443 : Card gx false := ⟨Group115.side08443,Group115.side08443_sound⟩
def t08444 : Card gx false := ⟨Group115.side08444,Group115.side08444_sound⟩
def t08445 : Card gx false := ⟨Group115.side08445,Group115.side08445_sound⟩
def t08446 : Card gx false := ⟨Group115.side08446,Group115.side08446_sound⟩
def t08447 : Card gx false := ⟨Group115.side08447,Group115.side08447_sound⟩
def t08448 : Card gx false := ⟨Group115.side08448,Group115.side08448_sound⟩
def t08449 : Card gx false := ⟨Group115.side08449,Group115.side08449_sound⟩
def t08450 : Card gy true := ⟨Group115.side08450,Group115.side08450_sound⟩
def t08451 : Card gy true := ⟨Group115.side08451,Group115.side08451_sound⟩
def t08452 : Card gy true := ⟨Group115.side08452,Group115.side08452_sound⟩
def t08453 : Card gx false := ⟨Group115.side08453,Group115.side08453_sound⟩
def t08454 : Card gx false := ⟨Group115.side08454,Group115.side08454_sound⟩
def t08455 : Card gx false := ⟨Group115.side08455,Group115.side08455_sound⟩
def t08456 : Card gx false := ⟨Group115.side08456,Group115.side08456_sound⟩
def t08457 : Card gx false := ⟨Group115.side08457,Group115.side08457_sound⟩
def t08458 : Card gx false := ⟨Group115.side08458,Group115.side08458_sound⟩
def t08459 : Card gy true := ⟨Group115.side08459,Group115.side08459_sound⟩
def t08460 : Card gy true := ⟨Group115.side08460,Group115.side08460_sound⟩
def t08461 : Card gx false := ⟨Group115.side08461,Group115.side08461_sound⟩
def t08462 : Card gx false := ⟨Group115.side08462,Group115.side08462_sound⟩
def t08463 : Card gx false := ⟨Group115.side08463,Group115.side08463_sound⟩
def t08464 : Card gx false := ⟨Group115.side08464,Group115.side08464_sound⟩
def t08465 : Card gx false := ⟨Group115.side08465,Group115.side08465_sound⟩
def t08466 : Card gx false := ⟨Group115.side08466,Group115.side08466_sound⟩
def t08467 : Card gx false := ⟨Group115.side08467,Group115.side08467_sound⟩
def t08468 : Card gx false := ⟨Group115.side08468,Group115.side08468_sound⟩
def t08469 : Card gx false := ⟨Group115.side08469,Group115.side08469_sound⟩
def t08470 : Card gx false := ⟨Group115.side08470,Group115.side08470_sound⟩
def t08471 : Card gx false := ⟨Group115.side08471,Group115.side08471_sound⟩
def t08472 : Card gx false := ⟨Group115.side08472,Group115.side08472_sound⟩
def t08473 : Card gy true := ⟨Group115.side08473,Group115.side08473_sound⟩
def t08474 : Card gy true := ⟨Group115.side08474,Group115.side08474_sound⟩
def t08475 : Card gy true := ⟨Group115.side08475,Group115.side08475_sound⟩
def t08476 : Card gy true := ⟨Group115.side08476,Group115.side08476_sound⟩
def t08477 : Card gy true := ⟨Group115.side08477,Group115.side08477_sound⟩
def t08478 : Card gy true := ⟨Group115.side08478,Group115.side08478_sound⟩
def t08479 : Card gx false := ⟨Group115.side08479,Group115.side08479_sound⟩
def t08480 : Card gx false := ⟨Group115.side08480,Group115.side08480_sound⟩
def t08481 : Card gx false := ⟨Group115.side08481,Group115.side08481_sound⟩
def t08482 : Card gx false := ⟨Group115.side08482,Group115.side08482_sound⟩
def t08483 : Card gx false := ⟨Group115.side08483,Group115.side08483_sound⟩
def t08484 : Card gx false := ⟨Group115.side08484,Group115.side08484_sound⟩
def t08485 : Card gx false := ⟨Group115.side08485,Group115.side08485_sound⟩
def t08486 : Card gx false := ⟨Group115.side08486,Group115.side08486_sound⟩
def t08487 : Card gx false := ⟨Group115.side08487,Group115.side08487_sound⟩
def t08488 : Card gx false := ⟨Group115.side08488,Group115.side08488_sound⟩
def t08489 : Card gy true := ⟨Group115.side08489,Group115.side08489_sound⟩
def t08490 : Card gy true := ⟨Group115.side08490,Group115.side08490_sound⟩
def t08491 : Card gx false := ⟨Group115.side08491,Group115.side08491_sound⟩
def t08492 : Card gx false := ⟨Group115.side08492,Group115.side08492_sound⟩
def t08493 : Card gx false := ⟨Group115.side08493,Group115.side08493_sound⟩
def t08494 : Card gx false := ⟨Group115.side08494,Group115.side08494_sound⟩
def t08495 : Card gx false := ⟨Group115.side08495,Group115.side08495_sound⟩
def t08496 : Card gx false := ⟨Group115.side08496,Group115.side08496_sound⟩
def t08497 : Card gx false := ⟨Group115.side08497,Group115.side08497_sound⟩
def t08498 : Card gx false := ⟨Group115.side08498,Group115.side08498_sound⟩
def t08499 : Card gx false := ⟨Group115.side08499,Group115.side08499_sound⟩
def t08500 : Card gx false := ⟨Group115.side08500,Group115.side08500_sound⟩
def t08501 : Card gx false := ⟨Group115.side08501,Group115.side08501_sound⟩
def t08502 : Card gx false := ⟨Group115.side08502,Group115.side08502_sound⟩
def t08503 : Card gx false := ⟨Group115.side08503,Group115.side08503_sound⟩
def t08504 : Card gx false := ⟨Group115.side08504,Group115.side08504_sound⟩
def t08505 : Card gx false := ⟨Group115.side08505,Group115.side08505_sound⟩
def t08506 : Card gx false := ⟨Group115.side08506,Group115.side08506_sound⟩
def t08507 : Card gx false := ⟨Group115.side08507,Group115.side08507_sound⟩
def t08508 : Card gx false := ⟨Group115.side08508,Group115.side08508_sound⟩
def t08509 : Card gy true := ⟨Group115.side08509,Group115.side08509_sound⟩
def t08510 : Card gx false := ⟨Group115.side08510,Group115.side08510_sound⟩
def t08511 : Card gx false := ⟨Group115.side08511,Group115.side08511_sound⟩
def t08512 : Card gx false := ⟨Group115.side08512,Group115.side08512_sound⟩
def t08513 : Card gx false := ⟨Group115.side08513,Group115.side08513_sound⟩
def t08514 : Card gy true := ⟨Group115.side08514,Group115.side08514_sound⟩
def t08515 : Card gy true := ⟨Group115.side08515,Group115.side08515_sound⟩
def t08516 : Card gx false := ⟨Group115.side08516,Group115.side08516_sound⟩
def t08517 : Card gx false := ⟨Group115.side08517,Group115.side08517_sound⟩
def t08518 : Card gx false := ⟨Group115.side08518,Group115.side08518_sound⟩
def t08519 : Card gx false := ⟨Group115.side08519,Group115.side08519_sound⟩
def t08520 : Card gx false := ⟨Group115.side08520,Group115.side08520_sound⟩
def t08521 : Card gx false := ⟨Group115.side08521,Group115.side08521_sound⟩
def t08522 : Card gx false := ⟨Group115.side08522,Group115.side08522_sound⟩
def t08523 : Card gx false := ⟨Group115.side08523,Group115.side08523_sound⟩
def t08524 : Card gy true := ⟨Group115.side08524,Group115.side08524_sound⟩
def t08525 : Card gy true := ⟨Group116.side08525,Group116.side08525_sound⟩
def t08526 : Card gx false := ⟨Group116.side08526,Group116.side08526_sound⟩
def t08527 : Card gx false := ⟨Group116.side08527,Group116.side08527_sound⟩
def t08528 : Card gx false := ⟨Group116.side08528,Group116.side08528_sound⟩
def t08529 : Card gx false := ⟨Group116.side08529,Group116.side08529_sound⟩
def t08530 : Card gx false := ⟨Group116.side08530,Group116.side08530_sound⟩
def t08531 : Card gx false := ⟨Group116.side08531,Group116.side08531_sound⟩
def t08532 : Card gx false := ⟨Group116.side08532,Group116.side08532_sound⟩
def t08533 : Card gx false := ⟨Group116.side08533,Group116.side08533_sound⟩
def t08534 : Card gy true := ⟨Group116.side08534,Group116.side08534_sound⟩
def t08535 : Card gy true := ⟨Group116.side08535,Group116.side08535_sound⟩
def t08536 : Card gy true := ⟨Group116.side08536,Group116.side08536_sound⟩
def t08537 : Card gy true := ⟨Group116.side08537,Group116.side08537_sound⟩
def t08538 : Card gx false := ⟨Group116.side08538,Group116.side08538_sound⟩
def t08539 : Card gx false := ⟨Group116.side08539,Group116.side08539_sound⟩
def t08540 : Card gx false := ⟨Group116.side08540,Group116.side08540_sound⟩
def t08541 : Card gy true := ⟨Group116.side08541,Group116.side08541_sound⟩
def t08542 : Card gy true := ⟨Group116.side08542,Group116.side08542_sound⟩
def t08543 : Card gx false := ⟨Group116.side08543,Group116.side08543_sound⟩
def t08544 : Card gx false := ⟨Group116.side08544,Group116.side08544_sound⟩
def t08545 : Card gx false := ⟨Group116.side08545,Group116.side08545_sound⟩
def t08546 : Card gx false := ⟨Group116.side08546,Group116.side08546_sound⟩
def t08547 : Card gx false := ⟨Group116.side08547,Group116.side08547_sound⟩
def t08548 : Card gx false := ⟨Group116.side08548,Group116.side08548_sound⟩
def t08549 : Card gx false := ⟨Group116.side08549,Group116.side08549_sound⟩
def t08550 : Card gx false := ⟨Group116.side08550,Group116.side08550_sound⟩
def t08551 : Card gy true := ⟨Group116.side08551,Group116.side08551_sound⟩
def t08552 : Card gy true := ⟨Group116.side08552,Group116.side08552_sound⟩
def t08553 : Card gx false := ⟨Group116.side08553,Group116.side08553_sound⟩
def t08554 : Card gx false := ⟨Group116.side08554,Group116.side08554_sound⟩
def t08555 : Card gx false := ⟨Group116.side08555,Group116.side08555_sound⟩
def t08556 : Card gx false := ⟨Group116.side08556,Group116.side08556_sound⟩
def t08557 : Card gx false := ⟨Group116.side08557,Group116.side08557_sound⟩
def t08558 : Card gx false := ⟨Group116.side08558,Group116.side08558_sound⟩
def t08559 : Card gx false := ⟨Group116.side08559,Group116.side08559_sound⟩
def t08560 : Card gx false := ⟨Group116.side08560,Group116.side08560_sound⟩
def t08561 : Card gx false := ⟨Group116.side08561,Group116.side08561_sound⟩
def t08562 : Card gx false := ⟨Group116.side08562,Group116.side08562_sound⟩
def t08563 : Card gx false := ⟨Group116.side08563,Group116.side08563_sound⟩
def t08564 : Card gx false := ⟨Group116.side08564,Group116.side08564_sound⟩
def t08565 : Card gx false := ⟨Group116.side08565,Group116.side08565_sound⟩
def t08566 : Card gx false := ⟨Group116.side08566,Group116.side08566_sound⟩
def t08567 : Card gx false := ⟨Group116.side08567,Group116.side08567_sound⟩
def t08568 : Card gx false := ⟨Group116.side08568,Group116.side08568_sound⟩
def t08569 : Card gx false := ⟨Group116.side08569,Group116.side08569_sound⟩
def t08570 : Card gx false := ⟨Group116.side08570,Group116.side08570_sound⟩
def t08571 : Card gx false := ⟨Group116.side08571,Group116.side08571_sound⟩
def t08572 : Card gx false := ⟨Group116.side08572,Group116.side08572_sound⟩
def t08573 : Card gx false := ⟨Group116.side08573,Group116.side08573_sound⟩
def t08574 : Card gx false := ⟨Group116.side08574,Group116.side08574_sound⟩
def t08575 : Card gx false := ⟨Group116.side08575,Group116.side08575_sound⟩
def t08576 : Card gx false := ⟨Group116.side08576,Group116.side08576_sound⟩
def t08577 : Card gx false := ⟨Group116.side08577,Group116.side08577_sound⟩
def t08578 : Card gx false := ⟨Group116.side08578,Group116.side08578_sound⟩
def t08579 : Card gx false := ⟨Group116.side08579,Group116.side08579_sound⟩
def t08580 : Card gy true := ⟨Group116.side08580,Group116.side08580_sound⟩
def t08581 : Card gy true := ⟨Group116.side08581,Group116.side08581_sound⟩
def t08582 : Card gy true := ⟨Group116.side08582,Group116.side08582_sound⟩
def t08583 : Card gy true := ⟨Group116.side08583,Group116.side08583_sound⟩
def t08584 : Card gx false := ⟨Group116.side08584,Group116.side08584_sound⟩
def t08585 : Card gx false := ⟨Group116.side08585,Group116.side08585_sound⟩
def t08586 : Card gx false := ⟨Group116.side08586,Group116.side08586_sound⟩
def t08587 : Card gx false := ⟨Group116.side08587,Group116.side08587_sound⟩
def t08588 : Card gx false := ⟨Group116.side08588,Group116.side08588_sound⟩
def t08589 : Card gx false := ⟨Group116.side08589,Group116.side08589_sound⟩
def t08590 : Card gy true := ⟨Group116.side08590,Group116.side08590_sound⟩
def t08591 : Card gy true := ⟨Group117.side08591,Group117.side08591_sound⟩
def t08592 : Card gx false := ⟨Group117.side08592,Group117.side08592_sound⟩
def t08593 : Card gy true := ⟨Group117.side08593,Group117.side08593_sound⟩
def t08594 : Card gy true := ⟨Group117.side08594,Group117.side08594_sound⟩
def t08595 : Card gx false := ⟨Group117.side08595,Group117.side08595_sound⟩
def t08596 : Card gx false := ⟨Group117.side08596,Group117.side08596_sound⟩
def t08597 : Card gx false := ⟨Group117.side08597,Group117.side08597_sound⟩
def t08598 : Card gx false := ⟨Group117.side08598,Group117.side08598_sound⟩
def t08599 : Card gx false := ⟨Group117.side08599,Group117.side08599_sound⟩
def t08600 : Card gx false := ⟨Group117.side08600,Group117.side08600_sound⟩
def t08601 : Card gx false := ⟨Group117.side08601,Group117.side08601_sound⟩
def t08602 : Card gx false := ⟨Group117.side08602,Group117.side08602_sound⟩
def t08603 : Card gx false := ⟨Group117.side08603,Group117.side08603_sound⟩
def t08604 : Card gx false := ⟨Group117.side08604,Group117.side08604_sound⟩
def t08605 : Card gx false := ⟨Group117.side08605,Group117.side08605_sound⟩
def t08606 : Card gx false := ⟨Group117.side08606,Group117.side08606_sound⟩
def t08607 : Card gx false := ⟨Group117.side08607,Group117.side08607_sound⟩
def t08608 : Card gx false := ⟨Group117.side08608,Group117.side08608_sound⟩
def t08609 : Card gx false := ⟨Group117.side08609,Group117.side08609_sound⟩
def t08610 : Card gx false := ⟨Group117.side08610,Group117.side08610_sound⟩
def t08611 : Card gx false := ⟨Group117.side08611,Group117.side08611_sound⟩
def t08612 : Card gx false := ⟨Group117.side08612,Group117.side08612_sound⟩
def t08613 : Card gx false := ⟨Group117.side08613,Group117.side08613_sound⟩
def t08614 : Card gx false := ⟨Group117.side08614,Group117.side08614_sound⟩
def t08615 : Card gx false := ⟨Group117.side08615,Group117.side08615_sound⟩
def t08616 : Card gx false := ⟨Group117.side08616,Group117.side08616_sound⟩
def t08617 : Card gx false := ⟨Group117.side08617,Group117.side08617_sound⟩
def t08618 : Card gy true := ⟨Group117.side08618,Group117.side08618_sound⟩
def t08619 : Card gy true := ⟨Group117.side08619,Group117.side08619_sound⟩
def t08620 : Card gx false := ⟨Group117.side08620,Group117.side08620_sound⟩
def t08621 : Card gx false := ⟨Group117.side08621,Group117.side08621_sound⟩
def t08622 : Card gx false := ⟨Group117.side08622,Group117.side08622_sound⟩
def t08623 : Card gx false := ⟨Group117.side08623,Group117.side08623_sound⟩
def t08624 : Card gy true := ⟨Group117.side08624,Group117.side08624_sound⟩
def t08625 : Card gy true := ⟨Group117.side08625,Group117.side08625_sound⟩
def t08626 : Card gx false := ⟨Group117.side08626,Group117.side08626_sound⟩
def t08627 : Card gx false := ⟨Group117.side08627,Group117.side08627_sound⟩
def t08628 : Card gx false := ⟨Group117.side08628,Group117.side08628_sound⟩
def t08629 : Card gx false := ⟨Group117.side08629,Group117.side08629_sound⟩
def t08630 : Card gx false := ⟨Group117.side08630,Group117.side08630_sound⟩
def t08631 : Card gx false := ⟨Group117.side08631,Group117.side08631_sound⟩
def t08632 : Card gx false := ⟨Group117.side08632,Group117.side08632_sound⟩
def t08633 : Card gx false := ⟨Group117.side08633,Group117.side08633_sound⟩
def t08634 : Card gx false := ⟨Group117.side08634,Group117.side08634_sound⟩
def t08635 : Card gx false := ⟨Group117.side08635,Group117.side08635_sound⟩
def t08636 : Card gx false := ⟨Group117.side08636,Group117.side08636_sound⟩
def t08637 : Card gx false := ⟨Group117.side08637,Group117.side08637_sound⟩
def t08638 : Card gx false := ⟨Group117.side08638,Group117.side08638_sound⟩
def t08639 : Card gx false := ⟨Group117.side08639,Group117.side08639_sound⟩
def t08640 : Card gx false := ⟨Group117.side08640,Group117.side08640_sound⟩
def t08641 : Card gx false := ⟨Group117.side08641,Group117.side08641_sound⟩
def t08642 : Card gx false := ⟨Group117.side08642,Group117.side08642_sound⟩
def t08643 : Card gx false := ⟨Group117.side08643,Group117.side08643_sound⟩
def t08644 : Card gx false := ⟨Group117.side08644,Group117.side08644_sound⟩
def t08645 : Card gx false := ⟨Group117.side08645,Group117.side08645_sound⟩
def t08646 : Card gx false := ⟨Group117.side08646,Group117.side08646_sound⟩
def t08647 : Card gx false := ⟨Group117.side08647,Group117.side08647_sound⟩
def t08648 : Card gx false := ⟨Group117.side08648,Group117.side08648_sound⟩
def t08649 : Card gx false := ⟨Group117.side08649,Group117.side08649_sound⟩
def t08650 : Card gx false := ⟨Group117.side08650,Group117.side08650_sound⟩
def t08651 : Card gx false := ⟨Group117.side08651,Group117.side08651_sound⟩
def t08652 : Card gx false := ⟨Group117.side08652,Group117.side08652_sound⟩
def t08653 : Card gx false := ⟨Group117.side08653,Group117.side08653_sound⟩
def t08654 : Card gx false := ⟨Group117.side08654,Group117.side08654_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t07931 t07932)
(.right false 132500000000000000000000000
(.stop 63 t07933 t07934)
(.stop 63 t07933 t07935)))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t07936 t07937)
(.stop 95 t07938 t07937))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t07939 t07940)
(.stop 63 t07941 t07940))
(.left false 375000000000000000000000000
(.stop 63 t07939 t07942)
(.stop 63 t07941 t07942)))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t07943 t07934)
(.left false 750000000000000000000000000
(.stop 63 t07944 t07935)
(.stop 63 t07945 t07935)))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.stop 95 t07944 t07940)
(.stop 95 t07945 t07940))
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 63 t07944 t07947)
(.stop 95 t07944 t07946))
(.right true 41250000000000000000000000
(.stop 63 t07945 t07947)
(.stop 95 t07945 t07946))))))

theorem tree11_ok : Route.test 92 359 61818978372022 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t07931 t07948)
(.stop 95 t07931 t07949))
(.right false 198750000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t07936 t07950)
(.stop 95 t07938 t07950))
(.left false 125000000000000000000000000
(.stop 95 t07936 t07951)
(.right true 76250000000000000000000000
(.stop 63 t07938 t07952)
(.stop 95 t07938 t07953)))))
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t07933 t07948)
(.right true 76250000000000000000000000
(.stop 63 t07933 t07954)
(.stop 95 t07933 t07955)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t07933 t07956)
(.left false 375000000000000000000000000
(.stop 95 t07939 t07957)
(.stop 95 t07941 t07957)))
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t07939 t07952)
(.stop 95 t07939 t07953))
(.right true 76250000000000000000000000
(.stop 63 t07941 t07952)
(.stop 95 t07941 t07953))))))
(.right false 397500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 127 t07936 t07958)
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t07938 t07959)
(.stop 95 t07938 t07960))
(.left false 187500000000000000000000000
(.stop 95 t07961 t07962)
(.stop 127 t07963 t07962))))
(.right false 331250000000000000000000000
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t07939 t07959)
(.stop 95 t07939 t07960))
(.right true 76250000000000000000000000
(.stop 95 t07941 t07959)
(.stop 127 t07941 t07960)))
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t07939 t07964)
(.stop 127 t07939 t07965))
(.right true 76250000000000000000000000
(.stop 95 t07941 t07964)
(.left true 41250000000000000000000000
(.stop 95 t07967 t07965)
(.stop 95 t07966 t07965))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t07936 t07968)
(.left false 187500000000000000000000000
(.stop 127 t07961 t07968)
(.right true 76250000000000000000000000
(.stop 63 t07963 t07969)
(.stop 127 t07963 t07970))))
(.left false 375000000000000000000000000
(.left true 41250000000000000000000000
(.stop 127 t07972 t07968)
(.right true 76250000000000000000000000
(.stop 95 t07971 t07969)
(.stop 127 t07971 t07970)))
(.left true 41250000000000000000000000
(.stop 159 t07967 t07968)
(.right true 76250000000000000000000000
(.stop 95 t07966 t07969)
(.stop 127 t07966 t07970)))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t07944 t07948)
(.stop 127 t07944 t07949))
(.right false 66250000000000000000000000
(.stop 95 t07945 t07948)
(.stop 127 t07945 t07949)))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t07944 t07956)
(.stop 95 t07944 t07957))
(.right true 76250000000000000000000000
(.stop 95 t07945 t07956)
(.stop 95 t07945 t07957)))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07944 t07952)
(.right true 102812500000000000000000000
(.stop 95 t07944 t07973)
(.stop 95 t07944 t07974)))
(.right true 76250000000000000000000000
(.stop 95 t07945 t07952)
(.right true 102812500000000000000000000
(.stop 95 t07945 t07973)
(.stop 95 t07945 t07974))))))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07944 t07959)
(.left true 41250000000000000000000000
(.stop 95 t07976 t07960)
(.stop 127 t07975 t07960)))
(.left true 41250000000000000000000000
(.stop 159 t07976 t07962)
(.right true 76250000000000000000000000
(.stop 95 t07975 t07964)
(.stop 127 t07975 t07965))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07945 t07959)
(.left true 41250000000000000000000000
(.stop 127 t07978 t07960)
(.stop 127 t07977 t07960)))
(.left true 41250000000000000000000000
(.stop 159 t07978 t07962)
(.right true 76250000000000000000000000
(.stop 95 t07977 t07964)
(.stop 127 t07977 t07965)))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07976 t07969)
(.stop 159 t07976 t07970))
(.right true 76250000000000000000000000
(.stop 95 t07975 t07969)
(.right true 102812500000000000000000000
(.stop 95 t07975 t07979)
(.stop 127 t07975 t07980))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07978 t07969)
(.stop 159 t07978 t07970))
(.right true 76250000000000000000000000
(.stop 95 t07977 t07969)
(.right true 102812500000000000000000000
(.stop 95 t07977 t07979)
(.stop 127 t07977 t07980))))))))

theorem tree10_ok : Route.test 92 359 61818978372022 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t07981 t07932)
(.left true 228847656250000000000000000
(.stop 63 t07982 t07932)
(.stop 63 t07983 t07932)))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t07984 t07934)
(.stop 95 t07984 t07935))
(.left true 228847656250000000000000000
(.stop 95 t07985 t07932)
(.stop 95 t07986 t07932))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t07981 t07937)
(.left true 228847656250000000000000000
(.stop 95 t07982 t07937)
(.stop 95 t07983 t07937)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t07984 t07940)
(.left false 187500000000000000000000000
(.stop 95 t07987 t07942)
(.stop 95 t07988 t07942)))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t07989 t07937)
(.stop 95 t07990 t07937))
(.left false 187500000000000000000000000
(.stop 95 t07991 t07937)
(.stop 95 t07992 t07937))))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.stop 63 t07993 t07932)
(.stop 47 t07994 t07932))
(.left true 537910156250000000000000000
(.stop 63 t07993 t07937)
(.stop 63 t07994 t07937)))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.stop 95 t07995 t07932)
(.left false 187500000000000000000000000
(.stop 63 t07996 t07937)
(.stop 95 t07997 t07937)))
(.right false 265000000000000000000000000
(.stop 63 t07998 t07932)
(.left false 187500000000000000000000000
(.stop 63 t07999 t07937)
(.stop 63 t08000 t07937)))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 63 t08001 t08002)
(.stop 47 t08003 t08002))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08004 t07932)
(.stop 63 t08004 t07937))
(.stop 47 t08005 t08002)))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08006 t07934)
(.stop 95 t08006 t07935))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08007 t07934)
(.stop 95 t08007 t07935))
(.left false 312500000000000000000000000
(.stop 95 t08008 t07932)
(.stop 95 t08009 t07932))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t08006 t08011)
(.stop 95 t08006 t08010))
(.right true 41250000000000000000000000
(.stop 95 t08006 t07947)
(.stop 95 t08006 t07946)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08007 t07940)
(.left false 312500000000000000000000000
(.stop 95 t08012 t07942)
(.stop 95 t08013 t07942)))
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08008 t07940)
(.stop 95 t08008 t07942))
(.right false 397500000000000000000000000
(.stop 95 t08009 t07940)
(.stop 95 t08009 t07942))))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08014 t07934)
(.stop 95 t08014 t07935))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08015 t07934)
(.stop 95 t08016 t07934))
(.left true 228847656250000000000000000
(.stop 95 t08015 t07935)
(.left false 437500000000000000000000000
(.stop 95 t08017 t07935)
(.stop 95 t08018 t07935)))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08014 t07940)
(.right true 41250000000000000000000000
(.stop 95 t08014 t07947)
(.stop 95 t08014 t07946)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08015 t07940)
(.right true 41250000000000000000000000
(.stop 95 t08015 t07947)
(.stop 95 t08015 t07946)))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t08017 t07940)
(.stop 95 t08018 t07940))
(.left false 437500000000000000000000000
(.stop 95 t08017 t07942)
(.right true 41250000000000000000000000
(.stop 95 t08018 t07947)
(.stop 95 t08018 t07946))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t08019 t07932)
(.right false 132500000000000000000000000
(.stop 95 t08020 t07934)
(.stop 95 t08020 t07935)))
(.left false 312500000000000000000000000
(.stop 63 t08021 t07932)
(.stop 95 t08022 t07932)))
(.left true 537910156250000000000000000
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08019 t07940)
(.stop 95 t08019 t07942))
(.right false 397500000000000000000000000
(.stop 127 t08020 t07940)
(.left true 446157226562500000000000000
(.stop 95 t08023 t07942)
(.stop 95 t08024 t07942))))
(.left false 312500000000000000000000000
(.stop 95 t08021 t07937)
(.left true 639321289062500000000000000
(.stop 127 t08025 t07937)
(.stop 95 t08026 t07937)))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t08027 t07934)
(.stop 127 t08028 t07934))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08029 t07935)
(.stop 95 t08030 t07935))
(.left true 446157226562500000000000000
(.stop 95 t08031 t07935)
(.stop 95 t08032 t07935))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t08033 t07932)
(.stop 63 t08034 t07932))
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t08035 t07934)
(.stop 95 t08035 t07935))
(.right false 132500000000000000000000000
(.stop 95 t08036 t07934)
(.stop 95 t08036 t07935)))))
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08029 t07940)
(.stop 95 t08030 t07940))
(.left true 446157226562500000000000000
(.stop 95 t08029 t07942)
(.stop 95 t08030 t07942)))
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08031 t07940)
(.stop 95 t08032 t07940))
(.left true 446157226562500000000000000
(.stop 95 t08031 t07942)
(.stop 127 t08032 t07942))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08033 t07940)
(.stop 95 t08033 t07942))
(.right false 397500000000000000000000000
(.stop 95 t08034 t07940)
(.stop 95 t08034 t07942)))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 159 t08035 t07940)
(.left true 587408447265625000000000000
(.stop 95 t08037 t07942)
(.stop 127 t08038 t07942)))
(.right false 397500000000000000000000000
(.stop 127 t08036 t07940)
(.left true 693648681640625000000000000
(.stop 127 t08039 t07942)
(.stop 95 t08040 t07942))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t08041 t07932)
(.stop 63 t08042 t07932))
(.left false 312500000000000000000000000
(.stop 63 t08041 t07937)
(.left true 871118164062500000000000000
(.stop 63 t08043 t07937)
(.stop 47 t08044 t07937))))
(.right false 265000000000000000000000000
(.stop 47 t08045 t07932)
(.stop 47 t08045 t07937)))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t08046 t07932)
(.stop 47 t08047 t07932))
(.left true 871118164062500000000000000
(.stop 95 t08048 t07932)
(.stop 63 t08049 t07932)))
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t08046 t07937)
(.stop 63 t08047 t07937))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08048 t07940)
(.stop 127 t08048 t07942))
(.stop 95 t08049 t07937))))
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t08050 t07932)
(.stop 47 t08051 t07932))
(.left false 437500000000000000000000000
(.stop 47 t08050 t07937)
(.stop 63 t08051 t07937))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t08052 t08002)
(.stop 47 t08053 t08002))
(.stop 31 t08054 t08002))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t08055 t08002)
(.stop 31 t08056 t08002))
(.left true 1619628906250000000000000000
(.stop 47 t08057 t08002)
(.stop 31 t08058 t08002)))
(.left false 375000000000000000000000000
(.stop 23 t08059 t08002)
(.stop 23 t08060 t08002))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t08061 t08002)
(.stop 23 t08062 t08002))
(.left true 3841015625000000000000000000
(.stop 23 t08063 t08002)
(.stop 23 t08064 t08002)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t08065 t07934)
(.stop 95 t08065 t07935))
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08066 t07934)
(.stop 95 t08067 t07934))
(.left true 228847656250000000000000000
(.stop 95 t08066 t07935)
(.right false 198750000000000000000000000
(.stop 95 t08067 t08068)
(.stop 127 t08067 t08069))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08070 t07934)
(.stop 95 t08071 t07934))
(.left true 228847656250000000000000000
(.stop 95 t08070 t07935)
(.right false 198750000000000000000000000
(.stop 95 t08071 t08068)
(.stop 127 t08071 t08069))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t08065 t08011)
(.stop 95 t08065 t08010))
(.right true 41250000000000000000000000
(.stop 95 t08065 t07947)
(.stop 95 t08065 t07946)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08066 t07940)
(.right true 41250000000000000000000000
(.stop 95 t08066 t07947)
(.stop 95 t08066 t07946)))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08067 t08011)
(.left true 291625976562500000000000000
(.stop 95 t08072 t08010)
(.stop 95 t08073 t08010)))
(.right true 41250000000000000000000000
(.stop 127 t08067 t07947)
(.left true 291625976562500000000000000
(.stop 95 t08072 t07946)
(.stop 95 t08073 t07946)))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08070 t07940)
(.right true 41250000000000000000000000
(.stop 127 t08071 t08011)
(.left true 291625976562500000000000000
(.stop 95 t08074 t08010)
(.stop 95 t08075 t08010))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t08070 t07947)
(.stop 95 t08070 t07946))
(.right true 41250000000000000000000000
(.stop 127 t08071 t07947)
(.left true 291625976562500000000000000
(.stop 95 t08074 t07946)
(.stop 95 t08075 t07946))))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08076 t07934)
(.left false 562500000000000000000000000
(.stop 95 t08077 t07934)
(.stop 95 t08078 t07934)))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t08076 t08068)
(.stop 95 t08076 t08069))
(.left false 562500000000000000000000000
(.stop 95 t08077 t07935)
(.right false 198750000000000000000000000
(.stop 95 t08078 t08068)
(.stop 95 t08078 t08069)))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t08079 t07934)
(.stop 95 t08080 t07934))
(.left true 639321289062500000000000000
(.stop 159 t08081 t07934)
(.left true 693648681640625000000000000
(.stop 127 t08082 t07934)
(.stop 127 t08083 t07934))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t08079 t08068)
(.stop 127 t08079 t08069))
(.right false 198750000000000000000000000
(.stop 95 t08080 t08068)
(.stop 127 t08080 t08069)))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 159 t08081 t08068)
(.left true 587408447265625000000000000
(.stop 95 t08084 t08069)
(.stop 127 t08085 t08069)))
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08082 t08068)
(.stop 127 t08083 t08068))
(.left true 693648681640625000000000000
(.stop 159 t08082 t08069)
(.left false 593750000000000000000000000
(.stop 95 t08086 t08069)
(.stop 127 t08087 t08069))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.stop 95 t08088 t07940)
(.stop 95 t08089 t07940))
(.left false 562500000000000000000000000
(.stop 127 t08077 t07940)
(.right true 41250000000000000000000000
(.stop 127 t08078 t08011)
(.stop 127 t08078 t08010))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 127 t08076 t07947)
(.stop 159 t08076 t07946))
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t08077 t07947)
(.stop 127 t08077 t07946))
(.right true 41250000000000000000000000
(.stop 127 t08078 t07947)
(.stop 159 t08078 t07946)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08079 t08011)
(.left true 587408447265625000000000000
(.stop 95 t08090 t08010)
(.stop 127 t08091 t08010)))
(.right true 41250000000000000000000000
(.stop 159 t08079 t07947)
(.left true 587408447265625000000000000
(.stop 127 t08090 t07946)
(.stop 159 t08091 t07946))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.stop 127 t08092 t08011)
(.stop 159 t08092 t08010))
(.left false 531250000000000000000000000
(.stop 95 t08093 t07940)
(.stop 127 t08094 t07940)))
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.stop 127 t08092 t07947)
(.stop 191 t08092 t07946))
(.left false 531250000000000000000000000
(.stop 127 t08093 t07942)
(.stop 159 t08094 t07942)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t08084 t08011)
(.stop 127 t08085 t08011))
(.left true 587408447265625000000000000
(.stop 127 t08084 t08010)
(.stop 191 t08085 t08010)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08082 t08011)
(.left false 593750000000000000000000000
(.stop 127 t08086 t08011)
(.stop 127 t08087 t08011)))
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 159 t08095 t08010)
(.stop 191 t08096 t08010))
(.left false 593750000000000000000000000
(.stop 127 t08086 t08010)
(.stop 255 t08087 t08010)))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08084 t07947)
(.stop 127 t08085 t07947))
(.left true 587408447265625000000000000
(.stop 127 t08084 t07946)
(.stop 191 t08085 t07946)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 127 t08095 t07947)
(.stop 159 t08096 t07947))
(.left false 593750000000000000000000000
(.stop 127 t08086 t07947)
(.stop 159 t08087 t07947)))
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 159 t08095 t07946)
(.stop 255 t08096 t07946))
(.left false 593750000000000000000000000
(.stop 159 t08086 t07946)
(.right false 463750000000000000000000000
(.stop 159 t08087 t08097)
(.stop 191 t08087 t08098))))))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08099 t07934)
(.left false 687500000000000000000000000
(.stop 95 t08100 t07934)
(.stop 95 t08101 t07934)))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08099 t08068)
(.left false 687500000000000000000000000
(.stop 95 t08100 t08068)
(.stop 127 t08101 t08068)))
(.left true 446157226562500000000000000
(.stop 127 t08099 t08069)
(.left false 687500000000000000000000000
(.stop 127 t08100 t08069)
(.stop 127 t08101 t08069)))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t08102 t08103)
(.stop 127 t08102 t08104))
(.right false 66250000000000000000000000
(.stop 127 t08105 t08103)
(.stop 159 t08105 t08104)))
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08106 t08103)
(.stop 127 t08107 t08103))
(.left true 693648681640625000000000000
(.stop 127 t08106 t08104)
(.stop 159 t08107 t08104)))
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08108 t08103)
(.stop 159 t08109 t08103))
(.left true 693648681640625000000000000
(.stop 159 t08108 t08104)
(.left false 718750000000000000000000000
(.stop 127 t08110 t08104)
(.stop 159 t08111 t08104))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t08112 t08068)
(.stop 127 t08113 t08068))
(.right true 41250000000000000000000000
(.stop 159 t08102 t08115)
(.stop 191 t08102 t08114)))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08105 t08117)
(.stop 191 t08105 t08116))
(.right true 41250000000000000000000000
(.stop 191 t08105 t08115)
(.left true 587408447265625000000000000
(.stop 127 t08118 t08114)
(.stop 159 t08119 t08114)))))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08120 t08068)
(.stop 159 t08121 t08068))
(.left false 656250000000000000000000000
(.stop 127 t08122 t08068)
(.stop 159 t08123 t08068)))
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.stop 159 t08106 t08115)
(.stop 191 t08106 t08114))
(.left false 656250000000000000000000000
(.stop 159 t08122 t08069)
(.right true 41250000000000000000000000
(.stop 127 t08123 t08115)
(.stop 159 t08123 t08114)))))
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.stop 159 t08108 t08117)
(.stop 191 t08108 t08116))
(.left false 718750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08110 t08117)
(.stop 159 t08110 t08116))
(.right true 41250000000000000000000000
(.stop 159 t08111 t08117)
(.stop 191 t08111 t08116))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08108 t08115)
(.left false 718750000000000000000000000
(.stop 159 t08110 t08115)
(.stop 191 t08111 t08115)))
(.left true 693648681640625000000000000
(.stop 319 t08108 t08114)
(.left false 718750000000000000000000000
(.stop 191 t08110 t08114)
(.stop 255 t08111 t08114)))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 127 t08099 t08011)
(.stop 159 t08099 t08010))
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t08100 t08011)
(.stop 127 t08101 t08011))
(.left false 687500000000000000000000000
(.stop 159 t08100 t08010)
(.stop 159 t08101 t08010))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08099 t07947)
(.left false 687500000000000000000000000
(.stop 127 t08100 t07947)
(.stop 127 t08101 t07947)))
(.left true 446157226562500000000000000
(.stop 159 t08099 t07946)
(.left false 687500000000000000000000000
(.stop 159 t08100 t07946)
(.stop 159 t08101 t07946)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08112 t08011)
(.stop 159 t08113 t08011))
(.left true 587408447265625000000000000
(.stop 159 t08112 t08010)
(.right false 331250000000000000000000000
(.stop 159 t08113 t08124)
(.stop 159 t08113 t08125))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08105 t08127)
(.left true 587408447265625000000000000
(.stop 127 t08118 t08126)
(.stop 159 t08119 t08126)))
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08118 t08124)
(.stop 159 t08119 t08124))
(.left true 587408447265625000000000000
(.stop 127 t08118 t08125)
(.stop 191 t08119 t08125)))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 159 t08120 t08011)
(.stop 255 t08121 t08011))
(.left false 656250000000000000000000000
(.stop 191 t08122 t08011)
(.right true 24062500000000000000000000
(.stop 127 t08123 t08127)
(.stop 191 t08123 t08126))))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t08120 t08124)
(.stop 159 t08121 t08124))
(.left false 656250000000000000000000000
(.stop 159 t08120 t08125)
(.stop 191 t08121 t08125)))
(.left false 656250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t08122 t08124)
(.stop 191 t08122 t08125))
(.right false 331250000000000000000000000
(.stop 191 t08123 t08124)
(.stop 359 t08123 t08125)))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.right true 24062500000000000000000000
(.stop 159 t08108 t08127)
(.left false 718750000000000000000000000
(.stop 159 t08128 t08126)
(.stop 159 t08129 t08126)))
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08110 t08127)
(.right false 331250000000000000000000000
(.stop 159 t08110 t08134)
(.stop 159 t08110 t08135)))
(.right true 24062500000000000000000000
(.stop 159 t08111 t08127)
(.right false 331250000000000000000000000
(.stop 159 t08111 t08134)
(.stop 159 t08111 t08135)))))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t08128 t08124)
(.stop 191 t08129 t08124))
(.left false 718750000000000000000000000
(.stop 191 t08128 t08125)
(.stop 255 t08129 t08125)))
(.right false 331250000000000000000000000
(.left false 718750000000000000000000000
(.stop 319 t08110 t08124)
(.left true 721717834472656250000000000
(.stop 191 t08130 t08124)
(.stop 191 t08131 t08124)))
(.left false 718750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08132 t08125)
(.stop 255 t08133 t08125))
(.left true 721717834472656250000000000
(.stop 255 t08130 t08125)
(.stop 319 t08131 t08125))))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08112 t07947)
(.stop 159 t08113 t07947))
(.left true 587408447265625000000000000
(.stop 159 t08112 t07946)
(.left false 656250000000000000000000000
(.stop 159 t08136 t07946)
(.stop 191 t08137 t07946))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08105 t08141)
(.stop 255 t08105 t08140))
(.left true 587408447265625000000000000
(.stop 159 t08118 t07946)
(.left false 718750000000000000000000000
(.stop 191 t08138 t07946)
(.stop 191 t08139 t07946)))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 159 t08120 t07947)
(.stop 255 t08121 t07947))
(.left false 656250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08122 t08141)
(.stop 159 t08122 t08140))
(.right true 24062500000000000000000000
(.stop 127 t08123 t08141)
(.stop 191 t08123 t08140))))
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t08120 t08097)
(.stop 191 t08120 t08098))
(.right false 463750000000000000000000000
(.stop 191 t08121 t08097)
(.stop 255 t08121 t08098)))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08122 t08097)
(.left true 721717834472656250000000000
(.stop 191 t08142 t08098)
(.stop 255 t08143 t08098)))
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08144 t08097)
(.stop 255 t08145 t08097))
(.left true 721717834472656250000000000
(.stop 255 t08144 t08098)
(.right true 51562500000000000000000000
(.stop 191 t08145 t08147)
(.stop 255 t08145 t08146)))))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.right true 24062500000000000000000000
(.stop 159 t08108 t08141)
(.left false 718750000000000000000000000
(.stop 159 t08128 t08140)
(.stop 159 t08129 t08140)))
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08110 t08141)
(.right false 463750000000000000000000000
(.stop 159 t08110 t08150)
(.stop 191 t08110 t08151)))
(.right true 24062500000000000000000000
(.stop 159 t08111 t08141)
(.right false 463750000000000000000000000
(.stop 191 t08111 t08150)
(.stop 191 t08111 t08151)))))
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08128 t08097)
(.stop 319 t08128 t08098))
(.right false 463750000000000000000000000
(.stop 255 t08129 t08097)
(.right true 51562500000000000000000000
(.stop 191 t08129 t08147)
(.stop 255 t08129 t08146))))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08132 t08097)
(.right true 51562500000000000000000000
(.stop 191 t08133 t08149)
(.stop 255 t08133 t08148)))
(.left true 721717834472656250000000000
(.stop 319 t08132 t08098)
(.right true 51562500000000000000000000
(.stop 255 t08133 t08147)
(.stop 319 t08133 t08146))))
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08130 t08097)
(.right true 51562500000000000000000000
(.stop 255 t08131 t08149)
(.stop 319 t08131 t08148)))
(.right true 51562500000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08130 t08147)
(.stop 255 t08131 t08147))
(.left true 721717834472656250000000000
(.stop 255 t08130 t08146)
(.stop 359 t08131 t08146)))))))))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t08152 t07934)
(.left true 809547119140625000000000000
(.stop 95 t08153 t07935)
(.stop 95 t08154 t07935)))
(.stop 95 t08155 t07932))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t08156 t07934)
(.stop 95 t08157 t07934))
(.left true 809547119140625000000000000
(.right false 198750000000000000000000000
(.stop 127 t08156 t08068)
(.stop 159 t08156 t08069))
(.left false 593750000000000000000000000
(.stop 95 t08158 t07935)
(.stop 95 t08159 t07935))))
(.right false 132500000000000000000000000
(.stop 95 t08160 t07934)
(.stop 127 t08160 t07935))))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08153 t07940)
(.stop 95 t08154 t07940))
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.stop 95 t08161 t07942)
(.stop 127 t08162 t07942))
(.stop 127 t08154 t07942)))
(.right false 397500000000000000000000000
(.stop 95 t08155 t07940)
(.stop 95 t08155 t07942)))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.left false 593750000000000000000000000
(.stop 159 t08163 t07940)
(.right true 41250000000000000000000000
(.stop 127 t08164 t08011)
(.stop 159 t08164 t08010)))
(.left false 593750000000000000000000000
(.stop 95 t08158 t07940)
(.stop 159 t08159 t07940)))
(.left true 809547119140625000000000000
(.left false 593750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08163 t07947)
(.stop 159 t08163 t07946))
(.right true 41250000000000000000000000
(.stop 127 t08164 t07947)
(.right false 463750000000000000000000000
(.stop 159 t08164 t08097)
(.stop 159 t08164 t08098))))
(.left false 593750000000000000000000000
(.stop 127 t08158 t07942)
(.right true 41250000000000000000000000
(.stop 127 t08159 t07947)
(.stop 159 t08159 t07946)))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t08165 t07940)
(.stop 63 t08166 t07940))
(.left true 935103759765625000000000000
(.stop 127 t08165 t07942)
(.stop 95 t08166 t07942))))))
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t08167 t07932)
(.left true 1141547851562500000000000000
(.stop 63 t08168 t07932)
(.stop 47 t08169 t07932)))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t08170 t07937)
(.stop 47 t08171 t07937))
(.left true 1141547851562500000000000000
(.stop 95 t08168 t07937)
(.stop 47 t08169 t07937)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 95 t08172 t07934)
(.stop 127 t08173 t07934))
(.left false 656250000000000000000000000
(.stop 95 t08174 t07934)
(.stop 127 t08175 t07934)))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08172 t08068)
(.stop 159 t08173 t08068))
(.left false 656250000000000000000000000
(.stop 95 t08174 t08068)
(.stop 127 t08175 t08068)))
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08172 t08069)
(.right true 41250000000000000000000000
(.stop 127 t08173 t08115)
(.stop 159 t08173 t08114)))
(.left false 656250000000000000000000000
(.stop 127 t08174 t08069)
(.stop 159 t08175 t08069)))))
(.right false 132500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t08176 t07934)
(.stop 63 t08177 t07934))
(.left true 935103759765625000000000000
(.right false 198750000000000000000000000
(.stop 95 t08176 t08068)
(.stop 127 t08176 t08069))
(.stop 95 t08177 t07935))))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.right false 66250000000000000000000000
(.stop 159 t08178 t08103)
(.left false 718750000000000000000000000
(.stop 127 t08179 t08104)
(.stop 159 t08180 t08104)))
(.left false 718750000000000000000000000
(.stop 159 t08181 t07934)
(.right false 66250000000000000000000000
(.stop 127 t08182 t08103)
(.stop 127 t08182 t08104))))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08179 t08117)
(.stop 159 t08179 t08116))
(.right true 41250000000000000000000000
(.stop 159 t08180 t08117)
(.stop 191 t08180 t08116)))
(.left false 718750000000000000000000000
(.stop 159 t08181 t08068)
(.right true 41250000000000000000000000
(.stop 127 t08182 t08117)
(.stop 159 t08182 t08116))))
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t08179 t08115)
(.stop 159 t08180 t08115))
(.left false 718750000000000000000000000
(.stop 191 t08179 t08114)
(.stop 255 t08180 t08114)))
(.left false 718750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08181 t08115)
(.stop 159 t08181 t08114))
(.right true 41250000000000000000000000
(.stop 159 t08182 t08115)
(.stop 191 t08182 t08114))))))
(.right false 132500000000000000000000000
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.stop 95 t08183 t07934)
(.stop 127 t08184 t07934))
(.stop 95 t08185 t07934))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.stop 95 t08183 t08068)
(.stop 127 t08184 t08068))
(.stop 95 t08185 t08068))
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.stop 127 t08183 t08069)
(.stop 159 t08184 t08069))
(.stop 127 t08185 t08069))))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t08172 t08011)
(.right false 331250000000000000000000000
(.stop 127 t08173 t08186)
(.stop 159 t08173 t08187)))
(.left false 656250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t08172 t08124)
(.stop 159 t08172 t08125))
(.right false 331250000000000000000000000
(.stop 159 t08173 t08124)
(.stop 255 t08173 t08125))))
(.left false 656250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08174 t08011)
(.stop 191 t08174 t08010))
(.right true 41250000000000000000000000
(.stop 159 t08175 t08011)
(.right false 331250000000000000000000000
(.stop 159 t08175 t08124)
(.stop 159 t08175 t08125)))))
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t08172 t07947)
(.right true 24062500000000000000000000
(.stop 127 t08173 t08141)
(.stop 191 t08173 t08140)))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t08172 t08097)
(.left true 779667053222656250000000000
(.stop 191 t08188 t08098)
(.stop 191 t08189 t08098)))
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08190 t08097)
(.stop 255 t08191 t08097))
(.left true 779667053222656250000000000
(.left false 671875000000000000000000000
(.stop 191 t08192 t08098)
(.stop 255 t08193 t08098))
(.stop 359 t08191 t08098)))))
(.right true 41250000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t08174 t07947)
(.right true 24062500000000000000000000
(.stop 127 t08175 t08141)
(.stop 159 t08175 t08140)))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t08174 t08097)
(.stop 191 t08174 t08098))
(.right false 463750000000000000000000000
(.stop 255 t08175 t08097)
(.left true 840030822753906250000000000
(.stop 255 t08194 t08098)
(.stop 159 t08195 t08098)))))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08179 t08127)
(.stop 319 t08179 t08126))
(.right true 24062500000000000000000000
(.stop 159 t08180 t08127)
(.right false 331250000000000000000000000
(.stop 159 t08180 t08134)
(.stop 191 t08180 t08135))))
(.left false 718750000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t08181 t08186)
(.stop 159 t08181 t08187))
(.right true 24062500000000000000000000
(.stop 127 t08182 t08127)
(.right false 331250000000000000000000000
(.stop 159 t08182 t08134)
(.stop 159 t08182 t08135)))))
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.right false 331250000000000000000000000
(.stop 255 t08179 t08124)
(.left true 779667053222656250000000000
(.stop 255 t08196 t08125)
(.stop 255 t08197 t08125)))
(.right false 331250000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08198 t08124)
(.stop 255 t08199 t08124))
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 255 t08198 t08201)
(.stop 255 t08198 t08200))
(.stop 319 t08199 t08125))))
(.left false 718750000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t08181 t08124)
(.left true 840030822753906250000000000
(.stop 191 t08202 t08125)
(.stop 159 t08203 t08125)))
(.right false 331250000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t08204 t08124)
(.stop 159 t08205 t08124))
(.left true 840030822753906250000000000
(.stop 255 t08204 t08125)
(.stop 191 t08205 t08125))))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08179 t08141)
(.left true 779667053222656250000000000
(.stop 191 t08196 t08140)
(.stop 191 t08197 t08140)))
(.right true 24062500000000000000000000
(.stop 159 t08180 t08141)
(.right false 463750000000000000000000000
(.stop 191 t08180 t08150)
(.stop 255 t08180 t08151))))
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08181 t08141)
(.stop 255 t08181 t08140))
(.right true 24062500000000000000000000
(.stop 127 t08182 t08141)
(.left true 840030822753906250000000000
(.stop 191 t08204 t08140)
(.stop 159 t08205 t08140)))))
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 255 t08196 t08149)
(.stop 255 t08196 t08148))
(.left false 703125000000000000000000000
(.stop 191 t08206 t08097)
(.stop 255 t08207 t08097)))
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 255 t08196 t08147)
(.stop 359 t08196 t08146))
(.left false 703125000000000000000000000
(.stop 255 t08206 t08098)
(.stop 359 t08207 t08098))))
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 255 t08198 t08149)
(.stop 319 t08198 t08148))
(.right true 51562500000000000000000000
(.stop 255 t08199 t08149)
(.stop 319 t08199 t08148)))
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 319 t08198 t08147)
(.left false 734375000000000000000000000
(.stop 255 t08208 t08146)
(.stop 319 t08209 t08146)))
(.right true 51562500000000000000000000
(.stop 255 t08199 t08147)
(.left false 734375000000000000000000000
(.stop 255 t08210 t08146)
(.stop 255 t08211 t08146))))))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t08202 t08097)
(.stop 159 t08203 t08097))
(.left true 840030822753906250000000000
(.left false 703125000000000000000000000
(.stop 191 t08212 t08098)
(.stop 255 t08213 t08098))
(.stop 191 t08203 t08098)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.left false 734375000000000000000000000
(.stop 255 t08214 t08097)
(.stop 255 t08215 t08097))
(.stop 255 t08205 t08097))
(.left true 840030822753906250000000000
(.left false 734375000000000000000000000
(.stop 319 t08214 t08098)
(.right true 51562500000000000000000000
(.stop 255 t08215 t08147)
(.stop 255 t08215 t08146)))
(.stop 255 t08205 t08098))))))))
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08216 t07940)
(.stop 319 t08217 t07940))
(.stop 95 t08177 t07940))
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08216 t07942)
(.right true 41250000000000000000000000
(.stop 127 t08217 t07947)
(.stop 159 t08217 t07946)))
(.stop 127 t08177 t07942)))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t08183 t08011)
(.stop 159 t08184 t08011))
(.left false 718750000000000000000000000
(.stop 159 t08183 t08010)
(.right false 331250000000000000000000000
(.stop 159 t08184 t08124)
(.stop 159 t08184 t08125))))
(.left false 718750000000000000000000000
(.stop 95 t08218 t07940)
(.stop 127 t08219 t07940)))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t08183 t07947)
(.stop 191 t08184 t07947))
(.left false 718750000000000000000000000
(.stop 255 t08183 t07946)
(.right false 463750000000000000000000000
(.stop 191 t08184 t08097)
(.stop 255 t08184 t08098))))
(.left false 718750000000000000000000000
(.stop 127 t08218 t07942)
(.stop 127 t08219 t07942)))))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t08220 t07932)
(.stop 47 t08221 t07932))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t08222 t07934)
(.stop 95 t08222 t07935))
(.stop 47 t08223 t07932)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t08220 t07940)
(.stop 95 t08220 t07942))
(.stop 47 t08221 t07937))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 127 t08222 t07940)
(.stop 127 t08222 t07942))
(.stop 63 t08223 t07937))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t08224 t07934)
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08225 t07934)
(.stop 95 t08226 t07934))
(.stop 127 t08227 t07934)))
(.left true 132265625000000000000000000
(.stop 95 t08224 t07935)
(.left false 875000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08225 t08068)
(.stop 95 t08226 t08068))
(.left true 228847656250000000000000000
(.stop 95 t08225 t08069)
(.stop 127 t08226 t08069)))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08228 t08068)
(.stop 95 t08229 t08068))
(.left true 228847656250000000000000000
(.stop 95 t08228 t08069)
(.stop 95 t08229 t08069))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08224 t07940)
(.right true 41250000000000000000000000
(.stop 95 t08224 t07947)
(.stop 95 t08224 t07946)))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t08230 t08011)
(.stop 127 t08230 t08010))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08226 t08011)
(.stop 127 t08226 t08010))
(.right true 41250000000000000000000000
(.stop 95 t08229 t08011)
(.stop 127 t08229 t08010))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t08230 t07947)
(.stop 127 t08230 t07946))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08226 t07947)
(.stop 127 t08226 t07946))
(.right true 41250000000000000000000000
(.stop 127 t08229 t07947)
(.stop 127 t08229 t07946)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08231 t07934)
(.left false 812500000000000000000000000
(.stop 95 t08232 t07934)
(.stop 95 t08233 t07934)))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08231 t08068)
(.left false 812500000000000000000000000
(.stop 127 t08232 t08068)
(.stop 127 t08233 t08068)))
(.left true 446157226562500000000000000
(.stop 127 t08231 t08069)
(.right true 41250000000000000000000000
(.stop 159 t08234 t08115)
(.stop 191 t08234 t08114)))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t08235 t08103)
(.stop 191 t08235 t08104))
(.right false 66250000000000000000000000
(.stop 127 t08236 t08103)
(.stop 159 t08236 t08104)))
(.left false 812500000000000000000000000
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08237 t08103)
(.stop 191 t08238 t08103))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 127 t08239 t08104)
(.stop 127 t08240 t08104))
(.left false 781250000000000000000000000
(.stop 191 t08241 t08104)
(.right false 99375000000000000000000000
(.stop 127 t08242 t08243)
(.stop 159 t08242 t08244)))))
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08245 t08103)
(.left false 843750000000000000000000000
(.stop 127 t08246 t08103)
(.stop 127 t08247 t08103)))
(.left true 693648681640625000000000000
(.stop 255 t08245 t08104)
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08246 t08249)
(.stop 159 t08246 t08248))
(.stop 191 t08247 t08104))))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08235 t08117)
(.stop 191 t08235 t08116))
(.right true 41250000000000000000000000
(.stop 159 t08236 t08117)
(.stop 159 t08236 t08116)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t08235 t08115)
(.left true 587408447265625000000000000
(.stop 127 t08250 t08114)
(.stop 159 t08251 t08114)))
(.right true 41250000000000000000000000
(.stop 159 t08236 t08115)
(.stop 191 t08236 t08114))))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08237 t08117)
(.left false 781250000000000000000000000
(.stop 159 t08241 t08117)
(.stop 191 t08242 t08117)))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 159 t08239 t08116)
(.stop 159 t08240 t08116))
(.left false 781250000000000000000000000
(.stop 255 t08241 t08116)
(.stop 319 t08242 t08116))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08237 t08115)
(.left false 781250000000000000000000000
(.stop 191 t08241 t08115)
(.stop 255 t08242 t08115)))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 159 t08239 t08114)
(.stop 159 t08240 t08114))
(.left false 781250000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08252 t08114)
(.stop 191 t08253 t08114))
(.left true 721717834472656250000000000
(.stop 191 t08254 t08114)
(.stop 191 t08255 t08114))))))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08245 t08117)
(.left false 843750000000000000000000000
(.stop 191 t08246 t08117)
(.stop 159 t08247 t08117)))
(.left true 693648681640625000000000000
(.stop 255 t08245 t08116)
(.left false 843750000000000000000000000
(.stop 255 t08246 t08116)
(.stop 191 t08247 t08116))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08245 t08115)
(.left false 843750000000000000000000000
(.stop 255 t08246 t08115)
(.stop 191 t08247 t08115)))
(.left true 693648681640625000000000000
(.stop 255 t08245 t08114)
(.left false 843750000000000000000000000
(.stop 319 t08246 t08114)
(.stop 255 t08247 t08114)))))))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t08256 t08103)
(.left true 446157226562500000000000000
(.stop 95 t08257 t08104)
(.stop 127 t08258 t08104)))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08257 t08068)
(.left false 937500000000000000000000000
(.stop 127 t08259 t08068)
(.stop 95 t08260 t08068)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08257 t08115)
(.stop 127 t08258 t08115))
(.left true 446157226562500000000000000
(.stop 95 t08257 t08114)
(.stop 159 t08258 t08114)))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t08261 t08103)
(.stop 127 t08261 t08104))
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08262 t08103)
(.stop 159 t08263 t08103))
(.left true 693648681640625000000000000
(.stop 159 t08262 t08104)
(.left false 906250000000000000000000000
(.stop 159 t08264 t08104)
(.stop 159 t08265 t08104)))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t08266 t08103)
(.stop 127 t08266 t08104))
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08267 t08103)
(.stop 127 t08268 t08103))
(.left true 693648681640625000000000000
(.stop 127 t08267 t08104)
(.left false 968750000000000000000000000
(.stop 159 t08269 t08104)
(.stop 127 t08270 t08104))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08261 t08117)
(.stop 159 t08261 t08116))
(.right true 41250000000000000000000000
(.stop 127 t08266 t08117)
(.stop 127 t08266 t08116)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08262 t08117)
(.left false 906250000000000000000000000
(.stop 159 t08264 t08117)
(.stop 159 t08265 t08117)))
(.left true 693648681640625000000000000
(.stop 159 t08262 t08116)
(.left false 906250000000000000000000000
(.stop 191 t08264 t08116)
(.stop 159 t08265 t08116))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08267 t08117)
(.stop 255 t08268 t08117))
(.left true 693648681640625000000000000
(.stop 159 t08267 t08116)
(.stop 319 t08268 t08116)))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08261 t08115)
(.stop 191 t08261 t08114))
(.right true 41250000000000000000000000
(.stop 159 t08266 t08115)
(.stop 159 t08266 t08114)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08262 t08115)
(.left false 906250000000000000000000000
(.stop 191 t08264 t08115)
(.stop 159 t08265 t08115)))
(.left true 693648681640625000000000000
(.stop 191 t08262 t08114)
(.left false 906250000000000000000000000
(.stop 191 t08264 t08114)
(.stop 191 t08265 t08114))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08267 t08115)
(.left false 968750000000000000000000000
(.stop 159 t08269 t08115)
(.stop 159 t08270 t08115)))
(.left true 693648681640625000000000000
(.stop 159 t08267 t08114)
(.stop 255 t08268 t08114)))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08231 t08011)
(.left false 812500000000000000000000000
(.stop 127 t08232 t08011)
(.stop 127 t08233 t08011)))
(.left true 446157226562500000000000000
(.stop 127 t08231 t08010)
(.left false 812500000000000000000000000
(.stop 159 t08232 t08010)
(.stop 159 t08233 t08010))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08231 t07947)
(.left false 812500000000000000000000000
(.stop 127 t08232 t07947)
(.stop 127 t08233 t07947)))
(.left true 446157226562500000000000000
(.stop 127 t08231 t07946)
(.left false 812500000000000000000000000
(.stop 159 t08232 t07946)
(.stop 159 t08233 t07946)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08235 t08127)
(.stop 319 t08235 t08126))
(.right true 24062500000000000000000000
(.stop 159 t08236 t08127)
(.stop 191 t08236 t08126)))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08250 t08124)
(.stop 191 t08251 t08124))
(.left true 587408447265625000000000000
(.stop 127 t08250 t08125)
(.stop 191 t08251 t08125)))
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08271 t08124)
(.stop 159 t08272 t08124))
(.left true 587408447265625000000000000
(.stop 127 t08271 t08125)
(.stop 191 t08272 t08125)))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.right true 24062500000000000000000000
(.stop 159 t08237 t08127)
(.left false 781250000000000000000000000
(.stop 191 t08239 t08126)
(.stop 191 t08240 t08126)))
(.right true 24062500000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t08241 t08127)
(.stop 159 t08242 t08127))
(.left false 781250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t08241 t08134)
(.stop 191 t08241 t08135))
(.right false 331250000000000000000000000
(.stop 191 t08242 t08134)
(.stop 191 t08242 t08135)))))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t08239 t08124)
(.stop 191 t08240 t08124))
(.left false 781250000000000000000000000
(.stop 255 t08239 t08125)
(.stop 191 t08240 t08125)))
(.right false 331250000000000000000000000
(.left false 781250000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08252 t08124)
(.stop 255 t08253 t08124))
(.left true 721717834472656250000000000
(.stop 191 t08254 t08124)
(.stop 255 t08255 t08124)))
(.left false 781250000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08252 t08125)
(.right true 51562500000000000000000000
(.stop 255 t08253 t08201)
(.stop 255 t08253 t08200)))
(.right true 51562500000000000000000000
(.stop 319 t08242 t08201)
(.stop 359 t08242 t08200))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08245 t08127)
(.left false 843750000000000000000000000
(.stop 159 t08246 t08127)
(.stop 159 t08247 t08127)))
(.left true 693648681640625000000000000
(.stop 255 t08245 t08126)
(.left false 843750000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t08246 t08134)
(.stop 191 t08246 t08135))
(.stop 255 t08247 t08126))))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 191 t08273 t08124)
(.stop 191 t08274 t08124))
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08246 t08276)
(.stop 255 t08246 t08275))
(.stop 319 t08247 t08124)))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 191 t08273 t08125)
(.stop 191 t08274 t08125))
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08246 t08201)
(.stop 319 t08246 t08200))
(.right true 51562500000000000000000000
(.stop 255 t08247 t08201)
(.stop 255 t08247 t08200))))))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08235 t08141)
(.stop 191 t08235 t08140))
(.right true 24062500000000000000000000
(.stop 159 t08236 t08141)
(.stop 191 t08236 t08140)))
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08250 t07946)
(.left false 781250000000000000000000000
(.stop 191 t08277 t07946)
(.stop 191 t08278 t07946)))
(.left true 587408447265625000000000000
(.stop 159 t08271 t07946)
(.stop 255 t08272 t07946))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.right true 24062500000000000000000000
(.stop 159 t08237 t08141)
(.left false 781250000000000000000000000
(.stop 159 t08239 t08140)
(.stop 159 t08240 t08140)))
(.right true 24062500000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t08241 t08141)
(.stop 159 t08242 t08141))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t08241 t08150)
(.stop 191 t08241 t08151))
(.right false 463750000000000000000000000
(.stop 191 t08242 t08150)
(.stop 191 t08242 t08151)))))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08239 t08097)
(.stop 319 t08239 t08098))
(.right true 51562500000000000000000000
(.stop 255 t08240 t08280)
(.stop 319 t08240 t08279)))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08252 t08149)
(.stop 255 t08253 t08149))
(.left true 721717834472656250000000000
(.stop 255 t08252 t08148)
(.stop 319 t08253 t08148)))
(.right true 51562500000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08252 t08147)
(.stop 255 t08253 t08147))
(.left true 721717834472656250000000000
(.stop 255 t08252 t08146)
(.stop 319 t08253 t08146))))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t08242 t08149)
(.left true 721717834472656250000000000
(.stop 255 t08254 t08148)
(.stop 255 t08255 t08148)))
(.right true 51562500000000000000000000
(.stop 359 t08242 t08147)
(.left true 721717834472656250000000000
(.stop 255 t08254 t08146)
(.stop 319 t08255 t08146)))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08245 t08141)
(.left false 843750000000000000000000000
(.stop 159 t08246 t08141)
(.stop 159 t08247 t08141)))
(.left true 693648681640625000000000000
(.stop 191 t08245 t08140)
(.left false 843750000000000000000000000
(.stop 255 t08246 t08140)
(.stop 191 t08247 t08140))))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08273 t08280)
(.stop 255 t08273 t08279))
(.right true 51562500000000000000000000
(.stop 191 t08274 t08280)
(.stop 255 t08274 t08279)))
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08246 t08149)
(.stop 255 t08246 t08147))
(.right false 463750000000000000000000000
(.stop 319 t08246 t08148)
(.stop 359 t08246 t08146)))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08247 t08149)
(.stop 255 t08247 t08147))
(.right false 463750000000000000000000000
(.stop 255 t08247 t08148)
(.stop 319 t08247 t08146))))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08257 t08011)
(.stop 255 t08258 t08011))
(.left true 446157226562500000000000000
(.stop 127 t08257 t08010)
(.left false 937500000000000000000000000
(.stop 159 t08259 t08010)
(.stop 127 t08260 t08010))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08257 t07947)
(.stop 255 t08258 t07947))
(.left true 446157226562500000000000000
(.stop 127 t08257 t07946)
(.left false 937500000000000000000000000
(.stop 159 t08259 t07946)
(.stop 127 t08260 t07946)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08261 t08127)
(.stop 159 t08261 t08126))
(.stop 359 t08266 t08011))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t08261 t08124)
(.stop 255 t08261 t08125))
(.right false 331250000000000000000000000
(.stop 159 t08266 t08124)
(.stop 191 t08266 t08125))))
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08262 t08127)
(.left false 906250000000000000000000000
(.stop 159 t08264 t08127)
(.stop 159 t08265 t08127)))
(.left true 693648681640625000000000000
(.stop 191 t08262 t08126)
(.left false 906250000000000000000000000
(.stop 255 t08264 t08126)
(.stop 191 t08265 t08126))))
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08267 t08127)
(.stop 159 t08268 t08127))
(.left true 693648681640625000000000000
(.stop 159 t08267 t08126)
(.left false 968750000000000000000000000
(.stop 159 t08269 t08126)
(.stop 159 t08270 t08126)))))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08262 t08124)
(.left false 906250000000000000000000000
(.stop 255 t08264 t08124)
(.stop 191 t08265 t08124)))
(.left true 693648681640625000000000000
(.stop 255 t08262 t08125)
(.left false 906250000000000000000000000
(.stop 255 t08264 t08125)
(.stop 255 t08265 t08125))))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08267 t08124)
(.left false 968750000000000000000000000
(.stop 191 t08269 t08124)
(.stop 159 t08270 t08124)))
(.left true 693648681640625000000000000
(.stop 191 t08267 t08125)
(.left false 968750000000000000000000000
(.stop 191 t08269 t08125)
(.stop 191 t08270 t08125)))))))
(.right true 41250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08261 t08141)
(.stop 159 t08261 t08140))
(.stop 255 t08266 t07947))
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08262 t08141)
(.stop 255 t08263 t08141))
(.left true 693648681640625000000000000
(.stop 191 t08262 t08140)
(.left false 906250000000000000000000000
(.stop 191 t08264 t08140)
(.stop 159 t08265 t08140))))
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08267 t08141)
(.stop 159 t08268 t08141))
(.left true 693648681640625000000000000
(.stop 159 t08267 t08140)
(.stop 191 t08268 t08140)))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08281 t07946)
(.stop 255 t08282 t07946))
(.left true 587408447265625000000000000
(.stop 127 t08283 t07946)
(.stop 191 t08284 t07946)))
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.right true 51562500000000000000000000
(.stop 255 t08262 t08280)
(.stop 319 t08262 t08279))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08264 t08280)
(.right false 463750000000000000000000000
(.stop 255 t08264 t08148)
(.stop 255 t08264 t08146)))
(.right true 51562500000000000000000000
(.stop 255 t08265 t08280)
(.stop 319 t08265 t08279))))
(.left true 693648681640625000000000000
(.right true 51562500000000000000000000
(.stop 191 t08267 t08280)
(.stop 255 t08267 t08279))
(.right true 51562500000000000000000000
(.stop 319 t08268 t08280)
(.left false 968750000000000000000000000
(.stop 255 t08269 t08279)
(.stop 255 t08270 t08279)))))))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 127 t08285 t08103)
(.stop 127 t08286 t08103))
(.left false 781250000000000000000000000
(.stop 127 t08287 t08103)
(.stop 127 t08288 t08103)))
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 255 t08285 t08104)
(.right false 99375000000000000000000000
(.stop 127 t08286 t08243)
(.stop 159 t08286 t08244)))
(.left false 781250000000000000000000000
(.stop 159 t08287 t08104)
(.right false 99375000000000000000000000
(.stop 127 t08288 t08243)
(.stop 159 t08288 t08244)))))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 159 t08289 t07934)
(.right false 66250000000000000000000000
(.stop 127 t08290 t08103)
(.stop 127 t08290 t08104)))
(.stop 127 t08291 t07934)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 127 t08292 t08103)
(.stop 127 t08293 t08103))
(.left false 843750000000000000000000000
(.stop 127 t08294 t08103)
(.stop 127 t08295 t08103)))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t08292 t08243)
(.stop 191 t08292 t08244))
(.right true 41250000000000000000000000
(.stop 159 t08293 t08249)
(.stop 191 t08293 t08248)))
(.left false 843750000000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t08294 t08243)
(.stop 159 t08294 t08244))
(.right false 99375000000000000000000000
(.stop 159 t08295 t08243)
(.stop 159 t08295 t08244)))))
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t08296 t08103)
(.stop 127 t08296 t08104))
(.right false 66250000000000000000000000
(.stop 127 t08297 t08103)
(.stop 159 t08297 t08104)))
(.left false 843750000000000000000000000
(.stop 127 t08298 t07934)
(.stop 127 t08299 t07934)))))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08285 t08117)
(.right false 165625000000000000000000000
(.stop 159 t08285 t08300)
(.stop 159 t08285 t08301)))
(.right true 41250000000000000000000000
(.stop 255 t08286 t08117)
(.right false 165625000000000000000000000
(.stop 159 t08286 t08300)
(.stop 191 t08286 t08301))))
(.left false 781250000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08287 t08117)
(.stop 191 t08287 t08116))
(.right true 41250000000000000000000000
(.stop 191 t08288 t08117)
(.right false 165625000000000000000000000
(.stop 159 t08288 t08300)
(.stop 159 t08288 t08301)))))
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08285 t08307)
(.stop 159 t08285 t08306))
(.right true 24062500000000000000000000
(.stop 159 t08286 t08307)
(.stop 191 t08286 t08306)))
(.left false 781250000000000000000000000
(.left true 779667053222656250000000000
(.stop 191 t08302 t08114)
(.stop 191 t08303 t08114))
(.left true 779667053222656250000000000
(.stop 255 t08304 t08114)
(.stop 255 t08305 t08114))))
(.right true 41250000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t08287 t08115)
(.right true 24062500000000000000000000
(.stop 127 t08288 t08307)
(.stop 159 t08288 t08306)))
(.left false 781250000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t08308 t08114)
(.stop 159 t08309 t08114))
(.left true 840030822753906250000000000
(.stop 191 t08310 t08114)
(.stop 191 t08311 t08114))))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 159 t08289 t08068)
(.stop 319 t08290 t08068))
(.stop 127 t08291 t08068))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t08289 t08115)
(.stop 159 t08289 t08114))
(.right true 41250000000000000000000000
(.stop 159 t08290 t08115)
(.stop 159 t08290 t08114)))
(.stop 255 t08291 t08069))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08292 t08313)
(.stop 159 t08292 t08312))
(.right true 24062500000000000000000000
(.stop 159 t08293 t08313)
(.stop 159 t08293 t08312)))
(.left false 843750000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08292 t08300)
(.stop 191 t08292 t08301))
(.right false 165625000000000000000000000
(.stop 159 t08293 t08300)
(.stop 191 t08293 t08301))))
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 255 t08294 t08117)
(.right false 165625000000000000000000000
(.stop 159 t08294 t08300)
(.stop 191 t08294 t08301)))
(.right true 41250000000000000000000000
(.stop 255 t08295 t08117)
(.right false 165625000000000000000000000
(.stop 159 t08295 t08300)
(.stop 191 t08295 t08301)))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08292 t08307)
(.stop 191 t08292 t08306))
(.right true 24062500000000000000000000
(.stop 159 t08293 t08307)
(.stop 191 t08293 t08306)))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08294 t08307)
(.stop 191 t08294 t08306))
(.right true 24062500000000000000000000
(.stop 159 t08295 t08307)
(.stop 159 t08295 t08306))))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08314 t08114)
(.stop 255 t08315 t08114))
(.left true 779667053222656250000000000
(.stop 255 t08316 t08114)
(.stop 255 t08317 t08114)))
(.left false 843750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t08318 t08114)
(.stop 191 t08319 t08114))
(.left true 840030822753906250000000000
(.stop 191 t08320 t08114)
(.stop 191 t08321 t08114))))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08296 t08117)
(.stop 159 t08296 t08116))
(.right true 41250000000000000000000000
(.stop 159 t08297 t08117)
(.stop 159 t08297 t08116)))
(.left false 843750000000000000000000000
(.stop 127 t08298 t08068)
(.stop 127 t08299 t08068)))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t08296 t08115)
(.stop 159 t08297 t08115))
(.left false 843750000000000000000000000
(.stop 191 t08296 t08114)
(.stop 191 t08297 t08114)))
(.left false 843750000000000000000000000
(.stop 127 t08298 t08069)
(.stop 127 t08299 t08069)))))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08285 t08127)
(.right false 331250000000000000000000000
(.stop 191 t08285 t08134)
(.stop 191 t08285 t08135)))
(.right true 24062500000000000000000000
(.stop 159 t08286 t08127)
(.right false 331250000000000000000000000
(.stop 191 t08286 t08134)
(.stop 255 t08286 t08135))))
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08287 t08127)
(.right false 331250000000000000000000000
(.stop 159 t08287 t08134)
(.stop 191 t08287 t08135)))
(.right true 24062500000000000000000000
(.stop 159 t08288 t08127)
(.right false 331250000000000000000000000
(.stop 191 t08288 t08134)
(.stop 191 t08288 t08135)))))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.left false 781250000000000000000000000
(.left true 779667053222656250000000000
(.stop 319 t08302 t08124)
(.stop 255 t08303 t08124))
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 255 t08304 t08276)
(.stop 255 t08304 t08275))
(.right true 51562500000000000000000000
(.stop 255 t08305 t08276)
(.stop 255 t08305 t08275))))
(.left false 781250000000000000000000000
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 255 t08302 t08201)
(.stop 319 t08302 t08200))
(.right true 51562500000000000000000000
(.stop 255 t08303 t08201)
(.stop 255 t08303 t08200)))
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 255 t08304 t08201)
(.stop 319 t08304 t08200))
(.right true 51562500000000000000000000
(.stop 255 t08305 t08201)
(.stop 319 t08305 t08200)))))
(.left false 781250000000000000000000000
(.right false 331250000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t08308 t08124)
(.stop 191 t08309 t08124))
(.left true 840030822753906250000000000
(.left false 765625000000000000000000000
(.stop 255 t08322 t08125)
(.stop 255 t08323 t08125))
(.stop 255 t08309 t08125)))
(.right false 331250000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t08310 t08124)
(.stop 191 t08311 t08124))
(.left true 840030822753906250000000000
(.right true 51562500000000000000000000
(.stop 255 t08310 t08201)
(.stop 319 t08310 t08200))
(.stop 255 t08311 t08125))))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t08292 t08127)
(.stop 191 t08293 t08127))
(.left false 843750000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t08292 t08134)
(.stop 255 t08292 t08135))
(.right false 331250000000000000000000000
(.stop 191 t08293 t08134)
(.stop 191 t08293 t08135))))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08294 t08127)
(.right false 331250000000000000000000000
(.stop 191 t08294 t08134)
(.stop 191 t08294 t08135)))
(.right true 24062500000000000000000000
(.stop 159 t08295 t08127)
(.right false 331250000000000000000000000
(.stop 191 t08295 t08134)
(.stop 191 t08295 t08135)))))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.left true 779667053222656250000000000
(.stop 319 t08314 t08124)
(.right true 51562500000000000000000000
(.stop 255 t08315 t08276)
(.stop 255 t08315 t08275)))
(.left true 779667053222656250000000000
(.stop 255 t08316 t08124)
(.stop 319 t08317 t08124)))
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08314 t08201)
(.stop 255 t08315 t08201))
(.left true 779667053222656250000000000
(.stop 255 t08314 t08200)
(.stop 319 t08315 t08200)))
(.right true 51562500000000000000000000
(.stop 319 t08293 t08201)
(.left true 779667053222656250000000000
(.stop 255 t08316 t08200)
(.stop 255 t08317 t08200)))))
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t08318 t08124)
(.stop 255 t08319 t08124))
(.left true 840030822753906250000000000
(.stop 255 t08320 t08124)
(.stop 255 t08321 t08124)))
(.left false 843750000000000000000000000
(.left true 840030822753906250000000000
(.right true 51562500000000000000000000
(.stop 255 t08318 t08201)
(.stop 255 t08318 t08200))
(.stop 319 t08319 t08125))
(.left true 840030822753906250000000000
(.stop 319 t08320 t08125)
(.stop 255 t08321 t08125)))))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08285 t08141)
(.right false 463750000000000000000000000
(.stop 255 t08285 t08150)
(.stop 255 t08285 t08151)))
(.right true 24062500000000000000000000
(.stop 159 t08286 t08141)
(.right false 463750000000000000000000000
(.stop 255 t08286 t08150)
(.stop 319 t08286 t08151))))
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08287 t08141)
(.left true 840030822753906250000000000
(.stop 255 t08308 t08140)
(.stop 191 t08309 t08140)))
(.right true 24062500000000000000000000
(.stop 159 t08288 t08141)
(.left true 840030822753906250000000000
(.stop 255 t08310 t08140)
(.stop 191 t08311 t08140)))))
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 255 t08302 t08149)
(.stop 359 t08302 t08148))
(.right true 51562500000000000000000000
(.stop 255 t08303 t08149)
(.stop 359 t08303 t08148)))
(.left true 779667053222656250000000000
(.right true 51562500000000000000000000
(.stop 319 t08302 t08147)
(.left false 765625000000000000000000000
(.stop 319 t08324 t08146)
(.stop 319 t08325 t08146)))
(.right true 51562500000000000000000000
(.stop 319 t08303 t08147)
(.left false 765625000000000000000000000
(.stop 319 t08326 t08146)
(.stop 319 t08327 t08146)))))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08304 t08149)
(.stop 255 t08305 t08149))
(.left true 779667053222656250000000000
(.stop 319 t08304 t08148)
(.stop 359 t08305 t08148)))
(.right true 51562500000000000000000000
(.left true 779667053222656250000000000
(.stop 319 t08304 t08147)
(.stop 319 t08305 t08147))
(.left true 779667053222656250000000000
(.left false 796875000000000000000000000
(.stop 319 t08328 t08146)
(.stop 319 t08329 t08146))
(.left false 796875000000000000000000000
(.stop 319 t08330 t08146)
(.stop 319 t08331 t08146))))))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.right true 51562500000000000000000000
(.stop 255 t08308 t08149)
(.stop 319 t08308 t08148))
(.stop 255 t08309 t08097))
(.left true 840030822753906250000000000
(.right true 51562500000000000000000000
(.stop 319 t08308 t08147)
(.left false 765625000000000000000000000
(.stop 255 t08322 t08146)
(.stop 255 t08323 t08146)))
(.right true 51562500000000000000000000
(.stop 255 t08309 t08147)
(.stop 255 t08309 t08146))))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.right true 51562500000000000000000000
(.stop 255 t08310 t08149)
(.stop 319 t08310 t08148))
(.right true 51562500000000000000000000
(.stop 255 t08311 t08149)
(.stop 255 t08311 t08148)))
(.left true 840030822753906250000000000
(.right true 51562500000000000000000000
(.stop 319 t08310 t08147)
(.left false 796875000000000000000000000
(.stop 255 t08332 t08146)
(.stop 255 t08333 t08146)))
(.right true 51562500000000000000000000
(.stop 255 t08311 t08147)
(.stop 319 t08311 t08146)))))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t08292 t08141)
(.stop 159 t08293 t08141))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08292 t08150)
(.stop 255 t08292 t08151))
(.right false 463750000000000000000000000
(.stop 191 t08293 t08150)
(.stop 255 t08293 t08151))))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08294 t08141)
(.left true 840030822753906250000000000
(.stop 255 t08318 t08140)
(.stop 191 t08319 t08140)))
(.right true 24062500000000000000000000
(.stop 159 t08295 t08141)
(.right false 463750000000000000000000000
(.stop 191 t08295 t08150)
(.stop 191 t08295 t08151)))))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08314 t08149)
(.stop 255 t08315 t08149))
(.left true 779667053222656250000000000
(.stop 319 t08314 t08148)
(.stop 319 t08315 t08148)))
(.right true 51562500000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08314 t08147)
(.stop 319 t08315 t08147))
(.left true 779667053222656250000000000
(.stop 319 t08314 t08146)
(.stop 359 t08315 t08146))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t08293 t08149)
(.stop 359 t08293 t08147))
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08316 t08148)
(.stop 319 t08317 t08148))
(.left true 779667053222656250000000000
(.stop 255 t08316 t08146)
(.stop 319 t08317 t08146)))))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.right true 51562500000000000000000000
(.stop 255 t08318 t08149)
(.stop 319 t08318 t08148))
(.right true 51562500000000000000000000
(.stop 255 t08319 t08149)
(.stop 255 t08319 t08148)))
(.right true 51562500000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t08318 t08147)
(.stop 255 t08319 t08147))
(.left true 840030822753906250000000000
(.stop 319 t08318 t08146)
(.stop 319 t08319 t08146))))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t08295 t08149)
(.left true 840030822753906250000000000
(.stop 255 t08320 t08148)
(.stop 255 t08321 t08148)))
(.right true 51562500000000000000000000
(.stop 319 t08295 t08147)
(.left true 840030822753906250000000000
(.stop 319 t08320 t08146)
(.stop 255 t08321 t08146)))))))))
(.left false 812500000000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08289 t08127)
(.stop 159 t08289 t08126))
(.right true 24062500000000000000000000
(.stop 127 t08290 t08127)
(.stop 191 t08290 t08126)))
(.stop 255 t08291 t08011))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t08289 t08124)
(.stop 191 t08289 t08125))
(.right false 331250000000000000000000000
(.stop 191 t08290 t08124)
(.stop 255 t08290 t08125)))
(.left false 781250000000000000000000000
(.stop 127 t08334 t08010)
(.stop 159 t08335 t08010))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08289 t08141)
(.stop 159 t08289 t08140))
(.right true 24062500000000000000000000
(.stop 127 t08290 t08141)
(.stop 191 t08290 t08140)))
(.stop 255 t08291 t07947))
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08289 t08097)
(.stop 359 t08289 t08098))
(.right false 463750000000000000000000000
(.stop 319 t08290 t08097)
(.left true 902809143066406250000000000
(.stop 255 t08336 t08098)
(.stop 159 t08337 t08098))))
(.left false 781250000000000000000000000
(.stop 127 t08334 t07946)
(.stop 159 t08335 t07946)))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08296 t08127)
(.stop 255 t08296 t08126))
(.right true 24062500000000000000000000
(.stop 159 t08297 t08127)
(.stop 255 t08297 t08126)))
(.left false 843750000000000000000000000
(.stop 127 t08298 t08011)
(.stop 159 t08299 t08011)))
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 331250000000000000000000000
(.stop 255 t08296 t08124)
(.stop 255 t08296 t08125))
(.right false 331250000000000000000000000
(.stop 255 t08297 t08124)
(.stop 319 t08297 t08125)))
(.left false 843750000000000000000000000
(.stop 159 t08298 t08010)
(.stop 191 t08299 t08010))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08296 t08141)
(.stop 191 t08296 t08140))
(.right true 24062500000000000000000000
(.stop 159 t08297 t08141)
(.stop 191 t08297 t08140)))
(.left false 843750000000000000000000000
(.stop 127 t08298 t07947)
(.stop 159 t08299 t07947)))
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t08338 t08097)
(.stop 159 t08339 t08097))
(.left true 902809143066406250000000000
(.stop 255 t08338 t08098)
(.stop 159 t08339 t08098)))
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t08340 t08097)
(.stop 159 t08341 t08097))
(.left true 902809143066406250000000000
(.stop 255 t08340 t08098)
(.stop 191 t08341 t08098))))
(.left false 843750000000000000000000000
(.stop 159 t08298 t07946)
(.stop 159 t08299 t07946))))))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t08342 t07934)
(.left true 1070318603515625000000000000
(.stop 95 t08343 t07935)
(.stop 63 t08344 t07935)))
(.stop 63 t08345 t07932))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 127 t08346 t07934)
(.right false 198750000000000000000000000
(.stop 127 t08346 t08068)
(.left true 1070318603515625000000000000
(.stop 127 t08347 t08069)
(.stop 95 t08348 t08069))))
(.stop 63 t08349 t07932)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t08343 t07940)
(.stop 63 t08344 t07940))
(.left true 1070318603515625000000000000
(.stop 127 t08343 t07942)
(.stop 95 t08344 t07942)))
(.stop 63 t08345 t07937))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.stop 127 t08347 t08011)
(.stop 127 t08347 t08010))
(.stop 95 t08348 t07940))
(.left true 1070318603515625000000000000
(.right true 41250000000000000000000000
(.stop 127 t08347 t07947)
(.stop 127 t08347 t07946))
(.stop 95 t08348 t07942)))
(.stop 95 t08349 t07937)))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 127 t08350 t08103)
(.stop 127 t08351 t08103))
(.left false 906250000000000000000000000
(.stop 127 t08352 t08103)
(.stop 127 t08353 t08103)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08350 t08249)
(.stop 191 t08350 t08248))
(.right true 41250000000000000000000000
(.stop 159 t08351 t08249)
(.stop 159 t08351 t08248)))
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08352 t08249)
(.stop 159 t08352 t08248))
(.stop 191 t08353 t08104))))
(.left true 935103759765625000000000000
(.right false 66250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t08354 t08103)
(.stop 127 t08355 t08103))
(.left false 906250000000000000000000000
(.stop 159 t08354 t08104)
(.stop 159 t08355 t08104)))
(.left false 906250000000000000000000000
(.stop 127 t08356 t07934)
(.stop 127 t08357 t07934))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08358 t08103)
(.stop 127 t08359 t08103))
(.stop 159 t08360 t08103))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08358 t08104)
(.stop 159 t08361 t08104))
(.left false 968750000000000000000000000
(.stop 159 t08359 t08104)
(.stop 159 t08362 t08104))))
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t08363 t08103)
(.stop 95 t08364 t08103))
(.stop 159 t08365 t08103))
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 159 t08363 t08104)
(.stop 127 t08364 t08104))
(.left true 935103759765625000000000000
(.stop 127 t08366 t08104)
(.stop 127 t08367 t08104))))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t08350 t08117)
(.stop 191 t08351 t08117))
(.left false 906250000000000000000000000
(.stop 191 t08352 t08117)
(.stop 159 t08353 t08117)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08350 t08300)
(.stop 191 t08350 t08301))
(.stop 255 t08351 t08116))
(.left false 906250000000000000000000000
(.stop 255 t08352 t08116)
(.stop 191 t08353 t08116))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08350 t08307)
(.stop 159 t08350 t08306))
(.stop 255 t08351 t08115))
(.left false 906250000000000000000000000
(.stop 255 t08352 t08115)
(.stop 191 t08353 t08115)))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t08350 t08368)
(.stop 255 t08350 t08369))
(.stop 255 t08351 t08114))
(.left false 906250000000000000000000000
(.stop 255 t08352 t08114)
(.stop 191 t08353 t08114)))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t08354 t08117)
(.stop 159 t08354 t08116))
(.right true 41250000000000000000000000
(.stop 159 t08355 t08117)
(.stop 159 t08355 t08116)))
(.left false 906250000000000000000000000
(.stop 127 t08356 t08068)
(.stop 127 t08357 t08068)))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t08354 t08115)
(.stop 159 t08355 t08115))
(.left false 906250000000000000000000000
(.stop 191 t08354 t08114)
(.stop 191 t08355 t08114)))
(.left false 906250000000000000000000000
(.stop 159 t08356 t08069)
(.stop 159 t08357 t08069)))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t08358 t08117)
(.stop 159 t08361 t08117))
(.left false 968750000000000000000000000
(.stop 159 t08359 t08117)
(.stop 159 t08362 t08117)))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08358 t08116)
(.stop 159 t08361 t08116))
(.left false 968750000000000000000000000
(.stop 159 t08359 t08116)
(.stop 159 t08362 t08116))))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08358 t08115)
(.stop 159 t08361 t08115))
(.left false 968750000000000000000000000
(.stop 159 t08359 t08115)
(.stop 159 t08362 t08115)))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08358 t08114)
(.stop 191 t08361 t08114))
(.left false 968750000000000000000000000
(.stop 191 t08359 t08114)
(.stop 191 t08362 t08114)))))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.stop 159 t08363 t08117)
(.stop 159 t08363 t08116))
(.stop 127 t08364 t08068))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.stop 127 t08366 t08117)
(.stop 159 t08366 t08116))
(.stop 127 t08367 t08068)))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 159 t08363 t08115)
(.stop 127 t08364 t08115))
(.left true 935103759765625000000000000
(.stop 159 t08366 t08115)
(.stop 127 t08367 t08115)))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08363 t08114)
(.stop 159 t08366 t08114))
(.left false 968750000000000000000000000
(.stop 127 t08364 t08114)
(.stop 127 t08367 t08114))))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t08370 t07934)
(.stop 127 t08371 t07934))
(.right false 198750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t08370 t08068)
(.stop 127 t08371 t08068))
(.left true 1070318603515625000000000000
(.stop 127 t08372 t08069)
(.stop 95 t08373 t08069))))
(.stop 95 t08374 t07932))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t08375 t07934)
(.stop 127 t08376 t07934))
(.right false 198750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t08375 t08068)
(.stop 127 t08376 t08068))
(.left false 968750000000000000000000000
(.stop 127 t08375 t08069)
(.stop 159 t08376 t08069))))
(.right false 132500000000000000000000000
(.stop 95 t08377 t07934)
(.stop 95 t08377 t07935)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t08350 t08127)
(.stop 159 t08351 t08127))
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t08350 t08134)
(.stop 191 t08350 t08135))
(.right false 331250000000000000000000000
(.stop 159 t08351 t08134)
(.stop 159 t08351 t08135))))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08352 t08127)
(.right false 331250000000000000000000000
(.stop 159 t08352 t08134)
(.stop 159 t08352 t08135)))
(.right true 24062500000000000000000000
(.stop 159 t08353 t08127)
(.stop 255 t08353 t08126))))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08350 t08276)
(.stop 319 t08350 t08275))
(.stop 319 t08351 t08124))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08350 t08201)
(.stop 319 t08350 t08200))
(.right true 51562500000000000000000000
(.stop 255 t08351 t08201)
(.stop 255 t08351 t08200))))
(.right false 331250000000000000000000000
(.left false 906250000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t08378 t08124)
(.stop 191 t08379 t08124))
(.stop 255 t08353 t08124))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08352 t08201)
(.stop 255 t08352 t08200))
(.stop 319 t08353 t08125)))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08354 t08127)
(.stop 255 t08354 t08126))
(.right true 24062500000000000000000000
(.stop 159 t08355 t08127)
(.stop 191 t08355 t08126)))
(.left false 906250000000000000000000000
(.stop 159 t08356 t08011)
(.stop 159 t08357 t08011)))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 331250000000000000000000000
(.stop 255 t08354 t08124)
(.stop 255 t08354 t08125))
(.right false 331250000000000000000000000
(.stop 191 t08355 t08124)
(.stop 255 t08355 t08125)))
(.left false 906250000000000000000000000
(.stop 191 t08356 t08010)
(.stop 255 t08357 t08010)))))
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t08358 t08127)
(.stop 159 t08361 t08127))
(.left false 968750000000000000000000000
(.stop 159 t08359 t08127)
(.stop 159 t08362 t08127)))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t08358 t08126)
(.stop 191 t08361 t08126))
(.left false 968750000000000000000000000
(.stop 191 t08359 t08126)
(.stop 191 t08362 t08126))))
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t08358 t08124)
(.stop 191 t08361 t08124))
(.left false 968750000000000000000000000
(.stop 255 t08359 t08124)
(.stop 191 t08362 t08124)))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t08358 t08125)
(.stop 255 t08361 t08125))
(.left false 968750000000000000000000000
(.stop 255 t08359 t08125)
(.stop 255 t08362 t08125)))))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.right true 24062500000000000000000000
(.stop 159 t08363 t08127)
(.stop 191 t08363 t08126))
(.stop 159 t08364 t08011))
(.left true 935103759765625000000000000
(.right true 24062500000000000000000000
(.stop 127 t08366 t08127)
(.stop 159 t08366 t08126))
(.stop 159 t08367 t08011)))
(.left true 935103759765625000000000000
(.right false 331250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t08363 t08124)
(.stop 191 t08366 t08124))
(.left false 968750000000000000000000000
(.stop 191 t08363 t08125)
(.stop 191 t08366 t08125)))
(.left false 968750000000000000000000000
(.stop 255 t08364 t08010)
(.stop 255 t08367 t08010))))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t08350 t08141)
(.stop 159 t08351 t08141))
(.left false 906250000000000000000000000
(.stop 255 t08350 t08140)
(.stop 191 t08351 t08140)))
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08352 t08141)
(.stop 255 t08352 t08140))
(.right true 24062500000000000000000000
(.stop 159 t08353 t08141)
(.stop 191 t08353 t08140))))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08350 t08149)
(.stop 255 t08350 t08147))
(.right false 463750000000000000000000000
(.stop 319 t08350 t08148)
(.stop 319 t08350 t08146)))
(.right true 51562500000000000000000000
(.stop 359 t08351 t08280)
(.right false 463750000000000000000000000
(.stop 255 t08351 t08148)
(.stop 255 t08351 t08146))))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08352 t08149)
(.stop 319 t08352 t08148))
(.right true 51562500000000000000000000
(.stop 255 t08352 t08147)
(.stop 319 t08352 t08146)))
(.right true 51562500000000000000000000
(.stop 319 t08353 t08280)
(.right false 463750000000000000000000000
(.stop 255 t08353 t08148)
(.stop 255 t08353 t08146))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 159 t08358 t08141)
(.stop 159 t08361 t08141))
(.left false 968750000000000000000000000
(.stop 159 t08359 t08141)
(.stop 127 t08362 t08141)))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08358 t08140)
(.stop 159 t08361 t08140))
(.left false 968750000000000000000000000
(.stop 191 t08359 t08140)
(.stop 159 t08362 t08140))))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08358 t08280)
(.stop 319 t08358 t08279))
(.right true 51562500000000000000000000
(.stop 255 t08361 t08280)
(.stop 255 t08361 t08279)))
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08359 t08280)
(.stop 319 t08359 t08279))
(.right true 51562500000000000000000000
(.stop 255 t08362 t08280)
(.stop 255 t08362 t08279))))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t08354 t08141)
(.stop 191 t08354 t08140))
(.right true 24062500000000000000000000
(.stop 159 t08355 t08141)
(.stop 191 t08355 t08140)))
(.left false 906250000000000000000000000
(.stop 159 t08356 t07947)
(.stop 159 t08357 t07947)))
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 902809143066406250000000000
(.stop 255 t08380 t08097)
(.stop 159 t08381 t08097))
(.right true 51562500000000000000000000
(.stop 255 t08354 t08147)
(.stop 255 t08354 t08146)))
(.right false 463750000000000000000000000
(.stop 255 t08355 t08097)
(.stop 255 t08355 t08098)))
(.left false 906250000000000000000000000
(.stop 191 t08356 t07946)
(.stop 191 t08357 t07946))))
(.right true 41250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t08363 t08141)
(.stop 159 t08363 t08140))
(.right true 24062500000000000000000000
(.stop 127 t08366 t08141)
(.stop 159 t08366 t08140)))
(.left false 968750000000000000000000000
(.stop 159 t08364 t07947)
(.stop 159 t08367 t07947)))
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t08363 t08280)
(.stop 255 t08363 t08279))
(.right true 51562500000000000000000000
(.stop 191 t08366 t08280)
(.stop 255 t08366 t08279)))
(.left false 968750000000000000000000000
(.stop 191 t08364 t07946)
(.stop 191 t08367 t07946)))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t08370 t08011)
(.stop 127 t08371 t08011))
(.left true 1070318603515625000000000000
(.stop 159 t08372 t08010)
(.stop 95 t08373 t08010)))
(.right true 41250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t08372 t07947)
(.stop 95 t08373 t07947))
(.left true 1070318603515625000000000000
(.stop 159 t08372 t07946)
(.stop 95 t08373 t07946))))
(.right false 397500000000000000000000000
(.stop 95 t08374 t07940)
(.stop 95 t08374 t07942)))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t08375 t08011)
(.stop 159 t08376 t08011))
(.left true 1070318603515625000000000000
(.stop 255 t08382 t08010)
(.stop 127 t08383 t08010)))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t08375 t07947)
(.stop 159 t08376 t07947))
(.left true 1070318603515625000000000000
(.stop 191 t08382 t07946)
(.stop 127 t08383 t07946))))
(.right false 397500000000000000000000000
(.stop 95 t08377 t07940)
(.stop 95 t08377 t07942))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t08384 t08002)
(.stop 31 t08385 t08002))
(.left true 1619628906250000000000000000
(.left false 687500000000000000000000000
(.stop 47 t08386 t08002)
(.stop 47 t08387 t08002))
(.stop 31 t08388 t08002)))
(.left false 625000000000000000000000000
(.stop 23 t08389 t08002)
(.stop 31 t08390 t08002)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t08391 t08002)
(.stop 23 t08392 t08002))
(.left false 625000000000000000000000000
(.stop 15 t08393 t08002)
(.stop 15 t08394 t08002))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.left false 812500000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08395 t07932)
(.stop 47 t08395 t07937))
(.right false 265000000000000000000000000
(.stop 47 t08396 t07932)
(.stop 63 t08396 t07937)))
(.stop 47 t08397 t08002))
(.left true 1619628906250000000000000000
(.left false 937500000000000000000000000
(.right false 265000000000000000000000000
(.stop 63 t08398 t07932)
(.stop 95 t08398 t07937))
(.right false 265000000000000000000000000
(.stop 95 t08399 t07932)
(.left true 1450610351562500000000000000
(.stop 63 t08400 t07937)
(.stop 47 t08401 t07937))))
(.left false 937500000000000000000000000
(.stop 31 t08402 t08002)
(.stop 31 t08403 t08002))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 23 t08404 t08002)
(.stop 23 t08405 t08002))
(.left true 2392285156250000000000000000
(.stop 31 t08406 t08002)
(.stop 23 t08407 t08002))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t08408 t08002)
(.stop 15 t08409 t08002))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t08410 t08002)
(.stop 15 t08411 t08002))
(.left true 4401191406250000000000000000
(.stop 15 t08412 t08002)
(.stop 11 t08413 t08002))))))))

theorem tree01_ok : Route.test 92 359 61818978372022 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t07981 t07948)
(.stop 95 t07981 t07949))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t07981 t07956)
(.stop 95 t07981 t07957))
(.left false 62500000000000000000000000
(.stop 127 t08414 t07951)
(.stop 127 t08415 t07951))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t07982 t08416)
(.stop 63 t07983 t08416))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 95 t07982 t07950)
(.stop 95 t07982 t07951))
(.left false 62500000000000000000000000
(.stop 95 t08417 t08418)
(.stop 95 t08419 t08418)))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t07984 t07948)
(.right true 76250000000000000000000000
(.stop 95 t07984 t07954)
(.stop 95 t07984 t07955)))
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07987 t07956)
(.stop 95 t07987 t07957))
(.right true 76250000000000000000000000
(.stop 95 t07988 t07956)
(.stop 95 t07988 t07957)))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07987 t07952)
(.stop 95 t07987 t07953))
(.right true 76250000000000000000000000
(.stop 95 t07988 t07952)
(.stop 127 t07988 t07953)))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t07989 t08416)
(.stop 127 t07990 t08416))
(.left false 187500000000000000000000000
(.stop 95 t07991 t08416)
(.stop 95 t07992 t08416)))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t07989 t07950)
(.stop 127 t07990 t07950))
(.left false 187500000000000000000000000
(.stop 95 t07989 t07951)
(.right true 76250000000000000000000000
(.stop 95 t07990 t07952)
(.stop 95 t07990 t07953))))
(.left false 187500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t07991 t07950)
(.stop 95 t07991 t07951))
(.right false 198750000000000000000000000
(.stop 95 t07992 t07950)
(.stop 127 t07992 t07951)))))))
(.left false 125000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t08414 t08420)
(.stop 159 t08415 t08420))
(.left false 62500000000000000000000000
(.stop 127 t08414 t07962)
(.stop 159 t08415 t07962)))
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.stop 127 t08421 t07958)
(.right false 331250000000000000000000000
(.stop 95 t08422 t08420)
(.stop 95 t08422 t07962)))
(.left false 62500000000000000000000000
(.stop 95 t08417 t07958)
(.left true 291625976562500000000000000
(.stop 95 t08423 t07958)
(.stop 95 t08424 t07958)))))
(.left true 132265625000000000000000000
(.left false 62500000000000000000000000
(.stop 159 t08414 t07968)
(.left true 74316406250000000000000000
(.stop 127 t08425 t07968)
(.stop 127 t08426 t07968)))
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t08421 t07968)
(.stop 127 t08422 t07968))
(.left false 62500000000000000000000000
(.stop 95 t08417 t07968)
(.left true 291625976562500000000000000
(.stop 95 t08423 t07968)
(.stop 95 t08424 t07968))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07987 t07959)
(.stop 127 t07987 t07960))
(.left true 74316406250000000000000000
(.stop 95 t08427 t07962)
(.stop 127 t08428 t07962)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t07988 t07959)
(.stop 127 t07988 t07960))
(.right true 76250000000000000000000000
(.stop 95 t07988 t07964)
(.stop 127 t07988 t07965))))
(.left false 187500000000000000000000000
(.left true 74316406250000000000000000
(.stop 127 t08427 t07968)
(.right true 76250000000000000000000000
(.stop 95 t08428 t07969)
(.stop 127 t08428 t07970)))
(.left true 74316406250000000000000000
(.stop 127 t08429 t07968)
(.right true 76250000000000000000000000
(.stop 95 t08430 t07969)
(.stop 127 t08430 t07970)))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t07989 t08420)
(.stop 127 t07989 t07962))
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.stop 95 t08431 t08420)
(.stop 95 t08432 t08420))
(.left true 175727539062500000000000000
(.stop 95 t08431 t07962)
(.stop 95 t08432 t07962))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t08433 t07958)
(.stop 95 t08434 t07958))
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t08435 t08420)
(.stop 95 t08435 t07962))
(.stop 159 t08436 t07958))))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.left true 175727539062500000000000000
(.stop 95 t08437 t07968)
(.stop 95 t08438 t07968))
(.left true 175727539062500000000000000
(.stop 127 t08431 t07968)
(.stop 127 t08432 t07968)))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t08433 t07968)
(.stop 95 t08434 t07968))
(.left true 291625976562500000000000000
(.stop 127 t08435 t07968)
(.stop 127 t08436 t07968))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t07993 t08416)
(.stop 63 t07993 t08418))
(.stop 63 t07994 t08439))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t07995 t08416)
(.left false 187500000000000000000000000
(.stop 63 t07996 t08418)
(.stop 95 t07997 t08418)))
(.left false 187500000000000000000000000
(.stop 63 t07999 t08439)
(.stop 63 t08000 t08439))))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t08440 t07958)
(.stop 95 t08441 t07958))
(.left false 62500000000000000000000000
(.stop 95 t08440 t07968)
(.stop 95 t08441 t07968)))
(.right false 397500000000000000000000000
(.stop 63 t07994 t07958)
(.left false 62500000000000000000000000
(.stop 63 t08442 t07968)
(.stop 63 t08443 t07968))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t07996 t07958)
(.left true 446157226562500000000000000
(.stop 95 t08444 t07958)
(.stop 95 t08445 t07958)))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08446 t07968)
(.stop 95 t08447 t07968))
(.left true 446157226562500000000000000
(.stop 159 t08444 t07968)
(.stop 95 t08445 t07968))))
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t07999 t07958)
(.stop 95 t08000 t07958))
(.left false 187500000000000000000000000
(.stop 63 t07999 t07968)
(.left true 639321289062500000000000000
(.stop 63 t08448 t07968)
(.stop 63 t08449 t07968)))))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t08001 t08439)
(.stop 47 t08003 t08439))
(.left true 1001503906250000000000000000
(.stop 63 t08001 t08450)
(.stop 47 t08003 t08450)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 63 t08004 t08439)
(.stop 47 t08005 t08439))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08004 t07958)
(.stop 63 t08004 t07968))
(.stop 47 t08005 t08450))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t08006 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08006 t07954)
(.stop 95 t08006 t07955)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08006 t07956)
(.right true 102812500000000000000000000
(.stop 95 t08006 t08451)
(.stop 95 t08006 t08452)))
(.right true 76250000000000000000000000
(.stop 95 t08006 t07952)
(.left false 312500000000000000000000000
(.stop 127 t08453 t07953)
(.stop 127 t08454 t07953)))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t08012 t07948)
(.stop 95 t08013 t07948))
(.right true 76250000000000000000000000
(.stop 95 t08007 t07954)
(.stop 127 t08007 t07955)))
(.left false 312500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t08008 t07948)
(.stop 95 t08008 t07949))
(.right false 66250000000000000000000000
(.stop 95 t08009 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08009 t07954)
(.stop 95 t08009 t07955)))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08012 t07956)
(.stop 95 t08012 t07957))
(.right true 76250000000000000000000000
(.stop 95 t08013 t07956)
(.stop 95 t08013 t07957)))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08012 t07952)
(.stop 127 t08012 t07953))
(.right true 76250000000000000000000000
(.stop 95 t08013 t07952)
(.stop 127 t08013 t07953))))
(.left false 312500000000000000000000000
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t08455 t07950)
(.stop 95 t08456 t07950))
(.left true 291625976562500000000000000
(.stop 95 t08455 t07951)
(.stop 95 t08456 t07951)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08009 t07956)
(.stop 127 t08009 t07957))
(.left true 291625976562500000000000000
(.stop 127 t08457 t07951)
(.stop 127 t08458 t07951)))))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t08014 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08014 t07954)
(.stop 95 t08014 t07955)))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 159 t08015 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08015 t07954)
(.stop 127 t08015 t07955)))
(.right false 66250000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t08017 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08018 t08459)
(.stop 95 t08018 t08460)))
(.right true 76250000000000000000000000
(.stop 95 t08016 t07954)
(.left false 437500000000000000000000000
(.stop 127 t08017 t07955)
(.stop 159 t08018 t07955))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08014 t07956)
(.stop 127 t08014 t07957))
(.right true 76250000000000000000000000
(.stop 95 t08014 t07952)
(.right true 102812500000000000000000000
(.stop 95 t08014 t07973)
(.stop 95 t08014 t07974))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08015 t07956)
(.right true 102812500000000000000000000
(.stop 95 t08015 t08451)
(.stop 95 t08015 t08452)))
(.right true 76250000000000000000000000
(.stop 95 t08015 t07952)
(.right true 102812500000000000000000000
(.stop 95 t08015 t07973)
(.stop 127 t08015 t07974))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08016 t07956)
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t08461 t07957)
(.stop 95 t08462 t07957))
(.left true 291625976562500000000000000
(.stop 95 t08463 t07957)
(.stop 95 t08464 t07957))))
(.left false 437500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08017 t07952)
(.left true 291625976562500000000000000
(.stop 95 t08461 t07953)
(.stop 95 t08462 t07953)))
(.right true 76250000000000000000000000
(.stop 95 t08018 t07952)
(.left true 291625976562500000000000000
(.stop 127 t08463 t07953)
(.stop 127 t08464 t07953)))))))))
(.left false 375000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08006 t07959)
(.left false 312500000000000000000000000
(.stop 127 t08453 t07960)
(.stop 127 t08454 t07960)))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08453 t07964)
(.stop 159 t08453 t07965))
(.right true 76250000000000000000000000
(.stop 95 t08454 t07964)
(.stop 159 t08454 t07965))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08012 t07959)
(.stop 127 t08012 t07960))
(.left true 175727539062500000000000000
(.stop 127 t08465 t07962)
(.stop 127 t08466 t07962)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08013 t07959)
(.stop 127 t08013 t07960))
(.right true 76250000000000000000000000
(.stop 95 t08013 t07964)
(.stop 159 t08013 t07965))))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t08455 t08420)
(.stop 127 t08455 t07962))
(.right false 331250000000000000000000000
(.stop 95 t08456 t08420)
(.stop 127 t08456 t07962)))
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t08457 t08420)
(.stop 127 t08458 t08420))
(.left true 291625976562500000000000000
(.stop 127 t08457 t07962)
(.stop 159 t08458 t07962))))))
(.left true 132265625000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08453 t07969)
(.left true 74316406250000000000000000
(.stop 127 t08467 t07970)
(.stop 159 t08468 t07970)))
(.right true 76250000000000000000000000
(.stop 95 t08454 t07969)
(.left true 74316406250000000000000000
(.stop 127 t08469 t07970)
(.stop 159 t08470 t07970))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t08465 t07968)
(.stop 127 t08466 t07968))
(.left true 175727539062500000000000000
(.stop 159 t08471 t07968)
(.stop 159 t08472 t07968)))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t08455 t07968)
(.right true 76250000000000000000000000
(.stop 95 t08456 t07969)
(.stop 159 t08456 t07970)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08457 t07969)
(.stop 127 t08457 t07970))
(.right true 76250000000000000000000000
(.stop 95 t08458 t07969)
(.right false 463750000000000000000000000
(.stop 127 t08458 t08473)
(.stop 127 t08458 t08474))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08014 t07959)
(.right true 102812500000000000000000000
(.stop 95 t08014 t08475)
(.stop 127 t08014 t08476)))
(.right true 76250000000000000000000000
(.stop 95 t08014 t07964)
(.right true 102812500000000000000000000
(.stop 95 t08014 t08477)
(.stop 127 t08014 t08478))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08015 t07959)
(.left false 437500000000000000000000000
(.stop 159 t08479 t07960)
(.right true 102812500000000000000000000
(.stop 95 t08480 t08475)
(.stop 127 t08480 t08476))))
(.right true 76250000000000000000000000
(.stop 95 t08015 t07964)
(.left false 437500000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t08481 t07965)
(.stop 127 t08482 t07965))
(.left true 175727539062500000000000000
(.stop 127 t08483 t07965)
(.stop 127 t08484 t07965)))))
(.right false 331250000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t08461 t08420)
(.right true 76250000000000000000000000
(.stop 95 t08462 t07959)
(.stop 127 t08462 t07960)))
(.right true 76250000000000000000000000
(.stop 95 t08018 t07959)
(.left true 291625976562500000000000000
(.stop 127 t08463 t07960)
(.stop 127 t08464 t07960))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t08461 t07962)
(.right true 76250000000000000000000000
(.stop 95 t08462 t07964)
(.stop 127 t08462 t07965)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08463 t07964)
(.stop 127 t08463 t07965))
(.right true 76250000000000000000000000
(.stop 95 t08464 t07964)
(.stop 159 t08464 t07965)))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08014 t07969)
(.left true 74316406250000000000000000
(.stop 127 t08485 t07970)
(.right true 102812500000000000000000000
(.stop 95 t08486 t07979)
(.stop 127 t08486 t07980))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08015 t07969)
(.left true 175727539062500000000000000
(.left false 437500000000000000000000000
(.stop 127 t08481 t07970)
(.stop 127 t08483 t07970))
(.left false 437500000000000000000000000
(.stop 127 t08482 t07970)
(.stop 127 t08484 t07970))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08461 t07969)
(.stop 159 t08461 t07970))
(.right true 76250000000000000000000000
(.stop 95 t08462 t07969)
(.right false 463750000000000000000000000
(.stop 159 t08462 t08473)
(.stop 159 t08462 t08474))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08463 t07969)
(.stop 191 t08463 t07970))
(.right true 76250000000000000000000000
(.stop 95 t08464 t07969)
(.right false 463750000000000000000000000
(.stop 159 t08464 t08473)
(.stop 159 t08464 t08474))))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t08019 t08416)
(.stop 95 t08020 t08416))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08487 t08418)
(.stop 95 t08488 t08418))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t08023 t07950)
(.stop 95 t08023 t07951))
(.stop 159 t08024 t08418))))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t08021 t08416)
(.stop 63 t08021 t08418))
(.right false 132500000000000000000000000
(.stop 63 t08022 t08416)
(.left true 639321289062500000000000000
(.stop 95 t08025 t08418)
(.stop 63 t08026 t08418)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t08487 t08420)
(.stop 95 t08487 t07962))
(.stop 95 t08488 t07958))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t08023 t08420)
(.stop 191 t08023 t07962))
(.right false 331250000000000000000000000
(.stop 95 t08024 t08420)
(.stop 95 t08024 t07962))))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08487 t07969)
(.right false 463750000000000000000000000
(.stop 95 t08487 t08473)
(.stop 127 t08487 t08474)))
(.right false 463750000000000000000000000
(.stop 95 t08488 t08489)
(.stop 95 t08488 t08490)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08023 t07969)
(.right false 463750000000000000000000000
(.stop 127 t08023 t08473)
(.stop 255 t08023 t08474)))
(.right true 76250000000000000000000000
(.stop 95 t08024 t07969)
(.right false 463750000000000000000000000
(.stop 95 t08024 t08473)
(.stop 127 t08024 t08474))))))
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t08491 t07958)
(.stop 63 t08492 t07958))
(.left true 639321289062500000000000000
(.stop 127 t08025 t07958)
(.stop 63 t08026 t07958)))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t08491 t07968)
(.stop 63 t08492 t07968))
(.left true 639321289062500000000000000
(.right false 463750000000000000000000000
(.stop 95 t08025 t08489)
(.stop 127 t08025 t08490))
(.stop 95 t08026 t07968))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08029 t08416)
(.stop 95 t08030 t08416))
(.right false 66250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08031 t07948)
(.stop 95 t08032 t07948))
(.left true 446157226562500000000000000
(.stop 127 t08031 t07949)
(.stop 95 t08032 t07949))))
(.right false 198750000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08029 t07950)
(.stop 95 t08030 t07950))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08031 t07956)
(.stop 127 t08031 t07957))
(.stop 127 t08032 t07950)))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08029 t07952)
(.stop 95 t08029 t07953))
(.stop 95 t08030 t07951))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08031 t07952)
(.stop 127 t08031 t07953))
(.right true 76250000000000000000000000
(.stop 95 t08032 t07952)
(.stop 127 t08032 t07953))))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t08033 t08416)
(.stop 63 t08034 t08416))
(.left true 639321289062500000000000000
(.stop 127 t08035 t08416)
(.stop 95 t08036 t08416)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t08033 t07950)
(.stop 95 t08033 t07951))
(.stop 95 t08034 t08418))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t08035 t07950)
(.stop 127 t08035 t07951))
(.right false 198750000000000000000000000
(.stop 95 t08036 t07950)
(.stop 95 t08036 t07951))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08029 t07959)
(.stop 127 t08029 t07960))
(.right true 76250000000000000000000000
(.stop 95 t08029 t07964)
(.stop 159 t08029 t07965)))
(.right false 331250000000000000000000000
(.stop 127 t08030 t08420)
(.right true 76250000000000000000000000
(.stop 95 t08030 t07964)
(.stop 127 t08030 t07965))))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08031 t07959)
(.stop 159 t08031 t07960))
(.right true 76250000000000000000000000
(.stop 95 t08031 t07964)
(.right true 102812500000000000000000000
(.stop 95 t08031 t08477)
(.stop 127 t08031 t08478))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08032 t07959)
(.stop 159 t08032 t07960))
(.right true 76250000000000000000000000
(.stop 95 t08032 t07964)
(.left true 490826416015625000000000000
(.stop 127 t08493 t07965)
(.stop 127 t08494 t07965))))))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08029 t07969)
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t08495 t08473)
(.stop 127 t08496 t08473))
(.left true 403902587890625000000000000
(.stop 127 t08495 t08474)
(.stop 127 t08496 t08474))))
(.right true 76250000000000000000000000
(.stop 95 t08030 t07969)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t08497 t08473)
(.stop 127 t08498 t08473))
(.left true 490826416015625000000000000
(.stop 159 t08497 t08474)
(.stop 127 t08498 t08474)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08031 t07969)
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t08499 t08473)
(.stop 159 t08500 t08473))
(.left true 403902587890625000000000000
(.stop 159 t08499 t08474)
(.stop 159 t08500 t08474))))
(.right true 76250000000000000000000000
(.stop 127 t08032 t07969)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t08493 t08473)
(.stop 159 t08494 t08473))
(.left true 490826416015625000000000000
(.stop 255 t08493 t08474)
(.stop 255 t08494 t08474)))))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t08033 t08420)
(.stop 127 t08033 t07962))
(.stop 95 t08034 t07958))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08035 t07959)
(.stop 127 t08035 t07960))
(.right true 76250000000000000000000000
(.stop 127 t08035 t07964)
(.stop 159 t08035 t07965)))
(.right false 331250000000000000000000000
(.stop 127 t08036 t08420)
(.stop 127 t08036 t07962))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08033 t07969)
(.right false 463750000000000000000000000
(.stop 127 t08033 t08473)
(.left true 587408447265625000000000000
(.stop 127 t08501 t08474)
(.stop 95 t08502 t08474))))
(.stop 127 t08034 t07968))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t08035 t07969)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08037 t08473)
(.stop 95 t08038 t08473))
(.left true 587408447265625000000000000
(.stop 159 t08037 t08474)
(.stop 127 t08038 t08474))))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.stop 127 t08039 t07969)
(.stop 127 t08039 t07970))
(.right true 76250000000000000000000000
(.stop 95 t08040 t07969)
(.stop 95 t08040 t07970)))))))))
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t08041 t08439)
(.left true 871118164062500000000000000
(.stop 63 t08043 t08439)
(.stop 47 t08044 t08439)))
(.stop 47 t08045 t08439))
(.left true 1001503906250000000000000000
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08041 t07958)
(.stop 63 t08041 t07968))
(.right false 397500000000000000000000000
(.stop 95 t08042 t07958)
(.left true 871118164062500000000000000
(.stop 63 t08043 t07968)
(.stop 47 t08044 t07968))))
(.left false 312500000000000000000000000
(.stop 47 t08503 t08450)
(.stop 47 t08504 t08450))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t08046 t08416)
(.stop 63 t08046 t08418))
(.stop 63 t08047 t08439))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t08048 t08416)
(.stop 63 t08049 t08416))
(.left true 871118164062500000000000000
(.stop 159 t08048 t08418)
(.stop 63 t08049 t08418))))
(.left false 437500000000000000000000000
(.stop 47 t08050 t08439)
(.stop 63 t08051 t08439)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t08046 t07958)
(.stop 47 t08047 t07958))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t08048 t08420)
(.stop 95 t08048 t07962))
(.stop 63 t08049 t07958)))
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t08046 t07968)
(.stop 63 t08047 t07968))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.stop 127 t08505 t07968)
(.stop 95 t08506 t07968))
(.stop 63 t08049 t07968))))
(.left false 437500000000000000000000000
(.stop 63 t08050 t08450)
(.left true 1141547851562500000000000000
(.stop 63 t08507 t08450)
(.stop 47 t08508 t08450)))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t08052 t08509)
(.left true 1619628906250000000000000000
(.stop 31 t08510 t08509)
(.stop 31 t08511 t08509)))
(.stop 31 t08054 t08509))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t08055 t08509)
(.stop 31 t08056 t08509))
(.left true 1619628906250000000000000000
(.stop 47 t08057 t08509)
(.stop 31 t08058 t08509)))
(.left false 375000000000000000000000000
(.stop 23 t08059 t08509)
(.stop 23 t08060 t08509))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t08061 t08509)
(.stop 23 t08062 t08509))
(.left true 3841015625000000000000000000
(.stop 23 t08063 t08509)
(.stop 23 t08064 t08509)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08065 t08459)
(.stop 95 t08065 t08460))
(.right true 76250000000000000000000000
(.stop 95 t08065 t07954)
(.stop 191 t08065 t07955)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 159 t08066 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08066 t07954)
(.stop 127 t08066 t07955)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08067 t08459)
(.left false 562500000000000000000000000
(.stop 95 t08512 t08460)
(.stop 127 t08513 t08460)))
(.right true 76250000000000000000000000
(.stop 95 t08067 t07954)
(.right true 102812500000000000000000000
(.stop 95 t08067 t08514)
(.stop 127 t08067 t08515)))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 159 t08070 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08071 t08459)
(.left true 291625976562500000000000000
(.stop 95 t08074 t08460)
(.stop 127 t08075 t08460))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08070 t07954)
(.stop 127 t08070 t07955))
(.right true 76250000000000000000000000
(.stop 95 t08071 t07954)
(.right true 102812500000000000000000000
(.stop 95 t08071 t08514)
(.stop 127 t08071 t08515)))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08065 t07956)
(.left false 625000000000000000000000000
(.stop 127 t08516 t07957)
(.stop 127 t08517 t07957)))
(.right true 76250000000000000000000000
(.stop 95 t08065 t07952)
(.left false 625000000000000000000000000
(.stop 127 t08516 t07953)
(.stop 127 t08517 t07953))))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08066 t07956)
(.right true 102812500000000000000000000
(.stop 95 t08066 t08451)
(.stop 95 t08066 t08452)))
(.right true 76250000000000000000000000
(.stop 127 t08067 t07956)
(.right true 102812500000000000000000000
(.stop 127 t08067 t08451)
(.left true 291625976562500000000000000
(.stop 95 t08072 t08452)
(.stop 127 t08073 t08452)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08066 t07952)
(.right true 102812500000000000000000000
(.stop 95 t08066 t07973)
(.stop 127 t08066 t07974)))
(.right true 76250000000000000000000000
(.stop 127 t08067 t07952)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t08072 t07973)
(.stop 127 t08072 t07974))
(.left false 562500000000000000000000000
(.stop 127 t08518 t07953)
(.stop 159 t08519 t07953))))))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08070 t07956)
(.right true 102812500000000000000000000
(.stop 95 t08070 t08451)
(.stop 95 t08070 t08452)))
(.right true 76250000000000000000000000
(.stop 127 t08071 t07956)
(.right true 102812500000000000000000000
(.stop 127 t08071 t08451)
(.left true 291625976562500000000000000
(.stop 95 t08074 t08452)
(.stop 127 t08075 t08452)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08070 t07952)
(.right true 102812500000000000000000000
(.stop 95 t08070 t07973)
(.stop 127 t08070 t07974)))
(.right true 76250000000000000000000000
(.stop 127 t08071 t07952)
(.right true 102812500000000000000000000
(.stop 127 t08071 t07973)
(.left true 291625976562500000000000000
(.stop 127 t08074 t07974)
(.stop 127 t08075 t07974)))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08065 t07959)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t08516 t08475)
(.stop 127 t08516 t08476))
(.stop 159 t08517 t07960)))
(.right true 76250000000000000000000000
(.stop 95 t08065 t07964)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t08516 t08477)
(.stop 127 t08516 t08478))
(.stop 159 t08517 t07965))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08066 t07959)
(.right true 102812500000000000000000000
(.stop 95 t08066 t08475)
(.stop 127 t08066 t08476)))
(.right true 76250000000000000000000000
(.stop 95 t08066 t07964)
(.right true 102812500000000000000000000
(.stop 95 t08066 t08477)
(.stop 159 t08066 t08478))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t08067 t07959)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t08072 t08475)
(.stop 127 t08072 t08476))
(.left false 562500000000000000000000000
(.stop 159 t08518 t07960)
(.stop 159 t08519 t07960))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08072 t07964)
(.right true 102812500000000000000000000
(.stop 95 t08072 t08477)
(.stop 127 t08072 t08478)))
(.right true 76250000000000000000000000
(.stop 95 t08073 t07964)
(.left false 562500000000000000000000000
(.stop 159 t08518 t07965)
(.stop 159 t08519 t07965))))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08070 t07959)
(.right true 102812500000000000000000000
(.stop 95 t08070 t08475)
(.stop 127 t08070 t08476)))
(.right true 76250000000000000000000000
(.stop 95 t08070 t07964)
(.right true 102812500000000000000000000
(.stop 95 t08070 t08477)
(.stop 127 t08070 t08478))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08071 t07959)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t08074 t08475)
(.stop 127 t08074 t08476))
(.right true 102812500000000000000000000
(.stop 127 t08075 t08475)
(.stop 159 t08075 t08476))))
(.right true 76250000000000000000000000
(.stop 159 t08071 t07964)
(.left true 291625976562500000000000000
(.stop 159 t08074 t07965)
(.right true 102812500000000000000000000
(.stop 127 t08075 t08477)
(.stop 159 t08075 t08478))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08065 t07969)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t08516 t07979)
(.stop 159 t08516 t07980))
(.right true 102812500000000000000000000
(.stop 95 t08517 t07979)
(.stop 127 t08517 t07980))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08066 t07969)
(.left true 175727539062500000000000000
(.stop 159 t08520 t07970)
(.right true 102812500000000000000000000
(.stop 95 t08521 t07979)
(.stop 159 t08521 t07980))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08072 t07969)
(.right false 463750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t08522 t08473)
(.stop 127 t08523 t08473))
(.stop 191 t08072 t08474)))
(.right true 76250000000000000000000000
(.stop 127 t08073 t07969)
(.left false 562500000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t08518 t08473)
(.stop 159 t08518 t08474))
(.right false 463750000000000000000000000
(.stop 159 t08519 t08473)
(.stop 159 t08519 t08474))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08070 t07969)
(.right true 102812500000000000000000000
(.stop 127 t08070 t07979)
(.stop 191 t08070 t07980)))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t08074 t07969)
(.stop 127 t08075 t07969))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08074 t07979)
(.stop 159 t08074 t07980))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08075 t08524)
(.stop 159 t08075 t08525))
(.left false 687500000000000000000000000
(.stop 159 t08526 t08474)
(.stop 127 t08527 t08474))))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08088 t07948)
(.stop 95 t08077 t07948))
(.left true 446157226562500000000000000
(.stop 159 t08089 t07948)
(.stop 127 t08078 t07948)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08076 t07954)
(.left false 562500000000000000000000000
(.stop 95 t08088 t07955)
(.stop 127 t08089 t07955)))
(.left false 562500000000000000000000000
(.stop 191 t08077 t07949)
(.right true 76250000000000000000000000
(.stop 95 t08078 t07954)
(.stop 127 t08078 t07955)))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t08076 t07956)
(.left false 562500000000000000000000000
(.stop 159 t08088 t07957)
(.right true 102812500000000000000000000
(.stop 95 t08089 t08451)
(.stop 95 t08089 t08452))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08077 t07956)
(.stop 127 t08077 t07957))
(.right true 76250000000000000000000000
(.stop 95 t08078 t07956)
(.right true 102812500000000000000000000
(.stop 95 t08078 t08451)
(.stop 95 t08078 t08452)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t08076 t07952)
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t08088 t07973)
(.stop 127 t08088 t07974))
(.right true 102812500000000000000000000
(.stop 95 t08089 t07973)
(.stop 127 t08089 t07974))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08077 t07952)
(.right true 102812500000000000000000000
(.stop 95 t08077 t07973)
(.stop 95 t08077 t07974)))
(.right true 76250000000000000000000000
(.stop 127 t08078 t07952)
(.right true 102812500000000000000000000
(.stop 127 t08078 t07973)
(.stop 127 t08078 t07974)))))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t08079 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08079 t07954)
(.stop 95 t08079 t07955)))
(.right false 66250000000000000000000000
(.stop 95 t08080 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08080 t07954)
(.stop 95 t08080 t07955))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08081 t08459)
(.stop 95 t08081 t08460))
(.right true 76250000000000000000000000
(.stop 127 t08081 t07954)
(.stop 127 t08081 t07955)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08528 t08459)
(.stop 95 t08528 t08460))
(.right true 76250000000000000000000000
(.stop 159 t08528 t07954)
(.stop 95 t08528 t07955)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08079 t07956)
(.stop 95 t08079 t07957))
(.right true 76250000000000000000000000
(.stop 127 t08079 t07952)
(.stop 127 t08079 t07953)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08080 t07956)
(.stop 95 t08080 t07957))
(.right true 76250000000000000000000000
(.stop 127 t08080 t07952)
(.stop 95 t08080 t07953))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t08081 t07956)
(.right true 102812500000000000000000000
(.stop 127 t08081 t08451)
(.stop 95 t08081 t08452)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08082 t07956)
(.stop 127 t08083 t07956))
(.stop 127 t08528 t07957)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 191 t08081 t07952)
(.right true 102812500000000000000000000
(.stop 127 t08081 t07973)
(.stop 95 t08081 t07974)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08082 t07952)
(.stop 159 t08083 t07952))
(.left true 693648681640625000000000000
(.stop 127 t08082 t07953)
(.stop 95 t08083 t07953))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08099 t08459)
(.stop 127 t08529 t08459))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 95 t08530 t08460)
(.stop 95 t08531 t08460))
(.left false 687500000000000000000000000
(.stop 95 t08100 t08460)
(.stop 127 t08101 t08460))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08099 t07954)
(.stop 191 t08529 t07954))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 127 t08530 t07955)
(.stop 159 t08531 t07955))
(.left false 687500000000000000000000000
(.stop 159 t08100 t07955)
(.right true 102812500000000000000000000
(.stop 95 t08101 t08514)
(.stop 95 t08101 t08515))))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08102 t08459)
(.stop 95 t08102 t08460))
(.right true 76250000000000000000000000
(.stop 127 t08105 t08459)
(.stop 127 t08105 t08460)))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08102 t07954)
(.right true 102812500000000000000000000
(.stop 95 t08102 t08514)
(.stop 95 t08102 t08515)))
(.right true 76250000000000000000000000
(.stop 159 t08105 t07954)
(.right true 102812500000000000000000000
(.stop 127 t08105 t08514)
(.stop 95 t08105 t08515)))))
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08106 t08459)
(.stop 127 t08107 t08459))
(.stop 95 t08532 t08460))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08106 t07954)
(.stop 191 t08107 t07954))
(.right true 102812500000000000000000000
(.stop 95 t08532 t08514)
(.stop 95 t08532 t08515))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08108 t08459)
(.left false 718750000000000000000000000
(.stop 127 t08110 t08459)
(.stop 127 t08111 t08459)))
(.left true 693648681640625000000000000
(.stop 95 t08108 t08460)
(.stop 95 t08109 t08460)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08108 t07954)
(.left false 718750000000000000000000000
(.stop 127 t08110 t07954)
(.stop 159 t08111 t07954)))
(.right true 102812500000000000000000000
(.stop 159 t08533 t08514)
(.stop 95 t08533 t08515)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08099 t07956)
(.left false 687500000000000000000000000
(.stop 127 t08100 t07956)
(.stop 127 t08101 t07956)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08099 t08451)
(.left false 687500000000000000000000000
(.stop 127 t08530 t08452)
(.stop 127 t08531 t08452)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08100 t08451)
(.stop 127 t08100 t08452))
(.right true 102812500000000000000000000
(.stop 127 t08101 t08451)
(.stop 127 t08101 t08452)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08099 t07952)
(.left false 687500000000000000000000000
(.stop 127 t08100 t07952)
(.stop 127 t08101 t07952)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08099 t07973)
(.left false 687500000000000000000000000
(.stop 127 t08530 t07974)
(.stop 127 t08531 t07974)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08100 t07973)
(.stop 127 t08100 t07974))
(.right true 102812500000000000000000000
(.stop 127 t08101 t07973)
(.stop 127 t08101 t07974))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t08112 t07956)
(.stop 127 t08113 t07956))
(.right true 102812500000000000000000000
(.stop 127 t08102 t08451)
(.stop 95 t08102 t08452)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08118 t07956)
(.stop 159 t08119 t07956))
(.right true 102812500000000000000000000
(.stop 159 t08105 t08451)
(.stop 127 t08105 t08452))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08106 t07956)
(.left false 656250000000000000000000000
(.stop 127 t08122 t07956)
(.stop 159 t08123 t07956)))
(.right true 102812500000000000000000000
(.stop 159 t08532 t08451)
(.stop 95 t08532 t08452)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 159 t08128 t07956)
(.stop 159 t08129 t07956))
(.left false 718750000000000000000000000
(.stop 255 t08110 t07956)
(.right false 165625000000000000000000000
(.stop 159 t08111 t08534)
(.stop 159 t08111 t08535))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08108 t08451)
(.stop 127 t08109 t08451))
(.stop 95 t08533 t08452)))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08112 t07952)
(.stop 127 t08113 t07952))
(.right true 102812500000000000000000000
(.stop 159 t08102 t07973)
(.stop 127 t08102 t07974)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08118 t07952)
(.stop 159 t08119 t07952))
(.right true 102812500000000000000000000
(.stop 191 t08105 t07973)
(.stop 127 t08105 t07974))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08106 t07952)
(.left false 656250000000000000000000000
(.stop 159 t08122 t07952)
(.stop 191 t08123 t07952)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08106 t07973)
(.stop 127 t08107 t07973))
(.stop 95 t08532 t07974)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 159 t08128 t07952)
(.stop 191 t08129 t07952))
(.left false 718750000000000000000000000
(.stop 319 t08110 t07952)
(.right false 231875000000000000000000000
(.stop 191 t08111 t08536)
(.stop 191 t08111 t08537))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08108 t07973)
(.stop 159 t08109 t07973))
(.stop 127 t08533 t07974)))))))))
(.left false 625000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08076 t07959)
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t08088 t08475)
(.stop 127 t08088 t08476))
(.right true 102812500000000000000000000
(.stop 95 t08089 t08475)
(.stop 127 t08089 t08476))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08088 t07964)
(.right true 102812500000000000000000000
(.stop 127 t08088 t08477)
(.stop 159 t08088 t08478)))
(.right true 76250000000000000000000000
(.stop 95 t08089 t07964)
(.right true 102812500000000000000000000
(.stop 127 t08089 t08477)
(.stop 159 t08089 t08478)))))
(.right false 331250000000000000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08077 t07959)
(.right true 102812500000000000000000000
(.stop 127 t08077 t08475)
(.stop 127 t08077 t08476)))
(.right true 76250000000000000000000000
(.stop 127 t08078 t07959)
(.right true 102812500000000000000000000
(.stop 127 t08078 t08475)
(.stop 159 t08078 t08476))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08077 t07964)
(.right true 102812500000000000000000000
(.stop 127 t08077 t08477)
(.stop 159 t08077 t08478)))
(.right true 76250000000000000000000000
(.stop 127 t08078 t07964)
(.right true 102812500000000000000000000
(.stop 159 t08078 t08477)
(.stop 255 t08078 t08478))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08079 t07959)
(.stop 159 t08079 t07960))
(.right true 76250000000000000000000000
(.stop 159 t08079 t07964)
(.left true 587408447265625000000000000
(.stop 127 t08090 t07965)
(.stop 127 t08091 t07965))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t08080 t07959)
(.stop 127 t08080 t07960))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08092 t07964)
(.stop 127 t08538 t07964))
(.stop 127 t08080 t07965))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t08081 t07959)
(.right true 102812500000000000000000000
(.stop 159 t08081 t08475)
(.stop 127 t08081 t08476)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08084 t07964)
(.stop 159 t08085 t07964))
(.left true 587408447265625000000000000
(.stop 191 t08084 t07965)
(.stop 159 t08085 t07965))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08082 t07959)
(.stop 191 t08083 t07959))
(.left true 693648681640625000000000000
(.stop 159 t08082 t07960)
(.stop 127 t08083 t07960)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08082 t07964)
(.left false 593750000000000000000000000
(.stop 127 t08086 t07964)
(.stop 159 t08087 t07964)))
(.left true 693648681640625000000000000
(.stop 191 t08082 t07965)
(.stop 159 t08083 t07965)))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08088 t07969)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08088 t08524)
(.stop 191 t08088 t08525))
(.left true 403902587890625000000000000
(.stop 159 t08539 t08474)
(.stop 191 t08540 t08474))))
(.right true 76250000000000000000000000
(.stop 127 t08089 t07969)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08089 t08524)
(.stop 159 t08089 t08525))
(.right true 102812500000000000000000000
(.stop 127 t08089 t08541)
(.stop 191 t08089 t08542)))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t08077 t07969)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t08543 t08473)
(.stop 255 t08544 t08473))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 127 t08543 t08541)
(.stop 159 t08543 t08542))
(.right true 102812500000000000000000000
(.stop 127 t08544 t08541)
(.stop 159 t08544 t08542)))))
(.right true 76250000000000000000000000
(.stop 191 t08078 t07969)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t08078 t08524)
(.left true 490826416015625000000000000
(.stop 159 t08545 t08525)
(.stop 159 t08546 t08525)))
(.left true 490826416015625000000000000
(.stop 319 t08545 t08474)
(.right true 102812500000000000000000000
(.stop 127 t08546 t08541)
(.stop 191 t08546 t08542)))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08090 t07969)
(.stop 159 t08091 t07969))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08090 t08473)
(.stop 127 t08091 t08473))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 127 t08547 t08474)
(.stop 159 t08548 t08474))
(.stop 159 t08091 t08474))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 531250000000000000000000000
(.stop 127 t08549 t07969)
(.stop 127 t08550 t07969))
(.left false 531250000000000000000000000
(.stop 95 t08093 t07969)
(.stop 127 t08094 t07969)))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 127 t08092 t08473)
(.stop 159 t08092 t08474))
(.right false 463750000000000000000000000
(.stop 127 t08538 t08473)
(.stop 127 t08538 t08474)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08084 t07969)
(.stop 255 t08085 t07969))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t08084 t08473)
(.stop 191 t08085 t08473))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 159 t08084 t08541)
(.stop 191 t08084 t08542))
(.stop 319 t08085 t08474))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 191 t08095 t07969)
(.right false 463750000000000000000000000
(.stop 159 t08096 t08551)
(.stop 159 t08096 t08552)))
(.left false 593750000000000000000000000
(.stop 255 t08086 t07969)
(.right false 463750000000000000000000000
(.stop 159 t08087 t08551)
(.stop 191 t08087 t08552))))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t08095 t08473)
(.stop 159 t08096 t08473))
(.left false 593750000000000000000000000
(.stop 127 t08095 t08474)
(.stop 159 t08096 t08474)))
(.right false 463750000000000000000000000
(.stop 191 t08083 t08473)
(.left false 593750000000000000000000000
(.stop 127 t08086 t08474)
(.stop 159 t08087 t08474)))))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t08099 t07959)
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08530 t08475)
(.stop 127 t08530 t08476))
(.right true 102812500000000000000000000
(.stop 127 t08531 t08475)
(.stop 127 t08531 t08476))))
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t08100 t07959)
(.stop 127 t08101 t07959))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08100 t08475)
(.stop 159 t08100 t08476))
(.right true 102812500000000000000000000
(.stop 127 t08101 t08475)
(.stop 159 t08101 t08476)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t08099 t07964)
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08530 t08477)
(.stop 159 t08530 t08478))
(.right true 102812500000000000000000000
(.stop 127 t08531 t08477)
(.stop 127 t08531 t08478))))
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t08100 t07964)
(.stop 159 t08101 t07964))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t08100 t08477)
(.stop 255 t08100 t08478))
(.right true 102812500000000000000000000
(.stop 159 t08101 t08477)
(.stop 191 t08101 t08478))))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08112 t07959)
(.stop 159 t08113 t07959))
(.right true 102812500000000000000000000
(.stop 191 t08102 t08475)
(.stop 159 t08102 t08476)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08118 t07959)
(.stop 191 t08119 t07959))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08118 t08475)
(.stop 159 t08119 t08475))
(.stop 191 t08105 t08476))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08112 t07964)
(.stop 159 t08113 t07964))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08112 t08477)
(.stop 159 t08113 t08477))
(.stop 191 t08102 t08478)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08118 t07964)
(.stop 191 t08119 t07964))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08118 t08477)
(.stop 159 t08119 t08477))
(.stop 255 t08105 t08478)))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 159 t08120 t07959)
(.stop 159 t08121 t07959))
(.left false 656250000000000000000000000
(.stop 159 t08122 t07959)
(.stop 255 t08123 t07959)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t08106 t08475)
(.stop 95 t08106 t08476))
(.right true 102812500000000000000000000
(.stop 127 t08107 t08475)
(.stop 95 t08107 t08476))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 159 t08120 t07964)
(.stop 191 t08121 t07964))
(.left false 656250000000000000000000000
(.stop 191 t08122 t07964)
(.stop 359 t08123 t07964)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t08106 t08477)
(.stop 127 t08106 t08478))
(.right true 102812500000000000000000000
(.stop 159 t08107 t08477)
(.stop 95 t08107 t08478)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 191 t08128 t07959)
(.stop 191 t08129 t07959))
(.left false 718750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08132 t07959)
(.stop 191 t08133 t07959))
(.left true 721717834472656250000000000
(.stop 191 t08130 t07959)
(.stop 255 t08131 t07959))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08108 t08475)
(.stop 159 t08109 t08475))
(.stop 127 t08533 t08476)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 191 t08128 t07964)
(.stop 255 t08129 t07964))
(.left false 718750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08132 t07964)
(.stop 255 t08133 t07964))
(.left true 721717834472656250000000000
(.stop 255 t08130 t07964)
(.stop 319 t08131 t07964))))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 191 t08108 t08477)
(.stop 127 t08108 t08478))
(.right true 102812500000000000000000000
(.stop 191 t08109 t08477)
(.stop 127 t08109 t08478))))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 255 t08099 t07969)
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08530 t08524)
(.stop 159 t08530 t08525))
(.right true 102812500000000000000000000
(.stop 127 t08530 t08541)
(.stop 159 t08530 t08542)))
(.right false 463750000000000000000000000
(.stop 255 t08531 t08473)
(.stop 191 t08531 t08474))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t08100 t07969)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t08100 t08524)
(.left true 490826416015625000000000000
(.stop 159 t08553 t08525)
(.stop 159 t08554 t08525)))
(.left true 490826416015625000000000000
(.stop 255 t08553 t08474)
(.right true 102812500000000000000000000
(.stop 127 t08554 t08541)
(.stop 191 t08554 t08542)))))
(.right true 76250000000000000000000000
(.stop 191 t08101 t07969)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t08101 t08524)
(.stop 255 t08101 t08525))
(.right true 102812500000000000000000000
(.stop 191 t08101 t08541)
(.stop 255 t08101 t08542))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t08112 t07969)
(.left false 656250000000000000000000000
(.stop 191 t08136 t07969)
(.stop 191 t08137 t07969)))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 159 t08112 t08524)
(.stop 159 t08112 t08525))
(.right true 102812500000000000000000000
(.stop 159 t08113 t08524)
(.stop 159 t08113 t08525)))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 159 t08112 t08541)
(.stop 191 t08112 t08542))
(.right true 102812500000000000000000000
(.stop 191 t08113 t08541)
(.stop 159 t08113 t08542)))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t08118 t07969)
(.right false 463750000000000000000000000
(.stop 191 t08119 t08551)
(.stop 255 t08119 t08552)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08118 t08524)
(.stop 191 t08119 t08524))
(.left true 587408447265625000000000000
(.stop 159 t08118 t08525)
(.stop 159 t08119 t08525)))
(.left true 587408447265625000000000000
(.stop 319 t08118 t08474)
(.right true 102812500000000000000000000
(.stop 191 t08119 t08541)
(.stop 159 t08119 t08542))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t08120 t08551)
(.stop 191 t08120 t08552))
(.right false 463750000000000000000000000
(.stop 191 t08121 t08551)
(.stop 255 t08121 t08552)))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08122 t08551)
(.left true 721717834472656250000000000
(.stop 191 t08142 t08552)
(.stop 255 t08143 t08552)))
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08144 t08551)
(.stop 255 t08145 t08551))
(.left true 721717834472656250000000000
(.stop 255 t08144 t08552)
(.stop 319 t08145 t08552)))))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 191 t08106 t08524)
(.stop 127 t08106 t08525))
(.left false 656250000000000000000000000
(.stop 159 t08122 t08473)
(.stop 159 t08123 t08473)))
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 191 t08120 t08474)
(.stop 255 t08121 t08474))
(.left false 656250000000000000000000000
(.stop 159 t08122 t08474)
(.stop 191 t08123 t08474)))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08128 t08551)
(.stop 255 t08128 t08552))
(.right false 463750000000000000000000000
(.stop 255 t08129 t08551)
(.stop 255 t08129 t08552)))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08132 t08551)
(.stop 319 t08133 t08551))
(.left true 721717834472656250000000000
(.stop 255 t08132 t08552)
(.left false 703125000000000000000000000
(.stop 255 t08555 t08552)
(.stop 255 t08556 t08552))))
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08130 t08551)
(.stop 359 t08131 t08551))
(.left true 721717834472656250000000000
(.stop 319 t08130 t08552)
(.left false 734375000000000000000000000
(.stop 319 t08557 t08552)
(.stop 319 t08558 t08552))))))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t08108 t08524)
(.stop 159 t08108 t08525))
(.right true 102812500000000000000000000
(.stop 255 t08109 t08524)
(.stop 127 t08109 t08525)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 319 t08108 t08541)
(.stop 159 t08108 t08542))
(.left false 718750000000000000000000000
(.stop 255 t08110 t08474)
(.right true 102812500000000000000000000
(.stop 159 t08111 t08541)
(.stop 127 t08111 t08542))))))))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t08152 t07948)
(.stop 95 t08152 t07949))
(.stop 63 t08155 t08416))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08559 t08459)
(.stop 95 t08559 t08460))
(.right true 76250000000000000000000000
(.stop 127 t08559 t07954)
(.stop 95 t08559 t07955)))
(.right false 66250000000000000000000000
(.stop 95 t08160 t07948)
(.stop 95 t08160 t07949))))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08152 t07956)
(.stop 63 t08152 t07957))
(.right true 76250000000000000000000000
(.stop 95 t08152 t07952)
(.stop 95 t08152 t07953)))
(.stop 95 t08155 t08418))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08156 t07956)
(.stop 95 t08157 t07956))
(.stop 95 t08559 t07957))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08156 t07952)
(.stop 127 t08157 t07952))
(.stop 127 t08559 t07953)))
(.right false 198750000000000000000000000
(.stop 127 t08160 t07950)
(.left true 935103759765625000000000000
(.stop 95 t08165 t07951)
(.stop 63 t08166 t07951))))))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t08170 t08439)
(.stop 47 t08171 t08439))
(.left true 1141547851562500000000000000
(.stop 95 t08168 t08439)
(.stop 47 t08169 t08439))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08153 t08420)
(.stop 95 t08154 t08420))
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 127 t08153 t07964)
(.stop 95 t08153 t07965))
(.stop 95 t08154 t07962)))
(.left true 935103759765625000000000000
(.stop 95 t08560 t07958)
(.stop 63 t08561 t07958)))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t08156 t07959)
(.stop 127 t08157 t07959))
(.stop 191 t08559 t07960))
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t08163 t07964)
(.stop 127 t08164 t07964))
(.stop 127 t08156 t07965))
(.right true 76250000000000000000000000
(.stop 159 t08157 t07964)
(.stop 95 t08157 t07965))))
(.right false 331250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t08165 t08420)
(.stop 63 t08166 t08420))
(.left true 935103759765625000000000000
(.stop 127 t08165 t07962)
(.stop 95 t08166 t07962)))))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 255 t08153 t07969)
(.stop 127 t08153 t07970))
(.left false 531250000000000000000000000
(.stop 95 t08562 t07968)
(.stop 159 t08563 t07968)))
(.left true 935103759765625000000000000
(.stop 95 t08560 t07968)
(.stop 63 t08561 t07968)))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t08163 t07969)
(.right false 463750000000000000000000000
(.stop 159 t08164 t08551)
(.stop 159 t08164 t08552)))
(.right false 463750000000000000000000000
(.stop 159 t08156 t08473)
(.stop 159 t08156 t08474)))
(.right true 76250000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t08158 t07969)
(.stop 159 t08159 t07969))
(.stop 159 t08157 t07970)))
(.left true 935103759765625000000000000
(.left false 593750000000000000000000000
(.stop 95 t08564 t07968)
(.stop 255 t08565 t07968))
(.stop 95 t08166 t07968)))))
(.left false 562500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t08167 t07958)
(.stop 95 t08167 t07968))
(.right false 397500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t08168 t07958)
(.stop 47 t08169 t07958))
(.left true 1141547851562500000000000000
(.stop 63 t08168 t07968)
(.stop 47 t08169 t07968))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08566 t08459)
(.stop 95 t08567 t08459))
(.stop 95 t08568 t08460))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t08566 t07954)
(.stop 127 t08567 t07954))
(.stop 127 t08568 t07955)))
(.right false 66250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t08176 t07948)
(.stop 95 t08177 t07948))
(.right true 76250000000000000000000000
(.stop 127 t08569 t07954)
(.stop 63 t08569 t07955))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 127 t08179 t08459)
(.stop 127 t08180 t08459))
(.left false 718750000000000000000000000
(.stop 95 t08181 t08459)
(.stop 127 t08182 t08459)))
(.stop 159 t08570 t08460))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 127 t08179 t07954)
(.stop 159 t08180 t07954))
(.left false 718750000000000000000000000
(.stop 127 t08181 t07954)
(.stop 159 t08182 t07954)))
(.left true 809547119140625000000000000
(.stop 127 t08178 t07955)
(.stop 95 t08571 t07955))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t08572 t08459)
(.stop 95 t08185 t08459))
(.stop 95 t08573 t08460))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t08572 t07954)
(.stop 95 t08185 t07954))
(.stop 95 t08573 t07955)))))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08172 t07956)
(.stop 127 t08173 t07956))
(.left false 656250000000000000000000000
(.stop 95 t08174 t07956)
(.stop 127 t08175 t07956)))
(.left true 809547119140625000000000000
(.stop 127 t08566 t07957)
(.stop 95 t08567 t07957)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08172 t07952)
(.stop 159 t08173 t07952))
(.left false 656250000000000000000000000
(.stop 127 t08174 t07952)
(.stop 127 t08175 t07952)))
(.left true 809547119140625000000000000
(.stop 159 t08566 t07953)
(.stop 95 t08567 t07953))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t08176 t07956)
(.stop 95 t08177 t07956))
(.stop 95 t08569 t07957))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t08176 t07952)
(.stop 95 t08177 t07952))
(.stop 95 t08569 t07953))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 159 t08179 t07956)
(.right false 165625000000000000000000000
(.stop 159 t08180 t08534)
(.stop 159 t08180 t08535)))
(.left false 718750000000000000000000000
(.stop 159 t08181 t07956)
(.right false 165625000000000000000000000
(.stop 127 t08182 t08534)
(.stop 159 t08182 t08535))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 127 t08178 t08451)
(.stop 95 t08178 t08452))
(.stop 127 t08571 t07957)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 191 t08179 t07952)
(.right false 231875000000000000000000000
(.stop 191 t08180 t08536)
(.stop 255 t08180 t08537)))
(.left false 718750000000000000000000000
(.stop 159 t08181 t07952)
(.left true 840030822753906250000000000
(.stop 191 t08204 t07952)
(.stop 159 t08205 t07952))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 127 t08178 t07973)
(.stop 95 t08178 t07974))
(.stop 159 t08571 t07953))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.stop 95 t08183 t07956)
(.stop 127 t08184 t07956))
(.stop 95 t08185 t07956))
(.stop 95 t08573 t07957))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.stop 127 t08183 t07952)
(.stop 127 t08184 t07952))
(.stop 127 t08185 t07952))
(.stop 127 t08573 t07953))))))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t08220 t08416)
(.stop 95 t08220 t08418))
(.stop 47 t08221 t08439))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t08222 t08416)
(.stop 47 t08223 t08416))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t08222 t07950)
(.stop 95 t08222 t07951))
(.stop 47 t08223 t08418)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 159 t08172 t07959)
(.stop 191 t08173 t07959))
(.left false 656250000000000000000000000
(.stop 127 t08174 t07959)
(.stop 159 t08175 t07959)))
(.left true 809547119140625000000000000
(.stop 159 t08566 t07960)
(.stop 127 t08567 t07960)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 159 t08172 t07964)
(.stop 255 t08173 t07964))
(.left false 656250000000000000000000000
(.stop 127 t08174 t07964)
(.stop 191 t08175 t07964)))
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 127 t08172 t07965)
(.stop 127 t08173 t07965))
(.stop 127 t08567 t07965))))
(.right false 331250000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 127 t08176 t07959)
(.stop 95 t08176 t07960))
(.stop 95 t08177 t08420))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 159 t08176 t07964)
(.stop 95 t08176 t07965))
(.stop 127 t08177 t07962))))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 319 t08179 t07959)
(.left true 779667053222656250000000000
(.stop 319 t08198 t07959)
(.stop 255 t08199 t07959)))
(.left false 718750000000000000000000000
(.stop 255 t08181 t07959)
(.left true 840030822753906250000000000
(.stop 255 t08204 t07959)
(.stop 159 t08205 t07959))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 159 t08178 t08475)
(.stop 95 t08178 t08476))
(.stop 159 t08571 t07960)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08196 t07964)
(.stop 255 t08197 t07964))
(.left true 779667053222656250000000000
(.stop 359 t08198 t07964)
(.stop 319 t08199 t07964)))
(.left false 718750000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t08202 t07964)
(.stop 159 t08203 t07964))
(.left true 840030822753906250000000000
(.stop 319 t08204 t07964)
(.stop 191 t08205 t07964))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 159 t08178 t08477)
(.stop 95 t08178 t08478))
(.stop 191 t08571 t07965))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.stop 127 t08183 t07959)
(.stop 159 t08184 t07959))
(.stop 127 t08185 t07959))
(.stop 127 t08573 t07960))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t08183 t07964)
(.stop 159 t08184 t07964))
(.stop 127 t08572 t07965))
(.right true 76250000000000000000000000
(.stop 127 t08185 t07964)
(.stop 95 t08185 t07965))))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08172 t08551)
(.stop 359 t08172 t08552))
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08190 t08551)
(.stop 255 t08191 t08551))
(.left true 779667053222656250000000000
(.stop 319 t08190 t08552)
(.stop 319 t08191 t08552))))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t08174 t08551)
(.stop 191 t08174 t08552))
(.right false 463750000000000000000000000
(.stop 255 t08175 t08551)
(.left true 840030822753906250000000000
(.stop 255 t08194 t08552)
(.stop 159 t08195 t08552)))))
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t08172 t08473)
(.stop 159 t08173 t08473))
(.left false 656250000000000000000000000
(.stop 159 t08172 t08474)
(.stop 159 t08173 t08474)))
(.right false 463750000000000000000000000
(.stop 127 t08567 t08473)
(.stop 159 t08567 t08474))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.left false 703125000000000000000000000
(.stop 255 t08574 t08551)
(.stop 255 t08575 t08551))
(.stop 319 t08197 t08551))
(.left true 779667053222656250000000000
(.left false 703125000000000000000000000
(.stop 255 t08574 t08552)
(.stop 319 t08575 t08552))
(.left false 703125000000000000000000000
(.stop 255 t08206 t08552)
(.stop 319 t08207 t08552))))
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.left false 734375000000000000000000000
(.stop 319 t08208 t08551)
(.stop 319 t08209 t08551))
(.left false 734375000000000000000000000
(.stop 255 t08210 t08551)
(.stop 255 t08211 t08551)))
(.left true 779667053222656250000000000
(.left false 734375000000000000000000000
(.stop 359 t08208 t08552)
(.stop 359 t08209 t08552))
(.left false 734375000000000000000000000
(.stop 319 t08210 t08552)
(.stop 359 t08211 t08552)))))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t08202 t08551)
(.stop 159 t08203 t08551))
(.left true 840030822753906250000000000
(.stop 359 t08202 t08552)
(.stop 191 t08203 t08552)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.left false 734375000000000000000000000
(.stop 255 t08214 t08551)
(.stop 255 t08215 t08551))
(.stop 255 t08205 t08551))
(.left true 840030822753906250000000000
(.left false 734375000000000000000000000
(.stop 255 t08214 t08552)
(.stop 319 t08215 t08552))
(.stop 255 t08205 t08552)))))
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t08179 t08473)
(.stop 191 t08180 t08473))
(.left false 718750000000000000000000000
(.stop 191 t08179 t08474)
(.stop 255 t08180 t08474)))
(.right false 463750000000000000000000000
(.stop 255 t08571 t08473)
(.left false 718750000000000000000000000
(.stop 127 t08181 t08474)
(.stop 159 t08182 t08474))))))
(.left false 687500000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t08216 t07969)
(.stop 159 t08217 t07969))
(.stop 127 t08176 t07970))
(.left false 656250000000000000000000000
(.stop 95 t08576 t07968)
(.stop 127 t08577 t07968)))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t08183 t08551)
(.stop 159 t08183 t08552))
(.right false 463750000000000000000000000
(.stop 191 t08184 t08551)
(.stop 255 t08184 t08552)))
(.stop 191 t08572 t07970))
(.right true 76250000000000000000000000
(.stop 191 t08185 t07969)
(.stop 95 t08185 t07970))))))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t08220 t07958)
(.stop 47 t08221 t07958))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t08222 t08420)
(.stop 127 t08222 t07962))
(.stop 47 t08223 t07958)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t08220 t07968)
(.stop 47 t08221 t07968))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.stop 127 t08578 t07968)
(.stop 63 t08579 t07968))
(.stop 63 t08223 t07968)))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t08224 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08224 t07954)
(.stop 127 t08224 t07955)))
(.left false 875000000000000000000000000
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 159 t08225 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08226 t08459)
(.right true 102812500000000000000000000
(.stop 95 t08226 t08580)
(.stop 95 t08226 t08581))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08225 t07954)
(.stop 95 t08226 t07954))
(.left true 228847656250000000000000000
(.stop 127 t08225 t07955)
(.right true 102812500000000000000000000
(.stop 95 t08226 t08514)
(.stop 127 t08226 t08515)))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08227 t08459)
(.left true 228847656250000000000000000
(.stop 95 t08228 t08460)
(.stop 159 t08229 t08460)))
(.right true 76250000000000000000000000
(.stop 127 t08227 t07954)
(.left true 228847656250000000000000000
(.stop 95 t08228 t07955)
(.right true 102812500000000000000000000
(.stop 95 t08229 t08514)
(.stop 127 t08229 t08515)))))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08224 t07956)
(.right true 102812500000000000000000000
(.stop 95 t08224 t08451)
(.stop 95 t08224 t08452)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08225 t07956)
(.stop 127 t08226 t07956))
(.left true 228847656250000000000000000
(.stop 319 t08225 t07957)
(.right true 102812500000000000000000000
(.stop 127 t08226 t08451)
(.right false 165625000000000000000000000
(.stop 127 t08226 t08582)
(.stop 127 t08226 t08583)))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08228 t07956)
(.stop 95 t08229 t07956))
(.left true 228847656250000000000000000
(.stop 159 t08228 t07957)
(.right true 102812500000000000000000000
(.stop 95 t08229 t08451)
(.stop 159 t08229 t08452))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08224 t07952)
(.right true 102812500000000000000000000
(.stop 95 t08224 t07973)
(.stop 127 t08224 t07974)))
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08225 t07952)
(.right true 102812500000000000000000000
(.stop 95 t08225 t07973)
(.stop 127 t08225 t07974)))
(.right true 76250000000000000000000000
(.stop 127 t08226 t07952)
(.right true 102812500000000000000000000
(.stop 127 t08226 t07973)
(.left true 291625976562500000000000000
(.stop 127 t08584 t07974)
(.stop 127 t08585 t07974)))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t08228 t07952)
(.stop 95 t08229 t07952))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t08228 t07973)
(.stop 95 t08228 t07974))
(.right true 102812500000000000000000000
(.stop 127 t08229 t07973)
(.stop 159 t08229 t07974))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08224 t07959)
(.right true 102812500000000000000000000
(.stop 95 t08224 t08475)
(.stop 127 t08224 t08476)))
(.right true 76250000000000000000000000
(.stop 95 t08224 t07964)
(.right true 102812500000000000000000000
(.stop 95 t08224 t08477)
(.stop 127 t08224 t08478))))
(.right false 331250000000000000000000000
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08225 t07959)
(.right true 102812500000000000000000000
(.stop 95 t08225 t08475)
(.stop 127 t08225 t08476)))
(.right true 76250000000000000000000000
(.stop 127 t08226 t07959)
(.right true 102812500000000000000000000
(.stop 127 t08226 t08475)
(.left true 291625976562500000000000000
(.stop 127 t08584 t08476)
(.stop 127 t08585 t08476)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08228 t07959)
(.stop 159 t08228 t07960))
(.right true 76250000000000000000000000
(.stop 127 t08229 t07959)
(.right true 102812500000000000000000000
(.stop 127 t08229 t08475)
(.stop 159 t08229 t08476)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08230 t07964)
(.left false 875000000000000000000000000
(.stop 159 t08225 t07965)
(.stop 159 t08228 t07965)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08226 t07964)
(.right true 102812500000000000000000000
(.stop 127 t08226 t08477)
(.stop 255 t08226 t08478)))
(.right true 76250000000000000000000000
(.stop 127 t08229 t07964)
(.right true 102812500000000000000000000
(.stop 127 t08229 t08477)
(.stop 159 t08229 t08478)))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08224 t07969)
(.right true 102812500000000000000000000
(.stop 127 t08224 t07979)
(.right false 463750000000000000000000000
(.stop 127 t08224 t08525)
(.stop 127 t08224 t08542))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08230 t07969)
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08225 t07979)
(.stop 159 t08225 t07980))
(.right true 102812500000000000000000000
(.stop 95 t08228 t07979)
(.stop 127 t08228 t07980))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t08226 t07969)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t08584 t07979)
(.stop 127 t08584 t07980))
(.right true 102812500000000000000000000
(.stop 127 t08585 t07979)
(.stop 191 t08585 t07980))))
(.right true 76250000000000000000000000
(.stop 127 t08229 t07969)
(.right true 102812500000000000000000000
(.stop 127 t08229 t07979)
(.right false 463750000000000000000000000
(.stop 159 t08229 t08525)
(.stop 159 t08229 t08542)))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08231 t08459)
(.stop 127 t08234 t08459))
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 127 t08586 t08460)
(.stop 127 t08587 t08460))
(.left false 812500000000000000000000000
(.stop 127 t08232 t08460)
(.stop 127 t08233 t08460))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08231 t07954)
(.stop 159 t08234 t07954))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t08231 t08514)
(.stop 127 t08231 t08515))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t08232 t08514)
(.stop 95 t08232 t08515))
(.right true 102812500000000000000000000
(.stop 95 t08233 t08514)
(.stop 95 t08233 t08515))))))
(.right false 66250000000000000000000000
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t08235 t08459)
(.stop 127 t08235 t08460))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08237 t08459)
(.left false 781250000000000000000000000
(.stop 127 t08241 t08459)
(.stop 127 t08242 t08459)))
(.right true 102812500000000000000000000
(.stop 127 t08588 t08580)
(.stop 95 t08588 t08581))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t08236 t08459)
(.stop 127 t08236 t08460))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08245 t08459)
(.left false 843750000000000000000000000
(.stop 127 t08246 t08459)
(.stop 127 t08247 t08459)))
(.right true 102812500000000000000000000
(.stop 127 t08589 t08580)
(.stop 95 t08589 t08581)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t08235 t07954)
(.stop 159 t08236 t07954))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08235 t08514)
(.stop 95 t08235 t08515))
(.right true 102812500000000000000000000
(.stop 127 t08236 t08514)
(.stop 95 t08236 t08515))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 99375000000000000000000000
(.stop 127 t08237 t08590)
(.stop 159 t08237 t08591))
(.left false 781250000000000000000000000
(.stop 255 t08241 t07954)
(.right false 99375000000000000000000000
(.stop 127 t08242 t08590)
(.stop 159 t08242 t08591))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08237 t08514)
(.stop 127 t08238 t08514))
(.stop 95 t08588 t08515)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08245 t07954)
(.left false 843750000000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t08246 t08590)
(.stop 159 t08246 t08591))
(.stop 255 t08247 t07954)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08245 t08514)
(.stop 127 t08592 t08514))
(.stop 95 t08589 t08515)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08231 t07956)
(.left false 812500000000000000000000000
(.stop 127 t08232 t07956)
(.stop 127 t08233 t07956)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08231 t08451)
(.left false 812500000000000000000000000
(.stop 127 t08586 t08452)
(.stop 127 t08587 t08452)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08232 t08451)
(.stop 127 t08232 t08452))
(.right true 102812500000000000000000000
(.stop 127 t08233 t08451)
(.stop 127 t08233 t08452)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08231 t07952)
(.left false 812500000000000000000000000
(.stop 127 t08232 t07952)
(.stop 127 t08233 t07952)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08231 t07973)
(.left false 812500000000000000000000000
(.stop 127 t08586 t07974)
(.stop 127 t08587 t07974)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08232 t07973)
(.stop 159 t08232 t07974))
(.right true 102812500000000000000000000
(.stop 127 t08233 t07973)
(.stop 127 t08233 t07974))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08235 t08534)
(.stop 191 t08235 t08535))
(.right false 165625000000000000000000000
(.stop 159 t08236 t08534)
(.stop 159 t08236 t08535)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t08235 t08451)
(.stop 127 t08235 t08452))
(.right true 102812500000000000000000000
(.stop 159 t08236 t08451)
(.stop 127 t08236 t08452))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 165625000000000000000000000
(.stop 159 t08237 t08534)
(.stop 191 t08237 t08535))
(.left false 781250000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08241 t08534)
(.stop 191 t08241 t08535))
(.right false 165625000000000000000000000
(.stop 159 t08242 t08534)
(.stop 191 t08242 t08535))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08237 t08451)
(.stop 159 t08238 t08451))
(.stop 95 t08588 t08452)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 165625000000000000000000000
(.stop 159 t08245 t08534)
(.stop 191 t08245 t08535))
(.right false 165625000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t08246 t08534)
(.stop 159 t08247 t08534))
(.left false 843750000000000000000000000
(.stop 191 t08246 t08535)
(.stop 191 t08247 t08535))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08589 t08593)
(.stop 191 t08589 t08594))
(.stop 127 t08589 t08452)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08250 t07952)
(.stop 159 t08251 t07952))
(.stop 255 t08236 t07952))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t08235 t07973)
(.stop 127 t08235 t07974))
(.right true 102812500000000000000000000
(.stop 159 t08236 t07973)
(.stop 127 t08236 t07974))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 191 t08239 t07952)
(.stop 191 t08240 t07952))
(.left false 781250000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t08241 t08536)
(.stop 255 t08241 t08537))
(.right false 231875000000000000000000000
(.stop 191 t08242 t08536)
(.stop 255 t08242 t08537))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08237 t07973)
(.stop 159 t08238 t07973))
(.stop 127 t08588 t07974)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 191 t08273 t07952)
(.stop 159 t08274 t07952))
(.left false 843750000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t08246 t08536)
(.stop 255 t08246 t08537))
(.right false 231875000000000000000000000
(.stop 191 t08247 t08536)
(.stop 191 t08247 t08537))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08245 t07973)
(.stop 191 t08592 t07973))
(.stop 127 t08589 t07974))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t08595 t08459)
(.stop 127 t08596 t08459))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08597 t08460)
(.stop 127 t08259 t08460))
(.left true 446157226562500000000000000
(.stop 95 t08598 t08460)
(.stop 127 t08260 t08460))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08257 t07954)
(.stop 127 t08258 t07954))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08595 t08514)
(.left true 446157226562500000000000000
(.stop 95 t08597 t08515)
(.stop 95 t08259 t08515)))
(.right true 102812500000000000000000000
(.stop 127 t08596 t08514)
(.stop 159 t08596 t08515)))))
(.right false 66250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t08261 t08459)
(.stop 127 t08261 t08460))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08262 t08459)
(.left false 906250000000000000000000000
(.stop 127 t08264 t08459)
(.stop 127 t08265 t08459)))
(.right true 102812500000000000000000000
(.stop 127 t08599 t08580)
(.stop 95 t08599 t08581))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t08266 t08459)
(.stop 127 t08266 t08460))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08267 t08459)
(.stop 159 t08268 t08459))
(.right true 102812500000000000000000000
(.stop 127 t08600 t08580)
(.stop 95 t08600 t08581)))))
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t08261 t07954)
(.left true 693648681640625000000000000
(.stop 159 t08262 t07954)
(.right false 99375000000000000000000000
(.stop 159 t08263 t08590)
(.stop 191 t08263 t08591))))
(.left true 639321289062500000000000000
(.stop 127 t08266 t07954)
(.right false 99375000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08267 t08590)
(.stop 127 t08268 t08590))
(.left true 693648681640625000000000000
(.stop 127 t08267 t08591)
(.stop 159 t08268 t08591)))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08261 t08514)
(.stop 95 t08261 t08515))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08262 t08514)
(.stop 127 t08263 t08514))
(.stop 95 t08599 t08515)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08266 t08514)
(.stop 95 t08266 t08515))
(.right true 102812500000000000000000000
(.stop 159 t08600 t08514)
(.stop 95 t08600 t08515)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t08257 t07956)
(.stop 159 t08258 t07956))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08257 t08451)
(.left false 937500000000000000000000000
(.stop 127 t08259 t08451)
(.stop 95 t08260 t08451)))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08597 t08452)
(.stop 127 t08259 t08452))
(.left true 446157226562500000000000000
(.stop 95 t08598 t08452)
(.stop 127 t08260 t08452)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08257 t07952)
(.stop 159 t08258 t07952))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08257 t07973)
(.stop 191 t08258 t07973))
(.left true 446157226562500000000000000
(.stop 159 t08257 t07974)
(.left false 937500000000000000000000000
(.stop 127 t08259 t07974)
(.stop 127 t08260 t07974))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 159 t08261 t07956)
(.stop 159 t08266 t07956))
(.left false 937500000000000000000000000
(.right false 165625000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08262 t08534)
(.stop 255 t08263 t08534))
(.left true 693648681640625000000000000
(.stop 159 t08262 t08535)
(.stop 319 t08263 t08535)))
(.right false 165625000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08267 t08534)
(.stop 159 t08268 t08534))
(.left true 693648681640625000000000000
(.stop 127 t08267 t08535)
(.stop 191 t08268 t08535)))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08261 t08451)
(.stop 127 t08261 t08452))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08599 t08593)
(.stop 159 t08599 t08594))
(.stop 127 t08599 t08452)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08266 t08451)
(.stop 127 t08266 t08452))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t08600 t08593)
(.stop 159 t08600 t08594))
(.stop 127 t08600 t08452)))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 191 t08261 t07952)
(.stop 159 t08266 t07952))
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08262 t07952)
(.left false 906250000000000000000000000
(.stop 255 t08264 t07952)
(.stop 191 t08265 t07952)))
(.left true 693648681640625000000000000
(.stop 159 t08267 t07952)
(.left false 968750000000000000000000000
(.stop 191 t08269 t07952)
(.stop 159 t08270 t07952)))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 159 t08261 t07973)
(.stop 127 t08261 t07974))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08262 t07973)
(.stop 159 t08263 t07973))
(.stop 127 t08599 t07974)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08266 t07973)
(.stop 127 t08266 t07974))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t08267 t07973)
(.stop 159 t08268 t07973))
(.stop 127 t08600 t07974)))))))))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08231 t07959)
(.left false 812500000000000000000000000
(.stop 127 t08232 t07959)
(.stop 127 t08233 t07959)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08231 t08475)
(.stop 255 t08231 t08476))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08232 t08475)
(.stop 159 t08232 t08476))
(.right true 102812500000000000000000000
(.stop 127 t08233 t08475)
(.stop 159 t08233 t08476)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t08231 t07964)
(.right true 102812500000000000000000000
(.stop 127 t08231 t08477)
(.stop 191 t08231 t08478)))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t08232 t07964)
(.stop 127 t08233 t07964))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t08232 t08477)
(.stop 159 t08232 t08478))
(.right true 102812500000000000000000000
(.stop 127 t08233 t08477)
(.stop 159 t08233 t08478))))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t08250 t07959)
(.stop 191 t08251 t07959))
(.stop 255 t08236 t07959))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t08235 t08475)
(.stop 159 t08235 t08476))
(.right true 102812500000000000000000000
(.stop 191 t08236 t08475)
(.stop 159 t08236 t08476))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 191 t08239 t07959)
(.stop 191 t08240 t07959))
(.left false 781250000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08252 t07959)
(.stop 319 t08253 t07959))
(.left true 721717834472656250000000000
(.stop 191 t08254 t07959)
(.stop 319 t08255 t07959))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08237 t08475)
(.stop 191 t08238 t08475))
(.stop 159 t08588 t08476)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 359 t08245 t07959)
(.left false 843750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08601 t07959)
(.stop 255 t08602 t07959))
(.stop 319 t08247 t07959)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08245 t08475)
(.stop 191 t08592 t08475))
(.stop 159 t08589 t08476)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08250 t07964)
(.stop 191 t08251 t07964))
(.stop 319 t08236 t07964))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 319 t08235 t08477)
(.stop 191 t08235 t08478))
(.right true 102812500000000000000000000
(.stop 255 t08236 t08477)
(.stop 159 t08236 t08478))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 255 t08239 t07964)
(.stop 255 t08240 t07964))
(.left false 781250000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08252 t07964)
(.stop 319 t08253 t07964))
(.left true 721717834472656250000000000
(.stop 255 t08254 t07964)
(.stop 319 t08255 t07964))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08237 t08477)
(.stop 255 t08238 t08477))
(.stop 159 t08588 t08478)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 359 t08245 t07964)
(.left false 843750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t08601 t07964)
(.stop 255 t08602 t07964))
(.stop 319 t08247 t07964)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08245 t08477)
(.stop 255 t08592 t08477))
(.stop 191 t08589 t08478)))))))
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08257 t07959)
(.stop 191 t08258 t07959))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08257 t08475)
(.stop 159 t08257 t08476))
(.right true 102812500000000000000000000
(.stop 191 t08258 t08475)
(.left false 937500000000000000000000000
(.stop 127 t08259 t08476)
(.stop 127 t08260 t08476)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08257 t07964)
(.stop 191 t08258 t07964))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t08257 t08477)
(.stop 159 t08257 t08478))
(.left false 937500000000000000000000000
(.stop 191 t08259 t07965)
(.stop 159 t08260 t07965)))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t08261 t07959)
(.stop 159 t08266 t07959))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t08261 t08475)
(.stop 127 t08261 t08476))
(.right true 102812500000000000000000000
(.stop 127 t08266 t08475)
(.stop 127 t08266 t08476))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08262 t07959)
(.left false 906250000000000000000000000
(.stop 255 t08264 t07959)
(.stop 255 t08265 t07959)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08262 t08475)
(.stop 191 t08263 t08475))
(.stop 159 t08599 t08476)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08267 t07959)
(.stop 319 t08268 t07959))
(.right true 102812500000000000000000000
(.stop 319 t08600 t08475)
(.stop 127 t08600 t08476)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t08261 t07964)
(.stop 191 t08266 t07964))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t08261 t08477)
(.stop 127 t08261 t08478))
(.right true 102812500000000000000000000
(.stop 159 t08266 t08477)
(.stop 127 t08266 t08478))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08262 t07964)
(.left false 906250000000000000000000000
(.stop 255 t08264 t07964)
(.stop 255 t08265 t07964)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t08262 t08477)
(.stop 191 t08263 t08477))
(.stop 159 t08599 t08478)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08267 t07964)
(.stop 319 t08268 t07964))
(.right true 102812500000000000000000000
(.stop 319 t08600 t08477)
(.stop 159 t08600 t08478))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t08231 t07969)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t08231 t08524)
(.stop 191 t08231 t08525))
(.left false 812500000000000000000000000
(.stop 159 t08586 t08474)
(.stop 159 t08587 t08474))))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t08232 t07969)
(.stop 159 t08233 t07969))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t08232 t08524)
(.stop 159 t08232 t08525))
(.right true 102812500000000000000000000
(.stop 159 t08232 t08541)
(.stop 191 t08232 t08542)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t08233 t08524)
(.stop 159 t08233 t08525))
(.stop 255 t08233 t08474)))))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t08250 t07969)
(.right false 463750000000000000000000000
(.stop 191 t08251 t08551)
(.stop 191 t08251 t08552)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08250 t08524)
(.stop 191 t08251 t08524))
(.stop 255 t08235 t08525))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08250 t08541)
(.stop 191 t08251 t08541))
(.stop 255 t08235 t08542))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08271 t07969)
(.stop 255 t08272 t07969))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t08236 t08524)
(.stop 191 t08236 t08525))
(.right true 102812500000000000000000000
(.stop 255 t08236 t08541)
(.stop 191 t08236 t08542)))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t08239 t08551)
(.stop 255 t08240 t08551))
(.left false 781250000000000000000000000
(.stop 255 t08239 t08552)
(.stop 255 t08240 t08552)))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08252 t08551)
(.stop 359 t08253 t08551))
(.left true 721717834472656250000000000
(.stop 255 t08252 t08552)
(.left false 765625000000000000000000000
(.stop 319 t08603 t08552)
(.stop 319 t08604 t08552))))
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08254 t08551)
(.stop 319 t08255 t08551))
(.left true 721717834472656250000000000
(.stop 255 t08254 t08552)
(.stop 319 t08255 t08552)))))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t08237 t08524)
(.stop 159 t08237 t08525))
(.right true 102812500000000000000000000
(.stop 319 t08238 t08524)
(.stop 159 t08238 t08525)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t08237 t08541)
(.stop 159 t08237 t08542))
(.right true 102812500000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t08241 t08541)
(.stop 191 t08242 t08541))
(.stop 159 t08238 t08542)))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 359 t08245 t08551)
(.stop 359 t08245 t08552))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t08601 t08551)
(.stop 319 t08602 t08551))
(.left true 721717834472656250000000000
(.stop 255 t08601 t08552)
(.stop 319 t08602 t08552)))
(.right false 463750000000000000000000000
(.stop 319 t08247 t08551)
(.stop 319 t08247 t08552))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08245 t08524)
(.stop 255 t08592 t08524))
(.stop 191 t08589 t08525))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t08245 t08541)
(.stop 159 t08245 t08542))
(.right true 102812500000000000000000000
(.stop 319 t08592 t08541)
(.stop 159 t08592 t08542))))))))
(.left true 537910156250000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t08257 t07969)
(.left false 937500000000000000000000000
(.stop 159 t08259 t07969)
(.stop 127 t08260 t07969)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t08257 t07979)
(.stop 255 t08257 t07980))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t08259 t08473)
(.stop 159 t08259 t08474))
(.right false 463750000000000000000000000
(.stop 159 t08260 t08473)
(.stop 159 t08260 t08474)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t08281 t07969)
(.stop 255 t08282 t07969))
(.stop 255 t08266 t07969))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t08261 t08524)
(.stop 159 t08261 t08525))
(.right true 102812500000000000000000000
(.stop 191 t08261 t08541)
(.stop 159 t08261 t08542)))
(.right false 463750000000000000000000000
(.stop 255 t08266 t08473)
(.stop 255 t08266 t08474))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 255 t08262 t08551)
(.stop 255 t08262 t08552))
(.right false 463750000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t08264 t08551)
(.stop 255 t08265 t08551))
(.left false 906250000000000000000000000
(.stop 255 t08264 t08552)
(.stop 255 t08265 t08552))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t08262 t08524)
(.stop 191 t08263 t08524))
(.stop 191 t08599 t08525))
(.left true 693648681640625000000000000
(.stop 255 t08262 t08474)
(.right true 102812500000000000000000000
(.stop 255 t08263 t08541)
(.stop 159 t08263 t08542)))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t08267 t07969)
(.right false 463750000000000000000000000
(.stop 319 t08268 t08551)
(.stop 319 t08268 t08552)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 319 t08600 t08524)
(.stop 159 t08600 t08525))
(.right true 102812500000000000000000000
(.stop 359 t08600 t08541)
(.stop 159 t08600 t08542))))))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 127 t08285 t08459)
(.stop 159 t08286 t08459))
(.left false 781250000000000000000000000
(.stop 127 t08287 t08459)
(.stop 127 t08288 t08459)))
(.left true 809547119140625000000000000
(.stop 127 t08605 t08460)
(.stop 95 t08606 t08460)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t08285 t08590)
(.stop 159 t08285 t08591))
(.right false 99375000000000000000000000
(.stop 159 t08286 t08590)
(.stop 159 t08286 t08591)))
(.left false 781250000000000000000000000
(.stop 191 t08287 t07954)
(.right false 99375000000000000000000000
(.stop 127 t08288 t08590)
(.stop 159 t08288 t08591))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 95 t08605 t08514)
(.stop 95 t08605 t08515))
(.stop 127 t08606 t07955))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 95 t08289 t08459)
(.stop 127 t08290 t08459))
(.stop 95 t08291 t08459))
(.stop 95 t08607 t08460))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 127 t08289 t07954)
(.stop 127 t08290 t07954))
(.stop 127 t08291 t07954))
(.stop 127 t08607 t07955))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t08292 t08459)
(.stop 159 t08293 t08459))
(.left false 843750000000000000000000000
(.stop 159 t08294 t08459)
(.stop 159 t08295 t08459)))
(.left true 809547119140625000000000000
(.stop 127 t08608 t08460)
(.stop 127 t08609 t08460)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t08292 t08590)
(.stop 159 t08292 t08591))
(.right false 99375000000000000000000000
(.stop 159 t08293 t08590)
(.stop 159 t08293 t08591)))
(.left false 843750000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t08294 t08590)
(.stop 159 t08294 t08591))
(.right false 99375000000000000000000000
(.stop 159 t08295 t08590)
(.stop 159 t08295 t08591))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08608 t08514)
(.stop 95 t08609 t08514))
(.stop 95 t08610 t08515))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 127 t08296 t08459)
(.stop 127 t08297 t08459))
(.stop 127 t08611 t08459))
(.stop 127 t08612 t08460))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 159 t08296 t07954)
(.stop 159 t08297 t07954))
(.stop 159 t08611 t07954))
(.left true 935103759765625000000000000
(.stop 95 t08613 t07955)
(.stop 95 t08611 t07955))))))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08285 t08534)
(.stop 191 t08285 t08535))
(.right false 165625000000000000000000000
(.stop 191 t08286 t08534)
(.stop 191 t08286 t08535)))
(.left false 781250000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08287 t08534)
(.stop 191 t08287 t08535))
(.right false 165625000000000000000000000
(.stop 159 t08288 t08534)
(.stop 191 t08288 t08535))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08605 t08451)
(.stop 127 t08606 t08451))
(.stop 95 t08614 t08452)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t08285 t08536)
(.stop 255 t08285 t08537))
(.right false 231875000000000000000000000
(.stop 255 t08286 t08536)
(.stop 319 t08286 t08537)))
(.left false 781250000000000000000000000
(.left true 840030822753906250000000000
(.stop 255 t08308 t07952)
(.stop 191 t08309 t07952))
(.right false 231875000000000000000000000
(.stop 255 t08288 t08536)
(.stop 319 t08288 t08537))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t08605 t07973)
(.stop 127 t08606 t07973))
(.stop 95 t08614 t07974))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 159 t08289 t07956)
(.stop 159 t08290 t07956))
(.stop 127 t08291 t07956))
(.left true 935103759765625000000000000
(.stop 95 t08615 t07957)
(.stop 95 t08291 t07957)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 159 t08289 t07952)
(.stop 191 t08290 t07952))
(.stop 159 t08291 t07952))
(.left true 935103759765625000000000000
(.stop 127 t08615 t07953)
(.stop 95 t08291 t07953)))))
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t08292 t08534)
(.stop 255 t08292 t08535))
(.right false 165625000000000000000000000
(.stop 191 t08293 t08534)
(.stop 255 t08293 t08535)))
(.left false 843750000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t08294 t08534)
(.stop 191 t08294 t08535))
(.right false 165625000000000000000000000
(.stop 191 t08295 t08534)
(.stop 191 t08295 t08535))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t08608 t08451)
(.stop 127 t08609 t08451))
(.stop 95 t08610 t08452)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 191 t08296 t07956)
(.right false 165625000000000000000000000
(.stop 159 t08297 t08534)
(.stop 159 t08297 t08535)))
(.stop 191 t08611 t07956))
(.left true 935103759765625000000000000
(.stop 127 t08613 t07957)
(.stop 95 t08611 t07957))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 231875000000000000000000000
(.stop 319 t08292 t08536)
(.stop 359 t08292 t08537))
(.right false 231875000000000000000000000
(.stop 255 t08293 t08536)
(.stop 319 t08293 t08537)))
(.left false 843750000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t08294 t08536)
(.stop 319 t08294 t08537))
(.right false 231875000000000000000000000
(.stop 255 t08295 t08536)
(.stop 255 t08295 t08537))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t08608 t07973)
(.stop 159 t08609 t07973))
(.stop 127 t08610 t07974)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 255 t08296 t07952)
(.stop 255 t08297 t07952))
(.stop 191 t08611 t07952))
(.left true 935103759765625000000000000
(.stop 127 t08613 t07953)
(.stop 95 t08611 t07953)))))))
(.left false 812500000000000000000000000
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.stop 127 t08342 t07948)
(.right true 76250000000000000000000000
(.stop 95 t08342 t07954)
(.stop 63 t08342 t07955)))
(.stop 63 t08345 t08416))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t08342 t07956)
(.stop 63 t08342 t07957))
(.right true 76250000000000000000000000
(.stop 127 t08342 t07952)
(.stop 63 t08342 t07953)))
(.stop 63 t08345 t08418)))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t08616 t07948)
(.stop 127 t08617 t07948))
(.right true 76250000000000000000000000
(.stop 127 t08346 t07954)
(.stop 63 t08346 t07955)))
(.stop 63 t08349 t08416))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08346 t07956)
(.stop 63 t08346 t07957))
(.right true 76250000000000000000000000
(.stop 159 t08346 t07952)
(.stop 95 t08346 t07953)))
(.stop 63 t08349 t08418)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.left true 779667053222656250000000000
(.right false 298125000000000000000000000
(.stop 255 t08302 t08618)
(.stop 255 t08302 t08619))
(.stop 319 t08303 t07959))
(.left true 779667053222656250000000000
(.right false 298125000000000000000000000
(.stop 255 t08304 t08618)
(.stop 255 t08304 t08619))
(.right false 298125000000000000000000000
(.stop 255 t08305 t08618)
(.stop 255 t08305 t08619))))
(.left false 781250000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t08308 t07959)
(.stop 191 t08309 t07959))
(.left true 840030822753906250000000000
(.right false 298125000000000000000000000
(.stop 255 t08310 t08618)
(.stop 255 t08310 t08619))
(.stop 255 t08311 t07959))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 191 t08605 t08475)
(.stop 95 t08605 t08476))
(.right true 102812500000000000000000000
(.stop 159 t08606 t08475)
(.stop 95 t08606 t08476))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.left true 779667053222656250000000000
(.left false 765625000000000000000000000
(.stop 319 t08324 t07964)
(.stop 319 t08325 t07964))
(.left false 765625000000000000000000000
(.stop 255 t08326 t07964)
(.stop 255 t08327 t07964)))
(.left true 779667053222656250000000000
(.left false 796875000000000000000000000
(.stop 319 t08328 t07964)
(.stop 319 t08329 t07964))
(.left false 796875000000000000000000000
(.stop 319 t08330 t07964)
(.stop 319 t08331 t07964))))
(.left false 781250000000000000000000000
(.left true 840030822753906250000000000
(.stop 359 t08308 t07964)
(.stop 255 t08309 t07964))
(.left true 840030822753906250000000000
(.left false 796875000000000000000000000
(.stop 255 t08332 t07964)
(.stop 255 t08333 t07964))
(.stop 255 t08311 t07964))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 255 t08605 t08477)
(.stop 127 t08605 t08478))
(.left false 781250000000000000000000000
(.stop 159 t08287 t07965)
(.stop 159 t08288 t07965)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.left true 779667053222656250000000000
(.stop 359 t08314 t07959)
(.right false 298125000000000000000000000
(.stop 255 t08315 t08618)
(.stop 255 t08315 t08619)))
(.left true 779667053222656250000000000
(.stop 319 t08316 t07959)
(.stop 319 t08317 t07959)))
(.left false 843750000000000000000000000
(.left true 840030822753906250000000000
(.stop 359 t08318 t07959)
(.stop 255 t08319 t07959))
(.left true 840030822753906250000000000
(.stop 319 t08320 t07959)
(.stop 255 t08321 t07959))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t08608 t08475)
(.stop 159 t08609 t08475))
(.stop 127 t08610 t08476)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.left true 779667053222656250000000000
(.stop 359 t08314 t07964)
(.left false 828125000000000000000000000
(.stop 319 t08620 t07964)
(.stop 255 t08621 t07964)))
(.left true 779667053222656250000000000
(.stop 319 t08316 t07964)
(.stop 319 t08317 t07964)))
(.left false 843750000000000000000000000
(.left true 840030822753906250000000000
(.left false 828125000000000000000000000
(.stop 255 t08622 t07964)
(.stop 255 t08623 t07964))
(.stop 319 t08319 t07964))
(.left true 840030822753906250000000000
(.stop 319 t08320 t07964)
(.stop 255 t08321 t07964))))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 191 t08608 t08477)
(.stop 127 t08608 t08478))
(.right true 102812500000000000000000000
(.stop 191 t08609 t08477)
(.stop 95 t08609 t08478))))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 159 t08289 t07959)
(.stop 191 t08290 t07959))
(.stop 159 t08291 t07959))
(.left true 935103759765625000000000000
(.stop 127 t08615 t07960)
(.stop 95 t08291 t07960)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.stop 191 t08289 t07964)
(.stop 255 t08290 t07964))
(.stop 159 t08291 t07964))
(.left true 935103759765625000000000000
(.stop 127 t08615 t07965)
(.stop 95 t08291 t07965))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 255 t08296 t07959)
(.stop 255 t08297 t07959))
(.stop 255 t08611 t07959))
(.left true 935103759765625000000000000
(.stop 159 t08613 t07960)
(.stop 95 t08611 t07960)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.stop 319 t08296 t07964)
(.stop 319 t08297 t07964))
(.stop 255 t08611 t07964))
(.left true 935103759765625000000000000
(.stop 159 t08613 t07965)
(.stop 95 t08611 t07965))))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.left false 765625000000000000000000000
(.stop 319 t08324 t08551)
(.stop 319 t08325 t08551))
(.left false 765625000000000000000000000
(.stop 319 t08326 t08551)
(.stop 319 t08327 t08551)))
(.left true 779667053222656250000000000
(.left false 765625000000000000000000000
(.right false 496875000000000000000000000
(.stop 319 t08324 t08624)
(.stop 319 t08324 t08625))
(.stop 359 t08325 t08552))
(.left false 765625000000000000000000000
(.stop 359 t08326 t08552)
(.stop 359 t08327 t08552))))
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.left false 796875000000000000000000000
(.stop 319 t08328 t08551)
(.stop 319 t08329 t08551))
(.left false 796875000000000000000000000
(.stop 319 t08330 t08551)
(.stop 319 t08331 t08551)))
(.left true 779667053222656250000000000
(.left false 796875000000000000000000000
(.stop 319 t08328 t08552)
(.stop 319 t08329 t08552))
(.left false 796875000000000000000000000
(.stop 359 t08330 t08552)
(.stop 319 t08331 t08552)))))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.left false 765625000000000000000000000
(.stop 255 t08322 t08551)
(.stop 319 t08323 t08551))
(.stop 255 t08309 t08551))
(.left true 840030822753906250000000000
(.left false 765625000000000000000000000
(.stop 319 t08322 t08552)
(.stop 319 t08323 t08552))
(.stop 319 t08309 t08552)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.left false 796875000000000000000000000
(.stop 319 t08332 t08551)
(.stop 319 t08333 t08551))
(.stop 319 t08311 t08551))
(.left true 840030822753906250000000000
(.left false 796875000000000000000000000
(.stop 319 t08332 t08552)
(.stop 319 t08333 t08552))
(.stop 359 t08311 t08552)))))
(.left true 809547119140625000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t08605 t08524)
(.stop 127 t08605 t08525))
(.left false 781250000000000000000000000
(.stop 255 t08285 t08474)
(.stop 255 t08286 t08474)))
(.right false 463750000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t08287 t08473)
(.stop 159 t08288 t08473))
(.left false 781250000000000000000000000
(.stop 159 t08287 t08474)
(.stop 159 t08288 t08474)))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.stop 359 t08314 t08551)
(.left false 828125000000000000000000000
(.stop 319 t08620 t08551)
(.stop 319 t08621 t08551)))
(.left true 779667053222656250000000000
(.left false 828125000000000000000000000
(.stop 319 t08626 t08552)
(.stop 255 t08627 t08552))
(.left false 828125000000000000000000000
(.stop 319 t08620 t08552)
(.stop 319 t08621 t08552))))
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.stop 319 t08316 t08551)
(.stop 319 t08317 t08551))
(.left true 779667053222656250000000000
(.stop 319 t08316 t08552)
(.stop 319 t08317 t08552))))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.left false 828125000000000000000000000
(.stop 255 t08622 t08551)
(.stop 255 t08623 t08551))
(.stop 319 t08319 t08551))
(.left true 840030822753906250000000000
(.left false 828125000000000000000000000
(.stop 319 t08622 t08552)
(.stop 255 t08623 t08552))
(.stop 359 t08319 t08552)))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 319 t08320 t08551)
(.stop 319 t08321 t08551))
(.left true 840030822753906250000000000
(.stop 319 t08320 t08552)
(.stop 319 t08321 t08552)))))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 255 t08608 t08524)
(.stop 127 t08608 t08525))
(.left false 843750000000000000000000000
(.stop 159 t08294 t08473)
(.stop 159 t08295 t08473)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 255 t08608 t08541)
(.stop 127 t08608 t08542))
(.left false 843750000000000000000000000
(.stop 191 t08294 t08474)
(.stop 159 t08295 t08474))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08289 t08551)
(.stop 255 t08289 t08552))
(.right false 463750000000000000000000000
(.stop 255 t08290 t08551)
(.stop 359 t08290 t08552)))
(.left false 781250000000000000000000000
(.stop 127 t08334 t07969)
(.stop 159 t08335 t07969)))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.stop 159 t08615 t08473)
(.stop 159 t08615 t08474))
(.stop 127 t08291 t07970)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t08296 t08551)
(.stop 359 t08296 t08552))
(.right false 463750000000000000000000000
(.stop 319 t08297 t08551)
(.stop 319 t08297 t08552)))
(.left false 843750000000000000000000000
(.stop 159 t08298 t07969)
(.stop 191 t08299 t07969)))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.stop 159 t08613 t08473)
(.stop 191 t08613 t08474))
(.stop 127 t08611 t07970))))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t08343 t08420)
(.stop 63 t08344 t08420))
(.left true 1070318603515625000000000000
(.stop 127 t08343 t07962)
(.stop 95 t08344 t07962)))
(.stop 63 t08345 t07958))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t08346 t07959)
(.stop 95 t08346 t07960))
(.left true 1070318603515625000000000000
(.stop 159 t08347 t07962)
(.stop 95 t08348 t07962)))
(.stop 95 t08349 t07958)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.left false 781250000000000000000000000
(.stop 127 t08628 t07968)
(.stop 127 t08629 t07968))
(.stop 95 t08344 t07968))
(.stop 63 t08345 t07968))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 127 t08347 t07969)
(.stop 95 t08347 t07970))
(.stop 95 t08348 t07968))
(.stop 95 t08349 t07968))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t08350 t08459)
(.stop 159 t08351 t08459))
(.left false 906250000000000000000000000
(.stop 159 t08352 t08459)
(.stop 127 t08353 t08459)))
(.left true 809547119140625000000000000
(.stop 127 t08630 t08460)
(.stop 127 t08631 t08460)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t08350 t08590)
(.stop 159 t08350 t08591))
(.right false 99375000000000000000000000
(.stop 127 t08351 t08590)
(.stop 159 t08351 t08591)))
(.left false 906250000000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t08352 t08590)
(.stop 159 t08352 t08591))
(.stop 255 t08353 t07954)))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08630 t08514)
(.stop 127 t08631 t08514))
(.stop 95 t08632 t08515))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 906250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t08354 t08459)
(.stop 95 t08356 t08459))
(.left true 935103759765625000000000000
(.stop 127 t08355 t08459)
(.stop 95 t08357 t08459)))
(.stop 159 t08633 t08460))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 159 t08354 t07954)
(.stop 159 t08355 t07954))
(.left false 906250000000000000000000000
(.stop 127 t08356 t07954)
(.stop 127 t08357 t07954)))
(.left false 906250000000000000000000000
(.stop 95 t08634 t07955)
(.stop 127 t08635 t07955)))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08358 t08459)
(.stop 127 t08359 t08459))
(.left true 809547119140625000000000000
(.stop 127 t08361 t08459)
(.stop 127 t08362 t08459)))
(.left false 968750000000000000000000000
(.stop 127 t08636 t08460)
(.stop 127 t08360 t08460)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08358 t07954)
(.stop 159 t08361 t07954))
(.left false 968750000000000000000000000
(.stop 159 t08359 t07954)
(.stop 159 t08362 t07954)))
(.right true 102812500000000000000000000
(.stop 159 t08637 t08514)
(.stop 95 t08637 t08515))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t08363 t08459)
(.stop 127 t08364 t08459))
(.left true 935103759765625000000000000
(.stop 127 t08366 t08459)
(.stop 127 t08367 t08459)))
(.left false 968750000000000000000000000
(.stop 95 t08638 t08460)
(.stop 95 t08365 t08460)))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 159 t08363 t07954)
(.stop 127 t08364 t07954))
(.left true 935103759765625000000000000
(.stop 127 t08366 t07954)
(.stop 127 t08367 t07954)))
(.left false 968750000000000000000000000
(.stop 127 t08638 t07955)
(.stop 127 t08365 t07955))))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t08350 t08534)
(.stop 159 t08351 t08534))
(.left false 906250000000000000000000000
(.stop 191 t08350 t08535)
(.stop 191 t08351 t08535)))
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08352 t08534)
(.stop 191 t08352 t08535))
(.right false 165625000000000000000000000
(.stop 159 t08353 t08534)
(.stop 159 t08353 t08535))))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t08630 t08451)
(.stop 127 t08631 t08451))
(.stop 95 t08632 t08452)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08354 t08534)
(.stop 159 t08354 t08535))
(.right false 165625000000000000000000000
(.stop 159 t08355 t08534)
(.stop 159 t08355 t08535)))
(.left false 906250000000000000000000000
(.stop 127 t08356 t07956)
(.stop 127 t08357 t07956)))
(.right true 102812500000000000000000000
(.stop 159 t08633 t08451)
(.stop 95 t08633 t08452))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.right false 165625000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t08358 t08534)
(.stop 127 t08361 t08534))
(.left false 968750000000000000000000000
(.stop 159 t08358 t08535)
(.stop 159 t08361 t08535)))
(.left false 968750000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t08359 t08534)
(.stop 159 t08359 t08535))
(.stop 191 t08362 t07956)))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t08639 t08451)
(.stop 127 t08640 t08451))
(.stop 95 t08637 t08452)))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.left true 935103759765625000000000000
(.stop 191 t08363 t07956)
(.stop 127 t08364 t07956))
(.left true 935103759765625000000000000
(.stop 159 t08366 t07956)
(.stop 127 t08367 t07956)))
(.right true 102812500000000000000000000
(.stop 191 t08641 t08451)
(.stop 95 t08641 t08452)))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t08350 t08536)
(.stop 255 t08350 t08537))
(.right false 231875000000000000000000000
(.stop 191 t08351 t08536)
(.stop 191 t08351 t08537)))
(.left false 906250000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t08352 t08536)
(.stop 255 t08352 t08537))
(.stop 255 t08353 t07952)))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t08630 t07973)
(.stop 159 t08631 t07973))
(.stop 127 t08632 t07974)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 255 t08354 t07952)
(.stop 255 t08355 t07952))
(.left false 906250000000000000000000000
(.stop 127 t08356 t07952)
(.stop 159 t08357 t07952)))
(.left true 935103759765625000000000000
(.stop 191 t08642 t07953)
(.stop 95 t08643 t07953))))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t08358 t07952)
(.stop 191 t08361 t07952))
(.left false 968750000000000000000000000
(.stop 255 t08359 t07952)
(.stop 191 t08362 t07952)))
(.right true 102812500000000000000000000
(.stop 255 t08637 t07973)
(.stop 127 t08637 t07974)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08363 t07952)
(.stop 191 t08366 t07952))
(.left false 968750000000000000000000000
(.stop 159 t08364 t07952)
(.stop 159 t08367 t07952)))
(.right true 102812500000000000000000000
(.stop 191 t08641 t07973)
(.stop 95 t08641 t07974)))))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t08644 t08459)
(.stop 95 t08644 t08460))
(.right true 76250000000000000000000000
(.stop 127 t08644 t07954)
(.stop 95 t08644 t07955)))
(.stop 95 t08374 t08416))
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t08645 t08459)
(.stop 95 t08645 t08460))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t08375 t07954)
(.stop 127 t08376 t07954))
(.stop 95 t08645 t07955)))
(.stop 95 t08377 t08416)))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t08644 t07956)
(.stop 95 t08644 t07957))
(.right true 76250000000000000000000000
(.stop 255 t08644 t07952)
(.stop 95 t08644 t07953)))
(.stop 95 t08374 t08418))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t08375 t07956)
(.stop 127 t08376 t07956))
(.stop 95 t08645 t07957))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t08375 t07952)
(.stop 127 t08376 t07952))
(.stop 95 t08645 t07953)))
(.right false 198750000000000000000000000
(.stop 95 t08377 t07950)
(.stop 95 t08377 t07951))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08646 t07959)
(.stop 255 t08647 t07959))
(.stop 319 t08351 t07959))
(.left false 906250000000000000000000000
(.stop 359 t08352 t07959)
(.stop 255 t08353 t07959)))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t08630 t08475)
(.stop 159 t08631 t08475))
(.stop 127 t08632 t08476)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08646 t07964)
(.stop 255 t08647 t07964))
(.stop 319 t08351 t07964))
(.left false 906250000000000000000000000
(.stop 319 t08352 t07964)
(.stop 255 t08353 t07964)))
(.right true 102812500000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t08630 t08477)
(.stop 191 t08631 t08477))
(.stop 127 t08632 t08478))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 255 t08354 t07959)
(.stop 255 t08355 t07959))
(.left false 906250000000000000000000000
(.stop 159 t08356 t07959)
(.stop 159 t08357 t07959)))
(.left true 935103759765625000000000000
(.stop 191 t08642 t07960)
(.stop 127 t08643 t07960)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.stop 255 t08354 t07964)
(.stop 255 t08355 t07964))
(.left false 906250000000000000000000000
(.stop 159 t08356 t07964)
(.stop 159 t08357 t07964)))
(.left true 935103759765625000000000000
(.stop 191 t08642 t07965)
(.stop 127 t08643 t07965)))))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t08358 t07959)
(.stop 191 t08361 t07959))
(.left false 968750000000000000000000000
(.stop 255 t08359 t07959)
(.stop 191 t08362 t07959)))
(.right true 102812500000000000000000000
(.stop 255 t08637 t08475)
(.stop 127 t08637 t08476)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 255 t08358 t07964)
(.stop 191 t08361 t07964))
(.left false 968750000000000000000000000
(.stop 255 t08359 t07964)
(.stop 191 t08362 t07964)))
(.right true 102812500000000000000000000
(.stop 255 t08637 t08477)
(.stop 127 t08637 t08478))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08363 t07959)
(.stop 191 t08366 t07959))
(.left false 968750000000000000000000000
(.stop 159 t08364 t07959)
(.stop 159 t08367 t07959)))
(.left true 935103759765625000000000000
(.stop 191 t08648 t07960)
(.stop 127 t08649 t07960)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.stop 191 t08363 t07964)
(.stop 191 t08366 t07964))
(.left false 968750000000000000000000000
(.stop 159 t08364 t07964)
(.stop 159 t08367 t07964)))
(.left true 935103759765625000000000000
(.stop 191 t08648 t07965)
(.stop 127 t08649 t07965))))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.left true 779667053222656250000000000
(.stop 255 t08646 t08551)
(.stop 255 t08647 t08551))
(.left true 779667053222656250000000000
(.stop 255 t08646 t08552)
(.stop 319 t08647 t08552)))
(.right false 463750000000000000000000000
(.stop 319 t08351 t08551)
(.stop 319 t08351 t08552)))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t08352 t08551)
(.stop 319 t08352 t08552))
(.right false 463750000000000000000000000
(.stop 255 t08353 t08551)
(.stop 319 t08353 t08552))))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 191 t08630 t08524)
(.stop 127 t08630 t08525))
(.right true 102812500000000000000000000
(.stop 191 t08631 t08524)
(.stop 95 t08631 t08525)))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 255 t08630 t08541)
(.stop 127 t08630 t08542))
(.left false 906250000000000000000000000
(.stop 159 t08352 t08474)
(.stop 159 t08353 t08474)))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08358 t08551)
(.stop 255 t08358 t08552))
(.right false 463750000000000000000000000
(.stop 255 t08361 t08551)
(.stop 255 t08361 t08552)))
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08359 t08551)
(.stop 255 t08359 t08552))
(.right false 463750000000000000000000000
(.stop 191 t08362 t08551)
(.stop 255 t08362 t08552))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 319 t08637 t08524)
(.stop 127 t08637 t08525))
(.left true 809547119140625000000000000
(.right true 102812500000000000000000000
(.stop 191 t08639 t08541)
(.stop 127 t08639 t08542))
(.stop 255 t08640 t08474)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t08354 t08551)
(.stop 319 t08354 t08552))
(.right false 463750000000000000000000000
(.stop 255 t08355 t08551)
(.stop 255 t08355 t08552)))
(.left false 906250000000000000000000000
(.stop 191 t08356 t07969)
(.stop 191 t08357 t07969)))
(.left true 935103759765625000000000000
(.right false 463750000000000000000000000
(.stop 191 t08642 t08473)
(.stop 191 t08642 t08474))
(.stop 159 t08643 t07970)))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.left false 968750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t08363 t08551)
(.stop 191 t08363 t08552))
(.stop 319 t08366 t07969))
(.left false 968750000000000000000000000
(.stop 191 t08364 t07969)
(.stop 191 t08367 t07969)))
(.right false 463750000000000000000000000
(.left true 935103759765625000000000000
(.stop 191 t08648 t08473)
(.stop 127 t08649 t08473))
(.left true 935103759765625000000000000
(.stop 191 t08648 t08474)
(.stop 127 t08649 t08474)))))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t08644 t07959)
(.stop 95 t08644 t07960))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t08372 t07964)
(.stop 95 t08373 t07964))
(.stop 95 t08644 t07965)))
(.stop 95 t08374 t07958))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t08375 t07959)
(.stop 127 t08376 t07959))
(.stop 95 t08645 t07960))
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 159 t08382 t07964)
(.stop 95 t08383 t07964))
(.stop 127 t08645 t07965)))
(.right false 331250000000000000000000000
(.stop 95 t08377 t08420)
(.stop 95 t08377 t07962))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 159 t08372 t07969)
(.stop 95 t08373 t07969))
(.stop 127 t08644 t07970))
(.stop 95 t08374 t07968))
(.left true 1141547851562500000000000000
(.right true 76250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 191 t08382 t07969)
(.stop 127 t08383 t07969))
(.stop 159 t08645 t07970))
(.stop 127 t08377 t07968))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t08384 t08439)
(.stop 47 t08384 t08450))
(.stop 31 t08385 t08509))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 95 t08650 t08439)
(.left false 687500000000000000000000000
(.stop 47 t08386 t08450)
(.stop 47 t08387 t08450)))
(.stop 31 t08388 t08509)))
(.left false 625000000000000000000000000
(.stop 31 t08389 t08509)
(.stop 31 t08390 t08509)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t08391 t08509)
(.stop 23 t08392 t08509))
(.left false 625000000000000000000000000
(.stop 15 t08393 t08509)
(.stop 15 t08394 t08509))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t08395 t08439)
(.stop 63 t08396 t08439))
(.left false 812500000000000000000000000
(.stop 63 t08395 t08450)
(.left true 1450610351562500000000000000
(.stop 47 t08651 t08450)
(.stop 47 t08652 t08450))))
(.stop 47 t08397 t08509))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t08653 t08439)
(.stop 47 t08654 t08439))
(.left true 1450610351562500000000000000
(.stop 63 t08400 t08439)
(.stop 47 t08401 t08439)))
(.left false 937500000000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t08398 t07958)
(.stop 63 t08398 t07968))
(.right false 397500000000000000000000000
(.stop 95 t08399 t07958)
(.stop 95 t08399 t07968))))
(.left false 937500000000000000000000000
(.stop 31 t08402 t08509)
(.stop 47 t08403 t08509))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 23 t08404 t08509)
(.stop 23 t08405 t08509))
(.left true 2392285156250000000000000000
(.stop 31 t08406 t08509)
(.stop 23 t08407 t08509))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t08408 t08509)
(.stop 23 t08409 t08509))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t08410 t08509)
(.stop 15 t08411 t08509))
(.left true 4401191406250000000000000000
(.stop 15 t08412 t08509)
(.stop 11 t08413 t08509))))))))

theorem tree00_ok : Route.test 92 359 61818978372022 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R021
