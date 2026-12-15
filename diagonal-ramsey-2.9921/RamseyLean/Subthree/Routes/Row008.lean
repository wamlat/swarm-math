import Subthree.CheckedTree
import Subthree.Sides.Part054
import Subthree.Sides.Part055
import Subthree.Sides.Part056
import Subthree.Sides.Part057

/-! All 996 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R008
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,11,0,-40,76695302,53969524401314⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨220,92,0,400⟩
def gy : Grid := ⟨0,92,0,0⟩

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

def t01956 : Card gx false := ⟨Group054.side01956,Group054.side01956_sound⟩
def t01957 : Card gy true := ⟨Group054.side01957,Group054.side01957_sound⟩
def t01958 : Card gx false := ⟨Group054.side01958,Group054.side01958_sound⟩
def t01959 : Card gx false := ⟨Group054.side01959,Group054.side01959_sound⟩
def t01960 : Card gy true := ⟨Group054.side01960,Group054.side01960_sound⟩
def t01961 : Card gx false := ⟨Group054.side01961,Group054.side01961_sound⟩
def t01962 : Card gy true := ⟨Group054.side01962,Group054.side01962_sound⟩
def t01963 : Card gy true := ⟨Group054.side01963,Group054.side01963_sound⟩
def t01964 : Card gy true := ⟨Group054.side01964,Group054.side01964_sound⟩
def t01965 : Card gy true := ⟨Group054.side01965,Group054.side01965_sound⟩
def t01966 : Card gy true := ⟨Group054.side01966,Group054.side01966_sound⟩
def t01967 : Card gx false := ⟨Group054.side01967,Group054.side01967_sound⟩
def t01968 : Card gx false := ⟨Group054.side01968,Group054.side01968_sound⟩
def t01969 : Card gx false := ⟨Group054.side01969,Group054.side01969_sound⟩
def t01970 : Card gx false := ⟨Group054.side01970,Group054.side01970_sound⟩
def t01971 : Card gx false := ⟨Group054.side01971,Group054.side01971_sound⟩
def t01972 : Card gy true := ⟨Group054.side01972,Group054.side01972_sound⟩
def t01973 : Card gy true := ⟨Group055.side01973,Group055.side01973_sound⟩
def t01974 : Card gy true := ⟨Group055.side01974,Group055.side01974_sound⟩
def t01975 : Card gx false := ⟨Group055.side01975,Group055.side01975_sound⟩
def t01976 : Card gy true := ⟨Group055.side01976,Group055.side01976_sound⟩
def t01977 : Card gx false := ⟨Group055.side01977,Group055.side01977_sound⟩
def t01978 : Card gx false := ⟨Group055.side01978,Group055.side01978_sound⟩
def t01979 : Card gy true := ⟨Group055.side01979,Group055.side01979_sound⟩
def t01980 : Card gx false := ⟨Group055.side01980,Group055.side01980_sound⟩
def t01981 : Card gy true := ⟨Group055.side01981,Group055.side01981_sound⟩
def t01982 : Card gy true := ⟨Group055.side01982,Group055.side01982_sound⟩
def t01983 : Card gy true := ⟨Group055.side01983,Group055.side01983_sound⟩
def t01984 : Card gy true := ⟨Group055.side01984,Group055.side01984_sound⟩
def t01985 : Card gy true := ⟨Group055.side01985,Group055.side01985_sound⟩
def t01986 : Card gx false := ⟨Group055.side01986,Group055.side01986_sound⟩
def t01987 : Card gx false := ⟨Group055.side01987,Group055.side01987_sound⟩
def t01988 : Card gx false := ⟨Group055.side01988,Group055.side01988_sound⟩
def t01989 : Card gy true := ⟨Group055.side01989,Group055.side01989_sound⟩
def t01990 : Card gx false := ⟨Group055.side01990,Group055.side01990_sound⟩
def t01991 : Card gy true := ⟨Group055.side01991,Group055.side01991_sound⟩
def t01992 : Card gx false := ⟨Group055.side01992,Group055.side01992_sound⟩
def t01993 : Card gx false := ⟨Group055.side01993,Group055.side01993_sound⟩
def t01994 : Card gx false := ⟨Group055.side01994,Group055.side01994_sound⟩
def t01995 : Card gx false := ⟨Group055.side01995,Group055.side01995_sound⟩
def t01996 : Card gx false := ⟨Group055.side01996,Group055.side01996_sound⟩
def t01997 : Card gx false := ⟨Group055.side01997,Group055.side01997_sound⟩
def t01998 : Card gy true := ⟨Group055.side01998,Group055.side01998_sound⟩
def t01999 : Card gx false := ⟨Group055.side01999,Group055.side01999_sound⟩
def t02000 : Card gx false := ⟨Group055.side02000,Group055.side02000_sound⟩
def t02001 : Card gx false := ⟨Group055.side02001,Group055.side02001_sound⟩
def t02002 : Card gx false := ⟨Group055.side02002,Group055.side02002_sound⟩
def t02003 : Card gx false := ⟨Group055.side02003,Group055.side02003_sound⟩
def t02004 : Card gx false := ⟨Group055.side02004,Group055.side02004_sound⟩
def t02005 : Card gx false := ⟨Group055.side02005,Group055.side02005_sound⟩
def t02006 : Card gx false := ⟨Group055.side02006,Group055.side02006_sound⟩
def t02007 : Card gx false := ⟨Group055.side02007,Group055.side02007_sound⟩
def t02008 : Card gy true := ⟨Group055.side02008,Group055.side02008_sound⟩
def t02009 : Card gy true := ⟨Group055.side02009,Group055.side02009_sound⟩
def t02010 : Card gx false := ⟨Group055.side02010,Group055.side02010_sound⟩
def t02011 : Card gy true := ⟨Group055.side02011,Group055.side02011_sound⟩
def t02012 : Card gy true := ⟨Group055.side02012,Group055.side02012_sound⟩
def t02013 : Card gx false := ⟨Group055.side02013,Group055.side02013_sound⟩
def t02014 : Card gx false := ⟨Group055.side02014,Group055.side02014_sound⟩
def t02015 : Card gx false := ⟨Group055.side02015,Group055.side02015_sound⟩
def t02016 : Card gy true := ⟨Group055.side02016,Group055.side02016_sound⟩
def t02017 : Card gx false := ⟨Group055.side02017,Group055.side02017_sound⟩
def t02018 : Card gx false := ⟨Group055.side02018,Group055.side02018_sound⟩
def t02019 : Card gx false := ⟨Group055.side02019,Group055.side02019_sound⟩
def t02020 : Card gx false := ⟨Group055.side02020,Group055.side02020_sound⟩
def t02021 : Card gx false := ⟨Group055.side02021,Group055.side02021_sound⟩
def t02022 : Card gx false := ⟨Group055.side02022,Group055.side02022_sound⟩
def t02023 : Card gx false := ⟨Group055.side02023,Group055.side02023_sound⟩
def t02024 : Card gx false := ⟨Group055.side02024,Group055.side02024_sound⟩
def t02025 : Card gx false := ⟨Group055.side02025,Group055.side02025_sound⟩
def t02026 : Card gx false := ⟨Group055.side02026,Group055.side02026_sound⟩
def t02027 : Card gx false := ⟨Group055.side02027,Group055.side02027_sound⟩
def t02028 : Card gx false := ⟨Group055.side02028,Group055.side02028_sound⟩
def t02029 : Card gx false := ⟨Group055.side02029,Group055.side02029_sound⟩
def t02030 : Card gx false := ⟨Group055.side02030,Group055.side02030_sound⟩
def t02031 : Card gx false := ⟨Group055.side02031,Group055.side02031_sound⟩
def t02032 : Card gx false := ⟨Group055.side02032,Group055.side02032_sound⟩
def t02033 : Card gx false := ⟨Group055.side02033,Group055.side02033_sound⟩
def t02034 : Card gx false := ⟨Group055.side02034,Group055.side02034_sound⟩
def t02035 : Card gx false := ⟨Group055.side02035,Group055.side02035_sound⟩
def t02036 : Card gx false := ⟨Group055.side02036,Group055.side02036_sound⟩
def t02037 : Card gx false := ⟨Group055.side02037,Group055.side02037_sound⟩
def t02038 : Card gx false := ⟨Group055.side02038,Group055.side02038_sound⟩
def t02039 : Card gx false := ⟨Group055.side02039,Group055.side02039_sound⟩
def t02040 : Card gx false := ⟨Group055.side02040,Group055.side02040_sound⟩
def t02041 : Card gx false := ⟨Group055.side02041,Group055.side02041_sound⟩
def t02042 : Card gx false := ⟨Group055.side02042,Group055.side02042_sound⟩
def t02043 : Card gx false := ⟨Group055.side02043,Group055.side02043_sound⟩
def t02044 : Card gx false := ⟨Group055.side02044,Group055.side02044_sound⟩
def t02045 : Card gx false := ⟨Group055.side02045,Group055.side02045_sound⟩
def t02046 : Card gx false := ⟨Group055.side02046,Group055.side02046_sound⟩
def t02047 : Card gx false := ⟨Group055.side02047,Group055.side02047_sound⟩
def t02048 : Card gx false := ⟨Group055.side02048,Group055.side02048_sound⟩
def t02049 : Card gx false := ⟨Group055.side02049,Group055.side02049_sound⟩
def t02050 : Card gx false := ⟨Group055.side02050,Group055.side02050_sound⟩
def t02051 : Card gx false := ⟨Group055.side02051,Group055.side02051_sound⟩
def t02052 : Card gx false := ⟨Group055.side02052,Group055.side02052_sound⟩
def t02053 : Card gx false := ⟨Group055.side02053,Group055.side02053_sound⟩
def t02054 : Card gx false := ⟨Group055.side02054,Group055.side02054_sound⟩
def t02055 : Card gx false := ⟨Group055.side02055,Group055.side02055_sound⟩
def t02056 : Card gx false := ⟨Group055.side02056,Group055.side02056_sound⟩
def t02057 : Card gx false := ⟨Group055.side02057,Group055.side02057_sound⟩
def t02058 : Card gx false := ⟨Group055.side02058,Group055.side02058_sound⟩
def t02059 : Card gx false := ⟨Group055.side02059,Group055.side02059_sound⟩
def t02060 : Card gx false := ⟨Group055.side02060,Group055.side02060_sound⟩
def t02061 : Card gx false := ⟨Group055.side02061,Group055.side02061_sound⟩
def t02062 : Card gx false := ⟨Group055.side02062,Group055.side02062_sound⟩
def t02063 : Card gx false := ⟨Group055.side02063,Group055.side02063_sound⟩
def t02064 : Card gx false := ⟨Group055.side02064,Group055.side02064_sound⟩
def t02065 : Card gx false := ⟨Group055.side02065,Group055.side02065_sound⟩
def t02066 : Card gx false := ⟨Group055.side02066,Group055.side02066_sound⟩
def t02067 : Card gx false := ⟨Group055.side02067,Group055.side02067_sound⟩
def t02068 : Card gx false := ⟨Group055.side02068,Group055.side02068_sound⟩
def t02069 : Card gx false := ⟨Group055.side02069,Group055.side02069_sound⟩
def t02070 : Card gx false := ⟨Group055.side02070,Group055.side02070_sound⟩
def t02071 : Card gx false := ⟨Group055.side02071,Group055.side02071_sound⟩
def t02072 : Card gx false := ⟨Group055.side02072,Group055.side02072_sound⟩
def t02073 : Card gx false := ⟨Group055.side02073,Group055.side02073_sound⟩
def t02074 : Card gx false := ⟨Group055.side02074,Group055.side02074_sound⟩
def t02075 : Card gx false := ⟨Group055.side02075,Group055.side02075_sound⟩
def t02076 : Card gx false := ⟨Group055.side02076,Group055.side02076_sound⟩
def t02077 : Card gx false := ⟨Group055.side02077,Group055.side02077_sound⟩
def t02078 : Card gx false := ⟨Group055.side02078,Group055.side02078_sound⟩
def t02079 : Card gx false := ⟨Group055.side02079,Group055.side02079_sound⟩
def t02080 : Card gx false := ⟨Group055.side02080,Group055.side02080_sound⟩
def t02081 : Card gx false := ⟨Group055.side02081,Group055.side02081_sound⟩
def t02082 : Card gx false := ⟨Group055.side02082,Group055.side02082_sound⟩
def t02083 : Card gx false := ⟨Group055.side02083,Group055.side02083_sound⟩
def t02084 : Card gx false := ⟨Group055.side02084,Group055.side02084_sound⟩
def t02085 : Card gx false := ⟨Group055.side02085,Group055.side02085_sound⟩
def t02086 : Card gx false := ⟨Group055.side02086,Group055.side02086_sound⟩
def t02087 : Card gx false := ⟨Group055.side02087,Group055.side02087_sound⟩
def t02088 : Card gx false := ⟨Group055.side02088,Group055.side02088_sound⟩
def t02089 : Card gx false := ⟨Group055.side02089,Group055.side02089_sound⟩
def t02090 : Card gx false := ⟨Group055.side02090,Group055.side02090_sound⟩
def t02091 : Card gx false := ⟨Group055.side02091,Group055.side02091_sound⟩
def t02092 : Card gx false := ⟨Group055.side02092,Group055.side02092_sound⟩
def t02093 : Card gx false := ⟨Group055.side02093,Group055.side02093_sound⟩
def t02094 : Card gx false := ⟨Group055.side02094,Group055.side02094_sound⟩
def t02095 : Card gx false := ⟨Group055.side02095,Group055.side02095_sound⟩
def t02096 : Card gx false := ⟨Group055.side02096,Group055.side02096_sound⟩
def t02097 : Card gx false := ⟨Group055.side02097,Group055.side02097_sound⟩
def t02098 : Card gx false := ⟨Group055.side02098,Group055.side02098_sound⟩
def t02099 : Card gx false := ⟨Group055.side02099,Group055.side02099_sound⟩
def t02100 : Card gx false := ⟨Group055.side02100,Group055.side02100_sound⟩
def t02101 : Card gx false := ⟨Group055.side02101,Group055.side02101_sound⟩
def t02102 : Card gx false := ⟨Group055.side02102,Group055.side02102_sound⟩
def t02103 : Card gx false := ⟨Group055.side02103,Group055.side02103_sound⟩
def t02104 : Card gx false := ⟨Group055.side02104,Group055.side02104_sound⟩
def t02105 : Card gx false := ⟨Group055.side02105,Group055.side02105_sound⟩
def t02106 : Card gx false := ⟨Group055.side02106,Group055.side02106_sound⟩
def t02107 : Card gx false := ⟨Group055.side02107,Group055.side02107_sound⟩
def t02108 : Card gx false := ⟨Group055.side02108,Group055.side02108_sound⟩
def t02109 : Card gx false := ⟨Group055.side02109,Group055.side02109_sound⟩
def t02110 : Card gx false := ⟨Group055.side02110,Group055.side02110_sound⟩
def t02111 : Card gx false := ⟨Group055.side02111,Group055.side02111_sound⟩
def t02112 : Card gx false := ⟨Group055.side02112,Group055.side02112_sound⟩
def t02113 : Card gx false := ⟨Group055.side02113,Group055.side02113_sound⟩
def t02114 : Card gx false := ⟨Group055.side02114,Group055.side02114_sound⟩
def t02115 : Card gx false := ⟨Group055.side02115,Group055.side02115_sound⟩
def t02116 : Card gx false := ⟨Group055.side02116,Group055.side02116_sound⟩
def t02117 : Card gx false := ⟨Group055.side02117,Group055.side02117_sound⟩
def t02118 : Card gx false := ⟨Group055.side02118,Group055.side02118_sound⟩
def t02119 : Card gx false := ⟨Group055.side02119,Group055.side02119_sound⟩
def t02120 : Card gx false := ⟨Group055.side02120,Group055.side02120_sound⟩
def t02121 : Card gx false := ⟨Group055.side02121,Group055.side02121_sound⟩
def t02122 : Card gx false := ⟨Group055.side02122,Group055.side02122_sound⟩
def t02123 : Card gx false := ⟨Group055.side02123,Group055.side02123_sound⟩
def t02124 : Card gx false := ⟨Group055.side02124,Group055.side02124_sound⟩
def t02125 : Card gx false := ⟨Group055.side02125,Group055.side02125_sound⟩
def t02126 : Card gx false := ⟨Group055.side02126,Group055.side02126_sound⟩
def t02127 : Card gx false := ⟨Group055.side02127,Group055.side02127_sound⟩
def t02128 : Card gx false := ⟨Group055.side02128,Group055.side02128_sound⟩
def t02129 : Card gx false := ⟨Group055.side02129,Group055.side02129_sound⟩
def t02130 : Card gx false := ⟨Group055.side02130,Group055.side02130_sound⟩
def t02131 : Card gx false := ⟨Group055.side02131,Group055.side02131_sound⟩
def t02132 : Card gx false := ⟨Group055.side02132,Group055.side02132_sound⟩
def t02133 : Card gx false := ⟨Group055.side02133,Group055.side02133_sound⟩
def t02134 : Card gx false := ⟨Group055.side02134,Group055.side02134_sound⟩
def t02135 : Card gx false := ⟨Group055.side02135,Group055.side02135_sound⟩
def t02136 : Card gx false := ⟨Group055.side02136,Group055.side02136_sound⟩
def t02137 : Card gx false := ⟨Group055.side02137,Group055.side02137_sound⟩
def t02138 : Card gx false := ⟨Group055.side02138,Group055.side02138_sound⟩
def t02139 : Card gx false := ⟨Group055.side02139,Group055.side02139_sound⟩
def t02140 : Card gx false := ⟨Group055.side02140,Group055.side02140_sound⟩
def t02141 : Card gx false := ⟨Group055.side02141,Group055.side02141_sound⟩
def t02142 : Card gx false := ⟨Group055.side02142,Group055.side02142_sound⟩
def t02143 : Card gx false := ⟨Group055.side02143,Group055.side02143_sound⟩
def t02144 : Card gx false := ⟨Group055.side02144,Group055.side02144_sound⟩
def t02145 : Card gx false := ⟨Group055.side02145,Group055.side02145_sound⟩
def t02146 : Card gx false := ⟨Group055.side02146,Group055.side02146_sound⟩
def t02147 : Card gx false := ⟨Group055.side02147,Group055.side02147_sound⟩
def t02148 : Card gx false := ⟨Group055.side02148,Group055.side02148_sound⟩
def t02149 : Card gx false := ⟨Group056.side02149,Group056.side02149_sound⟩
def t02150 : Card gx false := ⟨Group056.side02150,Group056.side02150_sound⟩
def t02151 : Card gx false := ⟨Group056.side02151,Group056.side02151_sound⟩
def t02152 : Card gx false := ⟨Group056.side02152,Group056.side02152_sound⟩
def t02153 : Card gx false := ⟨Group056.side02153,Group056.side02153_sound⟩
def t02154 : Card gx false := ⟨Group056.side02154,Group056.side02154_sound⟩
def t02155 : Card gx false := ⟨Group056.side02155,Group056.side02155_sound⟩
def t02156 : Card gx false := ⟨Group056.side02156,Group056.side02156_sound⟩
def t02157 : Card gx false := ⟨Group056.side02157,Group056.side02157_sound⟩
def t02158 : Card gx false := ⟨Group056.side02158,Group056.side02158_sound⟩
def t02159 : Card gx false := ⟨Group056.side02159,Group056.side02159_sound⟩
def t02160 : Card gx false := ⟨Group056.side02160,Group056.side02160_sound⟩
def t02161 : Card gx false := ⟨Group056.side02161,Group056.side02161_sound⟩
def t02162 : Card gx false := ⟨Group056.side02162,Group056.side02162_sound⟩
def t02163 : Card gx false := ⟨Group056.side02163,Group056.side02163_sound⟩
def t02164 : Card gx false := ⟨Group056.side02164,Group056.side02164_sound⟩
def t02165 : Card gx false := ⟨Group056.side02165,Group056.side02165_sound⟩
def t02166 : Card gx false := ⟨Group056.side02166,Group056.side02166_sound⟩
def t02167 : Card gx false := ⟨Group056.side02167,Group056.side02167_sound⟩
def t02168 : Card gx false := ⟨Group056.side02168,Group056.side02168_sound⟩
def t02169 : Card gx false := ⟨Group056.side02169,Group056.side02169_sound⟩
def t02170 : Card gx false := ⟨Group056.side02170,Group056.side02170_sound⟩
def t02171 : Card gx false := ⟨Group056.side02171,Group056.side02171_sound⟩
def t02172 : Card gx false := ⟨Group056.side02172,Group056.side02172_sound⟩
def t02173 : Card gx false := ⟨Group056.side02173,Group056.side02173_sound⟩
def t02174 : Card gx false := ⟨Group056.side02174,Group056.side02174_sound⟩
def t02175 : Card gx false := ⟨Group056.side02175,Group056.side02175_sound⟩
def t02176 : Card gx false := ⟨Group056.side02176,Group056.side02176_sound⟩
def t02177 : Card gx false := ⟨Group056.side02177,Group056.side02177_sound⟩
def t02178 : Card gx false := ⟨Group056.side02178,Group056.side02178_sound⟩
def t02179 : Card gx false := ⟨Group056.side02179,Group056.side02179_sound⟩
def t02180 : Card gx false := ⟨Group056.side02180,Group056.side02180_sound⟩
def t02181 : Card gx false := ⟨Group056.side02181,Group056.side02181_sound⟩
def t02182 : Card gx false := ⟨Group056.side02182,Group056.side02182_sound⟩
def t02183 : Card gx false := ⟨Group056.side02183,Group056.side02183_sound⟩
def t02184 : Card gx false := ⟨Group056.side02184,Group056.side02184_sound⟩
def t02185 : Card gx false := ⟨Group056.side02185,Group056.side02185_sound⟩
def t02186 : Card gx false := ⟨Group056.side02186,Group056.side02186_sound⟩
def t02187 : Card gx false := ⟨Group056.side02187,Group056.side02187_sound⟩
def t02188 : Card gx false := ⟨Group056.side02188,Group056.side02188_sound⟩
def t02189 : Card gx false := ⟨Group056.side02189,Group056.side02189_sound⟩
def t02190 : Card gx false := ⟨Group056.side02190,Group056.side02190_sound⟩
def t02191 : Card gx false := ⟨Group056.side02191,Group056.side02191_sound⟩
def t02192 : Card gx false := ⟨Group056.side02192,Group056.side02192_sound⟩
def t02193 : Card gx false := ⟨Group056.side02193,Group056.side02193_sound⟩
def t02194 : Card gx false := ⟨Group056.side02194,Group056.side02194_sound⟩
def t02195 : Card gx false := ⟨Group056.side02195,Group056.side02195_sound⟩
def t02196 : Card gx false := ⟨Group056.side02196,Group056.side02196_sound⟩
def t02197 : Card gx false := ⟨Group056.side02197,Group056.side02197_sound⟩
def t02198 : Card gx false := ⟨Group056.side02198,Group056.side02198_sound⟩
def t02199 : Card gx false := ⟨Group056.side02199,Group056.side02199_sound⟩
def t02200 : Card gx false := ⟨Group056.side02200,Group056.side02200_sound⟩
def t02201 : Card gx false := ⟨Group056.side02201,Group056.side02201_sound⟩
def t02202 : Card gx false := ⟨Group056.side02202,Group056.side02202_sound⟩
def t02203 : Card gx false := ⟨Group056.side02203,Group056.side02203_sound⟩
def t02204 : Card gx false := ⟨Group056.side02204,Group056.side02204_sound⟩
def t02205 : Card gx false := ⟨Group056.side02205,Group056.side02205_sound⟩
def t02206 : Card gx false := ⟨Group056.side02206,Group056.side02206_sound⟩
def t02207 : Card gx false := ⟨Group056.side02207,Group056.side02207_sound⟩
def t02208 : Card gx false := ⟨Group056.side02208,Group056.side02208_sound⟩
def t02209 : Card gx false := ⟨Group056.side02209,Group056.side02209_sound⟩
def t02210 : Card gx false := ⟨Group056.side02210,Group056.side02210_sound⟩
def t02211 : Card gx false := ⟨Group056.side02211,Group056.side02211_sound⟩
def t02212 : Card gx false := ⟨Group056.side02212,Group056.side02212_sound⟩
def t02213 : Card gx false := ⟨Group056.side02213,Group056.side02213_sound⟩
def t02214 : Card gx false := ⟨Group056.side02214,Group056.side02214_sound⟩
def t02215 : Card gx false := ⟨Group056.side02215,Group056.side02215_sound⟩
def t02216 : Card gx false := ⟨Group056.side02216,Group056.side02216_sound⟩
def t02217 : Card gx false := ⟨Group056.side02217,Group056.side02217_sound⟩
def t02218 : Card gx false := ⟨Group056.side02218,Group056.side02218_sound⟩
def t02219 : Card gx false := ⟨Group056.side02219,Group056.side02219_sound⟩
def t02220 : Card gx false := ⟨Group056.side02220,Group056.side02220_sound⟩
def t02221 : Card gx false := ⟨Group056.side02221,Group056.side02221_sound⟩
def t02222 : Card gx false := ⟨Group056.side02222,Group056.side02222_sound⟩
def t02223 : Card gx false := ⟨Group056.side02223,Group056.side02223_sound⟩
def t02224 : Card gx false := ⟨Group056.side02224,Group056.side02224_sound⟩
def t02225 : Card gx false := ⟨Group056.side02225,Group056.side02225_sound⟩
def t02226 : Card gx false := ⟨Group056.side02226,Group056.side02226_sound⟩
def t02227 : Card gx false := ⟨Group056.side02227,Group056.side02227_sound⟩
def t02228 : Card gx false := ⟨Group056.side02228,Group056.side02228_sound⟩
def t02229 : Card gx false := ⟨Group056.side02229,Group056.side02229_sound⟩
def t02230 : Card gx false := ⟨Group056.side02230,Group056.side02230_sound⟩
def t02231 : Card gx false := ⟨Group056.side02231,Group056.side02231_sound⟩
def t02232 : Card gx false := ⟨Group056.side02232,Group056.side02232_sound⟩
def t02233 : Card gx false := ⟨Group056.side02233,Group056.side02233_sound⟩
def t02234 : Card gx false := ⟨Group056.side02234,Group056.side02234_sound⟩
def t02235 : Card gx false := ⟨Group056.side02235,Group056.side02235_sound⟩
def t02236 : Card gx false := ⟨Group056.side02236,Group056.side02236_sound⟩
def t02237 : Card gx false := ⟨Group056.side02237,Group056.side02237_sound⟩
def t02238 : Card gx false := ⟨Group056.side02238,Group056.side02238_sound⟩
def t02239 : Card gx false := ⟨Group056.side02239,Group056.side02239_sound⟩
def t02240 : Card gx false := ⟨Group056.side02240,Group056.side02240_sound⟩
def t02241 : Card gx false := ⟨Group056.side02241,Group056.side02241_sound⟩
def t02242 : Card gx false := ⟨Group056.side02242,Group056.side02242_sound⟩
def t02243 : Card gx false := ⟨Group056.side02243,Group056.side02243_sound⟩
def t02244 : Card gx false := ⟨Group056.side02244,Group056.side02244_sound⟩
def t02245 : Card gx false := ⟨Group056.side02245,Group056.side02245_sound⟩
def t02246 : Card gx false := ⟨Group056.side02246,Group056.side02246_sound⟩
def t02247 : Card gx false := ⟨Group056.side02247,Group056.side02247_sound⟩
def t02248 : Card gx false := ⟨Group056.side02248,Group056.side02248_sound⟩
def t02249 : Card gx false := ⟨Group056.side02249,Group056.side02249_sound⟩
def t02250 : Card gx false := ⟨Group056.side02250,Group056.side02250_sound⟩
def t02251 : Card gx false := ⟨Group056.side02251,Group056.side02251_sound⟩
def t02252 : Card gx false := ⟨Group056.side02252,Group056.side02252_sound⟩
def t02253 : Card gx false := ⟨Group056.side02253,Group056.side02253_sound⟩
def t02254 : Card gx false := ⟨Group056.side02254,Group056.side02254_sound⟩
def t02255 : Card gx false := ⟨Group056.side02255,Group056.side02255_sound⟩
def t02256 : Card gx false := ⟨Group056.side02256,Group056.side02256_sound⟩
def t02257 : Card gx false := ⟨Group056.side02257,Group056.side02257_sound⟩
def t02258 : Card gx false := ⟨Group056.side02258,Group056.side02258_sound⟩
def t02259 : Card gx false := ⟨Group056.side02259,Group056.side02259_sound⟩
def t02260 : Card gx false := ⟨Group056.side02260,Group056.side02260_sound⟩
def t02261 : Card gx false := ⟨Group056.side02261,Group056.side02261_sound⟩
def t02262 : Card gx false := ⟨Group056.side02262,Group056.side02262_sound⟩
def t02263 : Card gx false := ⟨Group056.side02263,Group056.side02263_sound⟩
def t02264 : Card gx false := ⟨Group056.side02264,Group056.side02264_sound⟩
def t02265 : Card gx false := ⟨Group056.side02265,Group056.side02265_sound⟩
def t02266 : Card gx false := ⟨Group056.side02266,Group056.side02266_sound⟩
def t02267 : Card gx false := ⟨Group056.side02267,Group056.side02267_sound⟩
def t02268 : Card gx false := ⟨Group056.side02268,Group056.side02268_sound⟩
def t02269 : Card gx false := ⟨Group056.side02269,Group056.side02269_sound⟩
def t02270 : Card gx false := ⟨Group056.side02270,Group056.side02270_sound⟩
def t02271 : Card gx false := ⟨Group056.side02271,Group056.side02271_sound⟩
def t02272 : Card gx false := ⟨Group056.side02272,Group056.side02272_sound⟩
def t02273 : Card gx false := ⟨Group056.side02273,Group056.side02273_sound⟩
def t02274 : Card gx false := ⟨Group056.side02274,Group056.side02274_sound⟩
def t02275 : Card gx false := ⟨Group056.side02275,Group056.side02275_sound⟩
def t02276 : Card gx false := ⟨Group056.side02276,Group056.side02276_sound⟩
def t02277 : Card gx false := ⟨Group056.side02277,Group056.side02277_sound⟩
def t02278 : Card gx false := ⟨Group056.side02278,Group056.side02278_sound⟩
def t02279 : Card gx false := ⟨Group056.side02279,Group056.side02279_sound⟩
def t02280 : Card gx false := ⟨Group056.side02280,Group056.side02280_sound⟩
def t02281 : Card gx false := ⟨Group056.side02281,Group056.side02281_sound⟩
def t02282 : Card gx false := ⟨Group056.side02282,Group056.side02282_sound⟩
def t02283 : Card gx false := ⟨Group056.side02283,Group056.side02283_sound⟩
def t02284 : Card gx false := ⟨Group056.side02284,Group056.side02284_sound⟩
def t02285 : Card gx false := ⟨Group056.side02285,Group056.side02285_sound⟩
def t02286 : Card gx false := ⟨Group056.side02286,Group056.side02286_sound⟩
def t02287 : Card gx false := ⟨Group056.side02287,Group056.side02287_sound⟩
def t02288 : Card gx false := ⟨Group056.side02288,Group056.side02288_sound⟩
def t02289 : Card gx false := ⟨Group056.side02289,Group056.side02289_sound⟩
def t02290 : Card gx false := ⟨Group056.side02290,Group056.side02290_sound⟩
def t02291 : Card gx false := ⟨Group056.side02291,Group056.side02291_sound⟩
def t02292 : Card gx false := ⟨Group056.side02292,Group056.side02292_sound⟩
def t02293 : Card gx false := ⟨Group056.side02293,Group056.side02293_sound⟩
def t02294 : Card gx false := ⟨Group056.side02294,Group056.side02294_sound⟩
def t02295 : Card gx false := ⟨Group056.side02295,Group056.side02295_sound⟩
def t02296 : Card gx false := ⟨Group056.side02296,Group056.side02296_sound⟩
def t02297 : Card gx false := ⟨Group056.side02297,Group056.side02297_sound⟩
def t02298 : Card gx false := ⟨Group056.side02298,Group056.side02298_sound⟩
def t02299 : Card gx false := ⟨Group056.side02299,Group056.side02299_sound⟩
def t02300 : Card gx false := ⟨Group056.side02300,Group056.side02300_sound⟩
def t02301 : Card gx false := ⟨Group056.side02301,Group056.side02301_sound⟩
def t02302 : Card gx false := ⟨Group056.side02302,Group056.side02302_sound⟩
def t02303 : Card gx false := ⟨Group056.side02303,Group056.side02303_sound⟩
def t02304 : Card gx false := ⟨Group056.side02304,Group056.side02304_sound⟩
def t02305 : Card gx false := ⟨Group056.side02305,Group056.side02305_sound⟩
def t02306 : Card gx false := ⟨Group056.side02306,Group056.side02306_sound⟩
def t02307 : Card gx false := ⟨Group056.side02307,Group056.side02307_sound⟩
def t02308 : Card gx false := ⟨Group056.side02308,Group056.side02308_sound⟩
def t02309 : Card gx false := ⟨Group056.side02309,Group056.side02309_sound⟩
def t02310 : Card gx false := ⟨Group056.side02310,Group056.side02310_sound⟩
def t02311 : Card gx false := ⟨Group056.side02311,Group056.side02311_sound⟩
def t02312 : Card gx false := ⟨Group056.side02312,Group056.side02312_sound⟩
def t02313 : Card gx false := ⟨Group056.side02313,Group056.side02313_sound⟩
def t02314 : Card gx false := ⟨Group056.side02314,Group056.side02314_sound⟩
def t02315 : Card gx false := ⟨Group056.side02315,Group056.side02315_sound⟩
def t02316 : Card gx false := ⟨Group056.side02316,Group056.side02316_sound⟩
def t02317 : Card gx false := ⟨Group056.side02317,Group056.side02317_sound⟩
def t02318 : Card gx false := ⟨Group056.side02318,Group056.side02318_sound⟩
def t02319 : Card gx false := ⟨Group056.side02319,Group056.side02319_sound⟩
def t02320 : Card gx false := ⟨Group056.side02320,Group056.side02320_sound⟩
def t02321 : Card gx false := ⟨Group056.side02321,Group056.side02321_sound⟩
def t02322 : Card gx false := ⟨Group056.side02322,Group056.side02322_sound⟩
def t02323 : Card gx false := ⟨Group056.side02323,Group056.side02323_sound⟩
def t02324 : Card gx false := ⟨Group056.side02324,Group056.side02324_sound⟩
def t02325 : Card gx false := ⟨Group056.side02325,Group056.side02325_sound⟩
def t02326 : Card gx false := ⟨Group056.side02326,Group056.side02326_sound⟩
def t02327 : Card gx false := ⟨Group056.side02327,Group056.side02327_sound⟩
def t02328 : Card gx false := ⟨Group056.side02328,Group056.side02328_sound⟩
def t02329 : Card gx false := ⟨Group056.side02329,Group056.side02329_sound⟩
def t02330 : Card gx false := ⟨Group056.side02330,Group056.side02330_sound⟩
def t02331 : Card gx false := ⟨Group056.side02331,Group056.side02331_sound⟩
def t02332 : Card gx false := ⟨Group056.side02332,Group056.side02332_sound⟩
def t02333 : Card gx false := ⟨Group056.side02333,Group056.side02333_sound⟩
def t02334 : Card gx false := ⟨Group056.side02334,Group056.side02334_sound⟩
def t02335 : Card gx false := ⟨Group056.side02335,Group056.side02335_sound⟩
def t02336 : Card gx false := ⟨Group056.side02336,Group056.side02336_sound⟩
def t02337 : Card gx false := ⟨Group056.side02337,Group056.side02337_sound⟩
def t02338 : Card gx false := ⟨Group056.side02338,Group056.side02338_sound⟩
def t02339 : Card gx false := ⟨Group056.side02339,Group056.side02339_sound⟩
def t02340 : Card gx false := ⟨Group056.side02340,Group056.side02340_sound⟩
def t02341 : Card gx false := ⟨Group056.side02341,Group056.side02341_sound⟩
def t02342 : Card gx false := ⟨Group056.side02342,Group056.side02342_sound⟩
def t02343 : Card gx false := ⟨Group056.side02343,Group056.side02343_sound⟩
def t02344 : Card gx false := ⟨Group056.side02344,Group056.side02344_sound⟩
def t02345 : Card gx false := ⟨Group057.side02345,Group057.side02345_sound⟩
def t02346 : Card gx false := ⟨Group057.side02346,Group057.side02346_sound⟩
def t02347 : Card gx false := ⟨Group057.side02347,Group057.side02347_sound⟩
def t02348 : Card gx false := ⟨Group057.side02348,Group057.side02348_sound⟩
def t02349 : Card gx false := ⟨Group057.side02349,Group057.side02349_sound⟩
def t02350 : Card gx false := ⟨Group057.side02350,Group057.side02350_sound⟩
def t02351 : Card gx false := ⟨Group057.side02351,Group057.side02351_sound⟩
def t02352 : Card gx false := ⟨Group057.side02352,Group057.side02352_sound⟩
def t02353 : Card gx false := ⟨Group057.side02353,Group057.side02353_sound⟩
def t02354 : Card gx false := ⟨Group057.side02354,Group057.side02354_sound⟩
def t02355 : Card gx false := ⟨Group057.side02355,Group057.side02355_sound⟩
def t02356 : Card gx false := ⟨Group057.side02356,Group057.side02356_sound⟩
def t02357 : Card gx false := ⟨Group057.side02357,Group057.side02357_sound⟩
def t02358 : Card gx false := ⟨Group057.side02358,Group057.side02358_sound⟩
def t02359 : Card gx false := ⟨Group057.side02359,Group057.side02359_sound⟩
def t02360 : Card gx false := ⟨Group057.side02360,Group057.side02360_sound⟩
def t02361 : Card gx false := ⟨Group057.side02361,Group057.side02361_sound⟩
def t02362 : Card gx false := ⟨Group057.side02362,Group057.side02362_sound⟩
def t02363 : Card gx false := ⟨Group057.side02363,Group057.side02363_sound⟩
def t02364 : Card gx false := ⟨Group057.side02364,Group057.side02364_sound⟩
def t02365 : Card gx false := ⟨Group057.side02365,Group057.side02365_sound⟩
def t02366 : Card gx false := ⟨Group057.side02366,Group057.side02366_sound⟩
def t02367 : Card gx false := ⟨Group057.side02367,Group057.side02367_sound⟩
def t02368 : Card gx false := ⟨Group057.side02368,Group057.side02368_sound⟩
def t02369 : Card gx false := ⟨Group057.side02369,Group057.side02369_sound⟩
def t02370 : Card gx false := ⟨Group057.side02370,Group057.side02370_sound⟩
def t02371 : Card gx false := ⟨Group057.side02371,Group057.side02371_sound⟩
def t02372 : Card gx false := ⟨Group057.side02372,Group057.side02372_sound⟩
def t02373 : Card gx false := ⟨Group057.side02373,Group057.side02373_sound⟩
def t02374 : Card gx false := ⟨Group057.side02374,Group057.side02374_sound⟩
def t02375 : Card gx false := ⟨Group057.side02375,Group057.side02375_sound⟩
def t02376 : Card gx false := ⟨Group057.side02376,Group057.side02376_sound⟩
def t02377 : Card gx false := ⟨Group057.side02377,Group057.side02377_sound⟩
def t02378 : Card gx false := ⟨Group057.side02378,Group057.side02378_sound⟩
def t02379 : Card gx false := ⟨Group057.side02379,Group057.side02379_sound⟩
def t02380 : Card gx false := ⟨Group057.side02380,Group057.side02380_sound⟩
def t02381 : Card gx false := ⟨Group057.side02381,Group057.side02381_sound⟩
def t02382 : Card gx false := ⟨Group057.side02382,Group057.side02382_sound⟩
def t02383 : Card gx false := ⟨Group057.side02383,Group057.side02383_sound⟩
def t02384 : Card gx false := ⟨Group057.side02384,Group057.side02384_sound⟩
def t02385 : Card gx false := ⟨Group057.side02385,Group057.side02385_sound⟩
def t02386 : Card gx false := ⟨Group057.side02386,Group057.side02386_sound⟩
def t02387 : Card gx false := ⟨Group057.side02387,Group057.side02387_sound⟩
def t02388 : Card gx false := ⟨Group057.side02388,Group057.side02388_sound⟩
def t02389 : Card gx false := ⟨Group057.side02389,Group057.side02389_sound⟩
def t02390 : Card gx false := ⟨Group057.side02390,Group057.side02390_sound⟩
def t02391 : Card gx false := ⟨Group057.side02391,Group057.side02391_sound⟩
def t02392 : Card gx false := ⟨Group057.side02392,Group057.side02392_sound⟩
def t02393 : Card gx false := ⟨Group057.side02393,Group057.side02393_sound⟩
def t02394 : Card gx false := ⟨Group057.side02394,Group057.side02394_sound⟩
def t02395 : Card gx false := ⟨Group057.side02395,Group057.side02395_sound⟩
def t02396 : Card gx false := ⟨Group057.side02396,Group057.side02396_sound⟩
def t02397 : Card gx false := ⟨Group057.side02397,Group057.side02397_sound⟩
def t02398 : Card gx false := ⟨Group057.side02398,Group057.side02398_sound⟩
def t02399 : Card gx false := ⟨Group057.side02399,Group057.side02399_sound⟩
def t02400 : Card gx false := ⟨Group057.side02400,Group057.side02400_sound⟩
def t02401 : Card gx false := ⟨Group057.side02401,Group057.side02401_sound⟩
def t02402 : Card gx false := ⟨Group057.side02402,Group057.side02402_sound⟩
def t02403 : Card gx false := ⟨Group057.side02403,Group057.side02403_sound⟩
def t02404 : Card gx false := ⟨Group057.side02404,Group057.side02404_sound⟩
def t02405 : Card gx false := ⟨Group057.side02405,Group057.side02405_sound⟩
def t02406 : Card gx false := ⟨Group057.side02406,Group057.side02406_sound⟩
def t02407 : Card gx false := ⟨Group057.side02407,Group057.side02407_sound⟩
def t02408 : Card gx false := ⟨Group057.side02408,Group057.side02408_sound⟩
def t02409 : Card gx false := ⟨Group057.side02409,Group057.side02409_sound⟩
def t02410 : Card gx false := ⟨Group057.side02410,Group057.side02410_sound⟩
def t02411 : Card gx false := ⟨Group057.side02411,Group057.side02411_sound⟩
def t02412 : Card gx false := ⟨Group057.side02412,Group057.side02412_sound⟩
def t02413 : Card gx false := ⟨Group057.side02413,Group057.side02413_sound⟩
def t02414 : Card gx false := ⟨Group057.side02414,Group057.side02414_sound⟩
def t02415 : Card gx false := ⟨Group057.side02415,Group057.side02415_sound⟩
def t02416 : Card gx false := ⟨Group057.side02416,Group057.side02416_sound⟩
def t02417 : Card gx false := ⟨Group057.side02417,Group057.side02417_sound⟩
def t02418 : Card gx false := ⟨Group057.side02418,Group057.side02418_sound⟩
def t02419 : Card gx false := ⟨Group057.side02419,Group057.side02419_sound⟩
def t02420 : Card gx false := ⟨Group057.side02420,Group057.side02420_sound⟩
def t02421 : Card gx false := ⟨Group057.side02421,Group057.side02421_sound⟩
def t02422 : Card gx false := ⟨Group057.side02422,Group057.side02422_sound⟩
def t02423 : Card gx false := ⟨Group057.side02423,Group057.side02423_sound⟩
def t02424 : Card gx false := ⟨Group057.side02424,Group057.side02424_sound⟩
def t02425 : Card gx false := ⟨Group057.side02425,Group057.side02425_sound⟩
def t02426 : Card gx false := ⟨Group057.side02426,Group057.side02426_sound⟩
def t02427 : Card gx false := ⟨Group057.side02427,Group057.side02427_sound⟩
def t02428 : Card gx false := ⟨Group057.side02428,Group057.side02428_sound⟩
def t02429 : Card gx false := ⟨Group057.side02429,Group057.side02429_sound⟩
def t02430 : Card gx false := ⟨Group057.side02430,Group057.side02430_sound⟩
def t02431 : Card gx false := ⟨Group057.side02431,Group057.side02431_sound⟩
def t02432 : Card gx false := ⟨Group057.side02432,Group057.side02432_sound⟩
def t02433 : Card gx false := ⟨Group057.side02433,Group057.side02433_sound⟩
def t02434 : Card gx false := ⟨Group057.side02434,Group057.side02434_sound⟩
def t02435 : Card gx false := ⟨Group057.side02435,Group057.side02435_sound⟩
def t02436 : Card gx false := ⟨Group057.side02436,Group057.side02436_sound⟩
def t02437 : Card gx false := ⟨Group057.side02437,Group057.side02437_sound⟩
def t02438 : Card gx false := ⟨Group057.side02438,Group057.side02438_sound⟩
def t02439 : Card gx false := ⟨Group057.side02439,Group057.side02439_sound⟩
def t02440 : Card gx false := ⟨Group057.side02440,Group057.side02440_sound⟩
def t02441 : Card gx false := ⟨Group057.side02441,Group057.side02441_sound⟩
def t02442 : Card gx false := ⟨Group057.side02442,Group057.side02442_sound⟩
def t02443 : Card gx false := ⟨Group057.side02443,Group057.side02443_sound⟩
def t02444 : Card gx false := ⟨Group057.side02444,Group057.side02444_sound⟩
def t02445 : Card gx false := ⟨Group057.side02445,Group057.side02445_sound⟩
def t02446 : Card gx false := ⟨Group057.side02446,Group057.side02446_sound⟩
def t02447 : Card gx false := ⟨Group057.side02447,Group057.side02447_sound⟩
def t02448 : Card gx false := ⟨Group057.side02448,Group057.side02448_sound⟩
def t02449 : Card gx false := ⟨Group057.side02449,Group057.side02449_sound⟩
def t02450 : Card gx false := ⟨Group057.side02450,Group057.side02450_sound⟩
def t02451 : Card gx false := ⟨Group057.side02451,Group057.side02451_sound⟩
def t02452 : Card gx false := ⟨Group057.side02452,Group057.side02452_sound⟩
def t02453 : Card gx false := ⟨Group057.side02453,Group057.side02453_sound⟩
def t02454 : Card gx false := ⟨Group057.side02454,Group057.side02454_sound⟩
def t02455 : Card gx false := ⟨Group057.side02455,Group057.side02455_sound⟩
def t02456 : Card gx false := ⟨Group057.side02456,Group057.side02456_sound⟩
def t02457 : Card gx false := ⟨Group057.side02457,Group057.side02457_sound⟩
def t02458 : Card gx false := ⟨Group057.side02458,Group057.side02458_sound⟩
def t02459 : Card gx false := ⟨Group057.side02459,Group057.side02459_sound⟩
def t02460 : Card gx false := ⟨Group057.side02460,Group057.side02460_sound⟩
def t02461 : Card gx false := ⟨Group057.side02461,Group057.side02461_sound⟩
def t02462 : Card gx false := ⟨Group057.side02462,Group057.side02462_sound⟩
def t02463 : Card gx false := ⟨Group057.side02463,Group057.side02463_sound⟩
def t02464 : Card gx false := ⟨Group057.side02464,Group057.side02464_sound⟩
def t02465 : Card gx false := ⟨Group057.side02465,Group057.side02465_sound⟩
def t02466 : Card gx false := ⟨Group057.side02466,Group057.side02466_sound⟩
def t02467 : Card gx false := ⟨Group057.side02467,Group057.side02467_sound⟩
def t02468 : Card gx false := ⟨Group057.side02468,Group057.side02468_sound⟩
def t02469 : Card gx false := ⟨Group057.side02469,Group057.side02469_sound⟩
def t02470 : Card gx false := ⟨Group057.side02470,Group057.side02470_sound⟩
def t02471 : Card gx false := ⟨Group057.side02471,Group057.side02471_sound⟩
def t02472 : Card gx false := ⟨Group057.side02472,Group057.side02472_sound⟩
def t02473 : Card gx false := ⟨Group057.side02473,Group057.side02473_sound⟩
def t02474 : Card gx false := ⟨Group057.side02474,Group057.side02474_sound⟩
def t02475 : Card gx false := ⟨Group057.side02475,Group057.side02475_sound⟩
def t02476 : Card gx false := ⟨Group057.side02476,Group057.side02476_sound⟩
def t02477 : Card gx false := ⟨Group057.side02477,Group057.side02477_sound⟩
def t02478 : Card gx false := ⟨Group057.side02478,Group057.side02478_sound⟩
def t02479 : Card gx false := ⟨Group057.side02479,Group057.side02479_sound⟩
def t02480 : Card gx false := ⟨Group057.side02480,Group057.side02480_sound⟩
def t02481 : Card gx false := ⟨Group057.side02481,Group057.side02481_sound⟩
def t02482 : Card gx false := ⟨Group057.side02482,Group057.side02482_sound⟩
def t02483 : Card gx false := ⟨Group057.side02483,Group057.side02483_sound⟩
def t02484 : Card gx false := ⟨Group057.side02484,Group057.side02484_sound⟩
def t02485 : Card gx false := ⟨Group057.side02485,Group057.side02485_sound⟩
def t02486 : Card gx false := ⟨Group057.side02486,Group057.side02486_sound⟩
def t02487 : Card gx false := ⟨Group057.side02487,Group057.side02487_sound⟩
def t02488 : Card gx false := ⟨Group057.side02488,Group057.side02488_sound⟩
def t02489 : Card gx false := ⟨Group057.side02489,Group057.side02489_sound⟩
def t02490 : Card gx false := ⟨Group057.side02490,Group057.side02490_sound⟩
def t02491 : Card gx false := ⟨Group057.side02491,Group057.side02491_sound⟩
def t02492 : Card gx false := ⟨Group057.side02492,Group057.side02492_sound⟩
def t02493 : Card gx false := ⟨Group057.side02493,Group057.side02493_sound⟩
def t02494 : Card gx false := ⟨Group057.side02494,Group057.side02494_sound⟩
def t02495 : Card gx false := ⟨Group057.side02495,Group057.side02495_sound⟩
def t02496 : Card gx false := ⟨Group057.side02496,Group057.side02496_sound⟩
def t02497 : Card gx false := ⟨Group057.side02497,Group057.side02497_sound⟩
def t02498 : Card gx false := ⟨Group057.side02498,Group057.side02498_sound⟩
def t02499 : Card gx false := ⟨Group057.side02499,Group057.side02499_sound⟩
def t02500 : Card gx false := ⟨Group057.side02500,Group057.side02500_sound⟩
def t02501 : Card gx false := ⟨Group057.side02501,Group057.side02501_sound⟩
def t02502 : Card gx false := ⟨Group057.side02502,Group057.side02502_sound⟩
def t02503 : Card gx false := ⟨Group057.side02503,Group057.side02503_sound⟩
def t02504 : Card gx false := ⟨Group057.side02504,Group057.side02504_sound⟩
def t02505 : Card gx false := ⟨Group057.side02505,Group057.side02505_sound⟩
def t02506 : Card gx false := ⟨Group057.side02506,Group057.side02506_sound⟩
def t02507 : Card gx false := ⟨Group057.side02507,Group057.side02507_sound⟩
def t02508 : Card gx false := ⟨Group057.side02508,Group057.side02508_sound⟩
def t02509 : Card gx false := ⟨Group057.side02509,Group057.side02509_sound⟩
def t02510 : Card gx false := ⟨Group057.side02510,Group057.side02510_sound⟩
def t02511 : Card gx false := ⟨Group057.side02511,Group057.side02511_sound⟩
def t02512 : Card gx false := ⟨Group057.side02512,Group057.side02512_sound⟩
def t02513 : Card gx false := ⟨Group057.side02513,Group057.side02513_sound⟩
def t02514 : Card gx false := ⟨Group057.side02514,Group057.side02514_sound⟩
def t02515 : Card gx false := ⟨Group057.side02515,Group057.side02515_sound⟩
def t02516 : Card gx false := ⟨Group057.side02516,Group057.side02516_sound⟩
def t02517 : Card gx false := ⟨Group057.side02517,Group057.side02517_sound⟩
def t02518 : Card gx false := ⟨Group057.side02518,Group057.side02518_sound⟩
def t02519 : Card gx false := ⟨Group057.side02519,Group057.side02519_sound⟩
def t02520 : Card gx false := ⟨Group057.side02520,Group057.side02520_sound⟩
def t02521 : Card gx false := ⟨Group057.side02521,Group057.side02521_sound⟩
def t02522 : Card gx false := ⟨Group057.side02522,Group057.side02522_sound⟩
def t02523 : Card gx false := ⟨Group057.side02523,Group057.side02523_sound⟩
def t02524 : Card gx false := ⟨Group057.side02524,Group057.side02524_sound⟩
def t02525 : Card gx false := ⟨Group057.side02525,Group057.side02525_sound⟩
def t02526 : Card gx false := ⟨Group057.side02526,Group057.side02526_sound⟩
def t02527 : Card gx false := ⟨Group057.side02527,Group057.side02527_sound⟩
def t02528 : Card gx false := ⟨Group057.side02528,Group057.side02528_sound⟩
def t02529 : Card gx false := ⟨Group057.side02529,Group057.side02529_sound⟩
def t02530 : Card gx false := ⟨Group057.side02530,Group057.side02530_sound⟩
def t02531 : Card gx false := ⟨Group057.side02531,Group057.side02531_sound⟩
def t02532 : Card gx false := ⟨Group057.side02532,Group057.side02532_sound⟩
def t02533 : Card gx false := ⟨Group057.side02533,Group057.side02533_sound⟩
def t02534 : Card gx false := ⟨Group057.side02534,Group057.side02534_sound⟩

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
(.stop 47 t01956 t01957)
(.left false 62500000000000000000000000
(.stop 63 t01958 t01957)
(.stop 63 t01959 t01957)))
(.left true 9765625000000000000000000
(.stop 47 t01956 t01960)
(.right true 23203125000000000000000000
(.stop 63 t01961 t01962)
(.stop 47 t01961 t01963))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t01956 t01964)
(.left false 62500000000000000000000000
(.stop 63 t01958 t01964)
(.stop 63 t01959 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t01956 t01965)
(.stop 63 t01961 t01965))
(.left true 9765625000000000000000000
(.stop 47 t01956 t01966)
(.stop 63 t01961 t01966)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t01967 t01957)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 47 t01968 t01957)
(.stop 47 t01969 t01957))
(.stop 63 t01970 t01957)))
(.left true 9765625000000000000000000
(.stop 47 t01967 t01960)
(.left false 187500000000000000000000000
(.stop 63 t01971 t01960)
(.stop 63 t01970 t01960))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t01967 t01964)
(.left false 187500000000000000000000000
(.stop 63 t01971 t01964)
(.stop 63 t01970 t01964)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 47 t01967 t01965)
(.stop 47 t01967 t01966))
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t01971 t01965)
(.stop 47 t01971 t01966))
(.right true 23203125000000000000000000
(.stop 63 t01970 t01965)
(.stop 47 t01970 t01966)))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01956 t01972)
(.right true 23203125000000000000000000
(.stop 63 t01956 t01973)
(.stop 47 t01956 t01974)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t01975 t01976)
(.stop 63 t01977 t01976))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01978 t01972)
(.stop 63 t01978 t01979))
(.stop 63 t01980 t01976))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01956 t01981)
(.right true 23203125000000000000000000
(.stop 63 t01956 t01982)
(.stop 63 t01956 t01983)))
(.left false 62500000000000000000000000
(.stop 95 t01958 t01984)
(.left true 32958984375000000000000000
(.stop 63 t01978 t01984)
(.stop 63 t01980 t01984)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01967 t01972)
(.right true 23203125000000000000000000
(.stop 63 t01967 t01973)
(.stop 47 t01967 t01974)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01971 t01972)
(.left true 32958984375000000000000000
(.stop 63 t01968 t01979)
(.stop 63 t01969 t01979)))
(.right true 6875000000000000000000000
(.stop 63 t01970 t01972)
(.right true 23203125000000000000000000
(.stop 63 t01970 t01973)
(.stop 63 t01970 t01974)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01967 t01981)
(.stop 63 t01967 t01985))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t01968 t01984)
(.stop 63 t01969 t01984))
(.left true 32958984375000000000000000
(.stop 63 t01986 t01984)
(.stop 63 t01987 t01984)))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t01988 t01989)
(.left true 152587890625000000000000000
(.stop 63 t01990 t01991)
(.stop 47 t01992 t01991)))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t01993 t01989)
(.stop 47 t01994 t01989))
(.left true 152587890625000000000000000
(.left false 187500000000000000000000000
(.stop 63 t01995 t01991)
(.stop 63 t01996 t01991))
(.stop 47 t01994 t01991))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t01997 t01998)
(.stop 47 t01999 t01998))
(.left true 418701171875000000000000000
(.stop 47 t02000 t01998)
(.stop 47 t02001 t01998)))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t02002 t01957)
(.left true 32958984375000000000000000
(.stop 47 t02003 t01957)
(.stop 47 t02004 t01957)))
(.right true 23203125000000000000000000
(.stop 63 t02005 t01962)
(.stop 47 t02005 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t02006 t01957)
(.stop 63 t02006 t01960)))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t02002 t01964)
(.left true 32958984375000000000000000
(.stop 47 t02003 t01964)
(.stop 47 t02004 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t02002 t01965)
(.right false 124500000000000000000000000
(.stop 63 t02007 t02008)
(.stop 63 t02007 t02009)))
(.stop 63 t02005 t01966)))
(.right true 6875000000000000000000000
(.stop 63 t02006 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02006 t01965)
(.stop 63 t02006 t01966)))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t02002 t01972)
(.stop 63 t02007 t01972))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t02002 t01973)
(.stop 63 t02007 t01973))
(.stop 63 t02005 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t02006 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02006 t01973)
(.stop 63 t02006 t01974))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t02002 t01984)
(.right true 6875000000000000000000000
(.stop 63 t02007 t01981)
(.left true 32958984375000000000000000
(.stop 63 t02003 t01985)
(.stop 63 t02004 t01985))))
(.right true 6875000000000000000000000
(.stop 63 t02006 t01981)
(.right true 23203125000000000000000000
(.stop 63 t02006 t01982)
(.stop 63 t02006 t01983))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.stop 47 t02010 t02011)
(.right true 6875000000000000000000000
(.stop 47 t02010 t01964)
(.stop 47 t02010 t02012)))
(.stop 47 t02013 t01989))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02010 t01976)
(.stop 63 t02010 t01984))
(.stop 63 t02013 t01991)))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02014 t02011)
(.stop 47 t02015 t02011))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 47 t02014 t01964)
(.stop 47 t02014 t02012))
(.stop 47 t02015 t02016)))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02014 t01976)
(.stop 63 t02015 t01976))
(.left true 152587890625000000000000000
(.stop 63 t02014 t01984)
(.stop 63 t02015 t01984)))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t02017 t01998)
(.stop 47 t02018 t01998))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 47 t02019 t01989)
(.stop 47 t02019 t01991))
(.stop 47 t02020 t01998))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t02021 t01998)
(.left true 1046600341796875000000000000
(.stop 47 t02022 t01998)
(.stop 47 t02023 t01998)))
(.left true 889892578125000000000000000
(.stop 47 t02024 t01998)
(.left true 1046600341796875000000000000
(.stop 47 t02025 t01998)
(.stop 47 t02026 t01998))))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.left true 1413116455078125000000000000
(.left false 62500000000000000000000000
(.stop 47 t02027 t01998)
(.stop 47 t02028 t01998))
(.left false 62500000000000000000000000
(.stop 47 t02029 t01998)
(.stop 47 t02030 t01998)))
(.left true 1413116455078125000000000000
(.left false 187500000000000000000000000
(.stop 47 t02031 t01998)
(.stop 47 t02032 t01998))
(.left false 187500000000000000000000000
(.left true 1516475677490234375000000000
(.stop 47 t02033 t01998)
(.stop 47 t02034 t01998))
(.left true 1516475677490234375000000000
(.stop 47 t02035 t01998)
(.stop 47 t02036 t01998)))))
(.left false 125000000000000000000000000
(.left true 1856536865234375000000000000
(.left false 62500000000000000000000000
(.stop 47 t02037 t01998)
(.left true 1738071441650390625000000000
(.stop 47 t02038 t01998)
(.stop 47 t02039 t01998)))
(.left false 62500000000000000000000000
(.stop 47 t02040 t01998)
(.left true 1980266571044921875000000000
(.stop 47 t02041 t01998)
(.stop 47 t02042 t01998))))
(.left true 1856536865234375000000000000
(.left false 187500000000000000000000000
(.left true 1738071441650390625000000000
(.stop 47 t02043 t01998)
(.stop 47 t02044 t01998))
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.stop 47 t02045 t01989)
(.stop 47 t02045 t01991))
(.left false 218750000000000000000000000
(.stop 47 t02046 t01998)
(.stop 47 t02047 t01998))))
(.left false 187500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 47 t02048 t01998)
(.stop 47 t02049 t01998))
(.left true 1980266571044921875000000000
(.left false 218750000000000000000000000
(.stop 47 t02050 t01998)
(.stop 47 t02051 t01998))
(.left false 218750000000000000000000000
(.stop 47 t02052 t01998)
(.stop 47 t02053 t01998))))))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t02054 t01998)
(.left true 1046600341796875000000000000
(.stop 47 t02055 t01998)
(.stop 47 t02056 t01998)))
(.left true 889892578125000000000000000
(.stop 63 t02057 t01998)
(.left true 1046600341796875000000000000
(.stop 47 t02058 t01998)
(.stop 63 t02059 t01998))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 312500000000000000000000000
(.stop 47 t02060 t01998)
(.stop 47 t02061 t01998))
(.left false 312500000000000000000000000
(.left true 1516475677490234375000000000
(.stop 47 t02062 t01998)
(.stop 47 t02063 t01998))
(.left true 1516475677490234375000000000
(.stop 47 t02064 t01998)
(.stop 63 t02065 t01998))))
(.left true 1856536865234375000000000000
(.left false 312500000000000000000000000
(.left true 1738071441650390625000000000
(.left false 281250000000000000000000000
(.stop 47 t02066 t01998)
(.stop 47 t02067 t01998))
(.left false 281250000000000000000000000
(.stop 47 t02068 t01998)
(.right false 166000000000000000000000000
(.stop 47 t02069 t01989)
(.stop 47 t02069 t01991))))
(.left true 1738071441650390625000000000
(.left false 343750000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t02070 t01989)
(.stop 47 t02070 t01991))
(.right false 166000000000000000000000000
(.stop 47 t02071 t01989)
(.stop 47 t02071 t01991)))
(.left false 343750000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t02072 t01989)
(.stop 47 t02072 t01991))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 47 t02073 t01989)
(.stop 47 t02074 t01989))
(.left true 1796653270721435546875000000
(.stop 47 t02073 t01991)
(.stop 47 t02074 t01991))))))
(.left false 312500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 281250000000000000000000000
(.stop 47 t02075 t01998)
(.right false 166000000000000000000000000
(.stop 47 t02076 t01989)
(.stop 47 t02076 t01991)))
(.left false 281250000000000000000000000
(.stop 47 t02077 t01998)
(.stop 47 t02078 t01998)))
(.left true 1980266571044921875000000000
(.left false 343750000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t02079 t01989)
(.stop 47 t02079 t01991))
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 47 t02080 t01989)
(.stop 47 t02081 t01989))
(.left true 1917736530303955078125000000
(.stop 47 t02080 t01991)
(.stop 47 t02081 t01991))))
(.left false 343750000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t02082 t01989)
(.stop 47 t02082 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02083 t01989)
(.left true 2044141292572021484375000000
(.stop 47 t02084 t01991)
(.stop 47 t02085 t01991))))))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 437500000000000000000000000
(.stop 47 t02086 t01998)
(.stop 47 t02087 t01998))
(.left false 437500000000000000000000000
(.left true 1516475677490234375000000000
(.stop 47 t02088 t01998)
(.stop 63 t02089 t01998))
(.left true 1516475677490234375000000000
(.stop 47 t02090 t01998)
(.left false 468750000000000000000000000
(.stop 47 t02091 t01998)
(.stop 47 t02092 t01998)))))
(.left true 1856536865234375000000000000
(.left false 437500000000000000000000000
(.left true 1738071441650390625000000000
(.left false 406250000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t02093 t01989)
(.stop 47 t02093 t01991))
(.right false 166000000000000000000000000
(.stop 47 t02094 t01989)
(.stop 47 t02094 t01991)))
(.left false 406250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 47 t02095 t01989)
(.stop 47 t02096 t01989))
(.left true 1796653270721435546875000000
(.stop 47 t02095 t01991)
(.stop 47 t02096 t01991)))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 47 t02097 t01989)
(.stop 63 t02098 t01989))
(.left true 1796653270721435546875000000
(.stop 47 t02097 t01991)
(.stop 95 t02098 t01991)))))
(.left true 1738071441650390625000000000
(.left false 468750000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t02099 t01989)
(.stop 63 t02099 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02100 t01989)
(.stop 63 t02100 t01991)))
(.left false 468750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 47 t02101 t01989)
(.left false 453125000000000000000000000
(.stop 47 t02102 t01989)
(.stop 63 t02103 t01989)))
(.left true 1796653270721435546875000000
(.stop 47 t02101 t01991)
(.left false 453125000000000000000000000
(.stop 63 t02102 t01991)
(.stop 63 t02103 t01991))))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t02104 t01989)
(.left false 484375000000000000000000000
(.stop 63 t02105 t01989)
(.stop 63 t02106 t01989)))
(.left true 1796653270721435546875000000
(.stop 63 t02104 t01991)
(.left false 484375000000000000000000000
(.stop 63 t02105 t01991)
(.stop 63 t02106 t01991)))))))
(.left false 437500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 406250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 47 t02107 t01989)
(.stop 47 t02108 t01989))
(.left true 1917736530303955078125000000
(.stop 47 t02107 t01991)
(.stop 47 t02108 t01991)))
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 421875000000000000000000000
(.stop 47 t02109 t01989)
(.stop 47 t02110 t01989))
(.left false 421875000000000000000000000
(.stop 47 t02111 t01989)
(.stop 47 t02112 t01989)))
(.left true 1917736530303955078125000000
(.left false 421875000000000000000000000
(.stop 47 t02109 t01991)
(.stop 63 t02110 t01991))
(.left false 421875000000000000000000000
(.stop 47 t02111 t01991)
(.stop 47 t02112 t01991)))))
(.left false 406250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.stop 47 t02113 t01989)
(.stop 47 t02114 t01989))
(.left true 2044141292572021484375000000
(.stop 47 t02113 t01991)
(.stop 47 t02114 t01991)))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.stop 95 t02115 t01989)
(.stop 47 t02116 t01989))
(.left true 2044141292572021484375000000
(.left false 421875000000000000000000000
(.stop 47 t02117 t01991)
(.stop 47 t02118 t01991))
(.stop 47 t02116 t01991)))))
(.left true 1980266571044921875000000000
(.left false 468750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 453125000000000000000000000
(.stop 63 t02119 t01989)
(.stop 63 t02120 t01989))
(.left false 453125000000000000000000000
(.stop 63 t02121 t01989)
(.stop 63 t02122 t01989)))
(.left true 1917736530303955078125000000
(.left false 453125000000000000000000000
(.stop 63 t02119 t01991)
(.right false 249000000000000000000000000
(.stop 63 t02120 t01976)
(.stop 63 t02120 t01984)))
(.left false 453125000000000000000000000
(.stop 63 t02121 t01991)
(.right false 249000000000000000000000000
(.stop 47 t02122 t01976)
(.stop 47 t02122 t01984)))))
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 484375000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t02123 t02011)
(.stop 63 t02123 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02124 t02011)
(.stop 63 t02124 t02016)))
(.left false 484375000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02125 t01989)
(.stop 63 t02126 t01989))
(.left true 1948834359645843505859375000
(.stop 63 t02127 t01989)
(.stop 63 t02128 t01989))))
(.left true 1917736530303955078125000000
(.left false 484375000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02123 t01976)
(.stop 63 t02123 t01984))
(.right false 249000000000000000000000000
(.stop 63 t02124 t01976)
(.stop 63 t02124 t01984)))
(.left false 484375000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02129 t01976)
(.stop 63 t02129 t01984))
(.right false 249000000000000000000000000
(.stop 63 t02130 t01976)
(.stop 63 t02130 t01984))))))
(.left false 468750000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 453125000000000000000000000
(.stop 47 t02131 t01989)
(.stop 63 t02132 t01989))
(.stop 63 t02133 t01989))
(.left true 2044141292572021484375000000
(.left false 453125000000000000000000000
(.stop 63 t02131 t01991)
(.right false 249000000000000000000000000
(.stop 47 t02132 t01976)
(.stop 47 t02132 t01984)))
(.left false 453125000000000000000000000
(.stop 47 t02134 t01991)
(.stop 47 t02135 t01991))))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 484375000000000000000000000
(.left true 2012034952640533447265625000
(.stop 63 t02136 t01989)
(.stop 47 t02137 t01989))
(.left true 2012034952640533447265625000
(.stop 63 t02138 t01989)
(.stop 63 t02139 t01989)))
(.left false 484375000000000000000000000
(.stop 47 t02140 t01989)
(.stop 63 t02141 t01989)))
(.left true 2044141292572021484375000000
(.left false 484375000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02142 t01976)
(.stop 63 t02142 t01984))
(.right false 249000000000000000000000000
(.stop 63 t02143 t01976)
(.stop 63 t02143 t01984)))
(.left false 484375000000000000000000000
(.stop 47 t02140 t01991)
(.stop 63 t02141 t01991))))))))))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.left false 125000000000000000000000000
(.left true 2384185791015625000000000000
(.left false 62500000000000000000000000
(.stop 47 t02144 t01998)
(.stop 47 t02145 t01998))
(.stop 47 t02146 t01998))
(.left true 2384185791015625000000000000
(.left false 187500000000000000000000000
(.left true 2243976593017578125000000000
(.stop 31 t02147 t01998)
(.stop 31 t02148 t01998))
(.left true 2243976593017578125000000000
(.stop 47 t02149 t01998)
(.stop 31 t02150 t01998)))
(.left false 187500000000000000000000000
(.stop 31 t02151 t01998)
(.stop 31 t02152 t01998))))
(.left false 125000000000000000000000000
(.left true 3003387451171875000000000000
(.stop 31 t02153 t01998)
(.stop 23 t02154 t01998))
(.left true 3003387451171875000000000000
(.stop 31 t02155 t01998)
(.stop 23 t02156 t01998))))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.left true 2384185791015625000000000000
(.left false 312500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 281250000000000000000000000
(.stop 31 t02157 t01998)
(.stop 47 t02158 t01998))
(.stop 31 t02159 t01998))
(.left true 2243976593017578125000000000
(.left false 343750000000000000000000000
(.stop 47 t02160 t01998)
(.stop 47 t02161 t01998))
(.stop 47 t02162 t01998)))
(.left false 312500000000000000000000000
(.stop 31 t02163 t01998)
(.left true 2530117034912109375000000000
(.stop 31 t02164 t01998)
(.stop 31 t02165 t01998))))
(.left true 2384185791015625000000000000
(.left false 437500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 406250000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t02166 t01989)
(.stop 47 t02166 t01991))
(.right false 166000000000000000000000000
(.stop 47 t02167 t01989)
(.stop 47 t02167 t01991)))
(.left false 406250000000000000000000000
(.stop 31 t02168 t01998)
(.stop 47 t02169 t01998)))
(.left true 2243976593017578125000000000
(.left false 468750000000000000000000000
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.stop 47 t02170 t01989)
(.stop 47 t02171 t01989))
(.left true 2175981998443603515625000000
(.stop 47 t02170 t01991)
(.stop 47 t02171 t01991)))
(.left true 2175981998443603515625000000
(.right false 166000000000000000000000000
(.stop 47 t02172 t01989)
(.stop 47 t02172 t01991))
(.stop 47 t02173 t01998)))
(.left false 468750000000000000000000000
(.stop 47 t02174 t01998)
(.stop 47 t02175 t01998))))
(.left false 437500000000000000000000000
(.left true 2530117034912109375000000000
(.stop 31 t02176 t01998)
(.stop 31 t02177 t01998))
(.left true 2530117034912109375000000000
(.stop 47 t02178 t01998)
(.stop 31 t02179 t01998)))))
(.left false 375000000000000000000000000
(.left true 3003387451171875000000000000
(.left false 312500000000000000000000000
(.stop 31 t02180 t01998)
(.stop 31 t02181 t01998))
(.stop 23 t02182 t01998))
(.left true 3003387451171875000000000000
(.left false 437500000000000000000000000
(.stop 31 t02183 t01998)
(.stop 31 t02184 t01998))
(.stop 31 t02185 t01998)))))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.left false 125000000000000000000000000
(.stop 31 t02186 t01998)
(.stop 31 t02187 t01998))
(.left false 125000000000000000000000000
(.stop 23 t02188 t01998)
(.stop 23 t02189 t01998)))
(.left true 4119873046875000000000000000
(.left false 375000000000000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t02190 t01998)
(.stop 23 t02191 t01998))
(.left true 3721466064453125000000000000
(.stop 23 t02192 t01998)
(.stop 23 t02193 t01998)))
(.left false 375000000000000000000000000
(.stop 23 t02194 t01998)
(.stop 23 t02195 t01998)))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t02196 t01957)
(.stop 63 t02197 t01957))
(.right true 23203125000000000000000000
(.stop 63 t02198 t01962)
(.stop 47 t02198 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t02198 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02198 t01965)
(.stop 63 t02198 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02198 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02198 t01973)
(.stop 63 t02198 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t02198 t01981)
(.right true 23203125000000000000000000
(.stop 63 t02198 t01982)
(.stop 63 t02198 t01983)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02199 t01957)
(.stop 63 t02199 t01960))
(.right true 6875000000000000000000000
(.stop 63 t02200 t01957)
(.stop 63 t02200 t01960)))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02199 t01964)
(.left true 152587890625000000000000000
(.stop 47 t02201 t02012)
(.stop 47 t02202 t02012)))
(.right true 6875000000000000000000000
(.stop 63 t02200 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02200 t01965)
(.stop 63 t02200 t01966)))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02201 t01976)
(.stop 63 t02202 t01976))
(.right true 6875000000000000000000000
(.stop 63 t02200 t01972)
(.left true 152587890625000000000000000
(.stop 63 t02203 t01979)
(.stop 63 t02204 t01979))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02201 t01984)
(.stop 63 t02202 t01984))
(.left true 152587890625000000000000000
(.stop 63 t02203 t01984)
(.stop 63 t02204 t01984)))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t02205 t01989)
(.stop 47 t02206 t01989))
(.left true 418701171875000000000000000
(.stop 63 t02205 t01991)
(.stop 47 t02206 t01991)))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t02207 t01989)
(.stop 47 t02208 t01989))
(.left true 418701171875000000000000000
(.stop 63 t02207 t01991)
(.stop 63 t02208 t01991))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02209 t01957)
(.stop 63 t02209 t01960))
(.right true 6875000000000000000000000
(.stop 63 t02209 t01964)
(.right true 23203125000000000000000000
(.stop 63 t02209 t01965)
(.stop 47 t02209 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02209 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02209 t01973)
(.stop 63 t02209 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t02209 t01981)
(.stop 95 t02209 t01985))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02210 t01957)
(.stop 63 t02211 t01957))
(.right true 23203125000000000000000000
(.stop 63 t02212 t01962)
(.stop 63 t02212 t01963)))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t02210 t01964)
(.stop 63 t02211 t01964))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t02210 t01965)
(.stop 63 t02211 t01965))
(.stop 63 t02212 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02212 t01972)
(.right true 23203125000000000000000000
(.stop 63 t02212 t01973)
(.stop 63 t02212 t01974)))
(.left true 152587890625000000000000000
(.stop 63 t02210 t01984)
(.right true 6875000000000000000000000
(.stop 63 t02211 t01981)
(.stop 63 t02211 t01985)))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t02213 t01957)
(.stop 63 t02213 t01960))
(.right true 6875000000000000000000000
(.stop 63 t02213 t01964)
(.left false 875000000000000000000000000
(.stop 47 t02214 t02012)
(.stop 47 t02215 t02012))))
(.left false 875000000000000000000000000
(.stop 63 t02216 t01989)
(.stop 63 t02217 t01989)))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t02214 t01976)
(.stop 63 t02215 t01976))
(.left false 875000000000000000000000000
(.stop 63 t02214 t01984)
(.stop 63 t02215 t01984)))
(.left false 875000000000000000000000000
(.stop 63 t02216 t01991)
(.stop 63 t02217 t01991)))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02218 t01989)
(.stop 63 t02218 t01991))
(.left true 1046600341796875000000000000
(.stop 47 t02219 t01998)
(.stop 63 t02220 t01998)))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02221 t01989)
(.stop 63 t02221 t01991))
(.left true 1046600341796875000000000000
(.stop 47 t02222 t01998)
(.stop 63 t02223 t01998))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.stop 47 t02224 t01998)
(.stop 63 t02225 t01998))
(.left false 562500000000000000000000000
(.left true 1516475677490234375000000000
(.stop 47 t02226 t01998)
(.right false 166000000000000000000000000
(.stop 63 t02227 t01989)
(.stop 63 t02227 t01991)))
(.left true 1516475677490234375000000000
(.stop 47 t02228 t01998)
(.stop 95 t02229 t01998))))
(.left true 1856536865234375000000000000
(.left false 562500000000000000000000000
(.left true 1738071441650390625000000000
(.left false 531250000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02230 t01989)
(.stop 63 t02230 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02231 t01989)
(.stop 63 t02231 t01991)))
(.left false 531250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t02232 t01989)
(.left false 515625000000000000000000000
(.stop 63 t02233 t01989)
(.stop 63 t02234 t01989)))
(.left true 1796653270721435546875000000
(.stop 63 t02232 t01991)
(.left false 515625000000000000000000000
(.stop 63 t02233 t01991)
(.stop 63 t02234 t01991))))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t02235 t01989)
(.left false 546875000000000000000000000
(.stop 63 t02236 t01989)
(.stop 63 t02237 t01989)))
(.left true 1796653270721435546875000000
(.stop 63 t02235 t01991)
(.left false 546875000000000000000000000
(.stop 63 t02236 t01991)
(.stop 63 t02237 t01991))))))
(.left true 1738071441650390625000000000
(.left false 593750000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02238 t01989)
(.stop 63 t02238 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02239 t01989)
(.stop 63 t02239 t01991)))
(.left false 593750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t02240 t01989)
(.left false 578125000000000000000000000
(.stop 63 t02241 t01989)
(.stop 63 t02242 t01989)))
(.left true 1796653270721435546875000000
(.stop 63 t02240 t01991)
(.left false 578125000000000000000000000
(.stop 63 t02241 t01991)
(.stop 63 t02242 t01991))))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t02243 t01989)
(.stop 95 t02244 t01989))
(.left true 1796653270721435546875000000
(.stop 63 t02243 t01991)
(.stop 127 t02244 t01991))))))
(.left false 562500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 531250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 515625000000000000000000000
(.right false 83000000000000000000000000
(.stop 63 t02245 t02011)
(.stop 63 t02245 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02246 t02011)
(.stop 95 t02246 t02016)))
(.left false 515625000000000000000000000
(.left true 1948834359645843505859375000
(.stop 95 t02247 t01989)
(.stop 95 t02248 t01989))
(.left true 1948834359645843505859375000
(.right false 83000000000000000000000000
(.stop 63 t02249 t02011)
(.stop 63 t02249 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02250 t02011)
(.stop 63 t02250 t02016)))))
(.left true 1917736530303955078125000000
(.left false 515625000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02245 t01976)
(.stop 63 t02245 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02246 t01976)
(.stop 95 t02246 t01984)))
(.left false 515625000000000000000000000
(.right false 249000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02247 t01976)
(.stop 63 t02248 t01976))
(.left true 1948834359645843505859375000
(.stop 63 t02247 t01984)
(.stop 63 t02248 t01984)))
(.right false 249000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02249 t01976)
(.stop 63 t02250 t01976))
(.left true 1948834359645843505859375000
(.stop 63 t02249 t01984)
(.stop 63 t02250 t01984))))))
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 546875000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t02251 t02011)
(.stop 95 t02251 t02016))
(.right false 83000000000000000000000000
(.stop 95 t02252 t02011)
(.stop 95 t02252 t02016)))
(.left false 546875000000000000000000000
(.left true 1948834359645843505859375000
(.right false 83000000000000000000000000
(.stop 63 t02253 t02011)
(.stop 63 t02253 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02254 t02011)
(.stop 63 t02254 t02016)))
(.left true 1948834359645843505859375000
(.right false 83000000000000000000000000
(.stop 63 t02255 t02011)
(.stop 63 t02255 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02256 t02011)
(.stop 63 t02256 t02016)))))
(.left true 1917736530303955078125000000
(.left false 546875000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02251 t01976)
(.stop 95 t02251 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02252 t01976)
(.stop 95 t02252 t01984)))
(.left false 546875000000000000000000000
(.right false 249000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02253 t01976)
(.stop 63 t02254 t01976))
(.left true 1948834359645843505859375000
(.stop 63 t02253 t01984)
(.stop 63 t02254 t01984)))
(.right false 249000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02255 t01976)
(.stop 63 t02256 t01976))
(.left true 1948834359645843505859375000
(.stop 63 t02255 t01984)
(.stop 63 t02256 t01984)))))))
(.left false 531250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 515625000000000000000000000
(.left true 2012034952640533447265625000
(.stop 95 t02257 t01989)
(.stop 63 t02258 t01989))
(.left true 2012034952640533447265625000
(.right false 83000000000000000000000000
(.stop 63 t02259 t02011)
(.stop 63 t02259 t02016))
(.stop 95 t02260 t01989)))
(.left false 515625000000000000000000000
(.stop 63 t02261 t01989)
(.left true 2076587378978729248046875000
(.stop 63 t02262 t01989)
(.stop 47 t02263 t01989))))
(.left true 2044141292572021484375000000
(.left false 515625000000000000000000000
(.right false 249000000000000000000000000
(.left true 2012034952640533447265625000
(.stop 63 t02257 t01976)
(.stop 47 t02258 t01976))
(.left true 2012034952640533447265625000
(.stop 63 t02257 t01984)
(.stop 47 t02258 t01984)))
(.right false 249000000000000000000000000
(.left true 2012034952640533447265625000
(.stop 63 t02259 t01976)
(.stop 63 t02260 t01976))
(.left true 2012034952640533447265625000
(.stop 63 t02259 t01984)
(.stop 63 t02260 t01984))))
(.left false 515625000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02261 t01976)
(.stop 63 t02261 t01984))
(.right false 249000000000000000000000000
(.stop 63 t02264 t01976)
(.stop 63 t02264 t01984)))))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 546875000000000000000000000
(.left true 2012034952640533447265625000
(.right false 83000000000000000000000000
(.stop 63 t02265 t02011)
(.stop 63 t02265 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02266 t02011)
(.stop 63 t02266 t02016)))
(.left true 2012034952640533447265625000
(.right false 83000000000000000000000000
(.stop 63 t02267 t02011)
(.stop 63 t02267 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02268 t02011)
(.stop 63 t02268 t02016))))
(.left false 546875000000000000000000000
(.left true 2076587378978729248046875000
(.stop 63 t02269 t01989)
(.stop 47 t02270 t01989))
(.left true 2076587378978729248046875000
(.stop 63 t02271 t01989)
(.stop 63 t02272 t01989))))
(.left true 2044141292572021484375000000
(.left false 546875000000000000000000000
(.right false 249000000000000000000000000
(.left true 2012034952640533447265625000
(.stop 63 t02265 t01976)
(.stop 63 t02266 t01976))
(.left true 2012034952640533447265625000
(.stop 63 t02265 t01984)
(.stop 63 t02266 t01984)))
(.right false 249000000000000000000000000
(.left true 2012034952640533447265625000
(.stop 63 t02267 t01976)
(.stop 63 t02268 t01976))
(.left true 2012034952640533447265625000
(.stop 63 t02267 t01984)
(.stop 63 t02268 t01984))))
(.left false 546875000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02273 t01976)
(.stop 63 t02273 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02274 t01976)
(.stop 95 t02274 t01984)))))))
(.left true 1980266571044921875000000000
(.left false 593750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 578125000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t02275 t02011)
(.stop 95 t02275 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02276 t02011)
(.stop 95 t02276 t02016)))
(.left false 578125000000000000000000000
(.left true 1948834359645843505859375000
(.right false 83000000000000000000000000
(.stop 63 t02277 t02011)
(.stop 63 t02277 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02278 t02011)
(.stop 63 t02278 t02016)))
(.right false 83000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02279 t02011)
(.stop 63 t02280 t02011))
(.left true 1948834359645843505859375000
(.stop 63 t02279 t02016)
(.stop 63 t02280 t02016)))))
(.left true 1917736530303955078125000000
(.left false 578125000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02275 t01976)
(.stop 95 t02275 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02276 t01976)
(.stop 95 t02276 t01984)))
(.left false 578125000000000000000000000
(.right false 249000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02277 t01976)
(.stop 63 t02278 t01976))
(.left true 1948834359645843505859375000
(.stop 63 t02277 t01984)
(.stop 63 t02278 t01984)))
(.right false 249000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02279 t01976)
(.stop 63 t02280 t01976))
(.left true 1948834359645843505859375000
(.stop 63 t02279 t01984)
(.stop 63 t02280 t01984))))))
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 609375000000000000000000000
(.stop 95 t02281 t01989)
(.stop 95 t02282 t01989))
(.left false 609375000000000000000000000
(.right false 83000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02283 t02011)
(.stop 63 t02284 t02011))
(.left true 1948834359645843505859375000
(.stop 63 t02283 t02016)
(.stop 63 t02284 t02016)))
(.right false 83000000000000000000000000
(.stop 95 t02285 t02011)
(.stop 95 t02285 t02016))))
(.left true 1917736530303955078125000000
(.left false 609375000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02281 t01976)
(.stop 63 t02281 t01984))
(.right false 249000000000000000000000000
(.stop 63 t02282 t01976)
(.stop 63 t02282 t01984)))
(.left false 609375000000000000000000000
(.right false 249000000000000000000000000
(.left true 1948834359645843505859375000
(.stop 63 t02283 t01976)
(.stop 63 t02284 t01976))
(.left true 1948834359645843505859375000
(.stop 63 t02283 t01984)
(.stop 63 t02284 t01984)))
(.right false 249000000000000000000000000
(.stop 95 t02285 t01976)
(.stop 95 t02285 t01984))))))
(.left false 593750000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 578125000000000000000000000
(.left true 2012034952640533447265625000
(.right false 83000000000000000000000000
(.stop 63 t02286 t02011)
(.stop 63 t02286 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02287 t02011)
(.stop 63 t02287 t02016)))
(.left true 2012034952640533447265625000
(.right false 83000000000000000000000000
(.stop 63 t02288 t02011)
(.stop 63 t02288 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02289 t02011)
(.stop 63 t02289 t02016))))
(.left false 578125000000000000000000000
(.left true 2076587378978729248046875000
(.stop 63 t02290 t01989)
(.stop 63 t02291 t01989))
(.left true 2076587378978729248046875000
(.stop 95 t02292 t01989)
(.stop 63 t02293 t01989))))
(.left true 2044141292572021484375000000
(.left false 578125000000000000000000000
(.right false 249000000000000000000000000
(.left true 2012034952640533447265625000
(.stop 63 t02286 t01976)
(.stop 63 t02287 t01976))
(.left true 2012034952640533447265625000
(.stop 63 t02286 t01984)
(.stop 63 t02287 t01984)))
(.right false 249000000000000000000000000
(.left true 2012034952640533447265625000
(.stop 63 t02288 t01976)
(.stop 63 t02289 t01976))
(.left true 2012034952640533447265625000
(.stop 63 t02288 t01984)
(.stop 63 t02289 t01984))))
(.left false 578125000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02294 t01976)
(.stop 95 t02294 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02295 t01976)
(.stop 95 t02295 t01984)))))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 609375000000000000000000000
(.left true 2012034952640533447265625000
(.right false 83000000000000000000000000
(.stop 63 t02296 t02011)
(.stop 63 t02296 t02016))
(.right false 83000000000000000000000000
(.stop 63 t02297 t02011)
(.stop 63 t02297 t02016)))
(.left true 2012034952640533447265625000
(.stop 95 t02298 t01989)
(.stop 95 t02299 t01989)))
(.left false 609375000000000000000000000
(.left true 2076587378978729248046875000
(.stop 95 t02300 t01989)
(.stop 63 t02301 t01989))
(.left true 2076587378978729248046875000
(.stop 95 t02302 t01989)
(.stop 63 t02303 t01989))))
(.left true 2044141292572021484375000000
(.left false 609375000000000000000000000
(.right false 249000000000000000000000000
(.left true 2012034952640533447265625000
(.stop 63 t02296 t01976)
(.stop 63 t02297 t01976))
(.left true 2012034952640533447265625000
(.stop 63 t02296 t01984)
(.stop 63 t02297 t01984)))
(.right false 249000000000000000000000000
(.stop 95 t02304 t01976)
(.stop 95 t02304 t01984)))
(.left false 609375000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02305 t01976)
(.stop 95 t02305 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02306 t01976)
(.stop 95 t02306 t01984))))))))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.stop 63 t02307 t01998)
(.stop 63 t02308 t01998))
(.left false 687500000000000000000000000
(.left true 1516475677490234375000000000
(.stop 47 t02309 t01998)
(.stop 95 t02310 t01998))
(.right false 166000000000000000000000000
(.stop 95 t02311 t01989)
(.stop 127 t02311 t01991))))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.left false 656250000000000000000000000
(.stop 63 t02312 t01989)
(.stop 63 t02313 t01989))
(.left false 656250000000000000000000000
(.stop 63 t02312 t01991)
(.stop 63 t02313 t01991)))
(.left false 656250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t02314 t01989)
(.stop 63 t02315 t01989))
(.left true 1796653270721435546875000000
(.stop 63 t02314 t01991)
(.stop 95 t02315 t01991)))
(.right false 166000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 63 t02316 t01989)
(.stop 63 t02317 t01989))
(.left true 1796653270721435546875000000
(.stop 63 t02316 t01991)
(.stop 63 t02317 t01991)))))
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.stop 95 t02318 t01989)
(.stop 95 t02318 t01991))
(.left false 718750000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t02319 t01989)
(.stop 95 t02319 t01991))
(.right false 166000000000000000000000000
(.stop 95 t02320 t01989)
(.stop 95 t02320 t01991)))))
(.left false 687500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 656250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.left false 640625000000000000000000000
(.stop 95 t02321 t01989)
(.stop 63 t02322 t01989))
(.left false 640625000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t02323 t02011)
(.stop 95 t02323 t02016))
(.stop 127 t02324 t01989)))
(.left true 1917736530303955078125000000
(.left false 640625000000000000000000000
(.stop 95 t02321 t01991)
(.stop 95 t02322 t01991))
(.left false 640625000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02323 t01976)
(.stop 95 t02323 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02324 t01976)
(.stop 95 t02324 t01984)))))
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 95 t02325 t01989)
(.left false 671875000000000000000000000
(.stop 95 t02326 t01989)
(.stop 95 t02327 t01989)))
(.left true 1917736530303955078125000000
(.left false 671875000000000000000000000
(.stop 63 t02328 t01991)
(.stop 63 t02329 t01991))
(.left false 671875000000000000000000000
(.stop 127 t02326 t01991)
(.stop 95 t02327 t01991)))))
(.left false 656250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 640625000000000000000000000
(.left true 2012034952640533447265625000
(.stop 95 t02330 t01989)
(.stop 95 t02331 t01989))
(.left true 2012034952640533447265625000
(.stop 95 t02332 t01989)
(.stop 63 t02333 t01989)))
(.left false 640625000000000000000000000
(.left true 2076587378978729248046875000
(.stop 95 t02334 t01989)
(.stop 63 t02335 t01989))
(.left true 2076587378978729248046875000
(.stop 63 t02336 t01989)
(.stop 63 t02337 t01989))))
(.left true 2044141292572021484375000000
(.left false 640625000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02338 t01976)
(.stop 95 t02338 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02339 t01976)
(.stop 95 t02339 t01984)))
(.left false 640625000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02340 t01976)
(.stop 95 t02340 t01984))
(.right false 249000000000000000000000000
(.stop 95 t02341 t01976)
(.stop 95 t02341 t01984)))))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 671875000000000000000000000
(.stop 95 t02342 t01989)
(.stop 95 t02343 t01989))
(.left false 671875000000000000000000000
(.stop 95 t02344 t01989)
(.stop 95 t02345 t01989)))
(.left true 2044141292572021484375000000
(.left false 671875000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t02342 t01976)
(.stop 63 t02342 t01984))
(.stop 95 t02343 t01991))
(.left false 671875000000000000000000000
(.right false 249000000000000000000000000
(.stop 63 t02344 t01976)
(.stop 63 t02344 t01984))
(.stop 95 t02345 t01991))))))
(.left true 1980266571044921875000000000
(.left false 718750000000000000000000000
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 95 t02346 t01989)
(.left false 703125000000000000000000000
(.stop 63 t02347 t01989)
(.stop 63 t02348 t01989)))
(.left true 1917736530303955078125000000
(.stop 95 t02346 t01991)
(.left false 703125000000000000000000000
(.stop 95 t02347 t01991)
(.stop 63 t02348 t01991))))
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 63 t02349 t01989)
(.stop 95 t02350 t01989))
(.left true 1917736530303955078125000000
(.stop 63 t02349 t01991)
(.stop 95 t02350 t01991))))
(.left false 718750000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.left false 703125000000000000000000000
(.stop 95 t02351 t01989)
(.stop 63 t02352 t01989))
(.left false 703125000000000000000000000
(.stop 63 t02353 t01989)
(.stop 63 t02354 t01989)))
(.left true 2044141292572021484375000000
(.left false 703125000000000000000000000
(.stop 95 t02351 t01991)
(.stop 95 t02352 t01991))
(.left false 703125000000000000000000000
(.stop 95 t02353 t01991)
(.stop 63 t02354 t01991))))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.stop 127 t02355 t01989)
(.stop 95 t02356 t01989))
(.left true 2044141292572021484375000000
(.left false 734375000000000000000000000
(.stop 63 t02357 t01991)
(.stop 63 t02358 t01991))
(.left false 734375000000000000000000000
(.stop 63 t02359 t01991)
(.stop 63 t02360 t01991)))))))))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 562500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 531250000000000000000000000
(.left true 2175981998443603515625000000
(.right false 166000000000000000000000000
(.stop 63 t02361 t01989)
(.left false 515625000000000000000000000
(.stop 47 t02362 t01991)
(.stop 47 t02363 t01991)))
(.right false 166000000000000000000000000
(.stop 47 t02364 t01989)
(.stop 47 t02364 t01991)))
(.left true 2175981998443603515625000000
(.right false 166000000000000000000000000
(.left false 546875000000000000000000000
(.stop 47 t02365 t01989)
(.stop 47 t02366 t01989))
(.left false 546875000000000000000000000
(.stop 47 t02365 t01991)
(.stop 63 t02366 t01991)))
(.right false 166000000000000000000000000
(.stop 47 t02367 t01989)
(.stop 47 t02367 t01991))))
(.left false 531250000000000000000000000
(.stop 63 t02368 t01998)
(.left true 2313373088836669921875000000
(.stop 47 t02369 t01998)
(.stop 47 t02370 t01998))))
(.left true 2243976593017578125000000000
(.left false 593750000000000000000000000
(.left true 2175981998443603515625000000
(.right false 166000000000000000000000000
(.left false 578125000000000000000000000
(.stop 63 t02371 t01989)
(.stop 63 t02372 t01989))
(.left false 578125000000000000000000000
(.stop 63 t02371 t01991)
(.stop 63 t02372 t01991)))
(.right false 166000000000000000000000000
(.stop 47 t02373 t01989)
(.stop 47 t02373 t01991)))
(.left true 2175981998443603515625000000
(.right false 166000000000000000000000000
(.left false 609375000000000000000000000
(.stop 63 t02374 t01989)
(.stop 63 t02375 t01989))
(.left false 609375000000000000000000000
(.stop 63 t02374 t01991)
(.stop 63 t02375 t01991)))
(.right false 166000000000000000000000000
(.stop 63 t02376 t01989)
(.stop 63 t02376 t01991))))
(.left false 593750000000000000000000000
(.left true 2313373088836669921875000000
(.stop 47 t02377 t01998)
(.stop 47 t02378 t01998))
(.left true 2313373088836669921875000000
(.stop 47 t02379 t01998)
(.stop 47 t02380 t01998)))))
(.left false 562500000000000000000000000
(.left true 2530117034912109375000000000
(.stop 47 t02381 t01998)
(.stop 31 t02382 t01998))
(.left true 2530117034912109375000000000
(.left false 593750000000000000000000000
(.stop 47 t02383 t01998)
(.stop 47 t02384 t01998))
(.stop 31 t02385 t01998))))
(.left true 3003387451171875000000000000
(.left false 562500000000000000000000000
(.stop 31 t02386 t01998)
(.stop 31 t02387 t01998))
(.left false 562500000000000000000000000
(.stop 23 t02388 t01998)
(.stop 23 t02389 t01998))))
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 687500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 656250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.left false 640625000000000000000000000
(.stop 63 t02390 t01989)
(.stop 63 t02391 t01989))
(.stop 63 t02392 t01989))
(.left true 2175981998443603515625000000
(.left false 640625000000000000000000000
(.stop 63 t02390 t01991)
(.stop 63 t02391 t01991))
(.stop 63 t02392 t01991)))
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.left false 671875000000000000000000000
(.stop 63 t02393 t01989)
(.stop 63 t02394 t01989))
(.stop 63 t02395 t01989))
(.left true 2175981998443603515625000000
(.left false 671875000000000000000000000
(.stop 63 t02393 t01991)
(.stop 63 t02394 t01991))
(.stop 63 t02395 t01991))))
(.left false 656250000000000000000000000
(.left true 2313373088836669921875000000
(.stop 63 t02396 t01998)
(.stop 47 t02397 t01998))
(.left true 2313373088836669921875000000
(.stop 63 t02398 t01998)
(.stop 47 t02399 t01998))))
(.left true 2243976593017578125000000000
(.left false 718750000000000000000000000
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.left false 703125000000000000000000000
(.stop 63 t02400 t01989)
(.stop 63 t02401 t01989))
(.stop 63 t02402 t01989))
(.left true 2175981998443603515625000000
(.left false 703125000000000000000000000
(.stop 63 t02400 t01991)
(.stop 63 t02401 t01991))
(.stop 63 t02402 t01991)))
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.stop 95 t02403 t01989)
(.stop 63 t02404 t01989))
(.left true 2175981998443603515625000000
(.stop 127 t02403 t01991)
(.stop 63 t02404 t01991))))
(.left false 718750000000000000000000000
(.left true 2313373088836669921875000000
(.stop 95 t02405 t01998)
(.stop 47 t02406 t01998))
(.left true 2313373088836669921875000000
(.stop 95 t02407 t01998)
(.stop 47 t02408 t01998)))))
(.left false 687500000000000000000000000
(.left true 2530117034912109375000000000
(.left false 656250000000000000000000000
(.stop 47 t02409 t01998)
(.stop 47 t02410 t01998))
(.stop 47 t02411 t01998))
(.left true 2530117034912109375000000000
(.left false 718750000000000000000000000
(.stop 47 t02412 t01998)
(.stop 47 t02413 t01998))
(.stop 47 t02414 t01998))))
(.left true 3003387451171875000000000000
(.left false 687500000000000000000000000
(.stop 47 t02415 t01998)
(.stop 63 t02416 t01998))
(.left false 687500000000000000000000000
(.stop 23 t02417 t01998)
(.stop 31 t02418 t01998)))))
(.left true 4119873046875000000000000000
(.left false 625000000000000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t02419 t01998)
(.stop 23 t02420 t01998))
(.left true 3721466064453125000000000000
(.stop 31 t02421 t01998)
(.stop 23 t02422 t01998)))
(.left false 625000000000000000000000000
(.left true 4545745849609375000000000000
(.stop 15 t02423 t01998)
(.stop 15 t02424 t01998))
(.left true 4545745849609375000000000000
(.stop 23 t02425 t01998)
(.stop 15 t02426 t01998))))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02427 t01989)
(.stop 63 t02427 t01991))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.stop 47 t02428 t01989)
(.stop 63 t02429 t01989))
(.left true 1046600341796875000000000000
(.stop 47 t02428 t01991)
(.stop 63 t02429 t01991))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02430 t01989)
(.stop 63 t02430 t01991))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.stop 47 t02431 t01989)
(.stop 63 t02432 t01989))
(.left true 1046600341796875000000000000
(.stop 47 t02431 t01991)
(.stop 63 t02432 t01991)))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.stop 63 t02433 t01998)
(.stop 63 t02434 t01998))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t02435 t01989)
(.stop 95 t02435 t01991))
(.right false 166000000000000000000000000
(.stop 95 t02436 t01989)
(.stop 95 t02436 t01991))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.stop 95 t02437 t01989)
(.stop 95 t02437 t01991))
(.right false 166000000000000000000000000
(.left false 781250000000000000000000000
(.stop 63 t02438 t01989)
(.stop 63 t02439 t01989))
(.left false 781250000000000000000000000
(.stop 63 t02438 t01991)
(.stop 63 t02439 t01991))))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 63 t02440 t01989)
(.left false 843750000000000000000000000
(.stop 63 t02441 t01989)
(.stop 63 t02442 t01989)))
(.left true 1738071441650390625000000000
(.stop 63 t02440 t01991)
(.left false 843750000000000000000000000
(.stop 63 t02441 t01991)
(.stop 63 t02442 t01991)))))
(.left false 812500000000000000000000000
(.left true 1980266571044921875000000000
(.left false 781250000000000000000000000
(.right false 166000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 63 t02443 t01989)
(.stop 95 t02444 t01989))
(.left true 1917736530303955078125000000
(.stop 63 t02443 t01991)
(.stop 95 t02444 t01991)))
(.right false 166000000000000000000000000
(.stop 95 t02445 t01989)
(.left true 1917736530303955078125000000
(.stop 63 t02446 t01991)
(.stop 63 t02447 t01991))))
(.left false 781250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.stop 95 t02448 t01989)
(.stop 95 t02449 t01989))
(.left true 2044141292572021484375000000
(.stop 95 t02448 t01991)
(.stop 95 t02449 t01991)))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.stop 63 t02450 t01989)
(.stop 63 t02451 t01989))
(.left true 2044141292572021484375000000
(.stop 95 t02450 t01991)
(.stop 95 t02451 t01991)))))
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t02452 t01989)
(.stop 95 t02453 t01989))
(.left false 843750000000000000000000000
(.stop 95 t02452 t01991)
(.stop 95 t02453 t01991)))
(.left false 843750000000000000000000000
(.right false 166000000000000000000000000
(.stop 127 t02454 t01989)
(.left true 2044141292572021484375000000
(.stop 63 t02455 t01991)
(.stop 63 t02456 t01991)))
(.right false 166000000000000000000000000
(.stop 95 t02457 t01989)
(.stop 95 t02457 t01991)))))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t02458 t01989)
(.stop 47 t02459 t01989))
(.left false 937500000000000000000000000
(.stop 63 t02458 t01991)
(.stop 47 t02459 t01991)))
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02460 t01989)
(.stop 95 t02460 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02461 t01989)
(.stop 63 t02461 t01991))))
(.left true 1856536865234375000000000000
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 63 t02462 t01989)
(.stop 95 t02463 t01989))
(.left true 1738071441650390625000000000
(.stop 63 t02462 t01991)
(.stop 95 t02463 t01991)))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 63 t02464 t01989)
(.stop 95 t02465 t01989))
(.left true 1738071441650390625000000000
(.stop 63 t02464 t01991)
(.stop 95 t02465 t01991))))
(.left false 937500000000000000000000000
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t02466 t01989)
(.stop 63 t02467 t01989))
(.left false 906250000000000000000000000
(.stop 63 t02466 t01991)
(.stop 63 t02467 t01991)))
(.left false 906250000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t02468 t01989)
(.stop 95 t02468 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02469 t01989)
(.stop 95 t02469 t01991))))
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t02470 t01989)
(.stop 63 t02471 t01989))
(.left false 968750000000000000000000000
(.stop 63 t02470 t01991)
(.stop 63 t02471 t01991)))
(.left false 968750000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02472 t01989)
(.stop 63 t02472 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02473 t01989)
(.stop 63 t02473 t01991)))))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 812500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 781250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.stop 95 t02474 t01989)
(.stop 63 t02475 t01989))
(.left true 2175981998443603515625000000
(.stop 95 t02474 t01991)
(.stop 63 t02475 t01991)))
(.right false 166000000000000000000000000
(.left true 2175981998443603515625000000
(.stop 63 t02476 t01989)
(.stop 63 t02477 t01989))
(.left true 2175981998443603515625000000
(.stop 63 t02476 t01991)
(.stop 63 t02477 t01991))))
(.left false 781250000000000000000000000
(.left true 2313373088836669921875000000
(.stop 95 t02478 t01998)
(.stop 47 t02479 t01998))
(.right false 166000000000000000000000000
(.stop 63 t02480 t01989)
(.stop 95 t02480 t01991))))
(.left true 2243976593017578125000000000
(.left false 843750000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t02481 t01989)
(.left true 2175981998443603515625000000
(.stop 63 t02482 t01991)
(.stop 63 t02483 t01991)))
(.right false 166000000000000000000000000
(.stop 95 t02484 t01989)
(.stop 95 t02484 t01991)))
(.left false 843750000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02485 t01989)
(.stop 63 t02485 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02486 t01989)
(.stop 63 t02486 t01991)))))
(.left false 812500000000000000000000000
(.left true 2530117034912109375000000000
(.left false 781250000000000000000000000
(.stop 47 t02487 t01998)
(.stop 47 t02488 t01998))
(.stop 47 t02489 t01998))
(.left true 2530117034912109375000000000
(.left false 843750000000000000000000000
(.stop 47 t02490 t01998)
(.stop 47 t02491 t01998))
(.stop 63 t02492 t01998))))
(.left true 3003387451171875000000000000
(.left false 812500000000000000000000000
(.left true 2839603424072265625000000000
(.stop 31 t02493 t01998)
(.stop 31 t02494 t01998))
(.left true 2839603424072265625000000000
(.stop 47 t02495 t01998)
(.stop 31 t02496 t01998)))
(.left false 812500000000000000000000000
(.stop 31 t02497 t01998)
(.stop 31 t02498 t01998))))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.left true 2384185791015625000000000000
(.left true 2243976593017578125000000000
(.left false 906250000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02499 t01989)
(.stop 95 t02499 t01991))
(.right false 166000000000000000000000000
(.stop 63 t02500 t01989)
(.stop 63 t02500 t01991)))
(.left false 906250000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02501 t01989)
(.stop 63 t02501 t01991))
(.stop 127 t02502 t01998)))
(.left true 2530117034912109375000000000
(.left false 906250000000000000000000000
(.stop 47 t02503 t01998)
(.stop 47 t02504 t01998))
(.left false 906250000000000000000000000
(.stop 47 t02505 t01998)
(.stop 47 t02506 t01998))))
(.left true 2384185791015625000000000000
(.left true 2243976593017578125000000000
(.left false 968750000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t02507 t01989)
(.stop 63 t02507 t01991))
(.stop 127 t02508 t01998))
(.left false 968750000000000000000000000
(.stop 95 t02509 t01998)
(.stop 95 t02510 t01998)))
(.left true 2530117034912109375000000000
(.left false 968750000000000000000000000
(.stop 63 t02511 t01998)
(.stop 63 t02512 t01998))
(.left false 968750000000000000000000000
(.stop 47 t02513 t01998)
(.stop 47 t02514 t01998)))))
(.left false 937500000000000000000000000
(.left true 3003387451171875000000000000
(.left true 2839603424072265625000000000
(.stop 47 t02515 t01998)
(.stop 31 t02516 t01998))
(.stop 31 t02517 t01998))
(.left true 3003387451171875000000000000
(.left true 2839603424072265625000000000
(.stop 47 t02518 t01998)
(.stop 31 t02519 t01998))
(.stop 47 t02520 t01998)))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.left true 3721466064453125000000000000
(.left false 812500000000000000000000000
(.stop 23 t02521 t01998)
(.stop 23 t02522 t01998))
(.left false 812500000000000000000000000
(.stop 23 t02523 t01998)
(.stop 23 t02524 t01998)))
(.left true 4545745849609375000000000000
(.stop 23 t02525 t01998)
(.stop 23 t02526 t01998)))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t02527 t01998)
(.stop 23 t02528 t01998))
(.left true 3721466064453125000000000000
(.stop 23 t02529 t01998)
(.stop 23 t02530 t01998)))
(.left false 937500000000000000000000000
(.left true 4545745849609375000000000000
(.stop 15 t02531 t01998)
(.stop 15 t02532 t01998))
(.left true 4545745849609375000000000000
(.stop 15 t02533 t01998)
(.stop 15 t02534 t01998))))))))))

theorem tree00_ok : Route.test 92 359 53969524401314 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R008
