import Subthree.CheckedTree
import Subthree.Sides.Part400
import Subthree.Sides.Part401
import Subthree.Sides.Part402
import Subthree.Sides.Part403
import Subthree.Sides.Part404
import Subthree.Sides.Part405
import Subthree.Sides.Part406

/-! All 4935 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R065
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b5,16,17,-3,92898485,65371510652851⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨320,92,0,30⟩
def gy : Grid := ⟨340,92,0,0⟩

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

def t33942 : Card gx false := ⟨Group400.side33942,Group400.side33942_sound⟩
def t33943 : Card gy true := ⟨Group400.side33943,Group400.side33943_sound⟩
def t33944 : Card gx false := ⟨Group400.side33944,Group400.side33944_sound⟩
def t33945 : Card gy true := ⟨Group400.side33945,Group400.side33945_sound⟩
def t33946 : Card gy true := ⟨Group400.side33946,Group400.side33946_sound⟩
def t33947 : Card gy true := ⟨Group400.side33947,Group400.side33947_sound⟩
def t33948 : Card gy true := ⟨Group400.side33948,Group400.side33948_sound⟩
def t33949 : Card gy true := ⟨Group400.side33949,Group400.side33949_sound⟩
def t33950 : Card gy true := ⟨Group400.side33950,Group400.side33950_sound⟩
def t33951 : Card gy true := ⟨Group400.side33951,Group400.side33951_sound⟩
def t33952 : Card gx false := ⟨Group400.side33952,Group400.side33952_sound⟩
def t33953 : Card gx false := ⟨Group400.side33953,Group400.side33953_sound⟩
def t33954 : Card gy true := ⟨Group400.side33954,Group400.side33954_sound⟩
def t33955 : Card gy true := ⟨Group400.side33955,Group400.side33955_sound⟩
def t33956 : Card gx false := ⟨Group400.side33956,Group400.side33956_sound⟩
def t33957 : Card gx false := ⟨Group400.side33957,Group400.side33957_sound⟩
def t33958 : Card gx false := ⟨Group400.side33958,Group400.side33958_sound⟩
def t33959 : Card gx false := ⟨Group400.side33959,Group400.side33959_sound⟩
def t33960 : Card gx false := ⟨Group400.side33960,Group400.side33960_sound⟩
def t33961 : Card gy true := ⟨Group400.side33961,Group400.side33961_sound⟩
def t33962 : Card gx false := ⟨Group400.side33962,Group400.side33962_sound⟩
def t33963 : Card gy true := ⟨Group400.side33963,Group400.side33963_sound⟩
def t33964 : Card gx false := ⟨Group400.side33964,Group400.side33964_sound⟩
def t33965 : Card gx false := ⟨Group400.side33965,Group400.side33965_sound⟩
def t33966 : Card gx false := ⟨Group400.side33966,Group400.side33966_sound⟩
def t33967 : Card gx false := ⟨Group400.side33967,Group400.side33967_sound⟩
def t33968 : Card gx false := ⟨Group400.side33968,Group400.side33968_sound⟩
def t33969 : Card gy true := ⟨Group400.side33969,Group400.side33969_sound⟩
def t33970 : Card gy true := ⟨Group400.side33970,Group400.side33970_sound⟩
def t33971 : Card gy true := ⟨Group400.side33971,Group400.side33971_sound⟩
def t33972 : Card gy true := ⟨Group400.side33972,Group400.side33972_sound⟩
def t33973 : Card gx false := ⟨Group400.side33973,Group400.side33973_sound⟩
def t33974 : Card gx false := ⟨Group400.side33974,Group400.side33974_sound⟩
def t33975 : Card gx false := ⟨Group400.side33975,Group400.side33975_sound⟩
def t33976 : Card gx false := ⟨Group400.side33976,Group400.side33976_sound⟩
def t33977 : Card gy true := ⟨Group400.side33977,Group400.side33977_sound⟩
def t33978 : Card gy true := ⟨Group400.side33978,Group400.side33978_sound⟩
def t33979 : Card gx false := ⟨Group400.side33979,Group400.side33979_sound⟩
def t33980 : Card gx false := ⟨Group400.side33980,Group400.side33980_sound⟩
def t33981 : Card gx false := ⟨Group400.side33981,Group400.side33981_sound⟩
def t33982 : Card gy true := ⟨Group400.side33982,Group400.side33982_sound⟩
def t33983 : Card gy true := ⟨Group400.side33983,Group400.side33983_sound⟩
def t33984 : Card gx false := ⟨Group400.side33984,Group400.side33984_sound⟩
def t33985 : Card gx false := ⟨Group400.side33985,Group400.side33985_sound⟩
def t33986 : Card gx false := ⟨Group400.side33986,Group400.side33986_sound⟩
def t33987 : Card gy true := ⟨Group400.side33987,Group400.side33987_sound⟩
def t33988 : Card gy true := ⟨Group400.side33988,Group400.side33988_sound⟩
def t33989 : Card gx false := ⟨Group400.side33989,Group400.side33989_sound⟩
def t33990 : Card gx false := ⟨Group400.side33990,Group400.side33990_sound⟩
def t33991 : Card gy true := ⟨Group400.side33991,Group400.side33991_sound⟩
def t33992 : Card gy true := ⟨Group400.side33992,Group400.side33992_sound⟩
def t33993 : Card gx false := ⟨Group400.side33993,Group400.side33993_sound⟩
def t33994 : Card gx false := ⟨Group400.side33994,Group400.side33994_sound⟩
def t33995 : Card gx false := ⟨Group400.side33995,Group400.side33995_sound⟩
def t33996 : Card gx false := ⟨Group400.side33996,Group400.side33996_sound⟩
def t33997 : Card gx false := ⟨Group400.side33997,Group400.side33997_sound⟩
def t33998 : Card gx false := ⟨Group400.side33998,Group400.side33998_sound⟩
def t33999 : Card gx false := ⟨Group400.side33999,Group400.side33999_sound⟩
def t34000 : Card gx false := ⟨Group400.side34000,Group400.side34000_sound⟩
def t34001 : Card gx false := ⟨Group400.side34001,Group400.side34001_sound⟩
def t34002 : Card gy true := ⟨Group400.side34002,Group400.side34002_sound⟩
def t34003 : Card gy true := ⟨Group400.side34003,Group400.side34003_sound⟩
def t34004 : Card gx false := ⟨Group400.side34004,Group400.side34004_sound⟩
def t34005 : Card gx false := ⟨Group400.side34005,Group400.side34005_sound⟩
def t34006 : Card gy true := ⟨Group400.side34006,Group400.side34006_sound⟩
def t34007 : Card gy true := ⟨Group400.side34007,Group400.side34007_sound⟩
def t34008 : Card gx false := ⟨Group400.side34008,Group400.side34008_sound⟩
def t34009 : Card gx false := ⟨Group400.side34009,Group400.side34009_sound⟩
def t34010 : Card gx false := ⟨Group400.side34010,Group400.side34010_sound⟩
def t34011 : Card gx false := ⟨Group400.side34011,Group400.side34011_sound⟩
def t34012 : Card gx false := ⟨Group400.side34012,Group400.side34012_sound⟩
def t34013 : Card gx false := ⟨Group400.side34013,Group400.side34013_sound⟩
def t34014 : Card gx false := ⟨Group400.side34014,Group400.side34014_sound⟩
def t34015 : Card gx false := ⟨Group400.side34015,Group400.side34015_sound⟩
def t34016 : Card gx false := ⟨Group400.side34016,Group400.side34016_sound⟩
def t34017 : Card gx false := ⟨Group400.side34017,Group400.side34017_sound⟩
def t34018 : Card gx false := ⟨Group400.side34018,Group400.side34018_sound⟩
def t34019 : Card gx false := ⟨Group400.side34019,Group400.side34019_sound⟩
def t34020 : Card gx false := ⟨Group400.side34020,Group400.side34020_sound⟩
def t34021 : Card gx false := ⟨Group400.side34021,Group400.side34021_sound⟩
def t34022 : Card gx false := ⟨Group400.side34022,Group400.side34022_sound⟩
def t34023 : Card gx false := ⟨Group400.side34023,Group400.side34023_sound⟩
def t34024 : Card gy true := ⟨Group401.side34024,Group401.side34024_sound⟩
def t34025 : Card gx false := ⟨Group401.side34025,Group401.side34025_sound⟩
def t34026 : Card gy true := ⟨Group401.side34026,Group401.side34026_sound⟩
def t34027 : Card gx false := ⟨Group401.side34027,Group401.side34027_sound⟩
def t34028 : Card gy true := ⟨Group401.side34028,Group401.side34028_sound⟩
def t34029 : Card gx false := ⟨Group401.side34029,Group401.side34029_sound⟩
def t34030 : Card gx false := ⟨Group401.side34030,Group401.side34030_sound⟩
def t34031 : Card gx false := ⟨Group401.side34031,Group401.side34031_sound⟩
def t34032 : Card gx false := ⟨Group401.side34032,Group401.side34032_sound⟩
def t34033 : Card gx false := ⟨Group401.side34033,Group401.side34033_sound⟩
def t34034 : Card gx false := ⟨Group401.side34034,Group401.side34034_sound⟩
def t34035 : Card gy true := ⟨Group401.side34035,Group401.side34035_sound⟩
def t34036 : Card gy true := ⟨Group401.side34036,Group401.side34036_sound⟩
def t34037 : Card gy true := ⟨Group401.side34037,Group401.side34037_sound⟩
def t34038 : Card gx false := ⟨Group401.side34038,Group401.side34038_sound⟩
def t34039 : Card gx false := ⟨Group401.side34039,Group401.side34039_sound⟩
def t34040 : Card gy true := ⟨Group401.side34040,Group401.side34040_sound⟩
def t34041 : Card gy true := ⟨Group401.side34041,Group401.side34041_sound⟩
def t34042 : Card gx false := ⟨Group401.side34042,Group401.side34042_sound⟩
def t34043 : Card gx false := ⟨Group401.side34043,Group401.side34043_sound⟩
def t34044 : Card gy true := ⟨Group401.side34044,Group401.side34044_sound⟩
def t34045 : Card gx false := ⟨Group401.side34045,Group401.side34045_sound⟩
def t34046 : Card gx false := ⟨Group401.side34046,Group401.side34046_sound⟩
def t34047 : Card gy true := ⟨Group401.side34047,Group401.side34047_sound⟩
def t34048 : Card gy true := ⟨Group401.side34048,Group401.side34048_sound⟩
def t34049 : Card gx false := ⟨Group401.side34049,Group401.side34049_sound⟩
def t34050 : Card gx false := ⟨Group401.side34050,Group401.side34050_sound⟩
def t34051 : Card gy true := ⟨Group401.side34051,Group401.side34051_sound⟩
def t34052 : Card gy true := ⟨Group401.side34052,Group401.side34052_sound⟩
def t34053 : Card gy true := ⟨Group401.side34053,Group401.side34053_sound⟩
def t34054 : Card gy true := ⟨Group401.side34054,Group401.side34054_sound⟩
def t34055 : Card gy true := ⟨Group401.side34055,Group401.side34055_sound⟩
def t34056 : Card gy true := ⟨Group401.side34056,Group401.side34056_sound⟩
def t34057 : Card gy true := ⟨Group401.side34057,Group401.side34057_sound⟩
def t34058 : Card gx false := ⟨Group401.side34058,Group401.side34058_sound⟩
def t34059 : Card gx false := ⟨Group401.side34059,Group401.side34059_sound⟩
def t34060 : Card gy true := ⟨Group401.side34060,Group401.side34060_sound⟩
def t34061 : Card gy true := ⟨Group401.side34061,Group401.side34061_sound⟩
def t34062 : Card gy true := ⟨Group401.side34062,Group401.side34062_sound⟩
def t34063 : Card gx false := ⟨Group401.side34063,Group401.side34063_sound⟩
def t34064 : Card gx false := ⟨Group401.side34064,Group401.side34064_sound⟩
def t34065 : Card gy true := ⟨Group401.side34065,Group401.side34065_sound⟩
def t34066 : Card gy true := ⟨Group401.side34066,Group401.side34066_sound⟩
def t34067 : Card gx false := ⟨Group401.side34067,Group401.side34067_sound⟩
def t34068 : Card gx false := ⟨Group401.side34068,Group401.side34068_sound⟩
def t34069 : Card gx false := ⟨Group401.side34069,Group401.side34069_sound⟩
def t34070 : Card gx false := ⟨Group401.side34070,Group401.side34070_sound⟩
def t34071 : Card gy true := ⟨Group401.side34071,Group401.side34071_sound⟩
def t34072 : Card gy true := ⟨Group401.side34072,Group401.side34072_sound⟩
def t34073 : Card gy true := ⟨Group401.side34073,Group401.side34073_sound⟩
def t34074 : Card gx false := ⟨Group401.side34074,Group401.side34074_sound⟩
def t34075 : Card gx false := ⟨Group401.side34075,Group401.side34075_sound⟩
def t34076 : Card gx false := ⟨Group401.side34076,Group401.side34076_sound⟩
def t34077 : Card gy true := ⟨Group401.side34077,Group401.side34077_sound⟩
def t34078 : Card gx false := ⟨Group401.side34078,Group401.side34078_sound⟩
def t34079 : Card gx false := ⟨Group401.side34079,Group401.side34079_sound⟩
def t34080 : Card gx false := ⟨Group401.side34080,Group401.side34080_sound⟩
def t34081 : Card gy true := ⟨Group401.side34081,Group401.side34081_sound⟩
def t34082 : Card gy true := ⟨Group401.side34082,Group401.side34082_sound⟩
def t34083 : Card gx false := ⟨Group401.side34083,Group401.side34083_sound⟩
def t34084 : Card gx false := ⟨Group401.side34084,Group401.side34084_sound⟩
def t34085 : Card gx false := ⟨Group401.side34085,Group401.side34085_sound⟩
def t34086 : Card gx false := ⟨Group401.side34086,Group401.side34086_sound⟩
def t34087 : Card gx false := ⟨Group401.side34087,Group401.side34087_sound⟩
def t34088 : Card gx false := ⟨Group401.side34088,Group401.side34088_sound⟩
def t34089 : Card gx false := ⟨Group401.side34089,Group401.side34089_sound⟩
def t34090 : Card gy true := ⟨Group401.side34090,Group401.side34090_sound⟩
def t34091 : Card gx false := ⟨Group401.side34091,Group401.side34091_sound⟩
def t34092 : Card gy true := ⟨Group401.side34092,Group401.side34092_sound⟩
def t34093 : Card gy true := ⟨Group401.side34093,Group401.side34093_sound⟩
def t34094 : Card gy true := ⟨Group401.side34094,Group401.side34094_sound⟩
def t34095 : Card gy true := ⟨Group401.side34095,Group401.side34095_sound⟩
def t34096 : Card gy true := ⟨Group401.side34096,Group401.side34096_sound⟩
def t34097 : Card gx false := ⟨Group401.side34097,Group401.side34097_sound⟩
def t34098 : Card gx false := ⟨Group401.side34098,Group401.side34098_sound⟩
def t34099 : Card gy true := ⟨Group401.side34099,Group401.side34099_sound⟩
def t34100 : Card gy true := ⟨Group401.side34100,Group401.side34100_sound⟩
def t34101 : Card gy true := ⟨Group401.side34101,Group401.side34101_sound⟩
def t34102 : Card gy true := ⟨Group401.side34102,Group401.side34102_sound⟩
def t34103 : Card gx false := ⟨Group401.side34103,Group401.side34103_sound⟩
def t34104 : Card gx false := ⟨Group401.side34104,Group401.side34104_sound⟩
def t34105 : Card gy true := ⟨Group401.side34105,Group401.side34105_sound⟩
def t34106 : Card gy true := ⟨Group401.side34106,Group401.side34106_sound⟩
def t34107 : Card gy true := ⟨Group401.side34107,Group401.side34107_sound⟩
def t34108 : Card gx false := ⟨Group401.side34108,Group401.side34108_sound⟩
def t34109 : Card gx false := ⟨Group401.side34109,Group401.side34109_sound⟩
def t34110 : Card gx false := ⟨Group401.side34110,Group401.side34110_sound⟩
def t34111 : Card gx false := ⟨Group402.side34111,Group402.side34111_sound⟩
def t34112 : Card gy true := ⟨Group402.side34112,Group402.side34112_sound⟩
def t34113 : Card gy true := ⟨Group402.side34113,Group402.side34113_sound⟩
def t34114 : Card gx false := ⟨Group402.side34114,Group402.side34114_sound⟩
def t34115 : Card gx false := ⟨Group402.side34115,Group402.side34115_sound⟩
def t34116 : Card gx false := ⟨Group402.side34116,Group402.side34116_sound⟩
def t34117 : Card gx false := ⟨Group402.side34117,Group402.side34117_sound⟩
def t34118 : Card gx false := ⟨Group402.side34118,Group402.side34118_sound⟩
def t34119 : Card gx false := ⟨Group402.side34119,Group402.side34119_sound⟩
def t34120 : Card gy true := ⟨Group402.side34120,Group402.side34120_sound⟩
def t34121 : Card gx false := ⟨Group402.side34121,Group402.side34121_sound⟩
def t34122 : Card gx false := ⟨Group402.side34122,Group402.side34122_sound⟩
def t34123 : Card gy true := ⟨Group402.side34123,Group402.side34123_sound⟩
def t34124 : Card gy true := ⟨Group402.side34124,Group402.side34124_sound⟩
def t34125 : Card gy true := ⟨Group402.side34125,Group402.side34125_sound⟩
def t34126 : Card gy true := ⟨Group402.side34126,Group402.side34126_sound⟩
def t34127 : Card gy true := ⟨Group402.side34127,Group402.side34127_sound⟩
def t34128 : Card gy true := ⟨Group402.side34128,Group402.side34128_sound⟩
def t34129 : Card gy true := ⟨Group402.side34129,Group402.side34129_sound⟩
def t34130 : Card gy true := ⟨Group402.side34130,Group402.side34130_sound⟩
def t34131 : Card gy true := ⟨Group402.side34131,Group402.side34131_sound⟩
def t34132 : Card gy true := ⟨Group402.side34132,Group402.side34132_sound⟩
def t34133 : Card gy true := ⟨Group402.side34133,Group402.side34133_sound⟩
def t34134 : Card gx false := ⟨Group402.side34134,Group402.side34134_sound⟩
def t34135 : Card gx false := ⟨Group402.side34135,Group402.side34135_sound⟩
def t34136 : Card gy true := ⟨Group402.side34136,Group402.side34136_sound⟩
def t34137 : Card gy true := ⟨Group402.side34137,Group402.side34137_sound⟩
def t34138 : Card gy true := ⟨Group402.side34138,Group402.side34138_sound⟩
def t34139 : Card gy true := ⟨Group402.side34139,Group402.side34139_sound⟩
def t34140 : Card gy true := ⟨Group402.side34140,Group402.side34140_sound⟩
def t34141 : Card gy true := ⟨Group402.side34141,Group402.side34141_sound⟩
def t34142 : Card gy true := ⟨Group402.side34142,Group402.side34142_sound⟩
def t34143 : Card gy true := ⟨Group402.side34143,Group402.side34143_sound⟩
def t34144 : Card gy true := ⟨Group402.side34144,Group402.side34144_sound⟩
def t34145 : Card gy true := ⟨Group402.side34145,Group402.side34145_sound⟩
def t34146 : Card gy true := ⟨Group402.side34146,Group402.side34146_sound⟩
def t34147 : Card gy true := ⟨Group402.side34147,Group402.side34147_sound⟩
def t34148 : Card gy true := ⟨Group402.side34148,Group402.side34148_sound⟩
def t34149 : Card gx false := ⟨Group402.side34149,Group402.side34149_sound⟩
def t34150 : Card gx false := ⟨Group402.side34150,Group402.side34150_sound⟩
def t34151 : Card gx false := ⟨Group402.side34151,Group402.side34151_sound⟩
def t34152 : Card gx false := ⟨Group402.side34152,Group402.side34152_sound⟩
def t34153 : Card gy true := ⟨Group402.side34153,Group402.side34153_sound⟩
def t34154 : Card gy true := ⟨Group402.side34154,Group402.side34154_sound⟩
def t34155 : Card gy true := ⟨Group402.side34155,Group402.side34155_sound⟩
def t34156 : Card gy true := ⟨Group402.side34156,Group402.side34156_sound⟩
def t34157 : Card gy true := ⟨Group402.side34157,Group402.side34157_sound⟩
def t34158 : Card gy true := ⟨Group402.side34158,Group402.side34158_sound⟩
def t34159 : Card gy true := ⟨Group402.side34159,Group402.side34159_sound⟩
def t34160 : Card gy true := ⟨Group402.side34160,Group402.side34160_sound⟩
def t34161 : Card gy true := ⟨Group402.side34161,Group402.side34161_sound⟩
def t34162 : Card gy true := ⟨Group402.side34162,Group402.side34162_sound⟩
def t34163 : Card gx false := ⟨Group402.side34163,Group402.side34163_sound⟩
def t34164 : Card gx false := ⟨Group402.side34164,Group402.side34164_sound⟩
def t34165 : Card gx false := ⟨Group402.side34165,Group402.side34165_sound⟩
def t34166 : Card gx false := ⟨Group402.side34166,Group402.side34166_sound⟩
def t34167 : Card gy true := ⟨Group402.side34167,Group402.side34167_sound⟩
def t34168 : Card gy true := ⟨Group402.side34168,Group402.side34168_sound⟩
def t34169 : Card gy true := ⟨Group402.side34169,Group402.side34169_sound⟩
def t34170 : Card gx false := ⟨Group402.side34170,Group402.side34170_sound⟩
def t34171 : Card gx false := ⟨Group402.side34171,Group402.side34171_sound⟩
def t34172 : Card gx false := ⟨Group402.side34172,Group402.side34172_sound⟩
def t34173 : Card gx false := ⟨Group402.side34173,Group402.side34173_sound⟩
def t34174 : Card gx false := ⟨Group402.side34174,Group402.side34174_sound⟩
def t34175 : Card gx false := ⟨Group402.side34175,Group402.side34175_sound⟩
def t34176 : Card gx false := ⟨Group402.side34176,Group402.side34176_sound⟩
def t34177 : Card gx false := ⟨Group402.side34177,Group402.side34177_sound⟩
def t34178 : Card gy true := ⟨Group402.side34178,Group402.side34178_sound⟩
def t34179 : Card gx false := ⟨Group402.side34179,Group402.side34179_sound⟩
def t34180 : Card gx false := ⟨Group402.side34180,Group402.side34180_sound⟩
def t34181 : Card gy true := ⟨Group402.side34181,Group402.side34181_sound⟩
def t34182 : Card gx false := ⟨Group402.side34182,Group402.side34182_sound⟩
def t34183 : Card gy true := ⟨Group402.side34183,Group402.side34183_sound⟩
def t34184 : Card gy true := ⟨Group402.side34184,Group402.side34184_sound⟩
def t34185 : Card gy true := ⟨Group402.side34185,Group402.side34185_sound⟩
def t34186 : Card gy true := ⟨Group402.side34186,Group402.side34186_sound⟩
def t34187 : Card gy true := ⟨Group402.side34187,Group402.side34187_sound⟩
def t34188 : Card gx false := ⟨Group402.side34188,Group402.side34188_sound⟩
def t34189 : Card gx false := ⟨Group402.side34189,Group402.side34189_sound⟩
def t34190 : Card gx false := ⟨Group402.side34190,Group402.side34190_sound⟩
def t34191 : Card gx false := ⟨Group402.side34191,Group402.side34191_sound⟩
def t34192 : Card gx false := ⟨Group402.side34192,Group402.side34192_sound⟩
def t34193 : Card gx false := ⟨Group402.side34193,Group402.side34193_sound⟩
def t34194 : Card gx false := ⟨Group402.side34194,Group402.side34194_sound⟩
def t34195 : Card gx false := ⟨Group402.side34195,Group402.side34195_sound⟩
def t34196 : Card gy true := ⟨Group402.side34196,Group402.side34196_sound⟩
def t34197 : Card gy true := ⟨Group402.side34197,Group402.side34197_sound⟩
def t34198 : Card gx false := ⟨Group402.side34198,Group402.side34198_sound⟩
def t34199 : Card gx false := ⟨Group403.side34199,Group403.side34199_sound⟩
def t34200 : Card gx false := ⟨Group403.side34200,Group403.side34200_sound⟩
def t34201 : Card gy true := ⟨Group403.side34201,Group403.side34201_sound⟩
def t34202 : Card gy true := ⟨Group403.side34202,Group403.side34202_sound⟩
def t34203 : Card gy true := ⟨Group403.side34203,Group403.side34203_sound⟩
def t34204 : Card gy true := ⟨Group403.side34204,Group403.side34204_sound⟩
def t34205 : Card gx false := ⟨Group403.side34205,Group403.side34205_sound⟩
def t34206 : Card gy true := ⟨Group403.side34206,Group403.side34206_sound⟩
def t34207 : Card gy true := ⟨Group403.side34207,Group403.side34207_sound⟩
def t34208 : Card gx false := ⟨Group403.side34208,Group403.side34208_sound⟩
def t34209 : Card gx false := ⟨Group403.side34209,Group403.side34209_sound⟩
def t34210 : Card gx false := ⟨Group403.side34210,Group403.side34210_sound⟩
def t34211 : Card gx false := ⟨Group403.side34211,Group403.side34211_sound⟩
def t34212 : Card gx false := ⟨Group403.side34212,Group403.side34212_sound⟩
def t34213 : Card gy true := ⟨Group403.side34213,Group403.side34213_sound⟩
def t34214 : Card gx false := ⟨Group403.side34214,Group403.side34214_sound⟩
def t34215 : Card gx false := ⟨Group403.side34215,Group403.side34215_sound⟩
def t34216 : Card gx false := ⟨Group403.side34216,Group403.side34216_sound⟩
def t34217 : Card gx false := ⟨Group403.side34217,Group403.side34217_sound⟩
def t34218 : Card gx false := ⟨Group403.side34218,Group403.side34218_sound⟩
def t34219 : Card gx false := ⟨Group403.side34219,Group403.side34219_sound⟩
def t34220 : Card gx false := ⟨Group403.side34220,Group403.side34220_sound⟩
def t34221 : Card gx false := ⟨Group403.side34221,Group403.side34221_sound⟩
def t34222 : Card gx false := ⟨Group403.side34222,Group403.side34222_sound⟩
def t34223 : Card gx false := ⟨Group403.side34223,Group403.side34223_sound⟩
def t34224 : Card gy true := ⟨Group403.side34224,Group403.side34224_sound⟩
def t34225 : Card gy true := ⟨Group403.side34225,Group403.side34225_sound⟩
def t34226 : Card gx false := ⟨Group403.side34226,Group403.side34226_sound⟩
def t34227 : Card gy true := ⟨Group403.side34227,Group403.side34227_sound⟩
def t34228 : Card gy true := ⟨Group403.side34228,Group403.side34228_sound⟩
def t34229 : Card gy true := ⟨Group403.side34229,Group403.side34229_sound⟩
def t34230 : Card gx false := ⟨Group403.side34230,Group403.side34230_sound⟩
def t34231 : Card gy true := ⟨Group403.side34231,Group403.side34231_sound⟩
def t34232 : Card gy true := ⟨Group403.side34232,Group403.side34232_sound⟩
def t34233 : Card gy true := ⟨Group403.side34233,Group403.side34233_sound⟩
def t34234 : Card gx false := ⟨Group403.side34234,Group403.side34234_sound⟩
def t34235 : Card gx false := ⟨Group403.side34235,Group403.side34235_sound⟩
def t34236 : Card gy true := ⟨Group403.side34236,Group403.side34236_sound⟩
def t34237 : Card gy true := ⟨Group403.side34237,Group403.side34237_sound⟩
def t34238 : Card gy true := ⟨Group403.side34238,Group403.side34238_sound⟩
def t34239 : Card gy true := ⟨Group403.side34239,Group403.side34239_sound⟩
def t34240 : Card gy true := ⟨Group403.side34240,Group403.side34240_sound⟩
def t34241 : Card gy true := ⟨Group403.side34241,Group403.side34241_sound⟩
def t34242 : Card gy true := ⟨Group403.side34242,Group403.side34242_sound⟩
def t34243 : Card gy true := ⟨Group403.side34243,Group403.side34243_sound⟩
def t34244 : Card gy true := ⟨Group403.side34244,Group403.side34244_sound⟩
def t34245 : Card gy true := ⟨Group403.side34245,Group403.side34245_sound⟩
def t34246 : Card gy true := ⟨Group403.side34246,Group403.side34246_sound⟩
def t34247 : Card gy true := ⟨Group403.side34247,Group403.side34247_sound⟩
def t34248 : Card gy true := ⟨Group403.side34248,Group403.side34248_sound⟩
def t34249 : Card gy true := ⟨Group403.side34249,Group403.side34249_sound⟩
def t34250 : Card gy true := ⟨Group403.side34250,Group403.side34250_sound⟩
def t34251 : Card gx false := ⟨Group403.side34251,Group403.side34251_sound⟩
def t34252 : Card gy true := ⟨Group403.side34252,Group403.side34252_sound⟩
def t34253 : Card gy true := ⟨Group403.side34253,Group403.side34253_sound⟩
def t34254 : Card gx false := ⟨Group403.side34254,Group403.side34254_sound⟩
def t34255 : Card gy true := ⟨Group403.side34255,Group403.side34255_sound⟩
def t34256 : Card gy true := ⟨Group403.side34256,Group403.side34256_sound⟩
def t34257 : Card gy true := ⟨Group403.side34257,Group403.side34257_sound⟩
def t34258 : Card gy true := ⟨Group403.side34258,Group403.side34258_sound⟩
def t34259 : Card gx false := ⟨Group403.side34259,Group403.side34259_sound⟩
def t34260 : Card gx false := ⟨Group403.side34260,Group403.side34260_sound⟩
def t34261 : Card gx false := ⟨Group403.side34261,Group403.side34261_sound⟩
def t34262 : Card gx false := ⟨Group403.side34262,Group403.side34262_sound⟩
def t34263 : Card gy true := ⟨Group403.side34263,Group403.side34263_sound⟩
def t34264 : Card gy true := ⟨Group403.side34264,Group403.side34264_sound⟩
def t34265 : Card gy true := ⟨Group403.side34265,Group403.side34265_sound⟩
def t34266 : Card gy true := ⟨Group403.side34266,Group403.side34266_sound⟩
def t34267 : Card gy true := ⟨Group403.side34267,Group403.side34267_sound⟩
def t34268 : Card gy true := ⟨Group403.side34268,Group403.side34268_sound⟩
def t34269 : Card gx false := ⟨Group403.side34269,Group403.side34269_sound⟩
def t34270 : Card gy true := ⟨Group403.side34270,Group403.side34270_sound⟩
def t34271 : Card gy true := ⟨Group403.side34271,Group403.side34271_sound⟩
def t34272 : Card gy true := ⟨Group403.side34272,Group403.side34272_sound⟩
def t34273 : Card gy true := ⟨Group403.side34273,Group403.side34273_sound⟩
def t34274 : Card gy true := ⟨Group403.side34274,Group403.side34274_sound⟩
def t34275 : Card gy true := ⟨Group403.side34275,Group403.side34275_sound⟩
def t34276 : Card gy true := ⟨Group403.side34276,Group403.side34276_sound⟩
def t34277 : Card gy true := ⟨Group403.side34277,Group403.side34277_sound⟩
def t34278 : Card gx false := ⟨Group403.side34278,Group403.side34278_sound⟩
def t34279 : Card gy true := ⟨Group403.side34279,Group403.side34279_sound⟩
def t34280 : Card gy true := ⟨Group403.side34280,Group403.side34280_sound⟩
def t34281 : Card gy true := ⟨Group403.side34281,Group403.side34281_sound⟩
def t34282 : Card gy true := ⟨Group403.side34282,Group403.side34282_sound⟩
def t34283 : Card gy true := ⟨Group403.side34283,Group403.side34283_sound⟩
def t34284 : Card gy true := ⟨Group403.side34284,Group403.side34284_sound⟩
def t34285 : Card gy true := ⟨Group403.side34285,Group403.side34285_sound⟩
def t34286 : Card gy true := ⟨Group403.side34286,Group403.side34286_sound⟩
def t34287 : Card gy true := ⟨Group403.side34287,Group403.side34287_sound⟩
def t34288 : Card gy true := ⟨Group403.side34288,Group403.side34288_sound⟩
def t34289 : Card gy true := ⟨Group403.side34289,Group403.side34289_sound⟩
def t34290 : Card gy true := ⟨Group403.side34290,Group403.side34290_sound⟩
def t34291 : Card gy true := ⟨Group403.side34291,Group403.side34291_sound⟩
def t34292 : Card gy true := ⟨Group403.side34292,Group403.side34292_sound⟩
def t34293 : Card gy true := ⟨Group403.side34293,Group403.side34293_sound⟩
def t34294 : Card gy true := ⟨Group403.side34294,Group403.side34294_sound⟩
def t34295 : Card gy true := ⟨Group403.side34295,Group403.side34295_sound⟩
def t34296 : Card gy true := ⟨Group403.side34296,Group403.side34296_sound⟩
def t34297 : Card gy true := ⟨Group403.side34297,Group403.side34297_sound⟩
def t34298 : Card gy true := ⟨Group403.side34298,Group403.side34298_sound⟩
def t34299 : Card gy true := ⟨Group403.side34299,Group403.side34299_sound⟩
def t34300 : Card gy true := ⟨Group403.side34300,Group403.side34300_sound⟩
def t34301 : Card gy true := ⟨Group403.side34301,Group403.side34301_sound⟩
def t34302 : Card gy true := ⟨Group403.side34302,Group403.side34302_sound⟩
def t34303 : Card gy true := ⟨Group404.side34303,Group404.side34303_sound⟩
def t34304 : Card gy true := ⟨Group404.side34304,Group404.side34304_sound⟩
def t34305 : Card gy true := ⟨Group404.side34305,Group404.side34305_sound⟩
def t34306 : Card gy true := ⟨Group404.side34306,Group404.side34306_sound⟩
def t34307 : Card gy true := ⟨Group404.side34307,Group404.side34307_sound⟩
def t34308 : Card gy true := ⟨Group404.side34308,Group404.side34308_sound⟩
def t34309 : Card gy true := ⟨Group404.side34309,Group404.side34309_sound⟩
def t34310 : Card gy true := ⟨Group404.side34310,Group404.side34310_sound⟩
def t34311 : Card gy true := ⟨Group404.side34311,Group404.side34311_sound⟩
def t34312 : Card gy true := ⟨Group404.side34312,Group404.side34312_sound⟩
def t34313 : Card gy true := ⟨Group404.side34313,Group404.side34313_sound⟩
def t34314 : Card gy true := ⟨Group404.side34314,Group404.side34314_sound⟩
def t34315 : Card gy true := ⟨Group404.side34315,Group404.side34315_sound⟩
def t34316 : Card gy true := ⟨Group404.side34316,Group404.side34316_sound⟩
def t34317 : Card gy true := ⟨Group404.side34317,Group404.side34317_sound⟩
def t34318 : Card gy true := ⟨Group404.side34318,Group404.side34318_sound⟩
def t34319 : Card gy true := ⟨Group404.side34319,Group404.side34319_sound⟩
def t34320 : Card gy true := ⟨Group404.side34320,Group404.side34320_sound⟩
def t34321 : Card gy true := ⟨Group404.side34321,Group404.side34321_sound⟩
def t34322 : Card gy true := ⟨Group404.side34322,Group404.side34322_sound⟩
def t34323 : Card gy true := ⟨Group404.side34323,Group404.side34323_sound⟩
def t34324 : Card gy true := ⟨Group404.side34324,Group404.side34324_sound⟩
def t34325 : Card gy true := ⟨Group404.side34325,Group404.side34325_sound⟩
def t34326 : Card gy true := ⟨Group404.side34326,Group404.side34326_sound⟩
def t34327 : Card gy true := ⟨Group404.side34327,Group404.side34327_sound⟩
def t34328 : Card gy true := ⟨Group404.side34328,Group404.side34328_sound⟩
def t34329 : Card gy true := ⟨Group404.side34329,Group404.side34329_sound⟩
def t34330 : Card gy true := ⟨Group404.side34330,Group404.side34330_sound⟩
def t34331 : Card gy true := ⟨Group404.side34331,Group404.side34331_sound⟩
def t34332 : Card gy true := ⟨Group404.side34332,Group404.side34332_sound⟩
def t34333 : Card gy true := ⟨Group404.side34333,Group404.side34333_sound⟩
def t34334 : Card gy true := ⟨Group404.side34334,Group404.side34334_sound⟩
def t34335 : Card gy true := ⟨Group404.side34335,Group404.side34335_sound⟩
def t34336 : Card gy true := ⟨Group404.side34336,Group404.side34336_sound⟩
def t34337 : Card gy true := ⟨Group404.side34337,Group404.side34337_sound⟩
def t34338 : Card gy true := ⟨Group404.side34338,Group404.side34338_sound⟩
def t34339 : Card gy true := ⟨Group404.side34339,Group404.side34339_sound⟩
def t34340 : Card gy true := ⟨Group404.side34340,Group404.side34340_sound⟩
def t34341 : Card gy true := ⟨Group404.side34341,Group404.side34341_sound⟩
def t34342 : Card gy true := ⟨Group404.side34342,Group404.side34342_sound⟩
def t34343 : Card gy true := ⟨Group404.side34343,Group404.side34343_sound⟩
def t34344 : Card gy true := ⟨Group404.side34344,Group404.side34344_sound⟩
def t34345 : Card gy true := ⟨Group404.side34345,Group404.side34345_sound⟩
def t34346 : Card gy true := ⟨Group404.side34346,Group404.side34346_sound⟩
def t34347 : Card gy true := ⟨Group404.side34347,Group404.side34347_sound⟩
def t34348 : Card gy true := ⟨Group404.side34348,Group404.side34348_sound⟩
def t34349 : Card gy true := ⟨Group404.side34349,Group404.side34349_sound⟩
def t34350 : Card gy true := ⟨Group404.side34350,Group404.side34350_sound⟩
def t34351 : Card gy true := ⟨Group404.side34351,Group404.side34351_sound⟩
def t34352 : Card gy true := ⟨Group404.side34352,Group404.side34352_sound⟩
def t34353 : Card gy true := ⟨Group404.side34353,Group404.side34353_sound⟩
def t34354 : Card gy true := ⟨Group404.side34354,Group404.side34354_sound⟩
def t34355 : Card gy true := ⟨Group404.side34355,Group404.side34355_sound⟩
def t34356 : Card gy true := ⟨Group404.side34356,Group404.side34356_sound⟩
def t34357 : Card gy true := ⟨Group404.side34357,Group404.side34357_sound⟩
def t34358 : Card gy true := ⟨Group404.side34358,Group404.side34358_sound⟩
def t34359 : Card gy true := ⟨Group404.side34359,Group404.side34359_sound⟩
def t34360 : Card gy true := ⟨Group404.side34360,Group404.side34360_sound⟩
def t34361 : Card gy true := ⟨Group404.side34361,Group404.side34361_sound⟩
def t34362 : Card gy true := ⟨Group404.side34362,Group404.side34362_sound⟩
def t34363 : Card gy true := ⟨Group404.side34363,Group404.side34363_sound⟩
def t34364 : Card gy true := ⟨Group404.side34364,Group404.side34364_sound⟩
def t34365 : Card gy true := ⟨Group404.side34365,Group404.side34365_sound⟩
def t34366 : Card gy true := ⟨Group404.side34366,Group404.side34366_sound⟩
def t34367 : Card gy true := ⟨Group404.side34367,Group404.side34367_sound⟩
def t34368 : Card gy true := ⟨Group404.side34368,Group404.side34368_sound⟩
def t34369 : Card gy true := ⟨Group404.side34369,Group404.side34369_sound⟩
def t34370 : Card gy true := ⟨Group404.side34370,Group404.side34370_sound⟩
def t34371 : Card gy true := ⟨Group404.side34371,Group404.side34371_sound⟩
def t34372 : Card gy true := ⟨Group404.side34372,Group404.side34372_sound⟩
def t34373 : Card gy true := ⟨Group404.side34373,Group404.side34373_sound⟩
def t34374 : Card gy true := ⟨Group404.side34374,Group404.side34374_sound⟩
def t34375 : Card gy true := ⟨Group404.side34375,Group404.side34375_sound⟩
def t34376 : Card gy true := ⟨Group404.side34376,Group404.side34376_sound⟩
def t34377 : Card gy true := ⟨Group404.side34377,Group404.side34377_sound⟩
def t34378 : Card gy true := ⟨Group404.side34378,Group404.side34378_sound⟩
def t34379 : Card gy true := ⟨Group404.side34379,Group404.side34379_sound⟩
def t34380 : Card gy true := ⟨Group404.side34380,Group404.side34380_sound⟩
def t34381 : Card gy true := ⟨Group404.side34381,Group404.side34381_sound⟩
def t34382 : Card gy true := ⟨Group404.side34382,Group404.side34382_sound⟩
def t34383 : Card gy true := ⟨Group404.side34383,Group404.side34383_sound⟩
def t34384 : Card gy true := ⟨Group404.side34384,Group404.side34384_sound⟩
def t34385 : Card gy true := ⟨Group404.side34385,Group404.side34385_sound⟩
def t34386 : Card gy true := ⟨Group404.side34386,Group404.side34386_sound⟩
def t34387 : Card gy true := ⟨Group404.side34387,Group404.side34387_sound⟩
def t34388 : Card gy true := ⟨Group404.side34388,Group404.side34388_sound⟩
def t34389 : Card gy true := ⟨Group404.side34389,Group404.side34389_sound⟩
def t34390 : Card gx false := ⟨Group404.side34390,Group404.side34390_sound⟩
def t34391 : Card gx false := ⟨Group404.side34391,Group404.side34391_sound⟩
def t34392 : Card gx false := ⟨Group404.side34392,Group404.side34392_sound⟩
def t34393 : Card gx false := ⟨Group404.side34393,Group404.side34393_sound⟩
def t34394 : Card gy true := ⟨Group404.side34394,Group404.side34394_sound⟩
def t34395 : Card gx false := ⟨Group404.side34395,Group404.side34395_sound⟩
def t34396 : Card gx false := ⟨Group404.side34396,Group404.side34396_sound⟩
def t34397 : Card gx false := ⟨Group404.side34397,Group404.side34397_sound⟩
def t34398 : Card gy true := ⟨Group404.side34398,Group404.side34398_sound⟩
def t34399 : Card gx false := ⟨Group404.side34399,Group404.side34399_sound⟩
def t34400 : Card gy true := ⟨Group404.side34400,Group404.side34400_sound⟩
def t34401 : Card gx false := ⟨Group404.side34401,Group404.side34401_sound⟩
def t34402 : Card gx false := ⟨Group404.side34402,Group404.side34402_sound⟩
def t34403 : Card gx false := ⟨Group404.side34403,Group404.side34403_sound⟩
def t34404 : Card gx false := ⟨Group404.side34404,Group404.side34404_sound⟩
def t34405 : Card gx false := ⟨Group404.side34405,Group404.side34405_sound⟩
def t34406 : Card gx false := ⟨Group404.side34406,Group404.side34406_sound⟩
def t34407 : Card gx false := ⟨Group404.side34407,Group404.side34407_sound⟩
def t34408 : Card gx false := ⟨Group404.side34408,Group404.side34408_sound⟩
def t34409 : Card gx false := ⟨Group404.side34409,Group404.side34409_sound⟩
def t34410 : Card gx false := ⟨Group404.side34410,Group404.side34410_sound⟩
def t34411 : Card gx false := ⟨Group404.side34411,Group404.side34411_sound⟩
def t34412 : Card gx false := ⟨Group404.side34412,Group404.side34412_sound⟩
def t34413 : Card gx false := ⟨Group404.side34413,Group404.side34413_sound⟩
def t34414 : Card gx false := ⟨Group404.side34414,Group404.side34414_sound⟩
def t34415 : Card gy true := ⟨Group404.side34415,Group404.side34415_sound⟩
def t34416 : Card gy true := ⟨Group404.side34416,Group404.side34416_sound⟩
def t34417 : Card gx false := ⟨Group404.side34417,Group404.side34417_sound⟩
def t34418 : Card gx false := ⟨Group405.side34418,Group405.side34418_sound⟩
def t34419 : Card gx false := ⟨Group405.side34419,Group405.side34419_sound⟩
def t34420 : Card gx false := ⟨Group405.side34420,Group405.side34420_sound⟩
def t34421 : Card gx false := ⟨Group405.side34421,Group405.side34421_sound⟩
def t34422 : Card gy true := ⟨Group405.side34422,Group405.side34422_sound⟩
def t34423 : Card gx false := ⟨Group405.side34423,Group405.side34423_sound⟩
def t34424 : Card gx false := ⟨Group405.side34424,Group405.side34424_sound⟩
def t34425 : Card gx false := ⟨Group405.side34425,Group405.side34425_sound⟩
def t34426 : Card gx false := ⟨Group405.side34426,Group405.side34426_sound⟩
def t34427 : Card gx false := ⟨Group405.side34427,Group405.side34427_sound⟩
def t34428 : Card gx false := ⟨Group405.side34428,Group405.side34428_sound⟩
def t34429 : Card gx false := ⟨Group405.side34429,Group405.side34429_sound⟩
def t34430 : Card gx false := ⟨Group405.side34430,Group405.side34430_sound⟩
def t34431 : Card gx false := ⟨Group405.side34431,Group405.side34431_sound⟩
def t34432 : Card gx false := ⟨Group405.side34432,Group405.side34432_sound⟩
def t34433 : Card gx false := ⟨Group405.side34433,Group405.side34433_sound⟩
def t34434 : Card gx false := ⟨Group405.side34434,Group405.side34434_sound⟩
def t34435 : Card gx false := ⟨Group405.side34435,Group405.side34435_sound⟩
def t34436 : Card gx false := ⟨Group405.side34436,Group405.side34436_sound⟩
def t34437 : Card gx false := ⟨Group405.side34437,Group405.side34437_sound⟩
def t34438 : Card gx false := ⟨Group405.side34438,Group405.side34438_sound⟩
def t34439 : Card gx false := ⟨Group405.side34439,Group405.side34439_sound⟩
def t34440 : Card gx false := ⟨Group405.side34440,Group405.side34440_sound⟩
def t34441 : Card gx false := ⟨Group405.side34441,Group405.side34441_sound⟩
def t34442 : Card gx false := ⟨Group405.side34442,Group405.side34442_sound⟩
def t34443 : Card gy true := ⟨Group405.side34443,Group405.side34443_sound⟩
def t34444 : Card gx false := ⟨Group405.side34444,Group405.side34444_sound⟩
def t34445 : Card gx false := ⟨Group405.side34445,Group405.side34445_sound⟩
def t34446 : Card gx false := ⟨Group405.side34446,Group405.side34446_sound⟩
def t34447 : Card gx false := ⟨Group405.side34447,Group405.side34447_sound⟩
def t34448 : Card gx false := ⟨Group405.side34448,Group405.side34448_sound⟩
def t34449 : Card gx false := ⟨Group405.side34449,Group405.side34449_sound⟩
def t34450 : Card gx false := ⟨Group405.side34450,Group405.side34450_sound⟩
def t34451 : Card gx false := ⟨Group405.side34451,Group405.side34451_sound⟩
def t34452 : Card gx false := ⟨Group405.side34452,Group405.side34452_sound⟩
def t34453 : Card gx false := ⟨Group405.side34453,Group405.side34453_sound⟩
def t34454 : Card gy true := ⟨Group405.side34454,Group405.side34454_sound⟩
def t34455 : Card gx false := ⟨Group405.side34455,Group405.side34455_sound⟩
def t34456 : Card gx false := ⟨Group405.side34456,Group405.side34456_sound⟩
def t34457 : Card gx false := ⟨Group405.side34457,Group405.side34457_sound⟩
def t34458 : Card gx false := ⟨Group405.side34458,Group405.side34458_sound⟩
def t34459 : Card gx false := ⟨Group405.side34459,Group405.side34459_sound⟩
def t34460 : Card gx false := ⟨Group405.side34460,Group405.side34460_sound⟩
def t34461 : Card gx false := ⟨Group405.side34461,Group405.side34461_sound⟩
def t34462 : Card gy true := ⟨Group405.side34462,Group405.side34462_sound⟩
def t34463 : Card gx false := ⟨Group405.side34463,Group405.side34463_sound⟩
def t34464 : Card gy true := ⟨Group405.side34464,Group405.side34464_sound⟩
def t34465 : Card gy true := ⟨Group405.side34465,Group405.side34465_sound⟩
def t34466 : Card gy true := ⟨Group405.side34466,Group405.side34466_sound⟩
def t34467 : Card gx false := ⟨Group405.side34467,Group405.side34467_sound⟩
def t34468 : Card gx false := ⟨Group405.side34468,Group405.side34468_sound⟩
def t34469 : Card gx false := ⟨Group405.side34469,Group405.side34469_sound⟩
def t34470 : Card gx false := ⟨Group405.side34470,Group405.side34470_sound⟩
def t34471 : Card gx false := ⟨Group405.side34471,Group405.side34471_sound⟩
def t34472 : Card gx false := ⟨Group405.side34472,Group405.side34472_sound⟩
def t34473 : Card gx false := ⟨Group405.side34473,Group405.side34473_sound⟩
def t34474 : Card gx false := ⟨Group405.side34474,Group405.side34474_sound⟩
def t34475 : Card gx false := ⟨Group405.side34475,Group405.side34475_sound⟩
def t34476 : Card gx false := ⟨Group405.side34476,Group405.side34476_sound⟩
def t34477 : Card gx false := ⟨Group405.side34477,Group405.side34477_sound⟩
def t34478 : Card gx false := ⟨Group405.side34478,Group405.side34478_sound⟩
def t34479 : Card gx false := ⟨Group405.side34479,Group405.side34479_sound⟩
def t34480 : Card gx false := ⟨Group405.side34480,Group405.side34480_sound⟩
def t34481 : Card gx false := ⟨Group405.side34481,Group405.side34481_sound⟩
def t34482 : Card gx false := ⟨Group405.side34482,Group405.side34482_sound⟩
def t34483 : Card gx false := ⟨Group405.side34483,Group405.side34483_sound⟩
def t34484 : Card gx false := ⟨Group405.side34484,Group405.side34484_sound⟩
def t34485 : Card gx false := ⟨Group405.side34485,Group405.side34485_sound⟩
def t34486 : Card gx false := ⟨Group405.side34486,Group405.side34486_sound⟩
def t34487 : Card gx false := ⟨Group405.side34487,Group405.side34487_sound⟩
def t34488 : Card gx false := ⟨Group405.side34488,Group405.side34488_sound⟩
def t34489 : Card gx false := ⟨Group405.side34489,Group405.side34489_sound⟩
def t34490 : Card gx false := ⟨Group405.side34490,Group405.side34490_sound⟩
def t34491 : Card gx false := ⟨Group405.side34491,Group405.side34491_sound⟩
def t34492 : Card gx false := ⟨Group405.side34492,Group405.side34492_sound⟩
def t34493 : Card gx false := ⟨Group405.side34493,Group405.side34493_sound⟩
def t34494 : Card gy true := ⟨Group405.side34494,Group405.side34494_sound⟩
def t34495 : Card gx false := ⟨Group405.side34495,Group405.side34495_sound⟩
def t34496 : Card gx false := ⟨Group405.side34496,Group405.side34496_sound⟩
def t34497 : Card gx false := ⟨Group405.side34497,Group405.side34497_sound⟩
def t34498 : Card gx false := ⟨Group405.side34498,Group405.side34498_sound⟩
def t34499 : Card gx false := ⟨Group405.side34499,Group405.side34499_sound⟩
def t34500 : Card gx false := ⟨Group405.side34500,Group405.side34500_sound⟩
def t34501 : Card gx false := ⟨Group405.side34501,Group405.side34501_sound⟩
def t34502 : Card gx false := ⟨Group405.side34502,Group405.side34502_sound⟩
def t34503 : Card gx false := ⟨Group405.side34503,Group405.side34503_sound⟩
def t34504 : Card gx false := ⟨Group405.side34504,Group405.side34504_sound⟩
def t34505 : Card gx false := ⟨Group405.side34505,Group405.side34505_sound⟩
def t34506 : Card gx false := ⟨Group405.side34506,Group405.side34506_sound⟩
def t34507 : Card gy true := ⟨Group405.side34507,Group405.side34507_sound⟩
def t34508 : Card gy true := ⟨Group405.side34508,Group405.side34508_sound⟩
def t34509 : Card gy true := ⟨Group405.side34509,Group405.side34509_sound⟩
def t34510 : Card gy true := ⟨Group405.side34510,Group405.side34510_sound⟩
def t34511 : Card gy true := ⟨Group405.side34511,Group405.side34511_sound⟩
def t34512 : Card gy true := ⟨Group405.side34512,Group405.side34512_sound⟩
def t34513 : Card gy true := ⟨Group405.side34513,Group405.side34513_sound⟩
def t34514 : Card gy true := ⟨Group405.side34514,Group405.side34514_sound⟩
def t34515 : Card gx false := ⟨Group405.side34515,Group405.side34515_sound⟩
def t34516 : Card gx false := ⟨Group405.side34516,Group405.side34516_sound⟩
def t34517 : Card gx false := ⟨Group405.side34517,Group405.side34517_sound⟩
def t34518 : Card gx false := ⟨Group405.side34518,Group405.side34518_sound⟩
def t34519 : Card gx false := ⟨Group405.side34519,Group405.side34519_sound⟩
def t34520 : Card gy true := ⟨Group405.side34520,Group405.side34520_sound⟩
def t34521 : Card gx false := ⟨Group405.side34521,Group405.side34521_sound⟩
def t34522 : Card gx false := ⟨Group405.side34522,Group405.side34522_sound⟩
def t34523 : Card gx false := ⟨Group405.side34523,Group405.side34523_sound⟩
def t34524 : Card gx false := ⟨Group405.side34524,Group405.side34524_sound⟩
def t34525 : Card gx false := ⟨Group405.side34525,Group405.side34525_sound⟩
def t34526 : Card gx false := ⟨Group405.side34526,Group405.side34526_sound⟩
def t34527 : Card gx false := ⟨Group405.side34527,Group405.side34527_sound⟩
def t34528 : Card gx false := ⟨Group405.side34528,Group405.side34528_sound⟩
def t34529 : Card gx false := ⟨Group405.side34529,Group405.side34529_sound⟩
def t34530 : Card gx false := ⟨Group405.side34530,Group405.side34530_sound⟩
def t34531 : Card gx false := ⟨Group405.side34531,Group405.side34531_sound⟩
def t34532 : Card gx false := ⟨Group405.side34532,Group405.side34532_sound⟩
def t34533 : Card gx false := ⟨Group405.side34533,Group405.side34533_sound⟩
def t34534 : Card gx false := ⟨Group406.side34534,Group406.side34534_sound⟩
def t34535 : Card gx false := ⟨Group406.side34535,Group406.side34535_sound⟩
def t34536 : Card gx false := ⟨Group406.side34536,Group406.side34536_sound⟩
def t34537 : Card gx false := ⟨Group406.side34537,Group406.side34537_sound⟩
def t34538 : Card gx false := ⟨Group406.side34538,Group406.side34538_sound⟩
def t34539 : Card gx false := ⟨Group406.side34539,Group406.side34539_sound⟩
def t34540 : Card gx false := ⟨Group406.side34540,Group406.side34540_sound⟩
def t34541 : Card gx false := ⟨Group406.side34541,Group406.side34541_sound⟩
def t34542 : Card gx false := ⟨Group406.side34542,Group406.side34542_sound⟩
def t34543 : Card gx false := ⟨Group406.side34543,Group406.side34543_sound⟩
def t34544 : Card gx false := ⟨Group406.side34544,Group406.side34544_sound⟩
def t34545 : Card gx false := ⟨Group406.side34545,Group406.side34545_sound⟩
def t34546 : Card gx false := ⟨Group406.side34546,Group406.side34546_sound⟩
def t34547 : Card gx false := ⟨Group406.side34547,Group406.side34547_sound⟩
def t34548 : Card gx false := ⟨Group406.side34548,Group406.side34548_sound⟩
def t34549 : Card gx false := ⟨Group406.side34549,Group406.side34549_sound⟩
def t34550 : Card gx false := ⟨Group406.side34550,Group406.side34550_sound⟩
def t34551 : Card gx false := ⟨Group406.side34551,Group406.side34551_sound⟩
def t34552 : Card gx false := ⟨Group406.side34552,Group406.side34552_sound⟩
def t34553 : Card gx false := ⟨Group406.side34553,Group406.side34553_sound⟩
def t34554 : Card gx false := ⟨Group406.side34554,Group406.side34554_sound⟩
def t34555 : Card gy true := ⟨Group406.side34555,Group406.side34555_sound⟩
def t34556 : Card gx false := ⟨Group406.side34556,Group406.side34556_sound⟩
def t34557 : Card gx false := ⟨Group406.side34557,Group406.side34557_sound⟩
def t34558 : Card gx false := ⟨Group406.side34558,Group406.side34558_sound⟩
def t34559 : Card gx false := ⟨Group406.side34559,Group406.side34559_sound⟩
def t34560 : Card gx false := ⟨Group406.side34560,Group406.side34560_sound⟩
def t34561 : Card gx false := ⟨Group406.side34561,Group406.side34561_sound⟩
def t34562 : Card gx false := ⟨Group406.side34562,Group406.side34562_sound⟩
def t34563 : Card gx false := ⟨Group406.side34563,Group406.side34563_sound⟩
def t34564 : Card gx false := ⟨Group406.side34564,Group406.side34564_sound⟩
def t34565 : Card gx false := ⟨Group406.side34565,Group406.side34565_sound⟩
def t34566 : Card gx false := ⟨Group406.side34566,Group406.side34566_sound⟩
def t34567 : Card gx false := ⟨Group406.side34567,Group406.side34567_sound⟩
def t34568 : Card gx false := ⟨Group406.side34568,Group406.side34568_sound⟩
def t34569 : Card gx false := ⟨Group406.side34569,Group406.side34569_sound⟩
def t34570 : Card gx false := ⟨Group406.side34570,Group406.side34570_sound⟩
def t34571 : Card gx false := ⟨Group406.side34571,Group406.side34571_sound⟩
def t34572 : Card gx false := ⟨Group406.side34572,Group406.side34572_sound⟩
def t34573 : Card gx false := ⟨Group406.side34573,Group406.side34573_sound⟩
def t34574 : Card gy true := ⟨Group406.side34574,Group406.side34574_sound⟩
def t34575 : Card gx false := ⟨Group406.side34575,Group406.side34575_sound⟩
def t34576 : Card gy true := ⟨Group406.side34576,Group406.side34576_sound⟩
def t34577 : Card gy true := ⟨Group406.side34577,Group406.side34577_sound⟩
def t34578 : Card gy true := ⟨Group406.side34578,Group406.side34578_sound⟩
def t34579 : Card gy true := ⟨Group406.side34579,Group406.side34579_sound⟩
def t34580 : Card gy true := ⟨Group406.side34580,Group406.side34580_sound⟩
def t34581 : Card gx false := ⟨Group406.side34581,Group406.side34581_sound⟩
def t34582 : Card gx false := ⟨Group406.side34582,Group406.side34582_sound⟩
def t34583 : Card gx false := ⟨Group406.side34583,Group406.side34583_sound⟩
def t34584 : Card gy true := ⟨Group406.side34584,Group406.side34584_sound⟩
def t34585 : Card gy true := ⟨Group406.side34585,Group406.side34585_sound⟩
def t34586 : Card gx false := ⟨Group406.side34586,Group406.side34586_sound⟩
def t34587 : Card gx false := ⟨Group406.side34587,Group406.side34587_sound⟩
def t34588 : Card gy true := ⟨Group406.side34588,Group406.side34588_sound⟩
def t34589 : Card gy true := ⟨Group406.side34589,Group406.side34589_sound⟩
def t34590 : Card gy true := ⟨Group406.side34590,Group406.side34590_sound⟩
def t34591 : Card gx false := ⟨Group406.side34591,Group406.side34591_sound⟩
def t34592 : Card gy true := ⟨Group406.side34592,Group406.side34592_sound⟩
def t34593 : Card gy true := ⟨Group406.side34593,Group406.side34593_sound⟩
def t34594 : Card gx false := ⟨Group406.side34594,Group406.side34594_sound⟩
def t34595 : Card gx false := ⟨Group406.side34595,Group406.side34595_sound⟩
def t34596 : Card gy true := ⟨Group406.side34596,Group406.side34596_sound⟩
def t34597 : Card gy true := ⟨Group406.side34597,Group406.side34597_sound⟩
def t34598 : Card gx false := ⟨Group406.side34598,Group406.side34598_sound⟩
def t34599 : Card gy true := ⟨Group406.side34599,Group406.side34599_sound⟩
def t34600 : Card gx false := ⟨Group406.side34600,Group406.side34600_sound⟩
def t34601 : Card gx false := ⟨Group406.side34601,Group406.side34601_sound⟩
def t34602 : Card gy true := ⟨Group406.side34602,Group406.side34602_sound⟩
def t34603 : Card gy true := ⟨Group406.side34603,Group406.side34603_sound⟩
def t34604 : Card gx false := ⟨Group406.side34604,Group406.side34604_sound⟩
def t34605 : Card gx false := ⟨Group406.side34605,Group406.side34605_sound⟩
def t34606 : Card gy true := ⟨Group406.side34606,Group406.side34606_sound⟩
def t34607 : Card gy true := ⟨Group406.side34607,Group406.side34607_sound⟩
def t34608 : Card gy true := ⟨Group406.side34608,Group406.side34608_sound⟩
def t34609 : Card gx false := ⟨Group406.side34609,Group406.side34609_sound⟩
def t34610 : Card gx false := ⟨Group406.side34610,Group406.side34610_sound⟩
def t34611 : Card gy true := ⟨Group406.side34611,Group406.side34611_sound⟩
def t34612 : Card gx false := ⟨Group406.side34612,Group406.side34612_sound⟩
def t34613 : Card gy true := ⟨Group406.side34613,Group406.side34613_sound⟩
def t34614 : Card gy true := ⟨Group406.side34614,Group406.side34614_sound⟩
def t34615 : Card gy true := ⟨Group406.side34615,Group406.side34615_sound⟩
def t34616 : Card gy true := ⟨Group406.side34616,Group406.side34616_sound⟩
def t34617 : Card gy true := ⟨Group406.side34617,Group406.side34617_sound⟩
def t34618 : Card gy true := ⟨Group406.side34618,Group406.side34618_sound⟩
def t34619 : Card gy true := ⟨Group406.side34619,Group406.side34619_sound⟩
def t34620 : Card gy true := ⟨Group406.side34620,Group406.side34620_sound⟩
def t34621 : Card gy true := ⟨Group406.side34621,Group406.side34621_sound⟩
def t34622 : Card gy true := ⟨Group406.side34622,Group406.side34622_sound⟩
def t34623 : Card gy true := ⟨Group406.side34623,Group406.side34623_sound⟩
def t34624 : Card gx false := ⟨Group406.side34624,Group406.side34624_sound⟩
def t34625 : Card gx false := ⟨Group406.side34625,Group406.side34625_sound⟩
def t34626 : Card gy true := ⟨Group406.side34626,Group406.side34626_sound⟩
def t34627 : Card gy true := ⟨Group406.side34627,Group406.side34627_sound⟩
def t34628 : Card gy true := ⟨Group406.side34628,Group406.side34628_sound⟩
def t34629 : Card gy true := ⟨Group406.side34629,Group406.side34629_sound⟩
def t34630 : Card gy true := ⟨Group406.side34630,Group406.side34630_sound⟩
def t34631 : Card gy true := ⟨Group406.side34631,Group406.side34631_sound⟩
def t34632 : Card gy true := ⟨Group406.side34632,Group406.side34632_sound⟩
def t34633 : Card gy true := ⟨Group406.side34633,Group406.side34633_sound⟩
def t34634 : Card gy true := ⟨Group406.side34634,Group406.side34634_sound⟩
def t34635 : Card gy true := ⟨Group406.side34635,Group406.side34635_sound⟩
def t34636 : Card gy true := ⟨Group406.side34636,Group406.side34636_sound⟩
def t34637 : Card gy true := ⟨Group406.side34637,Group406.side34637_sound⟩
def t34638 : Card gy true := ⟨Group406.side34638,Group406.side34638_sound⟩
def t34639 : Card gx false := ⟨Group406.side34639,Group406.side34639_sound⟩
def t34640 : Card gx false := ⟨Group406.side34640,Group406.side34640_sound⟩
def t34641 : Card gx false := ⟨Group406.side34641,Group406.side34641_sound⟩
def t34642 : Card gx false := ⟨Group406.side34642,Group406.side34642_sound⟩
def t34643 : Card gx false := ⟨Group406.side34643,Group406.side34643_sound⟩
def t34644 : Card gx false := ⟨Group406.side34644,Group406.side34644_sound⟩
def t34645 : Card gy true := ⟨Group406.side34645,Group406.side34645_sound⟩
def t34646 : Card gy true := ⟨Group406.side34646,Group406.side34646_sound⟩
def t34647 : Card gx false := ⟨Group406.side34647,Group406.side34647_sound⟩
def t34648 : Card gx false := ⟨Group406.side34648,Group406.side34648_sound⟩
def t34649 : Card gx false := ⟨Group406.side34649,Group406.side34649_sound⟩
def t34650 : Card gx false := ⟨Group406.side34650,Group406.side34650_sound⟩
def t34651 : Card gx false := ⟨Group406.side34651,Group406.side34651_sound⟩
def t34652 : Card gx false := ⟨Group406.side34652,Group406.side34652_sound⟩
def t34653 : Card gx false := ⟨Group406.side34653,Group406.side34653_sound⟩
def t34654 : Card gx false := ⟨Group406.side34654,Group406.side34654_sound⟩
def t34655 : Card gx false := ⟨Group406.side34655,Group406.side34655_sound⟩
def t34656 : Card gx false := ⟨Group406.side34656,Group406.side34656_sound⟩
def t34657 : Card gx false := ⟨Group406.side34657,Group406.side34657_sound⟩
def t34658 : Card gx false := ⟨Group406.side34658,Group406.side34658_sound⟩
def t34659 : Card gx false := ⟨Group406.side34659,Group406.side34659_sound⟩
def t34660 : Card gy true := ⟨Group406.side34660,Group406.side34660_sound⟩
def t34661 : Card gy true := ⟨Group406.side34661,Group406.side34661_sound⟩
def t34662 : Card gx false := ⟨Group406.side34662,Group406.side34662_sound⟩
def t34663 : Card gx false := ⟨Group406.side34663,Group406.side34663_sound⟩
def t34664 : Card gx false := ⟨Group406.side34664,Group406.side34664_sound⟩
def t34665 : Card gx false := ⟨Group406.side34665,Group406.side34665_sound⟩
def t34666 : Card gx false := ⟨Group406.side34666,Group406.side34666_sound⟩
def t34667 : Card gx false := ⟨Group406.side34667,Group406.side34667_sound⟩
def t34668 : Card gx false := ⟨Group406.side34668,Group406.side34668_sound⟩
def t34669 : Card gx false := ⟨Group406.side34669,Group406.side34669_sound⟩
def t34670 : Card gx false := ⟨Group406.side34670,Group406.side34670_sound⟩
def t34671 : Card gx false := ⟨Group406.side34671,Group406.side34671_sound⟩
def t34672 : Card gx false := ⟨Group406.side34672,Group406.side34672_sound⟩
def t34673 : Card gx false := ⟨Group406.side34673,Group406.side34673_sound⟩
def t34674 : Card gy true := ⟨Group406.side34674,Group406.side34674_sound⟩
def t34675 : Card gx false := ⟨Group406.side34675,Group406.side34675_sound⟩
def t34676 : Card gx false := ⟨Group406.side34676,Group406.side34676_sound⟩
def t34677 : Card gx false := ⟨Group406.side34677,Group406.side34677_sound⟩
def t34678 : Card gx false := ⟨Group406.side34678,Group406.side34678_sound⟩
def t34679 : Card gy true := ⟨Group406.side34679,Group406.side34679_sound⟩
def t34680 : Card gy true := ⟨Group406.side34680,Group406.side34680_sound⟩
def t34681 : Card gy true := ⟨Group406.side34681,Group406.side34681_sound⟩

def tree11 : Route gx gy :=
(.right false 500000000000000000000000000
(.left false 500000000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33942 t33943)
(.right false 125000000000000000000000000
(.stop 63 t33944 t33945)
(.stop 63 t33944 t33946)))
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33942 t33947)
(.right true 255000000000000000000000000
(.stop 63 t33944 t33949)
(.stop 127 t33944 t33948)))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33942 t33951)
(.stop 95 t33942 t33950))
(.right true 255000000000000000000000000
(.stop 95 t33944 t33951)
(.left false 187500000000000000000000000
(.stop 95 t33952 t33950)
(.right false 437500000000000000000000000
(.stop 95 t33953 t33954)
(.stop 127 t33953 t33955)))))))
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t33956 t33945)
(.left true 255000000000000000000000000
(.stop 63 t33958 t33946)
(.stop 95 t33957 t33946)))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33960 t33945)
(.stop 95 t33959 t33945))
(.left true 255000000000000000000000000
(.stop 95 t33960 t33946)
(.right false 187500000000000000000000000
(.stop 95 t33959 t33961)
(.left false 437500000000000000000000000
(.stop 95 t33962 t33963)
(.stop 95 t33964 t33963))))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33958 t33949)
(.stop 95 t33958 t33948))
(.right true 255000000000000000000000000
(.stop 95 t33957 t33949)
(.left false 312500000000000000000000000
(.stop 95 t33965 t33948)
(.stop 127 t33966 t33948))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33958 t33951)
(.left false 312500000000000000000000000
(.stop 95 t33965 t33951)
(.stop 95 t33966 t33951)))
(.left true 255000000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33958 t33954)
(.left true 148750000000000000000000000
(.stop 63 t33968 t33955)
(.stop 95 t33967 t33955)))
(.left false 312500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33965 t33954)
(.stop 95 t33965 t33955))
(.right false 437500000000000000000000000
(.stop 95 t33966 t33954)
(.stop 127 t33966 t33955))))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33960 t33949)
(.left true 148750000000000000000000000
(.stop 63 t33974 t33948)
(.stop 95 t33973 t33948)))
(.right true 255000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t33962 t33949)
(.right true 148750000000000000000000000
(.stop 63 t33964 t33972)
(.stop 95 t33964 t33971)))
(.right false 312500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t33962 t33969)
(.stop 95 t33964 t33969))
(.left false 437500000000000000000000000
(.stop 95 t33962 t33970)
(.stop 127 t33964 t33970)))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 127 t33960 t33951)
(.left true 148750000000000000000000000
(.stop 95 t33974 t33950)
(.right false 437500000000000000000000000
(.stop 95 t33973 t33954)
(.stop 95 t33973 t33955))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33959 t33978)
(.left false 437500000000000000000000000
(.stop 95 t33962 t33977)
(.stop 95 t33964 t33977)))
(.left false 437500000000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t33962 t33954)
(.stop 159 t33962 t33955))
(.right false 437500000000000000000000000
(.stop 127 t33964 t33954)
(.left true 318750000000000000000000000
(.stop 127 t33976 t33955)
(.stop 127 t33975 t33955))))))))))
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33981 t33945)
(.left false 562500000000000000000000000
(.stop 95 t33979 t33945)
(.stop 95 t33980 t33945)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33985 t33946)
(.stop 95 t33984 t33946))
(.right false 187500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t33979 t33961)
(.stop 95 t33980 t33961))
(.left false 562500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33979 t33983)
(.stop 95 t33979 t33982))
(.right true 255000000000000000000000000
(.stop 95 t33980 t33983)
(.stop 95 t33980 t33982))))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33990 t33945)
(.left false 687500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t33986 t33987)
(.stop 95 t33986 t33988))
(.right false 62500000000000000000000000
(.stop 95 t33989 t33987)
(.stop 95 t33989 t33988))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33994 t33946)
(.stop 95 t33993 t33946))
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33986 t33992)
(.stop 95 t33986 t33991))
(.right true 255000000000000000000000000
(.stop 95 t33989 t33992)
(.stop 95 t33989 t33991)))
(.left false 687500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33986 t33983)
(.stop 127 t33986 t33982))
(.right true 255000000000000000000000000
(.stop 95 t33989 t33983)
(.stop 127 t33989 t33982)))))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33985 t33947)
(.right true 255000000000000000000000000
(.stop 95 t33984 t33949)
(.stop 95 t33984 t33948)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33997 t33972)
(.left false 562500000000000000000000000
(.stop 95 t33979 t33971)
(.stop 127 t33980 t33971)))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t33979 t33969)
(.stop 127 t33980 t33969))
(.left false 562500000000000000000000000
(.stop 127 t33979 t33970)
(.left true 318750000000000000000000000
(.stop 95 t33996 t33970)
(.stop 127 t33995 t33970))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33994 t33947)
(.right true 255000000000000000000000000
(.stop 95 t33993 t33949)
(.stop 127 t33993 t33948)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33986 t33972)
(.stop 95 t33989 t33972))
(.left false 687500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33986 t34002)
(.stop 95 t33986 t34003))
(.right false 312500000000000000000000000
(.stop 95 t33989 t34002)
(.stop 95 t33989 t34003))))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33999 t33969)
(.stop 127 t33998 t33969))
(.left true 318750000000000000000000000
(.stop 95 t34001 t33969)
(.stop 127 t34000 t33969)))
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33999 t33970)
(.stop 127 t33998 t33970))
(.left true 318750000000000000000000000
(.stop 95 t34001 t33970)
(.stop 159 t34000 t33970)))))))
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33985 t33951)
(.stop 95 t33984 t33951))
(.left true 148750000000000000000000000
(.stop 95 t33985 t33950)
(.right false 437500000000000000000000000
(.stop 95 t33984 t33954)
(.stop 95 t33984 t33955))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 127 t33997 t33978)
(.left false 562500000000000000000000000
(.stop 127 t33979 t33977)
(.stop 127 t33980 t33977)))
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34005 t33954)
(.stop 127 t34004 t33954))
(.left true 318750000000000000000000000
(.stop 127 t33996 t33954)
(.stop 159 t33995 t33954)))
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34005 t33955)
(.stop 159 t34004 t33955))
(.left true 318750000000000000000000000
(.stop 127 t33996 t33955)
(.stop 159 t33995 t33955))))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33994 t33951)
(.stop 95 t33993 t33951))
(.left true 148750000000000000000000000
(.stop 95 t33994 t33950)
(.right false 437500000000000000000000000
(.stop 95 t33993 t33954)
(.stop 95 t33993 t33955))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33986 t33978)
(.stop 95 t33989 t33978))
(.left false 687500000000000000000000000
(.stop 159 t33986 t33977)
(.right false 437500000000000000000000000
(.stop 95 t33989 t34006)
(.stop 95 t33989 t34007))))
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33999 t33954)
(.stop 159 t33998 t33954))
(.left true 318750000000000000000000000
(.stop 127 t34001 t33954)
(.stop 159 t34000 t33954)))
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33999 t33955)
(.stop 159 t33998 t33955))
(.left true 318750000000000000000000000
(.stop 127 t34001 t33955)
(.stop 127 t34000 t33955)))))))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34010 t33945)
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34008 t33987)
(.stop 95 t34008 t33988))
(.right false 62500000000000000000000000
(.stop 95 t34009 t33987)
(.stop 95 t34009 t33988))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34012 t33946)
(.stop 95 t34011 t33946))
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34008 t33992)
(.stop 95 t34008 t33991))
(.right true 255000000000000000000000000
(.stop 95 t34009 t33992)
(.stop 127 t34009 t33991)))
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 127 t34008 t33983)
(.stop 159 t34008 t33982))
(.right true 255000000000000000000000000
(.stop 127 t34009 t33983)
(.stop 159 t34009 t33982))))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34015 t33945)
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34013 t33987)
(.stop 95 t34013 t33988))
(.right false 62500000000000000000000000
(.stop 95 t34014 t33987)
(.stop 95 t34014 t33988))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34017 t33946)
(.stop 95 t34016 t33946))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34013 t33992)
(.stop 95 t34013 t33991))
(.right true 255000000000000000000000000
(.stop 95 t34014 t33992)
(.stop 95 t34014 t33991)))
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.stop 127 t34013 t33983)
(.stop 127 t34013 t33982))
(.right true 255000000000000000000000000
(.stop 127 t34014 t33983)
(.stop 127 t34014 t33982)))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34012 t33947)
(.right true 255000000000000000000000000
(.stop 95 t34011 t33949)
(.stop 191 t34011 t33948)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34008 t33972)
(.stop 95 t34009 t33972))
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t34008 t34002)
(.stop 95 t34008 t34003))
(.right false 312500000000000000000000000
(.stop 95 t34009 t34002)
(.stop 95 t34009 t34003))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34019 t33969)
(.stop 127 t34018 t33969))
(.left true 318750000000000000000000000
(.stop 95 t34021 t33969)
(.stop 127 t34020 t33969)))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34019 t33970)
(.stop 159 t34018 t33970))
(.left true 318750000000000000000000000
(.stop 95 t34021 t33970)
(.stop 127 t34020 t33970))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34017 t33947)
(.right true 255000000000000000000000000
(.stop 95 t34016 t33949)
(.stop 159 t34016 t33948)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34013 t33972)
(.stop 127 t34014 t33972))
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t34013 t34002)
(.stop 95 t34013 t34003))
(.right false 312500000000000000000000000
(.stop 95 t34014 t34002)
(.stop 95 t34014 t34003))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34023 t33969)
(.stop 127 t34022 t33969))
(.stop 127 t34014 t33969))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34023 t33970)
(.stop 127 t34022 t33970))
(.stop 127 t34014 t33970))))))
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34012 t33951)
(.stop 95 t34011 t33951))
(.left true 148750000000000000000000000
(.stop 95 t34012 t33950)
(.right false 437500000000000000000000000
(.stop 95 t34011 t33954)
(.stop 95 t34011 t33955))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34008 t33978)
(.stop 127 t34009 t33978))
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t34008 t34006)
(.stop 95 t34008 t34007))
(.stop 159 t34009 t33977)))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34019 t33954)
(.stop 127 t34018 t33954))
(.left true 318750000000000000000000000
(.stop 127 t34021 t33954)
(.stop 127 t34020 t33954)))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34019 t33955)
(.stop 127 t34018 t33955))
(.left true 318750000000000000000000000
(.stop 127 t34021 t33955)
(.stop 127 t34020 t33955))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34017 t33951)
(.stop 95 t34017 t33950))
(.right true 255000000000000000000000000
(.stop 95 t34016 t33951)
(.right false 437500000000000000000000000
(.stop 95 t34016 t33954)
(.stop 95 t34016 t33955))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t34013 t33978)
(.stop 127 t34014 t33978))
(.left false 937500000000000000000000000
(.stop 127 t34013 t33977)
(.stop 127 t34014 t33977)))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34023 t33954)
(.stop 127 t34022 t33954))
(.stop 127 t34014 t33954))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34023 t33955)
(.stop 127 t34022 t33955))
(.stop 127 t34014 t33955))))))))))
(.left false 500000000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33942 t34028)
(.right false 562500000000000000000000000
(.stop 95 t33942 t34024)
(.left false 62500000000000000000000000
(.stop 95 t34025 t34026)
(.stop 95 t34027 t34026))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33944 t34036)
(.stop 95 t33944 t34035))
(.left false 187500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33952 t34024)
(.left true 255000000000000000000000000
(.stop 95 t34030 t34026)
(.stop 95 t34029 t34026)))
(.right false 562500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34032 t34024)
(.stop 95 t34031 t34024))
(.left true 255000000000000000000000000
(.stop 95 t34032 t34026)
(.left false 218750000000000000000000000
(.stop 95 t34033 t34026)
(.stop 127 t34034 t34026)))))))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33942 t34044)
(.right false 687500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t34025 t34037)
(.left true 255000000000000000000000000
(.stop 95 t34039 t34037)
(.stop 127 t34038 t34037)))
(.left false 62500000000000000000000000
(.right false 718750000000000000000000000
(.stop 95 t34025 t34040)
(.stop 95 t34025 t34041))
(.left true 255000000000000000000000000
(.right false 718750000000000000000000000
(.stop 95 t34039 t34040)
(.stop 127 t34039 t34041))
(.left false 93750000000000000000000000
(.right false 718750000000000000000000000
(.stop 95 t34042 t34040)
(.stop 95 t34042 t34041))
(.right false 718750000000000000000000000
(.stop 95 t34043 t34040)
(.stop 127 t34043 t34041)))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33944 t34062)
(.stop 95 t33944 t34061))
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34050 t34037)
(.stop 95 t34049 t34037))
(.left false 156250000000000000000000000
(.stop 127 t34045 t34037)
(.right false 656250000000000000000000000
(.stop 95 t34046 t34047)
(.stop 127 t34046 t34048))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34050 t34055)
(.right false 718750000000000000000000000
(.stop 95 t34049 t34040)
(.stop 127 t34049 t34041)))
(.left false 156250000000000000000000000
(.right false 718750000000000000000000000
(.stop 127 t34045 t34040)
(.right true 318750000000000000000000000
(.stop 95 t34045 t34052)
(.stop 95 t34045 t34051)))
(.right false 718750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34046 t34054)
(.stop 95 t34046 t34053))
(.right true 318750000000000000000000000
(.stop 95 t34046 t34052)
(.stop 127 t34046 t34051))))))
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34059 t34037)
(.stop 95 t34058 t34037))
(.left false 218750000000000000000000000
(.right false 656250000000000000000000000
(.stop 95 t34033 t34047)
(.stop 127 t34033 t34048))
(.right false 656250000000000000000000000
(.stop 127 t34034 t34047)
(.right true 318750000000000000000000000
(.stop 95 t34034 t34057)
(.stop 127 t34034 t34056)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34059 t34055)
(.right false 718750000000000000000000000
(.stop 127 t34058 t34040)
(.stop 127 t34058 t34041)))
(.left false 218750000000000000000000000
(.right false 718750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34033 t34054)
(.stop 127 t34033 t34053))
(.right true 318750000000000000000000000
(.stop 95 t34033 t34052)
(.stop 127 t34033 t34051)))
(.right true 318750000000000000000000000
(.stop 95 t34034 t34060)
(.right false 718750000000000000000000000
(.stop 127 t34034 t34053)
(.stop 159 t34034 t34051))))))))))
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 127 t33958 t34028)
(.right true 148750000000000000000000000
(.stop 63 t33957 t34036)
(.stop 127 t33957 t34035)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33968 t34024)
(.stop 95 t33968 t34026))
(.right false 562500000000000000000000000
(.stop 127 t33967 t34024)
(.left false 312500000000000000000000000
(.stop 95 t34069 t34026)
(.stop 95 t34070 t34026))))
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t33965 t34024)
(.left false 281250000000000000000000000
(.stop 159 t34063 t34026)
(.right true 318750000000000000000000000
(.stop 95 t34064 t34066)
(.stop 127 t34064 t34065))))
(.right false 562500000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t34067 t34024)
(.stop 127 t34068 t34024))
(.right true 318750000000000000000000000
(.stop 95 t33966 t34066)
(.left false 343750000000000000000000000
(.stop 127 t34067 t34065)
(.stop 127 t34068 t34065)))))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33958 t34062)
(.stop 95 t33958 t34061))
(.right true 148750000000000000000000000
(.stop 63 t33957 t34062)
(.left false 312500000000000000000000000
(.stop 95 t33965 t34061)
(.stop 95 t33966 t34061))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34079 t34037)
(.stop 95 t34080 t34037))
(.left false 312500000000000000000000000
(.stop 95 t34079 t34055)
(.stop 95 t34080 t34055)))
(.right false 687500000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t34069 t34037)
(.stop 127 t34070 t34037))
(.left false 312500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34069 t34060)
(.stop 127 t34069 t34077))
(.stop 127 t34070 t34055))))
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.left false 281250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34063 t34072)
(.right false 656250000000000000000000000
(.stop 127 t34063 t34071)
(.stop 127 t34063 t34056)))
(.right true 318750000000000000000000000
(.stop 95 t34064 t34072)
(.stop 255 t34064 t34073)))
(.left false 281250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34063 t34060)
(.right false 718750000000000000000000000
(.stop 127 t34063 t34053)
(.stop 159 t34063 t34051)))
(.right true 318750000000000000000000000
(.stop 95 t34064 t34060)
(.right false 718750000000000000000000000
(.stop 127 t34064 t34053)
(.stop 127 t34064 t34051)))))
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33966 t34072)
(.left true 318750000000000000000000000
(.stop 159 t34075 t34073)
(.stop 319 t34074 t34073)))
(.right true 318750000000000000000000000
(.stop 127 t33966 t34060)
(.left true 318750000000000000000000000
(.stop 159 t34075 t34077)
(.left false 343750000000000000000000000
(.stop 127 t34076 t34077)
(.stop 127 t34078 t34077)))))))))
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33960 t34036)
(.stop 95 t33960 t34035))
(.right true 148750000000000000000000000
(.stop 95 t33959 t34036)
(.left false 437500000000000000000000000
(.stop 95 t33962 t34035)
(.stop 95 t33964 t34035))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33974 t34024)
(.stop 95 t33974 t34026))
(.right false 562500000000000000000000000
(.stop 159 t33973 t34024)
(.left false 437500000000000000000000000
(.stop 95 t34085 t34026)
(.stop 95 t34086 t34026))))
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33962 t34082)
(.stop 191 t33962 t34081))
(.right true 318750000000000000000000000
(.stop 127 t33962 t34066)
(.left true 318750000000000000000000000
(.stop 127 t34084 t34065)
(.stop 159 t34083 t34065))))
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33976 t34024)
(.stop 191 t33975 t34024))
(.right true 318750000000000000000000000
(.stop 127 t33964 t34066)
(.left true 318750000000000000000000000
(.stop 127 t33976 t34065)
(.stop 127 t33975 t34065)))))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33960 t34062)
(.stop 95 t33960 t34061))
(.right true 148750000000000000000000000
(.stop 95 t33959 t34062)
(.left false 437500000000000000000000000
(.stop 95 t33962 t34061)
(.stop 95 t33964 t34061))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t33974 t34037)
(.left true 79687500000000000000000000
(.stop 95 t34088 t34055)
(.stop 127 t34087 t34055)))
(.right false 687500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34085 t34037)
(.stop 95 t34086 t34037))
(.left false 437500000000000000000000000
(.stop 127 t34085 t34055)
(.stop 127 t34086 t34055))))
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33962 t34072)
(.left true 318750000000000000000000000
(.stop 127 t34084 t34073)
(.stop 159 t34083 t34073)))
(.right true 318750000000000000000000000
(.stop 127 t33962 t34060)
(.left true 318750000000000000000000000
(.stop 127 t34084 t34077)
(.stop 159 t34083 t34077))))
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33964 t34072)
(.stop 191 t33964 t34073))
(.right true 318750000000000000000000000
(.stop 127 t33964 t34060)
(.stop 159 t33964 t34077)))))))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33942 t34107)
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.right false 781250000000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34089 t34090)
(.stop 95 t34091 t34090))
(.left false 31250000000000000000000000
(.stop 95 t34089 t34092)
(.right true 318750000000000000000000000
(.stop 95 t34091 t34094)
(.stop 95 t34091 t34093))))
(.left true 255000000000000000000000000
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34039 t34096)
(.stop 95 t34039 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34039 t34094)
(.left false 93750000000000000000000000
(.stop 95 t34097 t34093)
(.stop 95 t34098 t34093))))
(.left false 93750000000000000000000000
(.right false 781250000000000000000000000
(.stop 127 t34042 t34090)
(.right true 318750000000000000000000000
(.stop 95 t34042 t34094)
(.stop 95 t34042 t34093)))
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34043 t34096)
(.stop 95 t34043 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34043 t34094)
(.stop 127 t34043 t34093))))))
(.left false 62500000000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34025 t34100)
(.left false 31250000000000000000000000
(.stop 95 t34089 t34099)
(.stop 95 t34091 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34025 t34102)
(.left false 31250000000000000000000000
(.stop 95 t34089 t34101)
(.stop 127 t34091 t34101))))
(.left true 255000000000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34039 t34100)
(.left false 93750000000000000000000000
(.stop 95 t34097 t34099)
(.stop 127 t34098 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34039 t34102)
(.left false 93750000000000000000000000
(.stop 95 t34097 t34101)
(.stop 127 t34098 t34101))))
(.right false 843750000000000000000000000
(.left false 93750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34042 t34100)
(.stop 127 t34042 t34099))
(.right true 318750000000000000000000000
(.stop 95 t34043 t34100)
(.left false 109375000000000000000000000
(.stop 127 t34103 t34099)
(.stop 127 t34104 t34099))))
(.left false 93750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34042 t34102)
(.stop 127 t34042 t34101))
(.right true 318750000000000000000000000
(.stop 95 t34043 t34102)
(.right false 859375000000000000000000000
(.stop 127 t34043 t34105)
(.stop 127 t34043 t34106)))))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33944 t34125)
(.left false 187500000000000000000000000
(.stop 63 t33952 t34124)
(.stop 95 t33953 t34124)))
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34050 t34090)
(.stop 127 t34050 t34092))
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34049 t34096)
(.stop 95 t34049 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34049 t34094)
(.stop 127 t34049 t34093))))
(.left false 156250000000000000000000000
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34045 t34096)
(.stop 127 t34045 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34045 t34094)
(.left false 140625000000000000000000000
(.stop 127 t34108 t34093)
(.stop 127 t34109 t34093))))
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34046 t34096)
(.left false 171875000000000000000000000
(.stop 127 t34110 t34095)
(.stop 127 t34111 t34095)))
(.right true 318750000000000000000000000
(.stop 95 t34046 t34094)
(.left false 171875000000000000000000000
(.stop 159 t34110 t34093)
(.stop 159 t34111 t34093))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34050 t34100)
(.stop 95 t34050 t34099))
(.right true 318750000000000000000000000
(.stop 95 t34050 t34102)
(.stop 95 t34050 t34101)))
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34049 t34100)
(.left false 156250000000000000000000000
(.stop 95 t34114 t34099)
(.stop 95 t34115 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34049 t34102)
(.left false 156250000000000000000000000
(.stop 95 t34114 t34101)
(.stop 95 t34115 t34101)))))
(.left false 156250000000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34045 t34100)
(.left false 140625000000000000000000000
(.stop 191 t34108 t34099)
(.right false 828125000000000000000000000
(.stop 127 t34109 t34112)
(.stop 127 t34109 t34113))))
(.right true 318750000000000000000000000
(.stop 95 t34045 t34102)
(.left false 140625000000000000000000000
(.right false 859375000000000000000000000
(.stop 127 t34108 t34105)
(.stop 127 t34108 t34106))
(.right false 859375000000000000000000000
(.stop 127 t34109 t34105)
(.stop 127 t34109 t34106)))))
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34046 t34100)
(.left false 171875000000000000000000000
(.right false 828125000000000000000000000
(.stop 127 t34110 t34112)
(.stop 127 t34110 t34113))
(.right false 828125000000000000000000000
(.stop 127 t34111 t34112)
(.stop 127 t34111 t34113))))
(.right true 318750000000000000000000000
(.stop 95 t34046 t34102)
(.left false 171875000000000000000000000
(.right false 859375000000000000000000000
(.stop 127 t34110 t34105)
(.stop 127 t34110 t34106))
(.right false 859375000000000000000000000
(.stop 127 t34111 t34105)
(.stop 127 t34111 t34106))))))))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34059 t34090)
(.stop 127 t34059 t34092))
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34058 t34096)
(.stop 127 t34058 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34058 t34094)
(.stop 127 t34058 t34093))))
(.left false 218750000000000000000000000
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34033 t34096)
(.left false 203125000000000000000000000
(.stop 127 t34116 t34095)
(.stop 127 t34117 t34095)))
(.right true 318750000000000000000000000
(.stop 95 t34033 t34094)
(.left false 203125000000000000000000000
(.stop 159 t34116 t34093)
(.stop 127 t34117 t34093))))
(.right true 318750000000000000000000000
(.stop 95 t34034 t34120)
(.right false 781250000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34119 t34095)
(.stop 127 t34118 t34095))
(.left true 318750000000000000000000000
(.stop 127 t34119 t34093)
(.stop 127 t34118 t34093))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34059 t34100)
(.stop 95 t34059 t34099))
(.right true 318750000000000000000000000
(.stop 95 t34059 t34102)
(.stop 95 t34059 t34101)))
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34058 t34100)
(.stop 127 t34058 t34099))
(.right true 318750000000000000000000000
(.stop 95 t34058 t34102)
(.stop 127 t34058 t34101))))
(.left false 218750000000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34033 t34100)
(.left false 203125000000000000000000000
(.stop 159 t34116 t34099)
(.stop 159 t34117 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34033 t34102)
(.left true 318750000000000000000000000
(.stop 127 t34122 t34101)
(.stop 159 t34121 t34101))))
(.right true 318750000000000000000000000
(.stop 95 t34034 t34123)
(.right false 843750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34119 t34099)
(.stop 127 t34118 t34099))
(.stop 159 t34034 t34101)))))))))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33942 t34141)
(.stop 95 t33942 t34140))
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34025 t34127)
(.left false 31250000000000000000000000
(.stop 95 t34089 t34126)
(.stop 127 t34091 t34126)))
(.right true 318750000000000000000000000
(.stop 95 t34025 t34129)
(.left false 31250000000000000000000000
(.stop 95 t34089 t34128)
(.stop 127 t34091 t34128))))
(.right false 906250000000000000000000000
(.left true 255000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34039 t34127)
(.left false 93750000000000000000000000
(.stop 95 t34097 t34126)
(.stop 127 t34098 t34126)))
(.left false 93750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34042 t34127)
(.right false 890625000000000000000000000
(.stop 127 t34042 t34130)
(.stop 127 t34042 t34131)))
(.right true 318750000000000000000000000
(.stop 95 t34043 t34127)
(.right false 890625000000000000000000000
(.stop 127 t34043 t34130)
(.stop 127 t34043 t34131)))))
(.left true 255000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34039 t34129)
(.left false 93750000000000000000000000
(.stop 95 t34097 t34128)
(.left true 148750000000000000000000000
(.stop 95 t34135 t34128)
(.stop 95 t34134 t34128))))
(.left false 93750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34042 t34129)
(.stop 127 t34042 t34128))
(.right true 318750000000000000000000000
(.stop 95 t34043 t34129)
(.right false 921875000000000000000000000
(.stop 127 t34043 t34132)
(.stop 127 t34043 t34133)))))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34025 t34137)
(.left false 31250000000000000000000000
(.stop 95 t34089 t34136)
(.stop 127 t34091 t34136)))
(.right true 318750000000000000000000000
(.stop 95 t34025 t34139)
(.left false 31250000000000000000000000
(.stop 95 t34089 t34138)
(.stop 95 t34091 t34138))))
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34039 t34137)
(.left false 93750000000000000000000000
(.stop 95 t34097 t34136)
(.stop 127 t34098 t34136)))
(.left false 93750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34042 t34137)
(.stop 127 t34042 t34136))
(.right true 318750000000000000000000000
(.stop 95 t34043 t34137)
(.stop 127 t34043 t34136))))
(.left true 255000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34039 t34139)
(.left false 93750000000000000000000000
(.stop 95 t34097 t34138)
(.stop 95 t34098 t34138)))
(.right true 318750000000000000000000000
(.stop 95 t34038 t34139)
(.left false 93750000000000000000000000
(.stop 95 t34042 t34138)
(.stop 95 t34043 t34138))))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33944 t34141)
(.right false 937500000000000000000000000
(.stop 95 t33944 t34144)
(.stop 95 t33944 t34145)))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34050 t34127)
(.stop 95 t34050 t34126))
(.right true 318750000000000000000000000
(.stop 95 t34050 t34129)
(.stop 95 t34050 t34128)))
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34049 t34127)
(.left false 156250000000000000000000000
(.stop 95 t34114 t34126)
(.stop 95 t34115 t34126)))
(.right true 318750000000000000000000000
(.stop 95 t34049 t34129)
(.left false 156250000000000000000000000
(.stop 95 t34114 t34128)
(.stop 95 t34115 t34128)))))
(.left false 156250000000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34045 t34127)
(.right false 890625000000000000000000000
(.left false 140625000000000000000000000
(.stop 127 t34108 t34130)
(.stop 127 t34109 t34130))
(.stop 159 t34045 t34131)))
(.right true 318750000000000000000000000
(.stop 95 t34045 t34129)
(.right false 921875000000000000000000000
(.stop 127 t34045 t34132)
(.stop 127 t34045 t34133))))
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34046 t34127)
(.right false 890625000000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t34110 t34130)
(.stop 127 t34111 t34130))
(.stop 127 t34046 t34131)))
(.right true 318750000000000000000000000
(.stop 95 t34046 t34129)
(.right false 921875000000000000000000000
(.stop 127 t34046 t34132)
(.stop 127 t34046 t34133))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34059 t34127)
(.stop 127 t34059 t34126))
(.right true 318750000000000000000000000
(.stop 95 t34059 t34129)
(.stop 127 t34059 t34128)))
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34058 t34127)
(.stop 127 t34058 t34126))
(.right true 318750000000000000000000000
(.stop 95 t34058 t34129)
(.stop 127 t34058 t34128))))
(.left false 218750000000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34033 t34127)
(.left true 318750000000000000000000000
(.stop 127 t34122 t34126)
(.stop 127 t34121 t34126)))
(.right true 318750000000000000000000000
(.stop 95 t34033 t34129)
(.stop 127 t34033 t34128)))
(.right true 318750000000000000000000000
(.stop 95 t34034 t34142)
(.right false 906250000000000000000000000
(.stop 127 t34034 t34126)
(.stop 127 t34034 t34128))))))
(.left false 187500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34050 t34137)
(.stop 95 t34050 t34136))
(.right true 318750000000000000000000000
(.stop 95 t34050 t34139)
(.stop 95 t34050 t34138)))
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34049 t34137)
(.left false 156250000000000000000000000
(.stop 95 t34114 t34136)
(.stop 95 t34115 t34136)))
(.right true 318750000000000000000000000
(.stop 95 t34049 t34139)
(.stop 127 t34049 t34138))))
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34045 t34137)
(.stop 127 t34045 t34136))
(.right true 318750000000000000000000000
(.stop 95 t34046 t34137)
(.stop 127 t34046 t34136)))
(.left false 156250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34045 t34139)
(.stop 127 t34045 t34138))
(.right true 318750000000000000000000000
(.stop 95 t34046 t34139)
(.stop 127 t34046 t34138)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34059 t34137)
(.stop 127 t34059 t34136))
(.right true 318750000000000000000000000
(.stop 95 t34059 t34139)
(.stop 127 t34059 t34138)))
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34058 t34137)
(.stop 127 t34058 t34136))
(.right true 318750000000000000000000000
(.stop 95 t34058 t34139)
(.stop 95 t34058 t34138))))
(.right false 968750000000000000000000000
(.left false 218750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34033 t34137)
(.stop 127 t34033 t34136))
(.right true 318750000000000000000000000
(.stop 95 t34034 t34137)
(.stop 127 t34034 t34136)))
(.left false 218750000000000000000000000
(.stop 255 t34033 t34143)
(.stop 127 t34034 t34143)))))))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33956 t34125)
(.left true 255000000000000000000000000
(.stop 95 t33958 t34124)
(.left false 312500000000000000000000000
(.stop 95 t33965 t34124)
(.stop 95 t33966 t34124))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34150 t34148)
(.stop 95 t34149 t34148))
(.left true 79687500000000000000000000
(.stop 95 t34152 t34148)
(.stop 95 t34151 t34148)))
(.left false 312500000000000000000000000
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.stop 95 t34150 t34153)
(.stop 127 t34150 t34154))
(.right false 843750000000000000000000000
(.stop 95 t34149 t34153)
(.stop 95 t34149 t34154)))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.stop 95 t34152 t34153)
(.stop 127 t34152 t34154))
(.stop 127 t34151 t34155))))
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34069 t34120)
(.stop 127 t34069 t34146))
(.stop 159 t34070 t34148))
(.left false 312500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34069 t34123)
(.stop 159 t34069 t34147))
(.right true 318750000000000000000000000
(.stop 95 t34070 t34123)
(.stop 127 t34070 t34147)))))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33965 t34120)
(.left false 281250000000000000000000000
(.right false 781250000000000000000000000
(.stop 159 t34063 t34095)
(.stop 159 t34063 t34093))
(.right false 781250000000000000000000000
(.stop 127 t34064 t34095)
(.stop 127 t34064 t34093))))
(.right true 318750000000000000000000000
(.stop 127 t33965 t34123)
(.left false 281250000000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t34063 t34099)
(.stop 127 t34063 t34101))
(.right false 843750000000000000000000000
(.stop 127 t34064 t34099)
(.stop 127 t34064 t34101)))))
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33966 t34120)
(.left true 318750000000000000000000000
(.stop 159 t34075 t34146)
(.left false 343750000000000000000000000
(.stop 127 t34076 t34146)
(.stop 127 t34078 t34146))))
(.right true 318750000000000000000000000
(.stop 127 t33966 t34123)
(.left true 318750000000000000000000000
(.stop 159 t34075 t34147)
(.stop 159 t34074 t34147)))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33956 t34141)
(.left true 255000000000000000000000000
(.stop 95 t33958 t34140)
(.left false 312500000000000000000000000
(.stop 95 t33965 t34140)
(.stop 95 t33966 t34140))))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.left false 312500000000000000000000000
(.right false 906250000000000000000000000
(.left true 79687500000000000000000000
(.stop 127 t34150 t34159)
(.stop 95 t34149 t34159))
(.left true 79687500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34150 t34129)
(.stop 95 t34150 t34128))
(.stop 127 t34149 t34160)))
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34152 t34127)
(.stop 95 t34152 t34126))
(.right true 318750000000000000000000000
(.stop 95 t34152 t34129)
(.stop 95 t34152 t34128)))
(.stop 127 t34151 t34161)))
(.left false 312500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34069 t34142)
(.stop 159 t34069 t34156))
(.right true 318750000000000000000000000
(.stop 95 t34070 t34142)
(.stop 127 t34070 t34156))))
(.left true 148750000000000000000000000
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.left true 79687500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34150 t34137)
(.stop 95 t34150 t34136))
(.stop 95 t34149 t34162))
(.left true 79687500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34150 t34139)
(.stop 95 t34150 t34138))
(.stop 95 t34149 t34143)))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34152 t34137)
(.stop 95 t34152 t34136))
(.right true 318750000000000000000000000
(.stop 95 t34152 t34139)
(.stop 95 t34152 t34138)))
(.right false 968750000000000000000000000
(.stop 95 t34151 t34162)
(.stop 95 t34151 t34143))))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 127 t34069 t34162)
(.stop 127 t34069 t34143))
(.right true 318750000000000000000000000
(.stop 95 t34070 t34158)
(.stop 127 t34070 t34157)))))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33965 t34142)
(.left false 281250000000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t34063 t34126)
(.stop 127 t34063 t34128))
(.stop 127 t34064 t34156)))
(.right true 318750000000000000000000000
(.stop 95 t33965 t34158)
(.left false 281250000000000000000000000
(.stop 127 t34063 t34157)
(.stop 127 t34064 t34157))))
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33966 t34142)
(.left true 318750000000000000000000000
(.stop 127 t34075 t34156)
(.stop 127 t34074 t34156)))
(.right true 318750000000000000000000000
(.stop 95 t33966 t34158)
(.stop 127 t33966 t34157)))))))
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33960 t34125)
(.stop 127 t33960 t34124))
(.right true 148750000000000000000000000
(.stop 95 t33959 t34125)
(.left false 437500000000000000000000000
(.stop 95 t33962 t34124)
(.stop 95 t33964 t34124))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34165 t34148)
(.stop 127 t34166 t34148))
(.left false 437500000000000000000000000
(.stop 95 t34163 t34148)
(.stop 95 t34164 t34148)))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34165 t34153)
(.stop 127 t34166 t34153))
(.left false 437500000000000000000000000
(.stop 127 t34165 t34154)
(.right true 318750000000000000000000000
(.stop 95 t34166 t34102)
(.stop 95 t34166 t34101))))
(.left false 437500000000000000000000000
(.stop 95 t34163 t34155)
(.stop 95 t34164 t34155))))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34085 t34148)
(.stop 127 t34086 t34148))
(.left false 437500000000000000000000000
(.stop 127 t34085 t34155)
(.stop 127 t34086 t34155))))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33962 t34120)
(.left true 318750000000000000000000000
(.stop 127 t34084 t34146)
(.stop 127 t34083 t34146)))
(.right true 318750000000000000000000000
(.stop 127 t33962 t34123)
(.stop 159 t33962 t34147)))
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33964 t34120)
(.stop 159 t33964 t34146))
(.right true 318750000000000000000000000
(.stop 127 t33964 t34123)
(.stop 127 t33964 t34147))))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33960 t34141)
(.left true 148750000000000000000000000
(.stop 95 t33974 t34140)
(.stop 95 t33973 t34140)))
(.right true 148750000000000000000000000
(.stop 95 t33959 t34141)
(.left false 437500000000000000000000000
(.stop 95 t33962 t34140)
(.stop 95 t33964 t34140))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34088 t34127)
(.left false 437500000000000000000000000
(.stop 95 t34165 t34126)
(.stop 95 t34166 t34126)))
(.right true 318750000000000000000000000
(.stop 95 t34088 t34129)
(.left false 437500000000000000000000000
(.stop 95 t34165 t34128)
(.stop 95 t34166 t34128))))
(.left false 437500000000000000000000000
(.stop 127 t34163 t34161)
(.stop 95 t34164 t34161)))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34088 t34137)
(.left false 437500000000000000000000000
(.stop 95 t34165 t34136)
(.stop 95 t34166 t34136)))
(.right true 318750000000000000000000000
(.stop 95 t34088 t34139)
(.left false 437500000000000000000000000
(.stop 95 t34165 t34138)
(.stop 95 t34166 t34138))))
(.left false 437500000000000000000000000
(.stop 127 t34163 t34167)
(.stop 95 t34164 t34167))))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34085 t34161)
(.stop 127 t34086 t34161))
(.left false 437500000000000000000000000
(.stop 127 t34085 t34167)
(.stop 127 t34086 t34167))))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33962 t34142)
(.stop 127 t33962 t34156))
(.right true 318750000000000000000000000
(.stop 95 t33962 t34158)
(.stop 127 t33962 t34157)))
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t33964 t34142)
(.stop 127 t33964 t34156))
(.right true 318750000000000000000000000
(.stop 95 t33964 t34158)
(.stop 127 t33964 t34157))))))))))
(.right false 750000000000000000000000000
(.left false 750000000000000000000000000
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33985 t34028)
(.stop 95 t33984 t34028))
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33985 t34024)
(.stop 95 t33985 t34026))
(.right false 562500000000000000000000000
(.stop 127 t33984 t34024)
(.stop 127 t33984 t34026))))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33994 t34028)
(.stop 95 t33993 t34028))
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33994 t34024)
(.stop 95 t33994 t34026))
(.right false 562500000000000000000000000
(.stop 127 t33993 t34024)
(.stop 127 t33993 t34026)))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33981 t34062)
(.left true 148750000000000000000000000
(.stop 63 t33985 t34061)
(.stop 95 t33984 t34061)))
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t33985 t34037)
(.left true 79687500000000000000000000
(.stop 95 t34174 t34055)
(.stop 95 t34173 t34055)))
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34171 t34037)
(.stop 95 t34172 t34037))
(.left false 562500000000000000000000000
(.stop 127 t34171 t34055)
(.stop 127 t34172 t34055)))))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33994 t34044)
(.stop 127 t33993 t34044))
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34176 t34037)
(.stop 95 t34175 t34037))
(.left true 79687500000000000000000000
(.stop 95 t34176 t34055)
(.stop 95 t34175 t34055)))
(.right false 687500000000000000000000000
(.stop 127 t33993 t34037)
(.stop 159 t33993 t34055))))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33997 t34036)
(.left false 562500000000000000000000000
(.stop 127 t33979 t34035)
(.stop 127 t33980 t34035)))
(.right true 148750000000000000000000000
(.stop 95 t33997 t34062)
(.left false 562500000000000000000000000
(.stop 95 t33979 t34061)
(.stop 127 t33980 t34061))))
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33986 t34036)
(.stop 95 t33989 t34036))
(.left false 687500000000000000000000000
(.stop 127 t33986 t34035)
(.stop 127 t33989 t34035)))
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33986 t34062)
(.stop 127 t33989 t34062))
(.left false 687500000000000000000000000
(.stop 95 t33986 t34061)
(.stop 127 t33989 t34061)))))
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34005 t34024)
(.stop 159 t34004 t34024))
(.left true 318750000000000000000000000
(.stop 127 t34005 t34026)
(.stop 159 t34004 t34026)))
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33996 t34024)
(.stop 159 t33995 t34024))
(.left true 318750000000000000000000000
(.stop 127 t33996 t34026)
(.stop 127 t33995 t34026))))
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34005 t34037)
(.stop 127 t33996 t34037))
(.left false 562500000000000000000000000
(.stop 127 t34005 t34055)
(.stop 127 t33996 t34055)))
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t34004 t34169)
(.stop 127 t33995 t34169))
(.left false 562500000000000000000000000
(.stop 255 t34004 t34168)
(.stop 159 t33995 t34168)))))
(.right false 625000000000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t33999 t34024)
(.stop 127 t34001 t34024))
(.left false 687500000000000000000000000
(.stop 127 t33999 t34026)
(.stop 127 t34001 t34026)))
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t34170 t34082)
(.stop 127 t34170 t34066))
(.right false 562500000000000000000000000
(.stop 191 t34170 t34081)
(.stop 159 t34170 t34065))))
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t33999 t34037)
(.stop 127 t34001 t34037))
(.left false 687500000000000000000000000
(.stop 127 t33999 t34055)
(.stop 127 t34001 t34055)))
(.right true 318750000000000000000000000
(.stop 255 t34170 t34169)
(.right false 687500000000000000000000000
(.stop 159 t34170 t34073)
(.stop 127 t34170 t34077))))))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34012 t34028)
(.stop 95 t34011 t34028))
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t34012 t34024)
(.stop 95 t34012 t34026))
(.right false 562500000000000000000000000
(.stop 95 t34011 t34024)
(.stop 127 t34011 t34026))))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34017 t34028)
(.stop 95 t34016 t34028))
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t34017 t34024)
(.stop 127 t34017 t34026))
(.left false 937500000000000000000000000
(.stop 95 t34188 t34181)
(.stop 95 t34189 t34181)))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34012 t34044)
(.stop 127 t34011 t34044))
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34191 t34037)
(.stop 95 t34190 t34037))
(.left true 79687500000000000000000000
(.stop 127 t34191 t34055)
(.stop 95 t34190 t34055)))
(.right false 687500000000000000000000000
(.stop 127 t34011 t34037)
(.stop 127 t34011 t34055))))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34017 t34044)
(.stop 95 t34016 t34044))
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34193 t34037)
(.stop 95 t34192 t34037))
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34194 t34055)
(.stop 95 t34195 t34055))
(.stop 95 t34192 t34055)))
(.left false 937500000000000000000000000
(.stop 127 t34188 t34183)
(.stop 127 t34189 t34183))))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t34008 t34036)
(.stop 159 t34009 t34036))
(.left false 812500000000000000000000000
(.stop 127 t34008 t34035)
(.stop 127 t34009 t34035)))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34008 t34185)
(.stop 95 t34008 t34184))
(.right true 79687500000000000000000000
(.stop 95 t34009 t34185)
(.stop 95 t34009 t34184)))
(.left false 812500000000000000000000000
(.stop 127 t34008 t34061)
(.stop 127 t34009 t34061))))
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34013 t34187)
(.stop 95 t34013 t34186))
(.right true 79687500000000000000000000
(.stop 95 t34014 t34187)
(.stop 95 t34014 t34186)))
(.left false 937500000000000000000000000
(.stop 127 t34013 t34035)
(.stop 127 t34014 t34035)))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34013 t34185)
(.stop 95 t34013 t34184))
(.right true 79687500000000000000000000
(.stop 95 t34014 t34185)
(.stop 95 t34014 t34184)))
(.left false 937500000000000000000000000
(.stop 127 t34013 t34061)
(.stop 95 t34014 t34061)))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t34179 t34024)
(.stop 159 t34179 t34026))
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t34018 t34178)
(.stop 127 t34020 t34178))
(.right false 562500000000000000000000000
(.stop 159 t34177 t34081)
(.stop 127 t34177 t34065))))
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t34023 t34181)
(.stop 127 t34182 t34181))
(.right true 318750000000000000000000000
(.stop 191 t34180 t34178)
(.right false 562500000000000000000000000
(.stop 127 t34180 t34081)
(.stop 127 t34180 t34065)))))
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34179 t34169)
(.stop 255 t34179 t34168))
(.right true 318750000000000000000000000
(.stop 159 t34177 t34169)
(.stop 159 t34177 t34168)))
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t34023 t34183)
(.stop 127 t34182 t34183))
(.right true 318750000000000000000000000
(.stop 127 t34180 t34169)
(.stop 159 t34180 t34168))))))))
(.left false 750000000000000000000000000
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33981 t34125)
(.left true 148750000000000000000000000
(.stop 63 t33985 t34124)
(.stop 95 t33984 t34124)))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34174 t34090)
(.left false 562500000000000000000000000
(.stop 95 t34208 t34092)
(.stop 95 t34209 t34092)))
(.stop 127 t34173 t34148))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34174 t34100)
(.stop 127 t34174 t34099))
(.right true 318750000000000000000000000
(.stop 95 t34174 t34102)
(.left false 562500000000000000000000000
(.stop 95 t34208 t34101)
(.stop 95 t34209 t34101))))
(.stop 127 t34173 t34155)))
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34171 t34148)
(.stop 127 t34172 t34148))
(.left false 562500000000000000000000000
(.stop 127 t34171 t34155)
(.stop 127 t34172 t34155)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33990 t34125)
(.stop 127 t33990 t34124))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.left false 687500000000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34210 t34090)
(.stop 95 t34210 t34092))
(.right false 781250000000000000000000000
(.stop 95 t34211 t34090)
(.stop 95 t34211 t34092)))
(.stop 95 t34175 t34148))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t34210 t34153)
(.right true 318750000000000000000000000
(.stop 95 t34211 t34100)
(.stop 95 t34211 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34176 t34102)
(.left false 687500000000000000000000000
(.stop 95 t34210 t34101)
(.stop 95 t34211 t34101))))
(.stop 95 t34175 t34155)))
(.right false 812500000000000000000000000
(.stop 191 t33993 t34148)
(.stop 159 t33993 t34155)))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33981 t34141)
(.left true 148750000000000000000000000
(.stop 95 t33985 t34140)
(.stop 95 t33984 t34140)))
(.right true 148750000000000000000000000
(.stop 95 t33990 t34141)
(.stop 127 t33990 t34140)))
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34174 t34127)
(.left false 562500000000000000000000000
(.stop 95 t34208 t34126)
(.stop 95 t34209 t34126)))
(.right true 318750000000000000000000000
(.stop 95 t34174 t34129)
(.left false 562500000000000000000000000
(.stop 95 t34208 t34128)
(.stop 127 t34209 t34128))))
(.stop 127 t34173 t34161))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34174 t34137)
(.left false 562500000000000000000000000
(.stop 127 t34208 t34136)
(.stop 127 t34209 t34136)))
(.right true 318750000000000000000000000
(.stop 95 t34174 t34139)
(.left false 562500000000000000000000000
(.stop 95 t34208 t34138)
(.stop 127 t34209 t34138))))
(.stop 127 t34173 t34167)))
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34171 t34161)
(.stop 127 t34172 t34161))
(.left false 562500000000000000000000000
(.stop 127 t34171 t34167)
(.stop 127 t34172 t34167))))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34176 t34127)
(.left false 687500000000000000000000000
(.stop 127 t34210 t34126)
(.stop 127 t34211 t34126)))
(.right true 318750000000000000000000000
(.stop 95 t34176 t34129)
(.left false 687500000000000000000000000
(.stop 127 t34210 t34128)
(.stop 127 t34211 t34128))))
(.stop 95 t34175 t34161))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34176 t34137)
(.left false 687500000000000000000000000
(.stop 127 t34210 t34136)
(.stop 127 t34211 t34136)))
(.right true 318750000000000000000000000
(.stop 95 t34176 t34139)
(.left false 687500000000000000000000000
(.stop 127 t34210 t34138)
(.stop 127 t34211 t34138))))
(.stop 95 t34175 t34167)))
(.right false 937500000000000000000000000
(.stop 127 t33993 t34161)
(.stop 127 t33993 t34167))))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 127 t33997 t34125)
(.left false 562500000000000000000000000
(.stop 95 t33979 t34124)
(.stop 95 t33980 t34124)))
(.right true 148750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t33979 t34141)
(.stop 95 t33980 t34141))
(.stop 127 t33997 t34140)))
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33986 t34125)
(.right true 79687500000000000000000000
(.stop 95 t33989 t34204)
(.stop 95 t33989 t34203)))
(.left false 687500000000000000000000000
(.stop 95 t33986 t34124)
(.stop 127 t33989 t34124)))
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33986 t34207)
(.stop 95 t33986 t34206))
(.right true 79687500000000000000000000
(.stop 95 t33989 t34207)
(.stop 95 t33989 t34206)))
(.stop 191 t34205 t34140))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34005 t34148)
(.stop 127 t33996 t34148))
(.left false 562500000000000000000000000
(.stop 127 t34005 t34155)
(.stop 127 t33996 t34155)))
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34004 t34197)
(.stop 127 t33995 t34197))
(.left false 562500000000000000000000000
(.stop 159 t34004 t34196)
(.stop 127 t33995 t34196))))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34005 t34161)
(.stop 127 t33996 t34161))
(.stop 159 t34199 t34167))
(.right true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34198 t34142)
(.stop 127 t34198 t34158))
(.right false 937500000000000000000000000
(.stop 127 t34198 t34156)
(.stop 127 t34198 t34157)))))
(.right false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 159 t34200 t34148)
(.stop 159 t34200 t34155))
(.right true 318750000000000000000000000
(.stop 159 t34170 t34197)
(.stop 159 t34170 t34196)))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34200 t34161)
(.stop 127 t34200 t34167))
(.right true 318750000000000000000000000
(.stop 159 t34170 t34202)
(.stop 159 t34170 t34201)))))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34012 t34107)
(.stop 95 t34011 t34107))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.left false 812500000000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34216 t34090)
(.stop 127 t34216 t34092))
(.left true 41171875000000000000000000
(.stop 95 t34218 t34148)
(.stop 95 t34217 t34148)))
(.stop 95 t34190 t34148))
(.left true 79687500000000000000000000
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34216 t34123)
(.right false 843750000000000000000000000
(.stop 95 t34216 t34099)
(.stop 127 t34216 t34101)))
(.right true 318750000000000000000000000
(.stop 95 t34219 t34123)
(.right false 843750000000000000000000000
(.stop 95 t34219 t34099)
(.stop 127 t34219 t34101))))
(.stop 95 t34190 t34155)))
(.right false 812500000000000000000000000
(.stop 127 t34011 t34148)
(.stop 127 t34011 t34155))))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34017 t34107)
(.stop 95 t34016 t34107))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t34221 t34148)
(.stop 95 t34220 t34148))
(.left true 41171875000000000000000000
(.stop 95 t34223 t34148)
(.stop 95 t34222 t34148)))
(.stop 95 t34192 t34148))
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.right false 843750000000000000000000000
(.stop 95 t34221 t34153)
(.stop 95 t34221 t34154))
(.stop 95 t34220 t34155))
(.left true 41171875000000000000000000
(.right false 843750000000000000000000000
(.stop 95 t34223 t34153)
(.stop 127 t34223 t34154))
(.stop 95 t34222 t34155)))
(.stop 95 t34192 t34155)))
(.right false 812500000000000000000000000
(.stop 127 t34016 t34148)
(.stop 127 t34016 t34155)))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34010 t34141)
(.left true 148750000000000000000000000
(.stop 95 t34012 t34140)
(.stop 95 t34011 t34140)))
(.left true 148750000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34017 t34141)
(.stop 95 t34017 t34140))
(.right true 148750000000000000000000000
(.stop 95 t34016 t34141)
(.stop 95 t34016 t34140))))
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34216 t34127)
(.stop 127 t34216 t34126))
(.right true 318750000000000000000000000
(.stop 95 t34219 t34127)
(.stop 127 t34219 t34126)))
(.right true 318750000000000000000000000
(.stop 95 t34191 t34129)
(.left false 812500000000000000000000000
(.stop 127 t34216 t34128)
(.stop 127 t34219 t34128))))
(.stop 95 t34190 t34161))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34191 t34137)
(.left false 812500000000000000000000000
(.stop 127 t34216 t34136)
(.stop 127 t34219 t34136)))
(.right true 318750000000000000000000000
(.stop 95 t34191 t34139)
(.left false 812500000000000000000000000
(.stop 127 t34216 t34138)
(.stop 127 t34219 t34138))))
(.stop 95 t34190 t34167)))
(.right false 937500000000000000000000000
(.stop 127 t34011 t34161)
(.stop 127 t34011 t34167)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34194 t34127)
(.stop 127 t34194 t34126))
(.right true 318750000000000000000000000
(.stop 95 t34194 t34129)
(.stop 127 t34194 t34128)))
(.right false 906250000000000000000000000
(.left true 41171875000000000000000000
(.stop 127 t34223 t34159)
(.stop 95 t34222 t34159))
(.left true 41171875000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34223 t34129)
(.stop 95 t34223 t34128))
(.stop 95 t34222 t34160))))
(.stop 95 t34192 t34161))
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34194 t34137)
(.left true 41171875000000000000000000
(.stop 95 t34221 t34136)
(.stop 95 t34220 t34136)))
(.right true 318750000000000000000000000
(.stop 95 t34194 t34139)
(.stop 127 t34194 t34138)))
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34195 t34137)
(.left true 41171875000000000000000000
(.stop 95 t34223 t34136)
(.stop 95 t34222 t34136)))
(.right true 318750000000000000000000000
(.stop 95 t34195 t34139)
(.left true 41171875000000000000000000
(.stop 95 t34223 t34138)
(.stop 95 t34222 t34138)))))
(.stop 95 t34192 t34167)))
(.right false 937500000000000000000000000
(.stop 127 t34016 t34161)
(.stop 127 t34016 t34167))))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34008 t34204)
(.stop 95 t34008 t34203))
(.right true 79687500000000000000000000
(.stop 95 t34009 t34204)
(.stop 95 t34009 t34203)))
(.stop 191 t34214 t34124))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34008 t34207)
(.stop 95 t34008 t34206))
(.right true 79687500000000000000000000
(.stop 95 t34009 t34207)
(.stop 95 t34009 t34206)))
(.stop 159 t34214 t34140)))
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34013 t34204)
(.stop 95 t34013 t34203))
(.right true 79687500000000000000000000
(.stop 95 t34014 t34204)
(.stop 95 t34014 t34203)))
(.stop 127 t34215 t34124))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34013 t34207)
(.stop 95 t34013 t34206))
(.right true 79687500000000000000000000
(.stop 95 t34014 t34207)
(.stop 95 t34014 t34206)))
(.stop 127 t34215 t34140))))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34179 t34197)
(.stop 159 t34179 t34196))
(.right true 318750000000000000000000000
(.stop 127 t34177 t34197)
(.stop 127 t34177 t34196)))
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34212 t34197)
(.stop 127 t34212 t34196))
(.right true 318750000000000000000000000
(.stop 127 t34180 t34197)
(.stop 127 t34180 t34196))))
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 319 t34179 t34213)
(.right true 318750000000000000000000000
(.stop 127 t34177 t34202)
(.stop 127 t34177 t34201)))
(.left true 318750000000000000000000000
(.stop 159 t34212 t34213)
(.right true 318750000000000000000000000
(.stop 127 t34180 t34202)
(.stop 127 t34180 t34201)))))))))))

theorem tree11_ok : Route.test 92 359 65371510652851 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.right false 500000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33942 t34224)
(.stop 63 t33944 t34224))
(.right true 412812500000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33942 t34225)
(.stop 63 t33944 t34225))
(.stop 47 t34226 t34227)))
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33956 t34228)
(.stop 47 t33956 t34229))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33960 t34228)
(.stop 95 t33959 t34228))
(.stop 63 t34230 t34229)))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33958 t34225)
(.stop 95 t33957 t34225))
(.stop 47 t33956 t34227))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33960 t34225)
(.right false 187500000000000000000000000
(.stop 95 t33959 t34231)
(.left false 437500000000000000000000000
(.stop 95 t33962 t34232)
(.stop 95 t33964 t34232))))
(.stop 63 t34230 t34227)))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34226 t34233)
(.stop 47 t34234 t34233))
(.stop 31 t34235 t34236)))
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33942 t34237)
(.right false 312500000000000000000000000
(.stop 63 t33944 t34238)
(.stop 95 t33944 t34239)))
(.stop 63 t34226 t34240))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33942 t34241)
(.stop 63 t33942 t34242))
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t33952 t34243)
(.stop 95 t33953 t34243))
(.left false 187500000000000000000000000
(.stop 95 t33952 t34244)
(.left true 255000000000000000000000000
(.stop 95 t34032 t34244)
(.stop 95 t34031 t34244))))
(.stop 63 t33944 t34242))))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t33958 t34238)
(.stop 95 t33958 t34239))
(.right false 312500000000000000000000000
(.stop 95 t33957 t34238)
(.left false 312500000000000000000000000
(.stop 95 t33965 t34239)
(.stop 95 t33966 t34239))))
(.stop 63 t33956 t34240))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33960 t34238)
(.stop 95 t33960 t34239))
(.right false 312500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t33962 t34238)
(.stop 95 t33964 t34238))
(.left false 437500000000000000000000000
(.stop 95 t33962 t34239)
(.stop 127 t33964 t34239))))
(.stop 95 t34230 t34240)))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33958 t34243)
(.left true 148750000000000000000000000
(.stop 63 t33968 t34244)
(.stop 95 t33967 t34244)))
(.left false 312500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33965 t34243)
(.stop 95 t33965 t34244))
(.right false 437500000000000000000000000
(.stop 95 t33966 t34243)
(.stop 159 t33966 t34244))))
(.stop 95 t33956 t34242))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33974 t34241)
(.right false 437500000000000000000000000
(.stop 95 t33973 t34243)
(.stop 95 t33973 t34244)))
(.right false 437500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t33962 t34243)
(.stop 191 t33964 t34243))
(.left false 437500000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t33962 t34245)
(.stop 95 t33962 t34246))
(.left true 318750000000000000000000000
(.stop 127 t33976 t34244)
(.stop 159 t33975 t34244)))))
(.left true 255000000000000000000000000
(.stop 63 t33960 t34242)
(.stop 95 t33959 t34242))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34226 t34247)
(.right false 375000000000000000000000000
(.stop 47 t34234 t34248)
(.stop 47 t34234 t34249)))
(.stop 31 t34235 t34250))))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33981 t34228)
(.left false 562500000000000000000000000
(.stop 95 t33979 t34228)
(.stop 127 t33980 t34228)))
(.stop 63 t34251 t34229))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33990 t34228)
(.right false 62500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33986 t34252)
(.stop 95 t33989 t34252))
(.left false 687500000000000000000000000
(.stop 95 t33986 t34253)
(.stop 95 t33989 t34253))))
(.stop 95 t34254 t34229)))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 127 t33981 t34225)
(.right false 187500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t33979 t34231)
(.stop 95 t33980 t34231))
(.left false 562500000000000000000000000
(.stop 95 t33979 t34232)
(.stop 127 t33980 t34232))))
(.stop 95 t34251 t34227))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33994 t34225)
(.stop 95 t33993 t34225))
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t33986 t34231)
(.right false 156250000000000000000000000
(.stop 95 t33989 t34255)
(.stop 95 t33989 t34256)))
(.left false 687500000000000000000000000
(.right false 218750000000000000000000000
(.stop 95 t33986 t34257)
(.stop 127 t33986 t34258))
(.right false 218750000000000000000000000
(.stop 127 t33989 t34257)
(.stop 127 t33989 t34258)))))
(.left true 255000000000000000000000000
(.stop 63 t33990 t34227)
(.stop 63 t34205 t34227)))))
(.right true 995312500000000000000000000
(.stop 47 t34259 t34233)
(.stop 31 t34259 t34236)))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34010 t34228)
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34008 t34252)
(.stop 95 t34008 t34253))
(.right false 62500000000000000000000000
(.stop 95 t34009 t34252)
(.stop 127 t34009 t34253))))
(.left true 255000000000000000000000000
(.stop 63 t34010 t34229)
(.stop 63 t34214 t34229)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34012 t34225)
(.stop 95 t34011 t34225))
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t34008 t34255)
(.stop 127 t34008 t34256))
(.right false 156250000000000000000000000
(.stop 95 t34009 t34255)
(.stop 127 t34009 t34256)))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.stop 127 t34008 t34257)
(.stop 159 t34008 t34258))
(.right false 218750000000000000000000000
(.stop 127 t34009 t34257)
(.stop 159 t34009 t34258)))))
(.left true 255000000000000000000000000
(.stop 63 t34010 t34227)
(.stop 95 t34214 t34227))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t34015 t34228)
(.stop 63 t34015 t34229))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34013 t34252)
(.stop 127 t34013 t34253))
(.right false 62500000000000000000000000
(.stop 95 t34014 t34252)
(.stop 95 t34014 t34253)))
(.stop 63 t34215 t34229)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34017 t34225)
(.stop 95 t34016 t34225))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t34013 t34255)
(.stop 127 t34013 t34256))
(.stop 127 t34014 t34231))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.stop 127 t34013 t34257)
(.stop 127 t34013 t34258))
(.right false 218750000000000000000000000
(.stop 95 t34014 t34257)
(.stop 127 t34014 t34258)))))
(.left true 255000000000000000000000000
(.stop 63 t34015 t34227)
(.stop 95 t34215 t34227)))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34260 t34233)
(.stop 47 t34261 t34233))
(.stop 31 t34262 t34236))))
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33985 t34237)
(.right false 312500000000000000000000000
(.stop 95 t33984 t34238)
(.stop 95 t33984 t34239)))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t33979 t34238)
(.right false 281250000000000000000000000
(.stop 127 t33980 t34263)
(.stop 127 t33980 t34264)))
(.left false 562500000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t33979 t34265)
(.stop 127 t33979 t34266))
(.left true 318750000000000000000000000
(.stop 95 t33996 t34239)
(.stop 159 t33995 t34239)))))
(.right false 312500000000000000000000000
(.stop 63 t34251 t34267)
(.stop 95 t34251 t34268)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33994 t34237)
(.right false 312500000000000000000000000
(.stop 95 t33993 t34238)
(.stop 95 t33993 t34239)))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.right false 281250000000000000000000000
(.stop 127 t33986 t34263)
(.stop 159 t33986 t34264))
(.right false 281250000000000000000000000
(.stop 159 t33989 t34263)
(.left true 318750000000000000000000000
(.stop 95 t34001 t34264)
(.stop 127 t34000 t34264))))
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33999 t34239)
(.stop 255 t33998 t34239))
(.left true 318750000000000000000000000
(.stop 127 t34001 t34239)
(.right false 343750000000000000000000000
(.stop 127 t34000 t34265)
(.stop 127 t34000 t34266))))))
(.left true 255000000000000000000000000
(.stop 63 t33990 t34240)
(.stop 95 t34205 t34240))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33985 t34241)
(.right false 437500000000000000000000000
(.stop 95 t33984 t34243)
(.stop 127 t33984 t34244)))
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34005 t34243)
(.stop 159 t34004 t34243))
(.left true 318750000000000000000000000
(.stop 127 t33996 t34243)
(.stop 159 t33995 t34243)))
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34005 t34244)
(.stop 159 t34004 t34244))
(.left true 318750000000000000000000000
(.stop 127 t33996 t34244)
(.stop 159 t33995 t34244)))))
(.left true 255000000000000000000000000
(.stop 95 t33981 t34242)
(.stop 95 t33997 t34242)))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33994 t34241)
(.right false 437500000000000000000000000
(.stop 95 t33993 t34243)
(.stop 95 t33993 t34244)))
(.stop 95 t33990 t34242))
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33999 t34243)
(.stop 191 t33998 t34243))
(.left true 318750000000000000000000000
(.stop 127 t34001 t34243)
(.stop 159 t34000 t34243)))
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33999 t34244)
(.stop 159 t33998 t34244))
(.left true 318750000000000000000000000
(.stop 127 t34001 t34244)
(.stop 127 t34000 t34244))))
(.stop 127 t34205 t34242)))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34259 t34248)
(.stop 47 t34259 t34249))
(.stop 31 t34259 t34250)))
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34012 t34237)
(.right false 312500000000000000000000000
(.stop 95 t34011 t34238)
(.stop 95 t34011 t34239)))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34019 t34263)
(.stop 127 t34018 t34263))
(.left true 318750000000000000000000000
(.stop 95 t34019 t34264)
(.stop 127 t34018 t34264)))
(.left true 318750000000000000000000000
(.stop 95 t34021 t34238)
(.right false 281250000000000000000000000
(.stop 127 t34020 t34263)
(.stop 127 t34020 t34264))))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34019 t34239)
(.stop 191 t34018 t34239))
(.left true 318750000000000000000000000
(.stop 127 t34021 t34239)
(.stop 159 t34020 t34239)))))
(.left true 255000000000000000000000000
(.stop 63 t34010 t34240)
(.right false 312500000000000000000000000
(.stop 63 t34214 t34267)
(.stop 95 t34214 t34268))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34017 t34237)
(.right false 312500000000000000000000000
(.stop 95 t34016 t34238)
(.stop 95 t34016 t34239)))
(.stop 95 t34015 t34240))
(.right true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34023 t34238)
(.stop 127 t34022 t34238))
(.left true 318750000000000000000000000
(.stop 95 t34182 t34238)
(.stop 127 t34269 t34238)))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34023 t34239)
(.stop 127 t34022 t34239))
(.stop 191 t34014 t34239)))
(.right false 312500000000000000000000000
(.stop 95 t34215 t34267)
(.stop 95 t34215 t34268)))))
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34012 t34241)
(.right false 437500000000000000000000000
(.stop 95 t34011 t34243)
(.stop 95 t34011 t34244)))
(.stop 95 t34010 t34242))
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34019 t34243)
(.stop 159 t34018 t34243))
(.left true 318750000000000000000000000
(.stop 127 t34021 t34243)
(.stop 127 t34020 t34243)))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34019 t34244)
(.stop 127 t34018 t34244))
(.stop 159 t34009 t34244)))
(.right true 503828125000000000000000000
(.stop 95 t34214 t34270)
(.stop 47 t34214 t34271))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34017 t34241)
(.right false 437500000000000000000000000
(.stop 95 t34016 t34243)
(.stop 95 t34016 t34244)))
(.stop 95 t34015 t34242))
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34023 t34243)
(.stop 127 t34022 t34243))
(.stop 127 t34014 t34243))
(.left false 937500000000000000000000000
(.stop 127 t34013 t34244)
(.stop 127 t34014 t34244)))
(.right true 503828125000000000000000000
(.stop 95 t34215 t34270)
(.stop 47 t34215 t34271))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34262 t34248)
(.stop 63 t34262 t34249))
(.stop 31 t34262 t34250))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t34235 t34272)
(.right true 2160312500000000000000000000
(.stop 23 t34235 t34273)
(.stop 15 t34235 t34274)))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.stop 31 t34259 t34272)
(.stop 31 t34262 t34272))
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t34259 t34273)
(.stop 15 t34259 t34274))
(.right true 2160312500000000000000000000
(.stop 23 t34262 t34273)
(.stop 23 t34262 t34274)))))
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t34235 t34275)
(.right true 3907812500000000000000000000
(.stop 15 t34235 t34276)
(.stop 15 t34235 t34277)))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t34278 t34279)
(.stop 15 t34278 t34280))
(.right true 3907812500000000000000000000
(.stop 23 t34278 t34276)
(.stop 15 t34278 t34277))))))
(.right false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33942 t34281)
(.left false 62500000000000000000000000
(.stop 95 t34025 t34282)
(.stop 95 t34027 t34282)))
(.stop 63 t33942 t34283))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33952 t34281)
(.left true 255000000000000000000000000
(.stop 95 t34030 t34282)
(.stop 127 t34029 t34282)))
(.right false 562500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34032 t34281)
(.stop 127 t34031 t34281))
(.left true 255000000000000000000000000
(.stop 127 t34032 t34282)
(.left false 218750000000000000000000000
(.stop 127 t34033 t34282)
(.right false 593750000000000000000000000
(.stop 95 t34034 t34284)
(.stop 127 t34034 t34285))))))
(.stop 95 t33944 t34283)))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 687500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t34025 t34286)
(.right false 656250000000000000000000000
(.stop 95 t34027 t34287)
(.right true 358203125000000000000000000
(.stop 95 t34027 t34288)
(.stop 95 t34027 t34289))))
(.left false 62500000000000000000000000
(.right false 718750000000000000000000000
(.stop 95 t34025 t34290)
(.stop 95 t34025 t34291))
(.right false 718750000000000000000000000
(.right true 358203125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34039 t34292)
(.stop 95 t34038 t34292))
(.stop 95 t34027 t34293))
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34039 t34294)
(.stop 95 t34039 t34295))
(.right true 358203125000000000000000000
(.stop 127 t34038 t34294)
(.stop 95 t34038 t34295))))))
(.stop 63 t33942 t34296))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34050 t34286)
(.stop 95 t34049 t34286))
(.right false 656250000000000000000000000
(.stop 159 t34029 t34287)
(.left false 156250000000000000000000000
(.stop 95 t34045 t34297)
(.stop 127 t34046 t34297))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34050 t34298)
(.right false 718750000000000000000000000
(.stop 95 t34049 t34290)
(.stop 127 t34049 t34291)))
(.right false 718750000000000000000000000
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34045 t34292)
(.stop 95 t34045 t34293))
(.right true 358203125000000000000000000
(.stop 127 t34046 t34292)
(.stop 95 t34046 t34293)))
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34045 t34294)
(.stop 95 t34045 t34295))
(.right true 358203125000000000000000000
(.stop 127 t34046 t34294)
(.stop 95 t34046 t34295))))))
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34059 t34286)
(.stop 127 t34058 t34286))
(.left false 218750000000000000000000000
(.right false 656250000000000000000000000
(.stop 127 t34033 t34287)
(.right true 358203125000000000000000000
(.stop 95 t34033 t34288)
(.stop 95 t34033 t34289)))
(.right false 656250000000000000000000000
(.stop 127 t34034 t34287)
(.right true 358203125000000000000000000
(.stop 127 t34034 t34288)
(.stop 95 t34034 t34289)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 127 t34059 t34298)
(.right false 718750000000000000000000000
(.stop 127 t34058 t34290)
(.right true 358203125000000000000000000
(.stop 95 t34058 t34294)
(.stop 95 t34058 t34295))))
(.left false 218750000000000000000000000
(.right false 718750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34033 t34292)
(.stop 95 t34033 t34293))
(.right true 358203125000000000000000000
(.stop 127 t34033 t34294)
(.stop 95 t34033 t34295)))
(.right false 718750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34034 t34292)
(.stop 95 t34034 t34293))
(.right true 358203125000000000000000000
(.stop 159 t34034 t34294)
(.stop 95 t34034 t34295)))))))
(.stop 95 t33944 t34296))))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33968 t34281)
(.left false 312500000000000000000000000
(.stop 95 t34069 t34281)
(.stop 95 t34070 t34281)))
(.left true 148750000000000000000000000
(.stop 95 t33968 t34282)
(.left false 312500000000000000000000000
(.stop 95 t34069 t34282)
(.stop 95 t34070 t34282))))
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t34063 t34281)
(.stop 127 t34064 t34281))
(.left false 281250000000000000000000000
(.right false 593750000000000000000000000
(.stop 127 t34063 t34284)
(.stop 127 t34063 t34285))
(.right true 358203125000000000000000000
(.stop 127 t34064 t34299)
(.stop 95 t34064 t34300))))
(.right false 562500000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t33966 t34301)
(.stop 95 t33966 t34302))
(.left false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34067 t34299)
(.stop 95 t34067 t34300))
(.right true 358203125000000000000000000
(.stop 127 t34068 t34299)
(.stop 95 t34068 t34300))))))
(.right true 503828125000000000000000000
(.stop 63 t33956 t34303)
(.stop 47 t33956 t34304)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33974 t34281)
(.stop 95 t33974 t34282))
(.right false 562500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34085 t34281)
(.stop 95 t34086 t34281))
(.left false 437500000000000000000000000
(.stop 95 t34085 t34282)
(.stop 95 t34086 t34282))))
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34084 t34281)
(.stop 191 t34083 t34281))
(.left true 318750000000000000000000000
(.stop 159 t34084 t34282)
(.right true 358203125000000000000000000
(.stop 159 t34083 t34299)
(.stop 95 t34083 t34300))))
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33976 t34281)
(.stop 159 t33975 t34281))
(.left true 318750000000000000000000000
(.stop 127 t33976 t34282)
(.stop 159 t33975 t34282)))))
(.left true 255000000000000000000000000
(.stop 95 t33960 t34283)
(.stop 95 t33959 t34283))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34079 t34286)
(.stop 95 t34080 t34286))
(.left false 312500000000000000000000000
(.stop 127 t34079 t34298)
(.stop 127 t34080 t34298)))
(.right false 687500000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t34069 t34286)
(.stop 127 t34070 t34286))
(.left false 312500000000000000000000000
(.right false 718750000000000000000000000
(.stop 127 t34069 t34290)
(.stop 127 t34069 t34291))
(.stop 159 t34070 t34298))))
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.left false 281250000000000000000000000
(.right false 656250000000000000000000000
(.stop 191 t34063 t34287)
(.right true 358203125000000000000000000
(.stop 127 t34063 t34288)
(.stop 95 t34063 t34289)))
(.right false 656250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34064 t34305)
(.stop 95 t34064 t34306))
(.right true 358203125000000000000000000
(.stop 127 t34064 t34288)
(.stop 95 t34064 t34289))))
(.left false 281250000000000000000000000
(.right false 718750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34063 t34292)
(.stop 95 t34063 t34293))
(.right true 358203125000000000000000000
(.stop 159 t34063 t34294)
(.stop 95 t34063 t34295)))
(.right false 718750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34064 t34292)
(.stop 95 t34064 t34293))
(.right true 358203125000000000000000000
(.stop 127 t34064 t34294)
(.stop 95 t34064 t34295)))))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.right false 656250000000000000000000000
(.stop 159 t34075 t34287)
(.stop 159 t34075 t34297))
(.left false 343750000000000000000000000
(.right false 656250000000000000000000000
(.stop 127 t34076 t34287)
(.stop 127 t34076 t34297))
(.stop 159 t34078 t34286)))
(.left true 318750000000000000000000000
(.right false 718750000000000000000000000
(.stop 191 t34075 t34290)
(.stop 191 t34075 t34291))
(.left false 343750000000000000000000000
(.right false 718750000000000000000000000
(.stop 159 t34076 t34290)
(.stop 159 t34076 t34291))
(.stop 159 t34078 t34298))))))
(.left true 255000000000000000000000000
(.stop 95 t33958 t34296)
(.stop 95 t33957 t34296)))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34088 t34286)
(.stop 95 t34087 t34286))
(.left true 79687500000000000000000000
(.stop 95 t34088 t34298)
(.stop 127 t34087 t34298)))
(.right false 687500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34085 t34286)
(.stop 95 t34086 t34286))
(.left false 437500000000000000000000000
(.stop 127 t34085 t34298)
(.stop 127 t34086 t34298))))
(.right true 503828125000000000000000000
(.stop 95 t33960 t34309)
(.stop 47 t33960 t34310)))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34084 t34286)
(.right true 358203125000000000000000000
(.stop 159 t34083 t34307)
(.stop 95 t34083 t34308)))
(.left true 318750000000000000000000000
(.stop 159 t34084 t34298)
(.stop 255 t34083 t34298)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33976 t34286)
(.stop 159 t33975 t34286))
(.left true 318750000000000000000000000
(.stop 127 t33976 t34298)
(.stop 159 t33975 t34298))))
(.stop 127 t33959 t34296))))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34226 t34311)
(.stop 47 t34234 t34311))
(.stop 31 t34235 t34312))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34226 t34313)
(.stop 47 t34234 t34313))
(.stop 31 t34235 t34314))))
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33985 t34281)
(.stop 95 t33985 t34282))
(.right false 562500000000000000000000000
(.stop 127 t33984 t34281)
(.stop 127 t33984 t34282)))
(.stop 95 t33981 t34283))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33994 t34281)
(.stop 95 t33994 t34282))
(.right false 562500000000000000000000000
(.stop 127 t33993 t34281)
(.stop 127 t33993 t34282)))
(.stop 95 t33990 t34283)))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34005 t34281)
(.stop 159 t34004 t34281))
(.left true 318750000000000000000000000
(.stop 127 t33996 t34281)
(.stop 159 t33995 t34281)))
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34005 t34282)
(.stop 159 t34004 t34282))
(.stop 191 t33980 t34282)))
(.stop 95 t33997 t34283))
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t33999 t34281)
(.stop 127 t34001 t34281))
(.left false 687500000000000000000000000
(.stop 127 t33998 t34281)
(.stop 127 t34000 t34281)))
(.left true 318750000000000000000000000
(.stop 159 t34200 t34282)
(.stop 191 t34170 t34282)))
(.right true 503828125000000000000000000
(.stop 95 t34205 t34303)
(.stop 47 t34205 t34304)))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34174 t34286)
(.stop 95 t34173 t34286))
(.left true 79687500000000000000000000
(.stop 95 t34174 t34298)
(.stop 95 t34173 t34298)))
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34171 t34286)
(.stop 95 t34172 t34286))
(.left false 562500000000000000000000000
(.stop 127 t34171 t34298)
(.stop 127 t34172 t34298))))
(.right true 503828125000000000000000000
(.stop 95 t33981 t34309)
(.stop 47 t33981 t34310)))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34176 t34286)
(.stop 95 t34175 t34286))
(.left true 79687500000000000000000000
(.stop 127 t34176 t34298)
(.stop 95 t34175 t34298)))
(.right false 687500000000000000000000000
(.stop 127 t33993 t34286)
(.stop 127 t33993 t34298)))
(.left true 148750000000000000000000000
(.stop 95 t33994 t34296)
(.stop 95 t33993 t34296))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t33979 t34286)
(.left true 318750000000000000000000000
(.stop 127 t33996 t34286)
(.stop 127 t33995 t34286)))
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34005 t34298)
(.stop 127 t33996 t34298))
(.left false 562500000000000000000000000
(.stop 127 t34004 t34298)
(.stop 127 t33995 t34298))))
(.stop 127 t33997 t34296))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t34200 t34286)
(.stop 159 t34200 t34298))
(.right false 687500000000000000000000000
(.stop 159 t34170 t34286)
(.stop 159 t34170 t34298)))
(.right true 503828125000000000000000000
(.stop 95 t34205 t34309)
(.stop 63 t34205 t34310))))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t34259 t34311)
(.stop 23 t34259 t34312))
(.right true 995312500000000000000000000
(.stop 47 t34259 t34313)
(.stop 31 t34259 t34314))))
(.right true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t34012 t34281)
(.stop 95 t34012 t34282))
(.right false 562500000000000000000000000
(.stop 95 t34011 t34281)
(.stop 127 t34011 t34282)))
(.left true 148750000000000000000000000
(.stop 63 t34012 t34283)
(.stop 95 t34011 t34283)))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t34017 t34281)
(.left true 79687500000000000000000000
(.stop 95 t34193 t34282)
(.stop 95 t34192 t34282)))
(.right false 562500000000000000000000000
(.stop 95 t34016 t34281)
(.stop 127 t34016 t34282)))
(.left true 148750000000000000000000000
(.stop 63 t34017 t34283)
(.stop 95 t34016 t34283))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t34179 t34281)
(.stop 159 t34179 t34282))
(.right false 562500000000000000000000000
(.stop 191 t34177 t34281)
(.stop 159 t34177 t34282)))
(.right true 503828125000000000000000000
(.stop 95 t34214 t34303)
(.stop 47 t34214 t34304)))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t34212 t34281)
(.stop 127 t34212 t34282))
(.right false 562500000000000000000000000
(.stop 159 t34180 t34281)
(.stop 127 t34180 t34282)))
(.right true 503828125000000000000000000
(.stop 95 t34215 t34303)
(.stop 63 t34215 t34304)))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34191 t34286)
(.stop 95 t34190 t34286))
(.left true 79687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34216 t34298)
(.stop 95 t34219 t34298))
(.stop 95 t34190 t34298)))
(.right false 687500000000000000000000000
(.stop 127 t34011 t34286)
(.stop 127 t34011 t34298)))
(.left true 148750000000000000000000000
(.stop 95 t34012 t34296)
(.stop 95 t34011 t34296)))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34193 t34286)
(.stop 95 t34192 t34286))
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34194 t34298)
(.stop 95 t34195 t34298))
(.stop 95 t34192 t34298)))
(.right false 687500000000000000000000000
(.stop 127 t34016 t34286)
(.stop 127 t34016 t34298)))
(.left true 148750000000000000000000000
(.stop 95 t34017 t34296)
(.stop 95 t34016 t34296))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t34179 t34286)
(.stop 127 t34179 t34298))
(.right false 687500000000000000000000000
(.stop 127 t34177 t34286)
(.stop 127 t34177 t34298)))
(.right true 503828125000000000000000000
(.stop 95 t34214 t34309)
(.stop 63 t34214 t34310)))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t34212 t34286)
(.stop 127 t34212 t34298))
(.stop 191 t34180 t34315))
(.right true 503828125000000000000000000
(.stop 95 t34215 t34309)
(.stop 63 t34215 t34310))))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34260 t34311)
(.stop 47 t34261 t34311))
(.stop 31 t34262 t34312))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34260 t34313)
(.stop 47 t34261 t34313))
(.stop 31 t34262 t34314))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t34235 t34316)
(.stop 23 t34235 t34317))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t34259 t34316)
(.stop 23 t34262 t34316))
(.left false 750000000000000000000000000
(.stop 23 t34259 t34317)
(.stop 23 t34262 t34317))))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t34235 t34318)
(.stop 23 t34235 t34319))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 15 t34278 t34320)
(.stop 15 t34278 t34321))
(.right false 625000000000000000000000000
(.stop 15 t34278 t34322)
(.stop 15 t34278 t34323))))))
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34025 t34324)
(.stop 95 t34025 t34325))
(.right true 358203125000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34089 t34326)
(.stop 95 t34091 t34326))
(.stop 95 t34025 t34327)))
(.right false 781250000000000000000000000
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34039 t34324)
(.stop 95 t34039 t34325))
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34042 t34324)
(.stop 95 t34043 t34324))
(.stop 95 t34038 t34325)))
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34097 t34326)
(.stop 95 t34098 t34326))
(.stop 95 t34039 t34327))
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34042 t34326)
(.stop 127 t34043 t34326))
(.stop 95 t34038 t34327)))))
(.left false 62500000000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34089 t34328)
(.stop 95 t34091 t34328))
(.stop 95 t34025 t34329))
(.right true 358203125000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34089 t34330)
(.stop 127 t34091 t34330))
(.stop 95 t34025 t34331)))
(.right false 843750000000000000000000000
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34097 t34328)
(.stop 127 t34098 t34328))
(.stop 95 t34039 t34329))
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 127 t34042 t34328)
(.right false 828125000000000000000000000
(.stop 127 t34043 t34332)
(.stop 127 t34043 t34333)))
(.stop 95 t34038 t34329)))
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34097 t34330)
(.stop 127 t34098 t34330))
(.stop 95 t34039 t34331))
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.right false 859375000000000000000000000
(.stop 127 t34042 t34334)
(.stop 127 t34042 t34335))
(.right false 859375000000000000000000000
(.stop 127 t34043 t34334)
(.stop 159 t34043 t34335)))
(.stop 95 t34038 t34331))))))
(.stop 95 t33942 t34336))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34050 t34339)
(.stop 127 t34050 t34340))
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34049 t34324)
(.stop 95 t34049 t34325))
(.right true 358203125000000000000000000
(.stop 127 t34049 t34326)
(.stop 95 t34049 t34327))))
(.right false 781250000000000000000000000
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34045 t34324)
(.stop 95 t34045 t34325))
(.right true 358203125000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t34110 t34324)
(.stop 127 t34111 t34324))
(.stop 95 t34046 t34325)))
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left false 140625000000000000000000000
(.stop 127 t34108 t34326)
(.stop 127 t34109 t34326))
(.stop 95 t34045 t34327))
(.right true 358203125000000000000000000
(.left false 171875000000000000000000000
(.stop 159 t34110 t34326)
(.right false 796875000000000000000000000
(.stop 127 t34111 t34337)
(.stop 127 t34111 t34338)))
(.stop 95 t34046 t34327)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34050 t34328)
(.stop 95 t34050 t34329))
(.right true 358203125000000000000000000
(.stop 95 t34050 t34330)
(.stop 95 t34050 t34331)))
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t34114 t34328)
(.stop 95 t34115 t34328))
(.stop 95 t34049 t34329))
(.right true 358203125000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t34114 t34330)
(.stop 95 t34115 t34330))
(.stop 95 t34049 t34331))))
(.right false 843750000000000000000000000
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.right false 828125000000000000000000000
(.left false 140625000000000000000000000
(.stop 127 t34108 t34332)
(.stop 127 t34109 t34332))
(.left false 140625000000000000000000000
(.stop 127 t34108 t34333)
(.stop 127 t34109 t34333)))
(.stop 95 t34045 t34329))
(.right true 358203125000000000000000000
(.left false 171875000000000000000000000
(.right false 828125000000000000000000000
(.stop 127 t34110 t34332)
(.stop 127 t34110 t34333))
(.right false 828125000000000000000000000
(.stop 127 t34111 t34332)
(.stop 127 t34111 t34333)))
(.stop 95 t34046 t34329)))
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.right false 859375000000000000000000000
(.left false 140625000000000000000000000
(.stop 127 t34108 t34334)
(.stop 127 t34109 t34334))
(.left false 140625000000000000000000000
(.stop 127 t34108 t34335)
(.stop 127 t34109 t34335)))
(.stop 95 t34045 t34331))
(.right true 358203125000000000000000000
(.right false 859375000000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t34110 t34334)
(.stop 127 t34111 t34334))
(.left false 171875000000000000000000000
(.stop 127 t34110 t34335)
(.stop 127 t34111 t34335)))
(.stop 95 t34046 t34331))))))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34059 t34339)
(.stop 127 t34059 t34340))
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34058 t34324)
(.stop 95 t34058 t34325))
(.right true 358203125000000000000000000
(.stop 127 t34058 t34326)
(.stop 95 t34058 t34327))))
(.left false 218750000000000000000000000
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.left false 203125000000000000000000000
(.stop 127 t34116 t34324)
(.stop 127 t34117 t34324))
(.stop 95 t34033 t34325))
(.right true 358203125000000000000000000
(.left false 203125000000000000000000000
(.stop 159 t34116 t34326)
(.stop 127 t34117 t34326))
(.stop 95 t34033 t34327)))
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34119 t34324)
(.stop 127 t34118 t34324))
(.stop 95 t34034 t34325))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34119 t34326)
(.stop 127 t34118 t34326))
(.stop 95 t34034 t34327)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34059 t34328)
(.stop 95 t34059 t34329))
(.right true 358203125000000000000000000
(.stop 95 t34059 t34330)
(.stop 95 t34059 t34331)))
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34058 t34328)
(.stop 95 t34058 t34329))
(.right true 358203125000000000000000000
(.stop 127 t34058 t34330)
(.stop 95 t34058 t34331))))
(.right false 843750000000000000000000000
(.left false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left false 203125000000000000000000000
(.stop 159 t34116 t34328)
(.stop 159 t34117 t34328))
(.stop 95 t34033 t34329))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34119 t34328)
(.stop 127 t34118 t34328))
(.stop 95 t34034 t34329)))
(.left false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34122 t34330)
(.stop 159 t34121 t34330))
(.stop 95 t34033 t34331))
(.right true 358203125000000000000000000
(.stop 159 t34034 t34330)
(.stop 95 t34034 t34331)))))))
(.right false 812500000000000000000000000
(.stop 63 t33944 t34341)
(.stop 95 t33944 t34342))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34089 t34343)
(.stop 127 t34091 t34343))
(.stop 95 t34025 t34344))
(.right true 358203125000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34089 t34345)
(.right false 921875000000000000000000000
(.stop 95 t34091 t34346)
(.stop 95 t34091 t34347)))
(.stop 95 t34025 t34348)))
(.right false 906250000000000000000000000
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34097 t34343)
(.left true 148750000000000000000000000
(.stop 95 t34135 t34343)
(.stop 95 t34134 t34343)))
(.stop 95 t34039 t34344))
(.left false 93750000000000000000000000
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.stop 127 t34042 t34349)
(.stop 127 t34042 t34350))
(.stop 95 t34042 t34344))
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.stop 127 t34043 t34349)
(.stop 127 t34043 t34350))
(.stop 95 t34043 t34344))))
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34097 t34345)
(.left true 148750000000000000000000000
(.stop 95 t34135 t34345)
(.stop 95 t34134 t34345)))
(.stop 95 t34039 t34348))
(.left false 93750000000000000000000000
(.right true 358203125000000000000000000
(.right false 921875000000000000000000000
(.stop 127 t34042 t34346)
(.stop 95 t34042 t34347))
(.stop 95 t34042 t34348))
(.right true 358203125000000000000000000
(.right false 921875000000000000000000000
(.stop 127 t34043 t34346)
(.stop 127 t34043 t34347))
(.stop 95 t34043 t34348))))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34089 t34351)
(.stop 127 t34091 t34351))
(.stop 95 t34025 t34352))
(.right true 358203125000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34089 t34353)
(.stop 95 t34091 t34353))
(.stop 95 t34025 t34354)))
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34097 t34351)
(.stop 127 t34098 t34351))
(.stop 95 t34039 t34352))
(.left false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34042 t34351)
(.stop 95 t34042 t34352))
(.right true 358203125000000000000000000
(.stop 127 t34043 t34351)
(.stop 95 t34043 t34352))))
(.left true 255000000000000000000000000
(.right true 358203125000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34097 t34353)
(.stop 127 t34098 t34353))
(.stop 95 t34039 t34354))
(.left false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34042 t34353)
(.stop 95 t34042 t34354))
(.right true 358203125000000000000000000
(.stop 95 t34043 t34353)
(.stop 95 t34043 t34354)))))))
(.right false 937500000000000000000000000
(.stop 63 t33942 t34355)
(.stop 63 t33942 t34356)))
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.left true 255000000000000000000000000
(.right false 906250000000000000000000000
(.left true 148750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34050 t34343)
(.stop 95 t34050 t34344))
(.right true 358203125000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t34114 t34343)
(.stop 95 t34115 t34343))
(.stop 95 t34049 t34344)))
(.left true 148750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34050 t34345)
(.stop 95 t34050 t34348))
(.right true 358203125000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t34114 t34345)
(.stop 95 t34115 t34345))
(.stop 95 t34049 t34348))))
(.right false 906250000000000000000000000
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.left false 140625000000000000000000000
(.stop 127 t34108 t34349)
(.stop 127 t34109 t34349))
(.stop 159 t34045 t34350))
(.stop 95 t34045 t34344))
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t34110 t34349)
(.stop 127 t34111 t34349))
(.stop 127 t34046 t34350))
(.stop 95 t34046 t34344)))
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.right false 921875000000000000000000000
(.stop 127 t34045 t34346)
(.stop 127 t34045 t34347))
(.stop 95 t34045 t34348))
(.right true 358203125000000000000000000
(.right false 921875000000000000000000000
(.stop 127 t34046 t34346)
(.stop 127 t34046 t34347))
(.stop 95 t34046 t34348)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34059 t34343)
(.stop 95 t34059 t34344))
(.right true 358203125000000000000000000
(.stop 127 t34059 t34345)
(.stop 95 t34059 t34348)))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34058 t34343)
(.stop 95 t34058 t34344))
(.right true 358203125000000000000000000
(.stop 127 t34058 t34345)
(.stop 95 t34058 t34348))))
(.right false 906250000000000000000000000
(.left false 218750000000000000000000000
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.stop 127 t34033 t34349)
(.stop 127 t34033 t34350))
(.stop 95 t34033 t34344))
(.right true 358203125000000000000000000
(.stop 127 t34034 t34343)
(.stop 95 t34034 t34344)))
(.left false 218750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34033 t34345)
(.stop 95 t34033 t34348))
(.right true 358203125000000000000000000
(.stop 127 t34034 t34345)
(.stop 95 t34034 t34348))))))
(.left false 187500000000000000000000000
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.left true 148750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34050 t34351)
(.stop 95 t34050 t34352))
(.right true 358203125000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t34114 t34351)
(.stop 95 t34115 t34351))
(.stop 95 t34049 t34352)))
(.left true 148750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34050 t34353)
(.stop 95 t34050 t34354))
(.right true 358203125000000000000000000
(.stop 127 t34049 t34353)
(.stop 95 t34049 t34354))))
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34045 t34351)
(.stop 95 t34045 t34352))
(.right true 358203125000000000000000000
(.stop 127 t34046 t34351)
(.stop 95 t34046 t34352)))
(.left false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34045 t34353)
(.stop 95 t34045 t34354))
(.right true 358203125000000000000000000
(.stop 127 t34046 t34353)
(.stop 95 t34046 t34354)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34059 t34351)
(.stop 95 t34059 t34352))
(.right true 358203125000000000000000000
(.stop 127 t34059 t34353)
(.stop 95 t34059 t34354)))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34058 t34351)
(.stop 95 t34058 t34352))
(.right true 358203125000000000000000000
(.stop 95 t34058 t34353)
(.stop 95 t34058 t34354))))
(.right false 968750000000000000000000000
(.left false 218750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34033 t34351)
(.stop 95 t34033 t34352))
(.stop 159 t34034 t34357))
(.left false 218750000000000000000000000
(.stop 159 t34033 t34358)
(.stop 127 t34034 t34358))))))
(.right false 937500000000000000000000000
(.stop 95 t33944 t34355)
(.stop 95 t33944 t34356)))))
(.right false 875000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34079 t34339)
(.stop 127 t34079 t34340))
(.left true 79687500000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34152 t34339)
(.stop 95 t34152 t34340))
(.stop 127 t34151 t34360)))
(.left false 312500000000000000000000000
(.right false 843750000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t34150 t34362)
(.stop 95 t34149 t34362))
(.left true 79687500000000000000000000
(.stop 127 t34150 t34359)
(.stop 95 t34149 t34359)))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.stop 95 t34152 t34362)
(.stop 127 t34152 t34359))
(.stop 127 t34151 t34361))))
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.right false 781250000000000000000000000
(.stop 191 t34069 t34339)
(.right true 358203125000000000000000000
(.stop 127 t34069 t34326)
(.stop 95 t34069 t34327)))
(.right false 781250000000000000000000000
(.stop 127 t34070 t34339)
(.stop 127 t34070 t34340)))
(.left false 312500000000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34069 t34328)
(.stop 95 t34069 t34329))
(.right true 358203125000000000000000000
(.stop 127 t34069 t34330)
(.stop 95 t34069 t34331)))
(.right false 843750000000000000000000000
(.stop 127 t34070 t34362)
(.stop 127 t34070 t34359)))))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.left false 281250000000000000000000000
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34063 t34324)
(.stop 95 t34063 t34325))
(.right true 358203125000000000000000000
(.stop 159 t34063 t34326)
(.stop 95 t34063 t34327)))
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34064 t34324)
(.stop 95 t34064 t34325))
(.right true 358203125000000000000000000
(.stop 127 t34064 t34326)
(.stop 95 t34064 t34327))))
(.left false 281250000000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34063 t34328)
(.stop 95 t34063 t34329))
(.right true 358203125000000000000000000
(.stop 127 t34063 t34330)
(.stop 95 t34063 t34331)))
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34064 t34328)
(.stop 95 t34064 t34329))
(.stop 159 t34064 t34359))))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.right false 781250000000000000000000000
(.stop 191 t34075 t34339)
(.stop 159 t34075 t34340))
(.left false 343750000000000000000000000
(.right false 781250000000000000000000000
(.stop 127 t34076 t34339)
(.stop 127 t34076 t34340))
(.stop 159 t34078 t34360)))
(.left true 318750000000000000000000000
(.right false 843750000000000000000000000
(.stop 159 t34075 t34362)
(.stop 127 t34075 t34359))
(.left false 343750000000000000000000000
(.stop 159 t34076 t34361)
(.stop 127 t34078 t34361))))))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t33958 t34341)
(.stop 95 t33958 t34342))
(.right false 812500000000000000000000000
(.stop 95 t33957 t34341)
(.stop 95 t33957 t34342))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34088 t34339)
(.left false 437500000000000000000000000
(.stop 95 t34165 t34340)
(.stop 95 t34166 t34340)))
(.left false 437500000000000000000000000
(.stop 95 t34163 t34360)
(.stop 95 t34164 t34360)))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34165 t34362)
(.stop 127 t34166 t34362))
(.left false 437500000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34165 t34330)
(.stop 95 t34165 t34331))
(.right true 358203125000000000000000000
(.stop 95 t34166 t34330)
(.stop 95 t34166 t34331))))
(.left false 437500000000000000000000000
(.stop 127 t34163 t34361)
(.stop 95 t34164 t34361))))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34085 t34360)
(.stop 127 t34086 t34360))
(.left false 437500000000000000000000000
(.stop 127 t34085 t34361)
(.stop 127 t34086 t34361))))
(.right false 812500000000000000000000000
(.stop 95 t33960 t34341)
(.stop 95 t33960 t34342)))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34084 t34360)
(.stop 159 t34083 t34360))
(.left true 318750000000000000000000000
(.stop 127 t34084 t34361)
(.stop 159 t34083 t34361)))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t33976 t34360)
(.stop 127 t33975 t34360))
(.stop 191 t33964 t34361)))
(.right true 503828125000000000000000000
(.stop 95 t33959 t34363)
(.stop 47 t33959 t34364)))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.left false 312500000000000000000000000
(.right false 906250000000000000000000000
(.left true 79687500000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34150 t34343)
(.stop 95 t34150 t34344))
(.stop 95 t34149 t34365))
(.left true 79687500000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34150 t34345)
(.stop 95 t34150 t34348))
(.stop 127 t34149 t34366)))
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34152 t34343)
(.stop 95 t34152 t34344))
(.right true 358203125000000000000000000
(.stop 95 t34152 t34345)
(.stop 95 t34152 t34348)))
(.right false 906250000000000000000000000
(.stop 95 t34151 t34365)
(.stop 95 t34151 t34366))))
(.left false 312500000000000000000000000
(.right false 906250000000000000000000000
(.stop 159 t34069 t34365)
(.stop 127 t34069 t34366))
(.right false 906250000000000000000000000
(.stop 127 t34070 t34365)
(.stop 127 t34070 t34366))))
(.left true 148750000000000000000000000
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.left true 79687500000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34150 t34351)
(.stop 95 t34150 t34352))
(.stop 95 t34149 t34357))
(.left true 79687500000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34150 t34353)
(.stop 95 t34150 t34354))
(.stop 95 t34149 t34358)))
(.right false 968750000000000000000000000
(.left true 79687500000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34152 t34351)
(.stop 95 t34152 t34352))
(.stop 95 t34151 t34357))
(.left true 79687500000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34152 t34353)
(.stop 95 t34152 t34354))
(.stop 95 t34151 t34358))))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 127 t34069 t34357)
(.stop 127 t34069 t34358))
(.right false 968750000000000000000000000
(.stop 127 t34070 t34357)
(.stop 127 t34070 t34358)))))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right false 906250000000000000000000000
(.left false 281250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34063 t34343)
(.stop 95 t34063 t34344))
(.stop 127 t34064 t34365))
(.left false 281250000000000000000000000
(.stop 159 t34063 t34366)
(.stop 127 t34064 t34366)))
(.right false 968750000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t34063 t34357)
(.stop 127 t34064 t34357))
(.stop 255 t33965 t34358)))
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34075 t34367)
(.stop 255 t34074 t34367))
(.left true 318750000000000000000000000
(.stop 127 t34075 t34368)
(.stop 159 t34074 t34368)))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33958 t34355)
(.stop 95 t33957 t34355))
(.left true 255000000000000000000000000
(.stop 95 t33958 t34356)
(.stop 95 t33957 t34356))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.left false 437500000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34165 t34343)
(.stop 95 t34165 t34344))
(.right true 358203125000000000000000000
(.stop 95 t34166 t34343)
(.stop 95 t34166 t34344)))
(.right true 358203125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34165 t34345)
(.stop 95 t34166 t34345))
(.stop 95 t34088 t34348)))
(.left false 437500000000000000000000000
(.stop 127 t34163 t34367)
(.stop 95 t34164 t34367)))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34165 t34351)
(.stop 95 t34166 t34351))
(.stop 95 t34088 t34352))
(.right true 358203125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34165 t34353)
(.stop 95 t34166 t34353))
(.stop 95 t34088 t34354)))
(.left false 437500000000000000000000000
(.stop 127 t34163 t34368)
(.stop 95 t34164 t34368))))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34085 t34367)
(.stop 127 t34086 t34367))
(.left false 437500000000000000000000000
(.stop 127 t34085 t34368)
(.stop 127 t34086 t34368))))
(.right false 937500000000000000000000000
(.stop 127 t33960 t34355)
(.right true 503828125000000000000000000
(.stop 95 t33960 t34369)
(.stop 47 t33960 t34370))))
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 191 t33962 t34367)
(.stop 159 t33964 t34367))
(.left false 437500000000000000000000000
(.stop 159 t33962 t34368)
(.stop 127 t33964 t34368)))
(.right false 937500000000000000000000000
(.stop 95 t33959 t34355)
(.stop 95 t33959 t34356)))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34226 t34371)
(.stop 47 t34234 t34371))
(.stop 31 t34235 t34372))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34226 t34373)
(.left false 375000000000000000000000000
(.stop 47 t33956 t34373)
(.stop 47 t34230 t34373)))
(.stop 31 t34235 t34374))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34174 t34339)
(.right true 358203125000000000000000000
(.stop 95 t34174 t34326)
(.stop 95 t34174 t34327)))
(.stop 127 t34173 t34360))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34174 t34328)
(.stop 95 t34174 t34329))
(.right true 358203125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34208 t34330)
(.stop 95 t34209 t34330))
(.stop 95 t34174 t34331)))
(.stop 127 t34173 t34361)))
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34171 t34360)
(.stop 127 t34172 t34360))
(.left false 562500000000000000000000000
(.stop 127 t34171 t34361)
(.stop 127 t34172 t34361))))
(.left true 148750000000000000000000000
(.stop 95 t33985 t34336)
(.stop 95 t33984 t34336)))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.right false 781250000000000000000000000
(.stop 127 t34176 t34339)
(.right true 358203125000000000000000000
(.stop 95 t34176 t34326)
(.stop 95 t34176 t34327)))
(.stop 95 t34175 t34360))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34176 t34328)
(.stop 95 t34176 t34329))
(.right true 358203125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t34210 t34330)
(.stop 95 t34211 t34330))
(.stop 95 t34176 t34331)))
(.stop 95 t34175 t34361)))
(.right false 812500000000000000000000000
(.stop 159 t33993 t34360)
(.stop 127 t33993 t34361)))
(.left true 148750000000000000000000000
(.stop 127 t33994 t34336)
(.stop 95 t33993 t34336))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34005 t34360)
(.stop 127 t33996 t34360))
(.stop 191 t34199 t34361))
(.right false 812500000000000000000000000
(.stop 191 t34198 t34360)
(.stop 159 t34198 t34361)))
(.right true 503828125000000000000000000
(.stop 95 t33997 t34363)
(.stop 63 t33997 t34364)))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34200 t34360)
(.stop 127 t34200 t34361))
(.stop 255 t34170 t34375))
(.right true 503828125000000000000000000
(.stop 95 t34205 t34363)
(.stop 63 t34205 t34364)))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34208 t34343)
(.stop 95 t34209 t34343))
(.stop 95 t34174 t34344))
(.right true 358203125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34208 t34345)
(.stop 127 t34209 t34345))
(.stop 95 t34174 t34348)))
(.stop 127 t34173 t34367))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34208 t34351)
(.stop 127 t34209 t34351))
(.stop 95 t34174 t34352))
(.right true 358203125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34208 t34353)
(.stop 127 t34209 t34353))
(.stop 95 t34174 t34354)))
(.stop 127 t34173 t34368)))
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34171 t34367)
(.stop 127 t34172 t34367))
(.left false 562500000000000000000000000
(.stop 127 t34171 t34368)
(.stop 95 t34172 t34368))))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33985 t34355)
(.stop 95 t33984 t34355))
(.left true 148750000000000000000000000
(.stop 95 t33985 t34356)
(.stop 95 t33984 t34356))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t34210 t34343)
(.stop 127 t34211 t34343))
(.stop 95 t34176 t34344))
(.right true 358203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t34210 t34345)
(.stop 127 t34211 t34345))
(.stop 95 t34176 t34348)))
(.stop 95 t34175 t34367))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t34210 t34351)
(.stop 127 t34211 t34351))
(.stop 95 t34176 t34352))
(.right true 358203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t34210 t34353)
(.stop 127 t34211 t34353))
(.stop 95 t34176 t34354)))
(.stop 95 t34175 t34368)))
(.right false 937500000000000000000000000
(.stop 127 t33993 t34367)
(.stop 127 t33993 t34368)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33994 t34355)
(.stop 95 t33994 t34356))
(.stop 127 t33993 t34379))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t34199 t34367)
(.stop 127 t34199 t34368))
(.right false 937500000000000000000000000
(.stop 159 t34198 t34367)
(.stop 127 t34198 t34368)))
(.right false 937500000000000000000000000
(.stop 95 t33997 t34355)
(.stop 95 t33997 t34356)))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34200 t34367)
(.stop 127 t34200 t34368))
(.stop 159 t34170 t34376))
(.right true 503828125000000000000000000
(.stop 95 t34205 t34377)
(.stop 63 t34205 t34378))))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.right false 781250000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34216 t34339)
(.stop 95 t34219 t34339))
(.left false 812500000000000000000000000
(.stop 127 t34216 t34340)
(.stop 127 t34219 t34340)))
(.stop 95 t34190 t34360))
(.left true 79687500000000000000000000
(.right false 843750000000000000000000000
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34216 t34328)
(.stop 95 t34216 t34329))
(.right true 358203125000000000000000000
(.stop 95 t34219 t34328)
(.stop 95 t34219 t34329)))
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34216 t34330)
(.stop 95 t34216 t34331))
(.right true 358203125000000000000000000
(.stop 127 t34219 t34330)
(.stop 95 t34219 t34331))))
(.stop 95 t34190 t34361)))
(.right false 812500000000000000000000000
(.stop 127 t34011 t34360)
(.stop 127 t34011 t34361)))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34012 t34341)
(.stop 95 t34012 t34342))
(.stop 95 t34011 t34336)))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.right false 781250000000000000000000000
(.stop 95 t34194 t34339)
(.stop 127 t34194 t34340))
(.right false 781250000000000000000000000
(.stop 95 t34195 t34339)
(.stop 127 t34195 t34340)))
(.stop 95 t34192 t34360))
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.right false 843750000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t34221 t34362)
(.stop 95 t34220 t34362))
(.left true 41171875000000000000000000
(.stop 127 t34221 t34359)
(.stop 95 t34220 t34359)))
(.right false 843750000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t34223 t34362)
(.stop 95 t34222 t34362))
(.left true 41171875000000000000000000
(.stop 127 t34223 t34359)
(.stop 95 t34222 t34359))))
(.stop 95 t34192 t34361)))
(.right false 812500000000000000000000000
(.stop 95 t34017 t34341)
(.stop 95 t34017 t34342)))
(.right true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34016 t34360)
(.stop 127 t34016 t34361))
(.stop 95 t34016 t34336))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 191 t34179 t34375)
(.stop 159 t34177 t34375))
(.right true 503828125000000000000000000
(.stop 95 t34214 t34363)
(.stop 63 t34214 t34364)))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34212 t34375)
(.stop 127 t34180 t34375))
(.right true 503828125000000000000000000
(.stop 95 t34215 t34363)
(.stop 63 t34215 t34364)))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right false 906250000000000000000000000
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34216 t34343)
(.stop 95 t34216 t34344))
(.left true 41171875000000000000000000
(.stop 127 t34218 t34365)
(.stop 95 t34217 t34365)))
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34216 t34345)
(.stop 95 t34216 t34348))
(.left true 41171875000000000000000000
(.stop 127 t34218 t34366)
(.stop 95 t34217 t34366))))
(.stop 95 t34190 t34367))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34216 t34351)
(.stop 95 t34216 t34352))
(.left true 41171875000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34218 t34351)
(.stop 95 t34218 t34352))
(.stop 95 t34217 t34357)))
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34216 t34353)
(.stop 95 t34216 t34354))
(.left true 41171875000000000000000000
(.stop 127 t34218 t34358)
(.stop 95 t34217 t34358))))
(.stop 95 t34190 t34368)))
(.right false 937500000000000000000000000
(.stop 95 t34012 t34355)
(.stop 95 t34012 t34356)))
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34011 t34367)
(.stop 127 t34011 t34368))
(.stop 127 t34011 t34379)))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.left false 937500000000000000000000000
(.right false 906250000000000000000000000
(.left true 41171875000000000000000000
(.stop 127 t34221 t34365)
(.stop 95 t34220 t34365))
(.left true 41171875000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34221 t34345)
(.stop 95 t34221 t34348))
(.stop 95 t34220 t34366)))
(.right false 906250000000000000000000000
(.left true 41171875000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34223 t34343)
(.stop 95 t34223 t34344))
(.stop 95 t34222 t34365))
(.left true 41171875000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34223 t34345)
(.stop 95 t34223 t34348))
(.stop 95 t34222 t34366))))
(.stop 95 t34192 t34367))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34221 t34351)
(.stop 95 t34221 t34352))
(.stop 95 t34220 t34357))
(.left true 41171875000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34223 t34351)
(.stop 95 t34223 t34352))
(.stop 95 t34222 t34357)))
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34221 t34353)
(.stop 95 t34221 t34354))
(.stop 95 t34220 t34358))
(.left true 41171875000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34223 t34353)
(.stop 95 t34223 t34354))
(.stop 95 t34222 t34358))))
(.stop 95 t34192 t34368)))
(.right false 937500000000000000000000000
(.stop 95 t34017 t34355)
(.stop 95 t34017 t34356)))
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34016 t34367)
(.stop 127 t34016 t34368))
(.stop 127 t34016 t34379))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34179 t34376)
(.stop 127 t34177 t34376))
(.right true 503828125000000000000000000
(.stop 95 t34214 t34377)
(.stop 63 t34214 t34378)))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34212 t34376)
(.stop 127 t34180 t34376))
(.right true 503828125000000000000000000
(.stop 95 t34215 t34377)
(.stop 63 t34215 t34378)))))))
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t34251 t34371)
(.stop 47 t34254 t34371))
(.stop 31 t34259 t34372))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t34251 t34373)
(.stop 63 t34254 t34373))
(.stop 31 t34259 t34374)))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34260 t34371)
(.stop 63 t34261 t34371))
(.stop 31 t34262 t34372))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34010 t34373)
(.stop 47 t34214 t34373))
(.left true 255000000000000000000000000
(.stop 63 t34015 t34373)
(.stop 47 t34215 t34373)))
(.stop 31 t34262 t34374))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t34235 t34380)
(.stop 15 t34235 t34381))
(.right true 2160312500000000000000000000
(.stop 23 t34235 t34382)
(.stop 15 t34235 t34383)))
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t34259 t34380)
(.stop 23 t34262 t34380))
(.stop 23 t34278 t34381))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t34259 t34382)
(.stop 23 t34262 t34382))
(.left false 750000000000000000000000000
(.stop 15 t34259 t34383)
(.stop 15 t34262 t34383)))))
(.right false 875000000000000000000000000
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t34235 t34384)
(.stop 11 t34235 t34385))
(.right true 3907812500000000000000000000
(.stop 15 t34278 t34384)
(.left false 750000000000000000000000000
(.stop 11 t34259 t34385)
(.stop 11 t34262 t34385))))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t34235 t34386)
(.right false 937500000000000000000000000
(.stop 11 t34235 t34387)
(.stop 11 t34235 t34388)))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 15 t34259 t34386)
(.stop 15 t34262 t34386))
(.left false 750000000000000000000000000
(.stop 31 t34259 t34389)
(.right false 937500000000000000000000000
(.stop 11 t34262 t34387)
(.stop 11 t34262 t34388))))))))))

theorem tree10_ok : Route.test 92 359 65371510652851 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t34390 t33943)
(.stop 47 t34391 t33943))
(.left true 412812500000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t34392 t33945)
(.stop 63 t34392 t33946))
(.stop 63 t34393 t33943)))
(.left false 125000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t34390 t33947)
(.stop 47 t34391 t33947))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34390 t33951)
(.stop 95 t34390 t33950))
(.stop 63 t34391 t34394)))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t34395 t33947)
(.stop 95 t34396 t33947))
(.stop 63 t34393 t33947))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34392 t33951)
(.left false 187500000000000000000000000
(.stop 95 t34395 t33950)
(.right false 437500000000000000000000000
(.stop 95 t34396 t33954)
(.stop 95 t34396 t33955))))
(.stop 95 t34393 t34394)))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t34397 t33943)
(.stop 47 t34397 t34398))
(.stop 31 t34399 t34400)))
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t34401 t33945)
(.left false 312500000000000000000000000
(.stop 63 t34402 t33946)
(.stop 95 t34403 t33946)))
(.right false 125000000000000000000000000
(.stop 63 t34404 t33945)
(.stop 63 t34404 t33946)))
(.left true 412812500000000000000000000
(.right false 125000000000000000000000000
(.stop 95 t34405 t33945)
(.left false 437500000000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t34406 t33961)
(.stop 95 t34406 t33963))
(.right false 187500000000000000000000000
(.stop 95 t34407 t33961)
(.stop 95 t34407 t33963))))
(.right false 125000000000000000000000000
(.stop 63 t34408 t33945)
(.stop 95 t34408 t33946))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34402 t33949)
(.stop 95 t34402 t33948))
(.right true 255000000000000000000000000
(.stop 95 t34403 t33949)
(.right false 312500000000000000000000000
(.stop 95 t34403 t33969)
(.stop 95 t34403 t33970))))
(.stop 127 t34404 t33947))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34402 t33951)
(.stop 95 t34403 t33951))
(.left false 312500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t34402 t33954)
(.stop 127 t34402 t33955))
(.right false 437500000000000000000000000
(.stop 95 t34403 t33954)
(.stop 191 t34403 t33955))))
(.left false 312500000000000000000000000
(.stop 63 t34409 t34394)
(.stop 95 t34410 t34394))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34406 t33949)
(.right true 148750000000000000000000000
(.stop 63 t34407 t33972)
(.stop 95 t34407 t33971)))
(.left false 437500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t34406 t33969)
(.stop 95 t34406 t33970))
(.right false 312500000000000000000000000
(.stop 95 t34407 t33969)
(.stop 127 t34407 t33970))))
(.left true 503828125000000000000000000
(.stop 95 t34411 t33947)
(.stop 47 t34412 t33947)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 437500000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34406 t33978)
(.stop 95 t34406 t33977))
(.right true 148750000000000000000000000
(.stop 95 t34407 t33978)
(.stop 95 t34407 t33977)))
(.left false 437500000000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t34406 t33954)
(.left true 358203125000000000000000000
(.stop 127 t34413 t33955)
(.stop 95 t34414 t33955)))
(.right false 437500000000000000000000000
(.stop 159 t34407 t33954)
(.right true 318750000000000000000000000
(.stop 127 t34407 t34416)
(.stop 159 t34407 t34415)))))
(.left true 503828125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34411 t33951)
(.stop 95 t34411 t33950))
(.stop 47 t34412 t34394))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t34417 t33943)
(.stop 47 t34418 t33943))
(.left false 375000000000000000000000000
(.stop 47 t34417 t34398)
(.stop 47 t34418 t34398)))
(.stop 47 t34419 t34400))))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34390 t34028)
(.left false 62500000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t34420 t34024)
(.stop 95 t34420 t34026))
(.right false 562500000000000000000000000
(.stop 95 t34421 t34024)
(.stop 95 t34421 t34026))))
(.stop 95 t34391 t34422))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34390 t34044)
(.left false 62500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t34420 t34037)
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.stop 95 t34423 t34040)
(.stop 95 t34423 t34041))
(.stop 95 t34424 t34055)))
(.right false 687500000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34425 t34037)
(.left true 358203125000000000000000000
(.stop 95 t34426 t34037)
(.stop 95 t34427 t34037)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.stop 95 t34428 t34040)
(.stop 95 t34428 t34041))
(.stop 95 t34429 t34055))
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.stop 95 t34426 t34040)
(.stop 127 t34426 t34041))
(.stop 95 t34427 t34055))))))
(.right true 255000000000000000000000000
(.stop 63 t34391 t34044)
(.stop 95 t34391 t34183))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t34395 t34028)
(.stop 95 t34396 t34028))
(.left false 187500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t34395 t34024)
(.left false 156250000000000000000000000
(.stop 95 t34430 t34026)
(.stop 127 t34431 t34026)))
(.right false 562500000000000000000000000
(.stop 159 t34396 t34024)
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t34432 t34026)
(.stop 95 t34433 t34026))
(.left true 358203125000000000000000000
(.stop 127 t34434 t34026)
(.stop 95 t34435 t34026))))))
(.left true 503828125000000000000000000
(.stop 95 t34436 t34422)
(.stop 47 t34437 t34422)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34392 t34062)
(.stop 95 t34392 t34061))
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34438 t34037)
(.stop 95 t34439 t34037))
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 95 t34440 t34047)
(.stop 95 t34440 t34048))
(.stop 95 t34441 t34037)))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.stop 127 t34438 t34040)
(.right true 318750000000000000000000000
(.stop 95 t34438 t34052)
(.stop 95 t34438 t34051)))
(.stop 95 t34439 t34055))
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34440 t34054)
(.stop 95 t34440 t34053))
(.right true 318750000000000000000000000
(.stop 95 t34440 t34052)
(.stop 127 t34440 t34051)))
(.stop 95 t34441 t34055))))
(.right false 687500000000000000000000000
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 95 t34432 t34047)
(.stop 127 t34432 t34048))
(.stop 95 t34433 t34037))
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 127 t34434 t34047)
(.stop 127 t34434 t34048))
(.stop 95 t34435 t34037)))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34432 t34054)
(.stop 127 t34432 t34053))
(.right true 318750000000000000000000000
(.stop 95 t34432 t34052)
(.stop 127 t34432 t34051)))
(.stop 95 t34433 t34055))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34434 t34060)
(.right false 718750000000000000000000000
(.stop 127 t34434 t34053)
(.stop 127 t34434 t34051)))
(.stop 95 t34435 t34055))))))
(.right true 255000000000000000000000000
(.stop 63 t34393 t34044)
(.left true 503828125000000000000000000
(.stop 63 t34436 t34183)
(.stop 47 t34437 t34183))))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t34442 t34443)
(.stop 47 t34444 t34443))
(.stop 31 t34399 t34443)))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34390 t34107)
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t34445 t34090)
(.stop 95 t34446 t34090))
(.left false 31250000000000000000000000
(.stop 95 t34445 t34092)
(.stop 127 t34446 t34092)))
(.stop 95 t34424 t34148))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.stop 127 t34428 t34090)
(.right true 318750000000000000000000000
(.stop 95 t34428 t34094)
(.stop 95 t34428 t34093)))
(.stop 95 t34429 t34148))
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34426 t34096)
(.stop 95 t34426 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34426 t34094)
(.stop 127 t34426 t34093)))
(.stop 95 t34427 t34148))))
(.left false 62500000000000000000000000
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 95 t34445 t34153)
(.right true 318750000000000000000000000
(.stop 95 t34445 t34102)
(.stop 95 t34445 t34101)))
(.stop 95 t34447 t34155))
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34446 t34100)
(.stop 95 t34446 t34099))
(.right true 318750000000000000000000000
(.stop 95 t34446 t34102)
(.stop 95 t34446 t34101)))
(.stop 95 t34448 t34155)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34428 t34100)
(.stop 127 t34428 t34099))
(.right true 318750000000000000000000000
(.stop 95 t34428 t34102)
(.left false 78125000000000000000000000
(.stop 95 t34449 t34101)
(.stop 127 t34450 t34101))))
(.stop 95 t34429 t34155))
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34426 t34100)
(.left false 109375000000000000000000000
(.stop 127 t34451 t34099)
(.stop 127 t34452 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34426 t34102)
(.left false 109375000000000000000000000
(.stop 127 t34451 t34101)
(.stop 127 t34452 t34101))))
(.stop 95 t34427 t34155))))))
(.right true 255000000000000000000000000
(.stop 63 t34391 t34107)
(.left true 503828125000000000000000000
(.stop 63 t34453 t34454)
(.stop 47 t34455 t34454))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34392 t34125)
(.stop 127 t34392 t34124))
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34438 t34096)
(.stop 127 t34438 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34438 t34094)
(.left false 140625000000000000000000000
(.stop 127 t34456 t34093)
(.stop 127 t34457 t34093))))
(.stop 95 t34439 t34148))
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34440 t34096)
(.stop 127 t34440 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34440 t34094)
(.left false 171875000000000000000000000
(.stop 127 t34458 t34093)
(.stop 127 t34459 t34093))))
(.stop 95 t34441 t34148)))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34438 t34100)
(.left false 140625000000000000000000000
(.stop 159 t34456 t34099)
(.stop 159 t34457 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34438 t34102)
(.left false 140625000000000000000000000
(.right false 859375000000000000000000000
(.stop 127 t34456 t34105)
(.stop 127 t34456 t34106))
(.right false 859375000000000000000000000
(.stop 127 t34457 t34105)
(.stop 127 t34457 t34106)))))
(.stop 95 t34439 t34155))
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34440 t34100)
(.left false 171875000000000000000000000
(.stop 159 t34458 t34099)
(.stop 127 t34459 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34440 t34102)
(.left false 171875000000000000000000000
(.stop 159 t34458 t34101)
(.stop 127 t34459 t34101))))
(.stop 95 t34441 t34155))))
(.right false 812500000000000000000000000
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34432 t34096)
(.stop 159 t34432 t34095))
(.right true 318750000000000000000000000
(.stop 95 t34432 t34094)
(.left false 203125000000000000000000000
(.stop 127 t34460 t34093)
(.stop 127 t34461 t34093))))
(.stop 95 t34433 t34148))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34434 t34120)
(.right false 781250000000000000000000000
(.stop 127 t34434 t34095)
(.stop 159 t34434 t34093)))
(.stop 95 t34435 t34148)))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34432 t34100)
(.left false 203125000000000000000000000
(.stop 127 t34460 t34099)
(.stop 127 t34461 t34099)))
(.right true 318750000000000000000000000
(.stop 95 t34432 t34102)
(.left false 203125000000000000000000000
(.stop 127 t34460 t34101)
(.stop 127 t34461 t34101))))
(.stop 95 t34433 t34155))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34434 t34123)
(.right false 843750000000000000000000000
(.stop 159 t34434 t34099)
(.stop 127 t34434 t34101)))
(.stop 95 t34435 t34155))))))
(.right true 255000000000000000000000000
(.stop 95 t34393 t34107)
(.left true 503828125000000000000000000
(.stop 95 t34436 t34454)
(.stop 47 t34437 t34454)))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34390 t34141)
(.stop 95 t34390 t34140))
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right false 906250000000000000000000000
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34445 t34127)
(.stop 95 t34445 t34126))
(.stop 95 t34447 t34159))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34446 t34127)
(.stop 95 t34446 t34126))
(.stop 95 t34448 t34159)))
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34445 t34129)
(.stop 95 t34445 t34128))
(.stop 95 t34447 t34160))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34446 t34129)
(.stop 95 t34446 t34128))
(.stop 95 t34448 t34160))))
(.left false 93750000000000000000000000
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34428 t34127)
(.right false 890625000000000000000000000
(.stop 127 t34428 t34130)
(.stop 127 t34428 t34131)))
(.stop 95 t34429 t34159))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34428 t34129)
(.right false 921875000000000000000000000
(.stop 127 t34428 t34132)
(.stop 127 t34428 t34133)))
(.stop 95 t34429 t34160)))
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34426 t34127)
(.right false 890625000000000000000000000
(.stop 159 t34426 t34130)
(.stop 127 t34426 t34131)))
(.stop 95 t34427 t34159))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34426 t34129)
(.right false 921875000000000000000000000
(.stop 127 t34426 t34132)
(.stop 127 t34426 t34133)))
(.stop 95 t34427 t34160)))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34445 t34137)
(.stop 95 t34445 t34136))
(.stop 95 t34447 t34162))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34446 t34137)
(.stop 95 t34446 t34136))
(.stop 95 t34448 t34162)))
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34445 t34139)
(.stop 95 t34445 t34138))
(.stop 95 t34447 t34143))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34446 t34139)
(.stop 95 t34446 t34138))
(.stop 95 t34448 t34143))))
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34428 t34137)
(.stop 127 t34428 t34136))
(.stop 95 t34429 t34162))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34426 t34137)
(.stop 127 t34426 t34136))
(.stop 95 t34427 t34162)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34428 t34139)
(.stop 95 t34428 t34138))
(.stop 95 t34429 t34143))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34426 t34139)
(.stop 95 t34426 t34138))
(.stop 95 t34427 t34143)))))))
(.right true 255000000000000000000000000
(.stop 63 t34391 t34462)
(.left true 503828125000000000000000000
(.stop 63 t34453 t34213)
(.stop 47 t34455 t34213))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34392 t34141)
(.left false 187500000000000000000000000
(.stop 95 t34395 t34140)
(.stop 95 t34396 t34140)))
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.left false 156250000000000000000000000
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34438 t34127)
(.left false 140625000000000000000000000
(.stop 159 t34456 t34126)
(.stop 159 t34457 t34126)))
(.stop 95 t34439 t34159))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34438 t34129)
(.right false 921875000000000000000000000
(.stop 127 t34438 t34132)
(.stop 127 t34438 t34133)))
(.stop 95 t34439 t34160)))
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34440 t34127)
(.left false 171875000000000000000000000
(.stop 127 t34458 t34126)
(.stop 127 t34459 t34126)))
(.stop 95 t34441 t34159))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34440 t34129)
(.stop 127 t34440 t34128))
(.stop 95 t34441 t34160))))
(.left false 156250000000000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34438 t34137)
(.stop 127 t34438 t34136))
(.stop 95 t34439 t34162))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34438 t34139)
(.stop 127 t34438 t34138))
(.stop 95 t34439 t34143)))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34440 t34137)
(.stop 127 t34440 t34136))
(.stop 95 t34441 t34162))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34440 t34139)
(.stop 127 t34440 t34138))
(.stop 95 t34441 t34143)))))
(.right false 937500000000000000000000000
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34432 t34127)
(.stop 127 t34432 t34126))
(.right true 318750000000000000000000000
(.stop 95 t34432 t34129)
(.stop 127 t34432 t34128)))
(.stop 95 t34433 t34161))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34434 t34142)
(.right false 906250000000000000000000000
(.stop 127 t34434 t34126)
(.stop 127 t34434 t34128)))
(.stop 95 t34435 t34161)))
(.left false 218750000000000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34432 t34137)
(.stop 127 t34432 t34136))
(.stop 95 t34433 t34162))
(.left true 358203125000000000000000000
(.stop 127 t34432 t34143)
(.stop 95 t34433 t34143)))
(.right false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34463 t34137)
(.stop 159 t34463 t34136))
(.right true 318750000000000000000000000
(.stop 95 t34463 t34139)
(.stop 127 t34463 t34138)))))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t34436 t34462)
(.stop 47 t34437 t34462))
(.left true 503828125000000000000000000
(.stop 95 t34436 t34213)
(.stop 47 t34437 t34213))))))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t34397 t34464)
(.stop 63 t34397 t34465))
(.stop 31 t34399 t34466))))
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34402 t34028)
(.right true 148750000000000000000000000
(.stop 63 t34403 t34036)
(.stop 95 t34403 t34035)))
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t34467 t34024)
(.stop 127 t34468 t34024))
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34469 t34026)
(.stop 95 t34470 t34026))
(.left true 358203125000000000000000000
(.stop 159 t34471 t34026)
(.stop 95 t34472 t34026))))
(.right false 562500000000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t34473 t34024)
(.left true 358203125000000000000000000
(.stop 127 t34474 t34024)
(.stop 95 t34475 t34024)))
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t34476 t34026)
(.stop 95 t34477 t34026))
(.right true 318750000000000000000000000
(.stop 95 t34478 t34066)
(.stop 159 t34478 t34065))))))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t34479 t34422)
(.stop 47 t34480 t34422))
(.right true 255000000000000000000000000
(.stop 63 t34410 t34028)
(.stop 95 t34410 t34181))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34401 t34062)
(.left false 312500000000000000000000000
(.stop 95 t34402 t34061)
(.stop 95 t34403 t34061)))
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34469 t34072)
(.stop 159 t34469 t34073))
(.stop 95 t34470 t34037))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34471 t34072)
(.stop 127 t34471 t34073))
(.stop 95 t34472 t34037)))
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34469 t34060)
(.right false 718750000000000000000000000
(.stop 127 t34469 t34053)
(.stop 127 t34469 t34051)))
(.stop 95 t34470 t34055))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34471 t34060)
(.stop 159 t34471 t34077))
(.stop 95 t34472 t34055))))
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34403 t34072)
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34476 t34073)
(.stop 95 t34477 t34073))
(.stop 191 t34478 t34073)))
(.right true 318750000000000000000000000
(.stop 159 t34403 t34060)
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34476 t34077)
(.stop 95 t34477 t34077))
(.stop 191 t34478 t34077))))))
(.left false 312500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34409 t34044)
(.stop 95 t34409 t34183))
(.right true 255000000000000000000000000
(.stop 63 t34410 t34044)
(.stop 95 t34410 t34183)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34405 t34036)
(.left false 437500000000000000000000000
(.stop 95 t34406 t34035)
(.stop 95 t34407 t34035)))
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34406 t34082)
(.left true 358203125000000000000000000
(.stop 127 t34413 t34081)
(.stop 95 t34414 t34081)))
(.right true 318750000000000000000000000
(.stop 127 t34406 t34066)
(.left true 358203125000000000000000000
(.stop 159 t34413 t34065)
(.stop 95 t34414 t34065))))
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34407 t34082)
(.stop 191 t34407 t34081))
(.right true 318750000000000000000000000
(.stop 127 t34407 t34066)
(.stop 191 t34407 t34065)))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34411 t34028)
(.stop 47 t34412 t34028))
(.left true 503828125000000000000000000
(.stop 95 t34411 t34181)
(.stop 47 t34412 t34181))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34405 t34062)
(.left false 437500000000000000000000000
(.stop 95 t34406 t34061)
(.stop 95 t34407 t34061)))
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34406 t34072)
(.left true 358203125000000000000000000
(.stop 159 t34413 t34073)
(.stop 95 t34414 t34073)))
(.right true 318750000000000000000000000
(.stop 127 t34406 t34060)
(.left true 358203125000000000000000000
(.stop 159 t34413 t34077)
(.stop 95 t34414 t34077))))
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34407 t34072)
(.stop 159 t34407 t34073))
(.right true 318750000000000000000000000
(.stop 127 t34407 t34060)
(.stop 159 t34407 t34077)))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34411 t34044)
(.stop 47 t34412 t34044))
(.left true 503828125000000000000000000
(.stop 95 t34411 t34183)
(.stop 63 t34412 t34183))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t34417 t34443)
(.stop 63 t34418 t34443))
(.stop 31 t34419 t34443)))
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34401 t34125)
(.left false 312500000000000000000000000
(.stop 95 t34402 t34124)
(.stop 95 t34403 t34124)))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34469 t34120)
(.right false 781250000000000000000000000
(.stop 127 t34469 t34095)
(.stop 127 t34469 t34093)))
(.stop 95 t34470 t34148))
(.right true 318750000000000000000000000
(.stop 127 t34468 t34120)
(.left true 358203125000000000000000000
(.stop 159 t34471 t34146)
(.stop 95 t34472 t34146))))
(.left false 281250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34467 t34123)
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t34469 t34099)
(.stop 127 t34469 t34101))
(.stop 95 t34470 t34147)))
(.right true 318750000000000000000000000
(.stop 127 t34468 t34123)
(.left true 358203125000000000000000000
(.stop 159 t34471 t34147)
(.stop 95 t34472 t34147)))))
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t34403 t34120)
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34476 t34146)
(.stop 95 t34477 t34146))
(.stop 159 t34478 t34146)))
(.right true 318750000000000000000000000
(.stop 127 t34403 t34123)
(.left false 343750000000000000000000000
(.stop 191 t34473 t34147)
(.stop 127 t34478 t34147))))))
(.right true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t34409 t34107)
(.stop 95 t34410 t34107))
(.left false 312500000000000000000000000
(.stop 95 t34409 t34454)
(.stop 95 t34410 t34454))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34401 t34141)
(.left false 312500000000000000000000000
(.stop 95 t34402 t34140)
(.stop 95 t34403 t34140)))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.left false 281250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34467 t34142)
(.left true 358203125000000000000000000
(.stop 159 t34469 t34156)
(.stop 95 t34470 t34156)))
(.right true 318750000000000000000000000
(.stop 95 t34468 t34142)
(.stop 255 t34468 t34156)))
(.left false 281250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34467 t34158)
(.right false 968750000000000000000000000
(.stop 127 t34467 t34136)
(.stop 127 t34467 t34138)))
(.right true 318750000000000000000000000
(.stop 95 t34468 t34158)
(.stop 127 t34468 t34157))))
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34403 t34142)
(.left false 343750000000000000000000000
(.stop 127 t34473 t34156)
(.stop 127 t34478 t34156)))
(.right true 318750000000000000000000000
(.stop 127 t34403 t34158)
(.stop 159 t34403 t34157)))))
(.right true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34409 t34462)
(.stop 95 t34410 t34462))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34479 t34213)
(.stop 47 t34480 t34213))
(.left true 503828125000000000000000000
(.stop 95 t34481 t34213)
(.stop 47 t34482 t34213))))))
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34405 t34125)
(.left false 437500000000000000000000000
(.stop 95 t34406 t34124)
(.stop 95 t34407 t34124)))
(.left true 503828125000000000000000000
(.stop 95 t34411 t34107)
(.stop 47 t34412 t34107)))
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34406 t34120)
(.stop 255 t34406 t34146))
(.right true 318750000000000000000000000
(.stop 127 t34406 t34123)
(.stop 159 t34406 t34147)))
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34407 t34120)
(.stop 127 t34407 t34146))
(.stop 159 t34407 t34155)))
(.left true 503828125000000000000000000
(.stop 127 t34411 t34454)
(.stop 63 t34412 t34454))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34405 t34141)
(.left false 437500000000000000000000000
(.stop 95 t34406 t34140)
(.stop 95 t34407 t34140)))
(.right true 148750000000000000000000000
(.stop 63 t34408 t34141)
(.stop 127 t34408 t34140)))
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34406 t34142)
(.stop 127 t34406 t34156))
(.stop 159 t34406 t34167))
(.right false 937500000000000000000000000
(.stop 127 t34407 t34161)
(.stop 127 t34407 t34167)))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34483 t34213)
(.stop 95 t34484 t34213))
(.stop 63 t34412 t34213))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t34417 t34464)
(.stop 47 t34417 t34465))
(.right false 875000000000000000000000000
(.stop 47 t34418 t34464)
(.stop 47 t34418 t34465)))
(.stop 63 t34419 t34466))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t34485 t34400)
(.stop 23 t34486 t34400))
(.left true 2160312500000000000000000000
(.stop 23 t34487 t34400)
(.stop 23 t34488 t34400)))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.stop 47 t34489 t34443)
(.left true 2160312500000000000000000000
(.stop 23 t34485 t34466)
(.stop 23 t34486 t34466)))
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t34487 t34443)
(.stop 23 t34488 t34443))
(.left true 2160312500000000000000000000
(.stop 23 t34487 t34466)
(.stop 23 t34488 t34466)))))
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t34490 t34400)
(.left true 3907812500000000000000000000
(.stop 15 t34491 t34400)
(.stop 15 t34492 t34400)))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t34493 t34494)
(.stop 23 t34495 t34494))
(.left true 3907812500000000000000000000
(.stop 23 t34491 t34494)
(.stop 23 t34492 t34494))))))
(.left false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34496 t33945)
(.stop 95 t34497 t33945))
(.stop 95 t34498 t33945))
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t34496 t33961)
(.right true 255000000000000000000000000
(.stop 95 t34496 t33983)
(.stop 95 t34496 t33982)))
(.right false 187500000000000000000000000
(.stop 127 t34497 t33961)
(.right true 255000000000000000000000000
(.stop 95 t34497 t33983)
(.stop 127 t34497 t33982))))
(.left true 503828125000000000000000000
(.stop 63 t34499 t33946)
(.stop 47 t34500 t33946))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34501 t33987)
(.stop 95 t34501 t33988))
(.right false 62500000000000000000000000
(.stop 95 t34502 t33987)
(.stop 95 t34502 t33988)))
(.left true 503828125000000000000000000
(.stop 63 t34503 t33945)
(.stop 63 t34504 t33945)))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34501 t33992)
(.stop 95 t34501 t33991))
(.right true 255000000000000000000000000
(.stop 95 t34502 t33992)
(.stop 127 t34502 t33991)))
(.left false 687500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34501 t33983)
(.stop 127 t34501 t33982))
(.right true 255000000000000000000000000
(.stop 127 t34502 t33983)
(.stop 159 t34502 t33982))))
(.left true 503828125000000000000000000
(.stop 95 t34503 t33946)
(.stop 63 t34504 t33946)))))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 562500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34496 t33972)
(.stop 95 t34496 t33971))
(.right true 148750000000000000000000000
(.stop 95 t34497 t33972)
(.right false 312500000000000000000000000
(.stop 95 t34497 t34002)
(.stop 95 t34497 t34003))))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34496 t33969)
(.stop 159 t34497 t33969))
(.left false 562500000000000000000000000
(.stop 159 t34496 t33970)
(.left true 358203125000000000000000000
(.stop 127 t34505 t33970)
(.stop 95 t34506 t33970)))))
(.left true 503828125000000000000000000
(.stop 127 t34499 t33947)
(.stop 47 t34500 t33947)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34496 t33978)
(.stop 95 t34497 t33978))
(.left false 562500000000000000000000000
(.stop 127 t34496 t33977)
(.stop 127 t34497 t33977)))
(.left false 562500000000000000000000000
(.right false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34496 t34508)
(.stop 159 t34496 t34507))
(.right true 318750000000000000000000000
(.stop 127 t34496 t34416)
(.stop 159 t34496 t34415)))
(.right false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34497 t34508)
(.stop 159 t34497 t34507))
(.right true 318750000000000000000000000
(.stop 127 t34497 t34416)
(.stop 159 t34497 t34415)))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34499 t33951)
(.stop 47 t34500 t33951))
(.left true 503828125000000000000000000
(.stop 95 t34499 t33950)
(.stop 63 t34500 t33950)))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t34501 t33972)
(.stop 95 t34502 t33972))
(.left false 687500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t34501 t34002)
(.stop 95 t34501 t34003))
(.right false 312500000000000000000000000
(.stop 95 t34502 t34002)
(.stop 95 t34502 t34003))))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.right false 281250000000000000000000000
(.stop 127 t34501 t34509)
(.stop 127 t34501 t34510))
(.right false 281250000000000000000000000
(.stop 127 t34502 t34509)
(.stop 127 t34502 t34510)))
(.left false 687500000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t34501 t34511)
(.stop 159 t34501 t34512))
(.right true 318750000000000000000000000
(.stop 127 t34502 t34514)
(.stop 191 t34502 t34513)))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t33949)
(.stop 63 t34504 t33949))
(.left true 503828125000000000000000000
(.stop 95 t34503 t33948)
(.stop 63 t34504 t33948))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t34501 t33978)
(.stop 95 t34502 t33978))
(.left false 687500000000000000000000000
(.stop 159 t34501 t33977)
(.right false 437500000000000000000000000
(.stop 95 t34502 t34006)
(.stop 95 t34502 t34007))))
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34501 t34508)
(.stop 159 t34501 t34507))
(.right true 318750000000000000000000000
(.stop 127 t34502 t34508)
(.stop 159 t34502 t34507)))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34501 t34416)
(.stop 159 t34501 t34415))
(.stop 191 t34502 t33955))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t33951)
(.stop 63 t34504 t33951))
(.left true 503828125000000000000000000
(.stop 95 t34503 t33950)
(.stop 63 t34504 t33950)))))))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t34515 t33943)
(.stop 47 t34515 t34398))
(.stop 31 t34516 t34400))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t34517 t33943)
(.right false 375000000000000000000000000
(.stop 47 t34517 t33947)
(.stop 47 t34517 t34394)))
(.stop 31 t34518 t34400))))
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34496 t34036)
(.stop 95 t34497 t34036))
(.left false 562500000000000000000000000
(.stop 127 t34496 t34035)
(.stop 127 t34497 t34035)))
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34496 t34082)
(.stop 159 t34496 t34081))
(.right true 318750000000000000000000000
(.stop 127 t34496 t34066)
(.stop 159 t34496 t34065)))
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34497 t34082)
(.stop 159 t34497 t34081))
(.stop 159 t34497 t34026))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34499 t34028)
(.stop 63 t34500 t34028))
(.left true 503828125000000000000000000
(.stop 95 t34499 t34181)
(.stop 63 t34500 t34181))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34496 t34062)
(.stop 95 t34497 t34062))
(.left false 562500000000000000000000000
(.stop 127 t34496 t34061)
(.stop 127 t34497 t34061)))
(.left true 503828125000000000000000000
(.stop 95 t34499 t34044)
(.stop 63 t34500 t34044)))
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34496 t34072)
(.stop 127 t34496 t34073))
(.stop 159 t34496 t34055))
(.right true 318750000000000000000000000
(.stop 159 t34497 t34169)
(.stop 191 t34497 t34168)))
(.left true 503828125000000000000000000
(.stop 95 t34499 t34183)
(.stop 63 t34500 t34183)))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t34501 t34036)
(.stop 95 t34502 t34036))
(.left false 687500000000000000000000000
(.stop 127 t34501 t34035)
(.stop 127 t34502 t34035)))
(.left true 503828125000000000000000000
(.stop 191 t34503 t34028)
(.stop 63 t34504 t34028)))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t34501 t34062)
(.stop 127 t34502 t34062))
(.left false 687500000000000000000000000
(.stop 95 t34501 t34061)
(.stop 127 t34502 t34061)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t34062)
(.stop 63 t34504 t34062))
(.stop 127 t34519 t34061))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t34501 t34024)
(.stop 127 t34501 t34026))
(.right true 318750000000000000000000000
(.stop 159 t34502 t34178)
(.right false 562500000000000000000000000
(.stop 127 t34502 t34081)
(.stop 127 t34502 t34065))))
(.left true 503828125000000000000000000
(.stop 95 t34503 t34181)
(.stop 63 t34504 t34181)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t34501 t34169)
(.stop 127 t34502 t34169))
(.left false 687500000000000000000000000
(.stop 159 t34501 t34168)
(.stop 127 t34502 t34168)))
(.left true 503828125000000000000000000
(.stop 95 t34503 t34183)
(.stop 63 t34504 t34183))))))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t34515 t34422)
(.stop 47 t34515 t34520))
(.stop 31 t34516 t34443))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t34517 t34422)
(.stop 63 t34517 t34520))
(.stop 31 t34518 t34443))))
(.left true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34496 t34125)
(.stop 95 t34497 t34125))
(.left false 562500000000000000000000000
(.stop 95 t34496 t34124)
(.stop 95 t34497 t34124)))
(.right true 148750000000000000000000000
(.stop 95 t34498 t34125)
(.stop 95 t34498 t34124)))
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t34496 t34197)
(.stop 191 t34496 t34196))
(.right true 318750000000000000000000000
(.stop 127 t34497 t34197)
(.stop 159 t34497 t34196)))
(.left true 503828125000000000000000000
(.stop 95 t34499 t34454)
(.stop 63 t34500 t34454))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34496 t34141)
(.stop 95 t34497 t34141))
(.left false 562500000000000000000000000
(.stop 95 t34496 t34140)
(.stop 95 t34497 t34140)))
(.right true 148750000000000000000000000
(.stop 127 t34498 t34141)
(.stop 95 t34498 t34140)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t34496 t34202)
(.stop 127 t34497 t34202))
(.left false 562500000000000000000000000
(.stop 159 t34496 t34201)
(.stop 127 t34497 t34201)))
(.left true 503828125000000000000000000
(.stop 95 t34499 t34213)
(.stop 63 t34500 t34213)))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t34501 t34125)
(.right true 79687500000000000000000000
(.stop 95 t34502 t34204)
(.stop 95 t34502 t34203)))
(.left false 687500000000000000000000000
(.stop 95 t34501 t34124)
(.stop 127 t34502 t34124)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t34125)
(.stop 63 t34504 t34125))
(.stop 127 t34519 t34124)))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34501 t34207)
(.stop 95 t34501 t34206))
(.right true 79687500000000000000000000
(.stop 95 t34502 t34207)
(.stop 95 t34502 t34206)))
(.left false 687500000000000000000000000
(.stop 95 t34501 t34140)
(.stop 95 t34502 t34140)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t34141)
(.stop 63 t34504 t34141))
(.stop 127 t34519 t34140))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 319 t34521 t34197)
(.stop 191 t34521 t34196))
(.left true 503828125000000000000000000
(.stop 95 t34503 t34454)
(.stop 63 t34504 t34454)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 191 t34521 t34202)
(.stop 159 t34521 t34201))
(.left true 503828125000000000000000000
(.stop 127 t34503 t34213)
(.stop 63 t34504 t34213))))))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t34515 t34464)
(.stop 63 t34515 t34465))
(.stop 31 t34516 t34466))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t34522 t34464)
(.stop 47 t34523 t34464))
(.left true 795078125000000000000000000
(.stop 63 t34522 t34465)
(.stop 47 t34523 t34465)))
(.stop 47 t34518 t34466))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t34524 t34400)
(.stop 23 t34525 t34400))
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t34524 t34443)
(.stop 23 t34525 t34443))
(.left true 2160312500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t34526 t34466)
(.stop 23 t34527 t34466))
(.stop 23 t34525 t34466))))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t34528 t34400)
(.left false 625000000000000000000000000
(.stop 11 t34529 t34400)
(.stop 11 t34530 t34400)))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t34528 t34443)
(.stop 23 t34528 t34466))
(.left false 625000000000000000000000000
(.stop 15 t34529 t34494)
(.stop 23 t34530 t34494))))))
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34531 t33987)
(.stop 95 t34531 t33988))
(.right false 62500000000000000000000000
(.stop 95 t34532 t33987)
(.stop 127 t34532 t33988)))
(.left false 812500000000000000000000000
(.stop 95 t34533 t33945)
(.stop 95 t34534 t33945)))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34531 t33992)
(.stop 127 t34531 t33991))
(.right true 255000000000000000000000000
(.stop 95 t34532 t33992)
(.stop 127 t34532 t33991)))
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 127 t34531 t33983)
(.stop 359 t34531 t33982))
(.right true 255000000000000000000000000
(.stop 127 t34532 t33983)
(.stop 159 t34532 t33982))))
(.left false 812500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34535 t33946)
(.stop 63 t34536 t33946))
(.left true 503828125000000000000000000
(.stop 95 t34537 t33946)
(.stop 63 t34538 t33946)))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34539 t33987)
(.stop 127 t34539 t33988))
(.right false 62500000000000000000000000
(.stop 95 t34540 t33987)
(.stop 95 t34540 t33988)))
(.left false 937500000000000000000000000
(.stop 95 t34541 t33945)
(.stop 95 t34542 t33945)))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34539 t33992)
(.stop 95 t34539 t33991))
(.right true 255000000000000000000000000
(.stop 127 t34539 t33983)
(.stop 127 t34539 t33982)))
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34540 t33992)
(.stop 95 t34540 t33991))
(.right true 255000000000000000000000000
(.stop 127 t34540 t33983)
(.stop 127 t34540 t33982))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34543 t33946)
(.stop 63 t34544 t33946))
(.left true 503828125000000000000000000
(.stop 95 t34545 t33946)
(.stop 63 t34546 t33946))))))
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34531 t33972)
(.stop 95 t34532 t33972))
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t34531 t34002)
(.stop 95 t34531 t34003))
(.right false 312500000000000000000000000
(.stop 95 t34532 t34002)
(.stop 95 t34532 t34003))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.stop 127 t34531 t34509)
(.stop 127 t34531 t34510))
(.right false 281250000000000000000000000
(.stop 127 t34532 t34509)
(.stop 127 t34532 t34510)))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34531 t34514)
(.stop 159 t34531 t34513))
(.stop 255 t34532 t33970))))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t34533 t33949)
(.left true 503828125000000000000000000
(.stop 95 t34537 t33949)
(.stop 63 t34538 t33949)))
(.left true 503828125000000000000000000
(.stop 95 t34547 t33948)
(.stop 63 t34548 t33948))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34531 t33978)
(.stop 127 t34532 t33978))
(.left false 812500000000000000000000000
(.stop 159 t34531 t33977)
(.stop 127 t34532 t33977)))
(.left false 812500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34535 t33951)
(.stop 63 t34536 t33951))
(.left true 503828125000000000000000000
(.stop 95 t34537 t33951)
(.stop 63 t34538 t33951))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34531 t34508)
(.stop 127 t34531 t34507))
(.stop 159 t34532 t33954))
(.left false 812500000000000000000000000
(.stop 159 t34531 t33955)
(.stop 127 t34532 t33955)))
(.left true 503828125000000000000000000
(.stop 127 t34547 t33950)
(.stop 63 t34548 t33950)))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 127 t34539 t33972)
(.right false 312500000000000000000000000
(.stop 95 t34539 t34002)
(.stop 95 t34539 t34003)))
(.right true 148750000000000000000000000
(.stop 127 t34540 t33972)
(.right false 312500000000000000000000000
(.stop 95 t34540 t34002)
(.stop 95 t34540 t34003))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t34539 t33969)
(.stop 127 t34540 t33969))
(.left false 937500000000000000000000000
(.stop 127 t34539 t33970)
(.stop 127 t34540 t33970))))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34543 t33949)
(.stop 63 t34544 t33949))
(.left true 503828125000000000000000000
(.stop 95 t34545 t33949)
(.stop 63 t34546 t33949)))
(.left false 937500000000000000000000000
(.stop 159 t34541 t33948)
(.stop 159 t34542 t33948))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t34539 t33978)
(.stop 127 t34540 t33978))
(.left false 937500000000000000000000000
(.stop 127 t34539 t33977)
(.stop 127 t34540 t33977)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34543 t33951)
(.stop 63 t34544 t33951))
(.left true 503828125000000000000000000
(.stop 95 t34545 t33951)
(.stop 63 t34546 t33951))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t34539 t33954)
(.stop 127 t34540 t33954))
(.left false 937500000000000000000000000
(.stop 127 t34539 t33955)
(.stop 127 t34540 t33955)))
(.left false 937500000000000000000000000
(.stop 127 t34541 t33950)
(.stop 127 t34542 t33950)))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 63 t34549 t33943)
(.right false 375000000000000000000000000
(.stop 63 t34549 t33947)
(.stop 63 t34549 t34394)))
(.stop 47 t34550 t34400))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t34551 t33943)
(.stop 47 t34552 t33943))
(.right false 375000000000000000000000000
(.stop 95 t34553 t33947)
(.left true 795078125000000000000000000
(.stop 47 t34551 t34394)
(.stop 47 t34552 t34394))))
(.right false 250000000000000000000000000
(.stop 47 t34554 t33943)
(.stop 47 t34554 t34398)))))
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t34531 t34036)
(.stop 127 t34532 t34036))
(.left false 812500000000000000000000000
(.stop 127 t34531 t34035)
(.stop 127 t34532 t34035)))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34533 t34036)
(.stop 95 t34534 t34036))
(.left true 503828125000000000000000000
(.stop 95 t34547 t34035)
(.stop 63 t34548 t34035))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34531 t34185)
(.stop 95 t34531 t34184))
(.right true 79687500000000000000000000
(.stop 95 t34532 t34185)
(.stop 95 t34532 t34184)))
(.left false 812500000000000000000000000
(.stop 127 t34531 t34061)
(.stop 127 t34532 t34061)))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34533 t34062)
(.stop 95 t34534 t34062))
(.stop 159 t34557 t34061))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t34531 t34178)
(.stop 127 t34532 t34178))
(.left false 812500000000000000000000000
(.stop 191 t34531 t34555)
(.stop 159 t34532 t34555)))
(.left true 503828125000000000000000000
(.stop 127 t34547 t34181)
(.stop 63 t34548 t34181)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 255 t34556 t34169)
(.stop 191 t34556 t34168))
(.left true 503828125000000000000000000
(.stop 127 t34547 t34183)
(.stop 63 t34548 t34183)))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34539 t34187)
(.stop 95 t34539 t34186))
(.right true 79687500000000000000000000
(.stop 95 t34540 t34187)
(.stop 95 t34540 t34186)))
(.left false 937500000000000000000000000
(.stop 127 t34539 t34035)
(.stop 127 t34540 t34035)))
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34541 t34036)
(.stop 95 t34541 t34035))
(.right true 148750000000000000000000000
(.stop 95 t34542 t34036)
(.stop 95 t34542 t34035))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34539 t34185)
(.stop 95 t34539 t34184))
(.right true 79687500000000000000000000
(.stop 95 t34540 t34185)
(.stop 95 t34540 t34184)))
(.left false 937500000000000000000000000
(.stop 95 t34539 t34061)
(.stop 95 t34540 t34061)))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34541 t34062)
(.stop 95 t34542 t34062))
(.left false 937500000000000000000000000
(.stop 95 t34541 t34061)
(.stop 95 t34542 t34061)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t34539 t34178)
(.stop 127 t34540 t34178))
(.left false 937500000000000000000000000
(.stop 127 t34539 t34555)
(.stop 127 t34540 t34555)))
(.left false 937500000000000000000000000
(.stop 127 t34541 t34181)
(.stop 95 t34542 t34181)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t34558 t34169)
(.stop 159 t34558 t34168))
(.left true 503828125000000000000000000
(.stop 127 t34559 t34183)
(.stop 95 t34560 t34183))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t34561 t34422)
(.stop 47 t34562 t34422))
(.left true 795078125000000000000000000
(.stop 63 t34561 t34520)
(.stop 47 t34562 t34520)))
(.stop 31 t34550 t34443))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t34551 t34422)
(.stop 47 t34552 t34422))
(.left true 795078125000000000000000000
(.stop 63 t34551 t34520)
(.stop 47 t34552 t34520)))
(.stop 47 t34554 t34443))))
(.left true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34531 t34204)
(.stop 95 t34531 t34203))
(.right true 79687500000000000000000000
(.stop 95 t34532 t34204)
(.stop 95 t34532 t34203)))
(.stop 159 t34556 t34124))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34533 t34125)
(.stop 95 t34534 t34125))
(.stop 127 t34557 t34124)))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34531 t34207)
(.stop 95 t34531 t34206))
(.right true 79687500000000000000000000
(.stop 95 t34532 t34207)
(.stop 95 t34532 t34206)))
(.left false 812500000000000000000000000
(.stop 95 t34533 t34141)
(.stop 127 t34534 t34141)))
(.left true 412812500000000000000000000
(.stop 159 t34556 t34140)
(.stop 127 t34557 t34140))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t34556 t34197)
(.stop 127 t34556 t34196))
(.left true 503828125000000000000000000
(.stop 95 t34547 t34454)
(.stop 63 t34548 t34454)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34556 t34202)
(.stop 127 t34556 t34201))
(.left true 503828125000000000000000000
(.stop 95 t34547 t34213)
(.stop 63 t34548 t34213)))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34539 t34204)
(.stop 95 t34539 t34203))
(.right true 79687500000000000000000000
(.stop 95 t34540 t34204)
(.stop 95 t34540 t34203)))
(.stop 127 t34558 t34124))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34541 t34125)
(.stop 127 t34542 t34125))
(.stop 159 t34563 t34124)))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t34539 t34207)
(.stop 95 t34539 t34206))
(.right true 79687500000000000000000000
(.stop 95 t34540 t34207)
(.stop 95 t34540 t34206)))
(.left false 937500000000000000000000000
(.stop 127 t34541 t34141)
(.left true 503828125000000000000000000
(.stop 95 t34545 t34141)
(.stop 63 t34546 t34141))))
(.left true 412812500000000000000000000
(.stop 127 t34558 t34140)
(.stop 127 t34563 t34140))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34558 t34197)
(.stop 127 t34558 t34196))
(.left true 503828125000000000000000000
(.stop 95 t34559 t34454)
(.stop 95 t34560 t34454)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34558 t34202)
(.stop 127 t34558 t34201))
(.left true 503828125000000000000000000
(.stop 95 t34559 t34213)
(.stop 95 t34560 t34213))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t34561 t34464)
(.stop 47 t34562 t34464))
(.right true 255000000000000000000000000
(.stop 95 t34549 t34462)
(.stop 63 t34549 t34213)))
(.stop 47 t34550 t34466))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t34551 t34107)
(.stop 47 t34552 t34107))
(.stop 63 t34553 t34454))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t34551 t34462)
(.stop 47 t34552 t34462))
(.stop 63 t34553 t34213)))
(.right false 875000000000000000000000000
(.stop 47 t34554 t34464)
(.stop 47 t34554 t34465)))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t34564 t34400)
(.stop 15 t34565 t34400))
(.left true 2160312500000000000000000000
(.stop 23 t34566 t34400)
(.stop 23 t34567 t34400)))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t34564 t34443)
(.stop 23 t34564 t34466))
(.right false 750000000000000000000000000
(.stop 15 t34565 t34443)
(.stop 15 t34565 t34466)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t34566 t34443)
(.stop 31 t34566 t34466))
(.right false 750000000000000000000000000
(.stop 23 t34567 t34443)
(.stop 23 t34567 t34466)))))
(.left false 875000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t34568 t34400)
(.stop 11 t34569 t34400))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 15 t34568 t34443)
(.stop 15 t34568 t34466))
(.right false 750000000000000000000000000
(.stop 11 t34569 t34443)
(.stop 15 t34569 t34466))))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t34570 t34400)
(.left true 4435703125000000000000000000
(.stop 11 t34571 t34400)
(.stop 11 t34572 t34400)))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 15 t34570 t34443)
(.stop 23 t34570 t34466))
(.right false 750000000000000000000000000
(.left true 4435703125000000000000000000
(.stop 11 t34571 t34443)
(.stop 11 t34572 t34443))
(.left true 4435703125000000000000000000
(.stop 11 t34571 t34466)
(.stop 11 t34572 t34466))))))))))

theorem tree01_ok : Route.test 92 359 65371510652851 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t34573 t34224)
(.right true 412812500000000000000000000
(.stop 63 t34573 t34225)
(.stop 47 t34573 t34227)))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t34392 t34224)
(.stop 47 t34393 t34224))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t34392 t34225)
(.stop 47 t34392 t34227))
(.stop 63 t34393 t34574))))
(.right true 995312500000000000000000000
(.stop 47 t34575 t34233)
(.stop 31 t34575 t34236)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t34397 t34576)
(.stop 31 t34399 t34576))
(.left true 995312500000000000000000000
(.stop 31 t34397 t34577)
(.stop 23 t34399 t34577))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t34390 t34237)
(.stop 47 t34391 t34237))
(.stop 63 t34573 t34240))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t34392 t34238)
(.stop 95 t34392 t34239))
(.stop 47 t34392 t34240))
(.right true 412812500000000000000000000
(.stop 63 t34393 t34237)
(.stop 47 t34393 t34240))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t34390 t34243)
(.stop 95 t34390 t34244))
(.stop 63 t34391 t34241))
(.stop 95 t34573 t34242))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t34395 t34243)
(.stop 95 t34395 t34244))
(.right false 437500000000000000000000000
(.stop 95 t34396 t34243)
(.stop 95 t34396 t34244)))
(.stop 63 t34392 t34242))
(.right true 412812500000000000000000000
(.stop 63 t34393 t34241)
(.stop 47 t34393 t34242)))))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34397 t34578)
(.stop 47 t34397 t34579))
(.stop 31 t34399 t34580)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34575 t34248)
(.stop 47 t34575 t34249))
(.stop 31 t34575 t34250))
(.right true 995312500000000000000000000
(.stop 31 t34581 t34247)
(.stop 23 t34581 t34250)))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t34401 t34228)
(.stop 47 t34401 t34229))
(.stop 63 t34404 t34224))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t34402 t34225)
(.stop 95 t34403 t34225))
(.stop 47 t34401 t34227))
(.right true 412812500000000000000000000
(.stop 63 t34404 t34225)
(.stop 47 t34404 t34227))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t34405 t34228)
(.stop 63 t34405 t34229))
(.right true 412812500000000000000000000
(.stop 63 t34408 t34228)
(.stop 47 t34408 t34229)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t34405 t34231)
(.left false 437500000000000000000000000
(.stop 95 t34406 t34232)
(.stop 95 t34407 t34232)))
(.stop 95 t34408 t34225))
(.left true 412812500000000000000000000
(.stop 63 t34405 t34227)
(.stop 47 t34408 t34227)))))
(.right true 995312500000000000000000000
(.stop 47 t34582 t34233)
(.stop 31 t34582 t34236)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t34417 t34576)
(.stop 47 t34418 t34576))
(.stop 31 t34419 t34576))
(.left true 995312500000000000000000000
(.stop 31 t34583 t34577)
(.stop 23 t34419 t34577))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t34402 t34237)
(.right false 312500000000000000000000000
(.stop 95 t34403 t34238)
(.stop 95 t34403 t34239)))
(.stop 63 t34401 t34240))
(.right true 412812500000000000000000000
(.stop 95 t34404 t34237)
(.stop 47 t34404 t34240)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t34402 t34243)
(.stop 127 t34402 t34244))
(.right false 437500000000000000000000000
(.stop 127 t34403 t34243)
(.left false 343750000000000000000000000
(.stop 127 t34473 t34244)
(.stop 127 t34478 t34244))))
(.stop 63 t34401 t34242))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t34409 t34241)
(.stop 63 t34410 t34241))
(.stop 47 t34404 t34242))))
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34406 t34238)
(.stop 127 t34407 t34238))
(.left false 437500000000000000000000000
(.stop 127 t34406 t34239)
(.stop 191 t34407 t34239)))
(.left true 503828125000000000000000000
(.stop 63 t34411 t34237)
(.stop 47 t34412 t34237)))
(.left true 412812500000000000000000000
(.stop 63 t34405 t34240)
(.stop 47 t34408 t34240)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 437500000000000000000000000
(.stop 191 t34406 t34243)
(.left true 358203125000000000000000000
(.stop 159 t34413 t34244)
(.stop 95 t34414 t34244)))
(.right false 437500000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34407 t34584)
(.stop 95 t34407 t34585))
(.left true 358203125000000000000000000
(.stop 159 t34586 t34244)
(.stop 95 t34587 t34244))))
(.stop 95 t34405 t34242))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34411 t34241)
(.stop 47 t34412 t34241))
(.stop 63 t34408 t34242)))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34582 t34248)
(.stop 47 t34582 t34249))
(.stop 31 t34582 t34250)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t34417 t34580)
(.right false 375000000000000000000000000
(.stop 47 t34418 t34578)
(.stop 47 t34418 t34579)))
(.stop 31 t34419 t34580))
(.left true 995312500000000000000000000
(.stop 47 t34583 t34588)
(.stop 23 t34419 t34588))))))
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t34485 t34589)
(.stop 23 t34486 t34589))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34485 t34580)
(.stop 23 t34485 t34588))
(.stop 23 t34486 t34590)))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34487 t34576)
(.stop 23 t34487 t34577))
(.right true 631250000000000000000000000
(.stop 23 t34487 t34580)
(.stop 23 t34487 t34588)))
(.right false 250000000000000000000000000
(.stop 23 t34488 t34589)
(.stop 23 t34488 t34590))))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t34493 t34589)
(.stop 23 t34493 t34590))
(.right false 250000000000000000000000000
(.stop 15 t34495 t34589)
(.stop 15 t34495 t34590)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t34491 t34589)
(.stop 23 t34491 t34590))
(.right false 250000000000000000000000000
(.stop 15 t34492 t34589)
(.stop 23 t34492 t34590))))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t34591 t34592)
(.stop 23 t34591 t34593))
(.right true 2160312500000000000000000000
(.stop 31 t34594 t34592)
(.stop 23 t34594 t34593)))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t34591 t34273)
(.stop 31 t34594 t34273))
(.left false 250000000000000000000000000
(.stop 23 t34591 t34274)
(.stop 23 t34594 t34274))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t34595 t34279)
(.stop 23 t34595 t34280))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t34591 t34276)
(.stop 15 t34594 t34276))
(.right false 375000000000000000000000000
(.stop 15 t34595 t34596)
(.stop 15 t34595 t34597)))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t34489 t34272)
(.stop 15 t34598 t34272))
(.left false 250000000000000000000000000
(.stop 15 t34489 t34599)
(.stop 15 t34598 t34599)))
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t34490 t34272)
(.stop 15 t34490 t34599))
(.right false 250000000000000000000000000
(.stop 15 t34600 t34272)
(.stop 23 t34600 t34599))))
(.left true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t34489 t34275)
(.stop 15 t34598 t34275))
(.right true 3907812500000000000000000000
(.stop 15 t34601 t34276)
(.stop 15 t34601 t34277)))
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t34490 t34275)
(.stop 15 t34600 t34275))
(.left false 250000000000000000000000000
(.stop 15 t34490 t34602)
(.right true 3907812500000000000000000000
(.stop 11 t34600 t34276)
(.stop 11 t34600 t34277))))))))
(.right false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t34420 t34281)
(.stop 95 t34421 t34281))
(.left false 62500000000000000000000000
(.stop 95 t34420 t34282)
(.stop 95 t34421 t34282)))
(.stop 63 t34391 t34603))
(.left true 412812500000000000000000000
(.stop 63 t34390 t34283)
(.stop 47 t34391 t34283)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t34395 t34281)
(.left false 156250000000000000000000000
(.stop 95 t34430 t34282)
(.left true 358203125000000000000000000
(.stop 95 t34440 t34282)
(.stop 95 t34441 t34282))))
(.right false 562500000000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t34604 t34281)
(.stop 127 t34463 t34281))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34432 t34282)
(.stop 95 t34433 t34282))
(.left true 358203125000000000000000000
(.stop 159 t34434 t34282)
(.stop 95 t34435 t34282)))))
(.stop 63 t34392 t34283))
(.right true 412812500000000000000000000
(.stop 127 t34393 t34603)
(.stop 47 t34393 t34283))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.right false 687500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t34420 t34286)
(.left false 93750000000000000000000000
(.stop 127 t34425 t34286)
(.right false 656250000000000000000000000
(.stop 95 t34605 t34287)
(.stop 127 t34605 t34297))))
(.left false 62500000000000000000000000
(.right false 718750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t34423 t34290)
(.stop 95 t34424 t34290))
(.left true 358203125000000000000000000
(.stop 95 t34423 t34291)
(.stop 95 t34424 t34291)))
(.left false 93750000000000000000000000
(.right false 718750000000000000000000000
(.stop 127 t34425 t34290)
(.left true 358203125000000000000000000
(.stop 95 t34428 t34291)
(.stop 95 t34429 t34291)))
(.right false 718750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t34426 t34290)
(.stop 95 t34427 t34290))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34426 t34294)
(.stop 95 t34426 t34295))
(.stop 95 t34427 t34291))))))
(.stop 95 t34390 t34296))
(.right true 412812500000000000000000000
(.stop 95 t34391 t34315)
(.stop 47 t34391 t34296)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 95 t34438 t34287)
(.stop 95 t34438 t34297))
(.stop 95 t34439 t34286))
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 95 t34440 t34287)
(.stop 127 t34440 t34297))
(.stop 95 t34441 t34286)))
(.left false 156250000000000000000000000
(.right false 718750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34438 t34292)
(.stop 95 t34438 t34293))
(.stop 95 t34439 t34290))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34438 t34294)
(.stop 95 t34438 t34295))
(.stop 95 t34439 t34291)))
(.right false 718750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34440 t34292)
(.stop 95 t34440 t34293))
(.stop 95 t34441 t34290))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34440 t34294)
(.stop 95 t34440 t34295))
(.stop 95 t34441 t34291)))))
(.right false 687500000000000000000000000
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 127 t34432 t34287)
(.stop 255 t34432 t34297))
(.stop 95 t34433 t34286))
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 127 t34434 t34287)
(.right true 358203125000000000000000000
(.stop 127 t34434 t34288)
(.stop 95 t34434 t34289)))
(.stop 95 t34435 t34286)))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34432 t34292)
(.stop 95 t34432 t34293))
(.right true 358203125000000000000000000
(.stop 127 t34432 t34294)
(.stop 95 t34432 t34295)))
(.stop 95 t34433 t34298))
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34434 t34292)
(.stop 95 t34434 t34293))
(.right true 358203125000000000000000000
(.stop 127 t34434 t34294)
(.stop 95 t34434 t34295)))
(.stop 95 t34435 t34298)))))
(.stop 95 t34392 t34296))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t34436 t34315)
(.stop 47 t34437 t34315))
(.stop 63 t34393 t34296)))))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t34397 t34606)
(.stop 47 t34397 t34607))
(.stop 31 t34399 t34608)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t34575 t34311)
(.stop 23 t34575 t34312))
(.right true 995312500000000000000000000
(.stop 47 t34575 t34313)
(.stop 31 t34575 t34314)))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t34581 t34311)
(.stop 23 t34581 t34312))
(.right true 995312500000000000000000000
(.stop 31 t34581 t34313)
(.stop 23 t34581 t34314)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.left false 281250000000000000000000000
(.stop 159 t34467 t34281)
(.left true 358203125000000000000000000
(.stop 127 t34471 t34281)
(.stop 95 t34472 t34281)))
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.stop 255 t34469 t34282)
(.stop 95 t34470 t34282))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34471 t34299)
(.stop 95 t34471 t34300))
(.stop 95 t34472 t34282))))
(.right false 562500000000000000000000000
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34476 t34281)
(.stop 95 t34477 t34281))
(.left true 358203125000000000000000000
(.stop 127 t34474 t34281)
(.stop 95 t34475 t34281)))
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 191 t34476 t34282)
(.stop 95 t34477 t34282))
(.left true 358203125000000000000000000
(.stop 159 t34474 t34282)
(.stop 95 t34475 t34282)))))
(.stop 95 t34401 t34283))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34409 t34603)
(.stop 95 t34410 t34603))
(.stop 63 t34404 t34283)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 127 t34469 t34287)
(.right true 358203125000000000000000000
(.stop 127 t34469 t34288)
(.stop 95 t34469 t34289)))
(.stop 95 t34470 t34286))
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 159 t34471 t34287)
(.stop 159 t34471 t34297))
(.stop 95 t34472 t34286)))
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34469 t34292)
(.stop 95 t34469 t34293))
(.right true 358203125000000000000000000
(.stop 127 t34469 t34294)
(.stop 95 t34469 t34295)))
(.stop 95 t34470 t34298))
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.stop 191 t34471 t34290)
(.stop 191 t34471 t34291))
(.stop 95 t34472 t34298))))
(.right false 687500000000000000000000000
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.right false 656250000000000000000000000
(.stop 127 t34476 t34287)
(.stop 159 t34476 t34297))
(.stop 95 t34477 t34286))
(.left true 358203125000000000000000000
(.stop 159 t34474 t34286)
(.stop 95 t34475 t34286)))
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.right false 718750000000000000000000000
(.stop 159 t34476 t34290)
(.stop 159 t34476 t34291))
(.stop 95 t34477 t34298))
(.left true 358203125000000000000000000
(.stop 191 t34474 t34298)
(.stop 95 t34475 t34298)))))
(.right true 503828125000000000000000000
(.stop 95 t34401 t34309)
(.stop 47 t34401 t34310)))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34409 t34315)
(.stop 95 t34410 t34315))
(.stop 63 t34404 t34296))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.left true 358203125000000000000000000
(.stop 255 t34413 t34281)
(.stop 95 t34414 t34281))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34413 t34299)
(.stop 95 t34413 t34300))
(.stop 95 t34414 t34282)))
(.right false 562500000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t34586 t34281)
(.stop 95 t34587 t34281))
(.left true 358203125000000000000000000
(.stop 159 t34586 t34282)
(.stop 127 t34587 t34282))))
(.stop 95 t34405 t34283))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34411 t34603)
(.stop 47 t34412 t34603))
(.stop 63 t34408 t34283)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t34609 t34286)
(.stop 159 t34610 t34286))
(.stop 127 t34414 t34286))
(.left true 358203125000000000000000000
(.stop 255 t34413 t34298)
(.stop 127 t34414 t34298)))
(.right false 687500000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t34586 t34286)
(.stop 127 t34587 t34286))
(.stop 191 t34407 t34298)))
(.stop 127 t34405 t34296))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34411 t34315)
(.stop 63 t34412 t34315))
(.stop 63 t34408 t34296)))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t34417 t34606)
(.stop 47 t34417 t34607))
(.right false 625000000000000000000000000
(.stop 47 t34418 t34606)
(.stop 47 t34418 t34607)))
(.stop 31 t34419 t34608)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t34582 t34311)
(.stop 23 t34582 t34312))
(.right true 995312500000000000000000000
(.stop 95 t34582 t34313)
(.stop 23 t34582 t34314)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t34583 t34611)
(.stop 23 t34419 t34611))
(.stop 23 t34612 t34613)))))
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 47 t34489 t34608)
(.stop 31 t34489 t34614))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34487 t34608)
(.stop 23 t34487 t34614))
(.right true 631250000000000000000000000
(.stop 15 t34488 t34608)
(.stop 15 t34488 t34614))))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t34493 t34615)
(.stop 23 t34495 t34615))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t34491 t34608)
(.stop 15 t34491 t34614))
(.right true 631250000000000000000000000
(.stop 15 t34492 t34608)
(.stop 11 t34492 t34614))))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t34591 t34616)
(.stop 23 t34591 t34617))
(.right false 625000000000000000000000000
(.stop 23 t34594 t34616)
(.stop 23 t34594 t34617)))
(.right false 625000000000000000000000000
(.stop 23 t34595 t34618)
(.left false 250000000000000000000000000
(.stop 15 t34591 t34619)
(.stop 15 t34594 t34619))))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t34595 t34320)
(.stop 23 t34595 t34321))
(.right false 625000000000000000000000000
(.stop 15 t34595 t34322)
(.left false 250000000000000000000000000
(.stop 11 t34591 t34323)
(.stop 15 t34594 t34323)))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t34489 t34620)
(.right true 2160312500000000000000000000
(.stop 15 t34598 t34316)
(.stop 11 t34598 t34317)))
(.left false 250000000000000000000000000
(.stop 23 t34490 t34620)
(.left true 3907812500000000000000000000
(.stop 11 t34491 t34620)
(.stop 11 t34492 t34620))))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t34489 t34318)
(.stop 11 t34598 t34318))
(.right false 625000000000000000000000000
(.stop 11 t34601 t34322)
(.stop 15 t34601 t34323)))
(.left false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t34490 t34318)
(.stop 11 t34490 t34319))
(.right true 3907812500000000000000000000
(.stop 11 t34600 t34318)
(.right false 625000000000000000000000000
(.stop 11 t34600 t34322)
(.stop 11 t34600 t34323))))))))
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.right false 781250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34423 t34324)
(.stop 95 t34423 t34325))
(.stop 95 t34424 t34339))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34423 t34326)
(.stop 95 t34423 t34327))
(.stop 95 t34424 t34340)))
(.left false 93750000000000000000000000
(.right false 781250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34428 t34324)
(.stop 95 t34428 t34325))
(.stop 95 t34429 t34339))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34428 t34326)
(.stop 95 t34428 t34327))
(.stop 95 t34429 t34340)))
(.right false 781250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34426 t34324)
(.stop 95 t34426 t34325))
(.stop 95 t34427 t34339))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 109375000000000000000000000
(.stop 95 t34451 t34326)
(.stop 127 t34452 t34326))
(.stop 95 t34426 t34327))
(.stop 95 t34427 t34340)))))
(.left false 62500000000000000000000000
(.right false 843750000000000000000000000
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34445 t34362)
(.stop 95 t34447 t34362))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34446 t34328)
(.stop 95 t34446 t34329))
(.stop 95 t34448 t34362)))
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34445 t34330)
(.stop 95 t34445 t34331))
(.stop 95 t34447 t34359))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34446 t34330)
(.stop 95 t34446 t34331))
(.stop 95 t34448 t34359))))
(.right false 843750000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34428 t34328)
(.stop 95 t34428 t34329))
(.stop 95 t34429 t34362))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 109375000000000000000000000
(.stop 127 t34451 t34328)
(.stop 127 t34452 t34328))
(.stop 95 t34426 t34329))
(.stop 95 t34427 t34362)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 859375000000000000000000000
(.stop 127 t34428 t34334)
(.stop 127 t34428 t34335))
(.stop 95 t34428 t34331))
(.stop 95 t34429 t34359))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 859375000000000000000000000
(.left false 109375000000000000000000000
(.stop 127 t34451 t34334)
(.stop 127 t34452 t34334))
(.left false 109375000000000000000000000
(.stop 127 t34451 t34335)
(.stop 127 t34452 t34335)))
(.stop 95 t34426 t34331))
(.stop 95 t34427 t34359))))))
(.stop 95 t34390 t34336))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t34453 t34375)
(.stop 47 t34455 t34375))
(.stop 63 t34391 t34336)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left false 156250000000000000000000000
(.right false 781250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34438 t34324)
(.stop 95 t34438 t34325))
(.stop 95 t34439 t34339))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 140625000000000000000000000
(.stop 127 t34456 t34326)
(.stop 127 t34457 t34326))
(.stop 95 t34438 t34327))
(.stop 95 t34439 t34340)))
(.right false 781250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34440 t34324)
(.stop 95 t34440 t34325))
(.stop 95 t34441 t34339))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t34458 t34326)
(.stop 127 t34459 t34326))
(.stop 95 t34440 t34327))
(.stop 95 t34441 t34340))))
(.left false 156250000000000000000000000
(.right false 843750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 140625000000000000000000000
(.right false 828125000000000000000000000
(.stop 127 t34456 t34332)
(.stop 127 t34456 t34333))
(.right false 828125000000000000000000000
(.stop 127 t34457 t34332)
(.stop 127 t34457 t34333)))
(.stop 95 t34438 t34329))
(.stop 95 t34439 t34362))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 140625000000000000000000000
(.right false 859375000000000000000000000
(.stop 127 t34456 t34334)
(.stop 127 t34456 t34335))
(.right false 859375000000000000000000000
(.stop 127 t34457 t34334)
(.stop 127 t34457 t34335)))
(.stop 95 t34438 t34331))
(.stop 95 t34439 t34359)))
(.right false 843750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 171875000000000000000000000
(.stop 191 t34458 t34328)
(.stop 159 t34459 t34328))
(.stop 95 t34440 t34329))
(.stop 95 t34441 t34362))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 171875000000000000000000000
(.right false 859375000000000000000000000
(.stop 127 t34458 t34334)
(.stop 127 t34458 t34335))
(.stop 159 t34459 t34330))
(.stop 95 t34440 t34331))
(.stop 95 t34441 t34359)))))
(.right false 812500000000000000000000000
(.left false 218750000000000000000000000
(.right false 781250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34432 t34324)
(.stop 95 t34432 t34325))
(.stop 95 t34433 t34339))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 203125000000000000000000000
(.stop 127 t34460 t34326)
(.stop 127 t34461 t34326))
(.stop 95 t34432 t34327))
(.stop 95 t34433 t34340)))
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34434 t34324)
(.stop 95 t34434 t34325))
(.right true 358203125000000000000000000
(.stop 159 t34434 t34326)
(.stop 95 t34434 t34327)))
(.stop 95 t34435 t34360)))
(.left false 218750000000000000000000000
(.right false 843750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 203125000000000000000000000
(.stop 127 t34460 t34328)
(.stop 127 t34461 t34328))
(.stop 95 t34432 t34329))
(.stop 95 t34433 t34362))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.left false 203125000000000000000000000
(.stop 127 t34460 t34330)
(.stop 127 t34461 t34330))
(.stop 95 t34432 t34331))
(.stop 95 t34433 t34359)))
(.right false 843750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34434 t34328)
(.stop 95 t34434 t34329))
(.stop 95 t34435 t34362))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34434 t34330)
(.stop 95 t34434 t34331))
(.stop 95 t34435 t34359))))))
(.right false 812500000000000000000000000
(.stop 63 t34392 t34341)
(.stop 95 t34392 t34342)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34436 t34375)
(.stop 47 t34437 t34375))
(.stop 63 t34393 t34336))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right false 906250000000000000000000000
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34445 t34343)
(.stop 95 t34445 t34344))
(.stop 95 t34447 t34365))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34446 t34343)
(.stop 95 t34446 t34344))
(.stop 95 t34448 t34365)))
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34445 t34345)
(.stop 95 t34445 t34348))
(.stop 95 t34447 t34366))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34446 t34345)
(.stop 95 t34446 t34348))
(.stop 95 t34448 t34366))))
(.right false 906250000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.stop 127 t34428 t34349)
(.stop 127 t34428 t34350))
(.stop 95 t34428 t34344))
(.stop 95 t34429 t34365))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.stop 159 t34426 t34349)
(.stop 127 t34426 t34350))
(.stop 95 t34426 t34344))
(.stop 95 t34427 t34365)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 921875000000000000000000000
(.stop 127 t34428 t34346)
(.stop 127 t34428 t34347))
(.stop 95 t34428 t34348))
(.stop 95 t34429 t34366))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 921875000000000000000000000
(.stop 127 t34426 t34346)
(.stop 127 t34426 t34347))
(.stop 95 t34426 t34348))
(.stop 95 t34427 t34366)))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34445 t34351)
(.stop 95 t34445 t34352))
(.stop 95 t34447 t34357))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34446 t34351)
(.stop 95 t34446 t34352))
(.stop 95 t34448 t34357)))
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34445 t34353)
(.stop 95 t34445 t34354))
(.stop 95 t34447 t34358))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34446 t34353)
(.stop 95 t34446 t34354))
(.stop 95 t34448 t34358))))
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34428 t34351)
(.stop 95 t34428 t34352))
(.stop 95 t34429 t34357))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34426 t34351)
(.stop 95 t34426 t34352))
(.stop 95 t34427 t34357)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34428 t34353)
(.stop 95 t34428 t34354))
(.stop 95 t34429 t34358))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t34426 t34353)
(.stop 95 t34426 t34354))
(.stop 95 t34427 t34358))))))
(.right false 937500000000000000000000000
(.stop 63 t34390 t34355)
(.stop 63 t34390 t34356)))
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34391 t34367)
(.stop 95 t34391 t34368))
(.stop 63 t34391 t34379)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.left false 156250000000000000000000000
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.left false 140625000000000000000000000
(.stop 127 t34456 t34349)
(.stop 127 t34457 t34349))
(.stop 127 t34438 t34350))
(.stop 95 t34438 t34344))
(.stop 95 t34439 t34365))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 921875000000000000000000000
(.stop 127 t34438 t34346)
(.stop 127 t34438 t34347))
(.stop 95 t34438 t34348))
(.stop 95 t34439 t34366)))
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 890625000000000000000000000
(.stop 159 t34440 t34349)
(.stop 127 t34440 t34350))
(.stop 95 t34440 t34344))
(.stop 95 t34441 t34365))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34440 t34345)
(.stop 95 t34440 t34348))
(.stop 95 t34441 t34366))))
(.left false 218750000000000000000000000
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34432 t34343)
(.stop 95 t34432 t34344))
(.stop 95 t34433 t34365))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34432 t34345)
(.stop 95 t34432 t34348))
(.stop 95 t34433 t34366)))
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34434 t34343)
(.stop 95 t34434 t34344))
(.stop 95 t34435 t34365))
(.left true 358203125000000000000000000
(.stop 191 t34434 t34366)
(.stop 95 t34435 t34366)))))
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34438 t34351)
(.stop 95 t34438 t34352))
(.stop 95 t34439 t34357))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34440 t34351)
(.stop 95 t34440 t34352))
(.stop 95 t34441 t34357)))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34438 t34353)
(.stop 95 t34438 t34354))
(.stop 95 t34439 t34358))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34440 t34353)
(.stop 95 t34440 t34354))
(.stop 95 t34441 t34358))))
(.left false 218750000000000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34432 t34351)
(.stop 95 t34432 t34352))
(.stop 95 t34433 t34357))
(.left true 358203125000000000000000000
(.stop 127 t34432 t34358)
(.stop 95 t34433 t34358)))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t34434 t34357)
(.stop 95 t34435 t34357))
(.left true 358203125000000000000000000
(.stop 127 t34434 t34358)
(.stop 95 t34435 t34358))))))
(.right false 937500000000000000000000000
(.stop 95 t34392 t34355)
(.stop 95 t34392 t34356)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34436 t34376)
(.stop 47 t34437 t34376))
(.stop 63 t34393 t34379)))))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t34397 t34621)
(.left false 125000000000000000000000000
(.stop 47 t34442 t34622)
(.stop 47 t34444 t34622)))
(.stop 47 t34399 t34623)))
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t34575 t34371)
(.stop 31 t34575 t34372))
(.right true 995312500000000000000000000
(.stop 31 t34581 t34371)
(.stop 23 t34581 t34372)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.stop 95 t34575 t34373)
(.stop 31 t34575 t34374))
(.right true 995312500000000000000000000
(.stop 47 t34581 t34373)
(.stop 23 t34581 t34374)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34469 t34324)
(.stop 95 t34469 t34325))
(.right true 358203125000000000000000000
(.stop 127 t34469 t34326)
(.stop 95 t34469 t34327)))
(.stop 95 t34470 t34360))
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.stop 191 t34471 t34339)
(.stop 159 t34471 t34340))
(.stop 95 t34472 t34360)))
(.left false 281250000000000000000000000
(.right false 843750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34469 t34328)
(.stop 95 t34469 t34329))
(.stop 95 t34470 t34362))
(.left true 358203125000000000000000000
(.stop 255 t34469 t34359)
(.stop 95 t34470 t34359)))
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 159 t34471 t34362)
(.stop 127 t34471 t34359))
(.stop 95 t34472 t34361))))
(.right false 812500000000000000000000000
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.right false 781250000000000000000000000
(.stop 127 t34476 t34339)
(.stop 127 t34476 t34340))
(.stop 95 t34477 t34360))
(.left true 358203125000000000000000000
(.stop 159 t34474 t34360)
(.stop 95 t34475 t34360)))
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t34476 t34361)
(.stop 95 t34477 t34361))
(.stop 191 t34478 t34361))))
(.right false 812500000000000000000000000
(.stop 95 t34401 t34341)
(.stop 95 t34401 t34342)))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34409 t34375)
(.stop 127 t34410 t34375))
(.stop 63 t34404 t34336)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t34413 t34360)
(.stop 127 t34414 t34360))
(.left true 358203125000000000000000000
(.stop 159 t34413 t34361)
(.stop 127 t34414 t34361)))
(.right false 812500000000000000000000000
(.stop 159 t34407 t34360)
(.stop 127 t34407 t34361)))
(.right true 503828125000000000000000000
(.stop 95 t34405 t34363)
(.stop 63 t34405 t34364)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t34411 t34375)
(.stop 63 t34412 t34375))
(.stop 95 t34408 t34336))))
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.left false 281250000000000000000000000
(.right false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t34469 t34365)
(.stop 95 t34470 t34365))
(.left true 358203125000000000000000000
(.stop 127 t34469 t34366)
(.stop 95 t34470 t34366)))
(.right false 906250000000000000000000000
(.stop 255 t34468 t34365)
(.stop 159 t34468 t34366)))
(.left false 281250000000000000000000000
(.right false 968750000000000000000000000
(.stop 191 t34467 t34357)
(.stop 127 t34467 t34358))
(.right false 968750000000000000000000000
(.stop 127 t34468 t34357)
(.stop 127 t34468 t34358))))
(.right false 937500000000000000000000000
(.left false 343750000000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t34473 t34365)
(.stop 127 t34473 t34366))
(.stop 159 t34478 t34367))
(.left false 343750000000000000000000000
(.stop 159 t34473 t34368)
(.stop 127 t34478 t34368))))
(.right false 937500000000000000000000000
(.stop 95 t34401 t34355)
(.stop 95 t34401 t34356)))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34479 t34376)
(.stop 47 t34480 t34376))
(.left true 503828125000000000000000000
(.stop 95 t34481 t34376)
(.stop 47 t34482 t34376)))
(.stop 95 t34404 t34379)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t34406 t34367)
(.stop 127 t34406 t34368))
(.right false 937500000000000000000000000
(.stop 127 t34407 t34367)
(.stop 127 t34407 t34368)))
(.right false 937500000000000000000000000
(.stop 95 t34405 t34355)
(.stop 95 t34405 t34356)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34483 t34376)
(.stop 95 t34484 t34376))
(.stop 63 t34412 t34376))
(.stop 95 t34408 t34379)))))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t34417 t34621)
(.stop 47 t34418 t34621))
(.left false 375000000000000000000000000
(.stop 47 t34417 t34622)
(.stop 47 t34418 t34622)))
(.right false 875000000000000000000000000
(.stop 31 t34419 t34621)
(.stop 31 t34419 t34622))))
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t34624 t34371)
(.stop 47 t34625 t34371))
(.stop 31 t34582 t34372))
(.right true 995312500000000000000000000
(.stop 47 t34612 t34371)
(.stop 23 t34612 t34372)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t34624 t34373)
(.stop 47 t34625 t34373))
(.stop 31 t34582 t34374))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t34583 t34373)
(.stop 23 t34419 t34373))
(.stop 23 t34612 t34374))))))
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t34489 t34621)
(.stop 23 t34489 t34626))
(.right true 631250000000000000000000000
(.stop 31 t34489 t34622)
(.stop 31 t34489 t34627)))
(.right false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34487 t34621)
(.stop 15 t34487 t34626))
(.stop 31 t34488 t34628))
(.right true 631250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t34487 t34622)
(.stop 15 t34488 t34622))
(.left true 2160312500000000000000000000
(.stop 23 t34487 t34627)
(.stop 15 t34488 t34627)))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t34493 t34628)
(.stop 15 t34495 t34628))
(.left true 3907812500000000000000000000
(.stop 23 t34493 t34629)
(.stop 23 t34495 t34629)))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.stop 23 t34491 t34628)
(.right true 631250000000000000000000000
(.stop 15 t34491 t34622)
(.stop 11 t34491 t34627)))
(.right false 875000000000000000000000000
(.stop 23 t34492 t34628)
(.right true 631250000000000000000000000
(.stop 11 t34492 t34622)
(.stop 11 t34492 t34627)))))))
(.right true 2961250000000000000000000000
(.left true 1505000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t34591 t34380)
(.stop 31 t34594 t34380))
(.left false 250000000000000000000000000
(.stop 23 t34591 t34381)
(.stop 23 t34594 t34381)))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34591 t34382)
(.left true 631250000000000000000000000
(.stop 23 t34582 t34382)
(.stop 15 t34612 t34382)))
(.left false 250000000000000000000000000
(.stop 23 t34591 t34383)
(.left true 631250000000000000000000000
(.stop 15 t34582 t34383)
(.stop 15 t34612 t34383)))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t34489 t34630)
(.stop 23 t34598 t34630))
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 11 t34489 t34382)
(.stop 11 t34489 t34383))
(.right true 2160312500000000000000000000
(.stop 11 t34598 t34382)
(.stop 11 t34598 t34383))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.stop 15 t34490 t34630)
(.right true 2160312500000000000000000000
(.stop 11 t34490 t34382)
(.stop 11 t34490 t34383)))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34491 t34630)
(.stop 11 t34492 t34630))
(.right true 2160312500000000000000000000
(.stop 11 t34600 t34382)
(.stop 11 t34600 t34383))))))
(.left true 1505000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t34591 t34384)
(.stop 15 t34594 t34384))
(.right true 4435703125000000000000000000
(.stop 15 t34595 t34631)
(.stop 15 t34595 t34632)))
(.right true 3907812500000000000000000000
(.right false 937500000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t34591 t34633)
(.stop 15 t34594 t34633))
(.left false 250000000000000000000000000
(.stop 15 t34591 t34634)
(.stop 15 t34594 t34634)))
(.right false 937500000000000000000000000
(.right true 4435703125000000000000000000
(.stop 11 t34595 t34635)
(.stop 11 t34595 t34636))
(.right true 4435703125000000000000000000
(.stop 15 t34595 t34637)
(.stop 15 t34595 t34638)))))
(.right false 875000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t34601 t34384)
(.left false 250000000000000000000000000
(.stop 11 t34489 t34385)
(.stop 11 t34598 t34385)))
(.left false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t34490 t34384)
(.stop 11 t34490 t34385))
(.right true 3907812500000000000000000000
(.stop 11 t34600 t34384)
(.stop 11 t34600 t34385))))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t34489 t34386)
(.stop 11 t34598 t34386))
(.left false 250000000000000000000000000
(.stop 15 t34489 t34389)
(.right false 937500000000000000000000000
(.stop 11 t34598 t34387)
(.stop 11 t34598 t34388))))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t34490 t34386)
(.stop 11 t34600 t34386))
(.left false 250000000000000000000000000
(.stop 15 t34490 t34389)
(.left true 3907812500000000000000000000
(.stop 7 t34491 t34389)
(.stop 7 t34492 t34389)))))))))))
(.right false 500000000000000000000000000
(.left false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34496 t34228)
(.right false 62500000000000000000000000
(.stop 95 t34497 t34252)
(.stop 95 t34497 t34253)))
(.stop 63 t34639 t34229))
(.right true 412812500000000000000000000
(.stop 95 t34498 t34228)
(.stop 47 t34498 t34229)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34496 t34231)
(.stop 95 t34497 t34231))
(.left false 562500000000000000000000000
(.stop 95 t34496 t34232)
(.right false 218750000000000000000000000
(.stop 95 t34497 t34257)
(.stop 127 t34497 t34258))))
(.left true 503828125000000000000000000
(.stop 63 t34499 t34225)
(.stop 47 t34500 t34225)))
(.left true 412812500000000000000000000
(.stop 63 t34639 t34227)
(.stop 47 t34498 t34227))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34501 t34252)
(.stop 95 t34501 t34253))
(.right false 62500000000000000000000000
(.stop 95 t34502 t34252)
(.stop 95 t34502 t34253)))
(.stop 63 t34521 t34229))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t34228)
(.stop 63 t34504 t34228))
(.stop 63 t34519 t34229)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t34501 t34255)
(.stop 95 t34501 t34256))
(.right false 156250000000000000000000000
(.stop 95 t34502 t34255)
(.stop 127 t34502 t34256)))
(.left false 687500000000000000000000000
(.right false 218750000000000000000000000
(.stop 127 t34501 t34257)
(.stop 127 t34501 t34258))
(.right false 218750000000000000000000000
(.stop 127 t34502 t34257)
(.stop 159 t34502 t34258))))
(.left true 503828125000000000000000000
(.stop 95 t34503 t34225)
(.stop 63 t34504 t34225)))
(.left true 412812500000000000000000000
(.stop 63 t34521 t34227)
(.stop 63 t34519 t34227)))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t34640 t34233)
(.stop 47 t34641 t34233))
(.stop 31 t34642 t34236)))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.stop 63 t34515 t34576)
(.stop 31 t34516 t34576))
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t34517 t34224)
(.stop 47 t34517 t34574))
(.stop 31 t34518 t34576)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t34643 t34233)
(.stop 23 t34643 t34236))
(.stop 23 t34644 t34577))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.right false 281250000000000000000000000
(.stop 95 t34496 t34263)
(.stop 127 t34496 t34264))
(.right false 281250000000000000000000000
(.stop 127 t34497 t34263)
(.stop 127 t34497 t34264)))
(.left false 562500000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t34496 t34265)
(.stop 127 t34496 t34266))
(.right false 343750000000000000000000000
(.stop 159 t34497 t34265)
(.stop 159 t34497 t34266))))
(.left true 503828125000000000000000000
(.stop 95 t34499 t34237)
(.stop 47 t34500 t34237)))
(.left true 412812500000000000000000000
(.stop 95 t34639 t34240)
(.stop 63 t34498 t34240)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.right false 281250000000000000000000000
(.stop 159 t34501 t34263)
(.stop 191 t34501 t34264))
(.right false 281250000000000000000000000
(.stop 191 t34502 t34263)
(.right true 358203125000000000000000000
(.stop 127 t34502 t34645)
(.stop 95 t34502 t34646))))
(.left false 687500000000000000000000000
(.right false 343750000000000000000000000
(.stop 191 t34501 t34265)
(.stop 191 t34501 t34266))
(.right false 343750000000000000000000000
(.stop 191 t34502 t34265)
(.stop 159 t34502 t34266))))
(.left true 503828125000000000000000000
(.stop 95 t34503 t34237)
(.stop 63 t34504 t34237)))
(.left true 412812500000000000000000000
(.stop 95 t34521 t34240)
(.stop 63 t34519 t34240))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34496 t34584)
(.stop 95 t34496 t34585))
(.right true 358203125000000000000000000
(.stop 159 t34497 t34584)
(.stop 95 t34497 t34585)))
(.left false 562500000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34496 t34245)
(.stop 95 t34496 t34246))
(.right true 358203125000000000000000000
(.stop 159 t34497 t34245)
(.stop 95 t34497 t34246))))
(.left true 503828125000000000000000000
(.stop 95 t34499 t34241)
(.stop 63 t34500 t34241)))
(.left true 412812500000000000000000000
(.stop 95 t34639 t34242)
(.stop 63 t34498 t34242)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t34501 t34584)
(.stop 95 t34501 t34585))
(.right true 358203125000000000000000000
(.stop 159 t34502 t34584)
(.stop 95 t34502 t34585)))
(.left false 687500000000000000000000000
(.stop 191 t34501 t34244)
(.stop 159 t34502 t34244)))
(.left true 503828125000000000000000000
(.stop 95 t34503 t34241)
(.stop 63 t34504 t34241)))
(.left true 412812500000000000000000000
(.stop 159 t34521 t34242)
(.stop 63 t34519 t34242)))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34642 t34248)
(.stop 63 t34642 t34249))
(.stop 31 t34642 t34250)))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34515 t34578)
(.stop 47 t34515 t34579))
(.stop 31 t34516 t34580))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34517 t34578)
(.stop 63 t34517 t34579))
(.stop 31 t34518 t34580)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t34643 t34247)
(.stop 23 t34643 t34250))
(.stop 23 t34644 t34588)))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t34642 t34272)
(.stop 23 t34647 t34272))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t34642 t34273)
(.stop 23 t34647 t34273))
(.stop 23 t34648 t34274)))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t34648 t34279)
(.stop 15 t34648 t34280))
(.right true 3907812500000000000000000000
(.stop 23 t34648 t34276)
(.stop 23 t34648 t34277)))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t34526 t34589)
(.stop 31 t34527 t34589))
(.left false 625000000000000000000000000
(.stop 31 t34526 t34590)
(.right true 631250000000000000000000000
(.stop 23 t34527 t34580)
(.stop 15 t34527 t34588))))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t34649 t34589)
(.stop 23 t34649 t34590))
(.right false 250000000000000000000000000
(.stop 23 t34650 t34589)
(.stop 23 t34650 t34590))))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t34651 t34589)
(.stop 15 t34651 t34590))
(.right false 250000000000000000000000000
(.stop 15 t34652 t34589)
(.stop 15 t34652 t34590)))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t34529 t34589)
(.stop 15 t34529 t34590))
(.right false 250000000000000000000000000
(.stop 15 t34530 t34589)
(.stop 15 t34530 t34590)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t34653 t34272)
(.left true 2160312500000000000000000000
(.stop 15 t34524 t34599)
(.stop 11 t34525 t34599)))
(.right false 250000000000000000000000000
(.stop 23 t34653 t34275)
(.right true 3907812500000000000000000000
(.stop 11 t34653 t34276)
(.stop 11 t34653 t34277))))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t34528 t34272)
(.stop 11 t34528 t34599))
(.right false 250000000000000000000000000
(.stop 11 t34654 t34272)
(.stop 15 t34654 t34599)))
(.right false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34528 t34275)
(.stop 11 t34654 t34275))
(.left true 3907812500000000000000000000
(.stop 11 t34528 t34602)
(.right true 3907812500000000000000000000
(.stop 11 t34654 t34276)
(.stop 11 t34654 t34277))))))))
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34531 t34252)
(.stop 127 t34531 t34253))
(.right false 62500000000000000000000000
(.stop 95 t34532 t34252)
(.left false 843750000000000000000000000
(.stop 95 t34655 t34253)
(.stop 95 t34656 t34253))))
(.left false 812500000000000000000000000
(.stop 95 t34533 t34228)
(.stop 95 t34534 t34228)))
(.left true 412812500000000000000000000
(.stop 63 t34556 t34229)
(.stop 63 t34557 t34229)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t34531 t34255)
(.stop 127 t34531 t34256))
(.right false 156250000000000000000000000
(.stop 127 t34532 t34255)
(.stop 127 t34532 t34256)))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.stop 159 t34531 t34257)
(.stop 191 t34531 t34258))
(.right false 218750000000000000000000000
(.stop 127 t34532 t34257)
(.stop 159 t34532 t34258))))
(.left false 812500000000000000000000000
(.stop 95 t34533 t34225)
(.stop 127 t34534 t34225)))
(.left true 412812500000000000000000000
(.stop 95 t34556 t34227)
(.stop 63 t34557 t34227))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t34539 t34252)
(.stop 127 t34539 t34253))
(.right false 62500000000000000000000000
(.stop 95 t34540 t34252)
(.stop 95 t34540 t34253)))
(.left false 937500000000000000000000000
(.stop 95 t34541 t34228)
(.stop 95 t34542 t34228)))
(.left true 412812500000000000000000000
(.stop 95 t34558 t34229)
(.stop 63 t34563 t34229)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t34539 t34255)
(.stop 127 t34539 t34256))
(.stop 127 t34540 t34231))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.stop 127 t34539 t34257)
(.stop 127 t34539 t34258))
(.right false 218750000000000000000000000
(.stop 95 t34540 t34257)
(.stop 127 t34540 t34258))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34543 t34225)
(.stop 63 t34544 t34225))
(.left true 503828125000000000000000000
(.stop 95 t34545 t34225)
(.stop 63 t34546 t34225))))
(.left true 412812500000000000000000000
(.stop 95 t34558 t34227)
(.stop 63 t34563 t34227)))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34657 t34233)
(.stop 47 t34658 t34233))
(.stop 31 t34659 t34236)))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t34549 t34224)
(.stop 63 t34549 t34574))
(.stop 31 t34550 t34576))
(.left true 995312500000000000000000000
(.stop 31 t34549 t34577)
(.stop 23 t34550 t34577)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t34551 t34224)
(.stop 47 t34552 t34224))
(.left true 795078125000000000000000000
(.stop 47 t34551 t34574)
(.stop 47 t34552 t34574)))
(.stop 47 t34554 t34576))
(.left true 995312500000000000000000000
(.stop 47 t34553 t34577)
(.stop 23 t34554 t34577)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t34531 t34660)
(.stop 95 t34531 t34661))
(.stop 191 t34531 t34264))
(.right false 281250000000000000000000000
(.stop 159 t34532 t34263)
(.stop 159 t34532 t34264)))
(.left false 812500000000000000000000000
(.right false 343750000000000000000000000
(.stop 159 t34531 t34265)
(.stop 159 t34531 t34266))
(.right false 343750000000000000000000000
(.stop 127 t34532 t34265)
(.stop 127 t34532 t34266))))
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t34533 t34238)
(.stop 95 t34533 t34239))
(.right false 312500000000000000000000000
(.stop 95 t34534 t34238)
(.stop 95 t34534 t34239))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t34556 t34267)
(.stop 95 t34556 t34268))
(.stop 63 t34557 t34240)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.right false 281250000000000000000000000
(.stop 127 t34539 t34263)
(.stop 127 t34539 t34264))
(.stop 159 t34540 t34238))
(.left false 937500000000000000000000000
(.stop 159 t34539 t34239)
(.stop 127 t34540 t34239)))
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t34541 t34238)
(.stop 95 t34541 t34239))
(.right false 312500000000000000000000000
(.stop 95 t34542 t34238)
(.stop 95 t34542 t34239))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t34558 t34267)
(.stop 95 t34558 t34268))
(.stop 95 t34563 t34240))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t34531 t34243)
(.stop 159 t34532 t34243))
(.left false 812500000000000000000000000
(.stop 159 t34531 t34244)
(.stop 127 t34532 t34244)))
(.left true 503828125000000000000000000
(.stop 127 t34547 t34241)
(.stop 63 t34548 t34241)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34556 t34270)
(.stop 47 t34556 t34271))
(.stop 95 t34557 t34242)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t34539 t34243)
(.stop 127 t34540 t34243))
(.left false 937500000000000000000000000
(.stop 127 t34539 t34244)
(.stop 127 t34540 t34244)))
(.left false 937500000000000000000000000
(.stop 127 t34541 t34241)
(.stop 127 t34542 t34241)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34558 t34270)
(.stop 47 t34558 t34271))
(.stop 95 t34563 t34242)))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34657 t34248)
(.stop 47 t34657 t34249))
(.right false 375000000000000000000000000
(.stop 47 t34658 t34248)
(.stop 47 t34658 t34249)))
(.stop 31 t34659 t34250)))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t34549 t34578)
(.stop 63 t34549 t34579))
(.stop 31 t34550 t34580))
(.left true 995312500000000000000000000
(.stop 63 t34549 t34588)
(.stop 23 t34550 t34588)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t34551 t34578)
(.stop 47 t34552 t34578))
(.left true 795078125000000000000000000
(.stop 63 t34551 t34579)
(.stop 47 t34552 t34579)))
(.stop 47 t34554 t34580))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t34553 t34247)
(.stop 23 t34553 t34250))
(.stop 23 t34554 t34588))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t34659 t34592)
(.stop 15 t34659 t34593))
(.left false 875000000000000000000000000
(.stop 23 t34662 t34272)
(.stop 23 t34663 t34272)))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t34659 t34273)
(.stop 15 t34659 t34274))
(.left false 875000000000000000000000000
(.stop 31 t34662 t34599)
(.right true 2160312500000000000000000000
(.stop 23 t34663 t34273)
(.stop 15 t34663 t34274)))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t34659 t34279)
(.stop 15 t34664 t34279))
(.left true 631250000000000000000000000
(.stop 15 t34659 t34280)
(.stop 15 t34664 t34280)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t34659 t34276)
(.stop 15 t34664 t34276))
(.left true 631250000000000000000000000
(.stop 11 t34659 t34277)
(.stop 15 t34664 t34277))))))
(.left true 2961250000000000000000000000
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34564 t34576)
(.stop 15 t34564 t34577))
(.right true 631250000000000000000000000
(.stop 23 t34564 t34580)
(.stop 15 t34564 t34588)))
(.right false 250000000000000000000000000
(.stop 23 t34565 t34589)
(.stop 23 t34565 t34590)))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34566 t34576)
(.stop 23 t34566 t34577))
(.right true 631250000000000000000000000
(.stop 23 t34566 t34580)
(.stop 23 t34566 t34588)))
(.right false 250000000000000000000000000
(.left true 2542578125000000000000000000
(.stop 23 t34665 t34589)
(.stop 15 t34666 t34589))
(.right true 631250000000000000000000000
(.stop 15 t34567 t34580)
(.stop 15 t34567 t34588)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t34667 t34272)
(.stop 23 t34667 t34599))
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t34566 t34272)
(.stop 11 t34567 t34272))
(.left true 2160312500000000000000000000
(.stop 11 t34566 t34599)
(.stop 11 t34567 t34599))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.stop 15 t34667 t34275)
(.left true 2160312500000000000000000000
(.stop 11 t34566 t34275)
(.stop 11 t34567 t34275)))
(.left false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t34667 t34276)
(.stop 11 t34667 t34277))
(.right true 3907812500000000000000000000
(.stop 11 t34668 t34276)
(.stop 11 t34668 t34277))))))
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t34568 t34589)
(.stop 23 t34568 t34590))
(.right false 250000000000000000000000000
(.left true 4435703125000000000000000000
(.stop 11 t34669 t34589)
(.stop 11 t34670 t34589))
(.left true 4435703125000000000000000000
(.stop 11 t34669 t34590)
(.stop 11 t34670 t34590))))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.left true 3416328125000000000000000000
(.stop 15 t34671 t34589)
(.stop 15 t34672 t34589))
(.left true 3416328125000000000000000000
(.stop 15 t34671 t34590)
(.stop 15 t34672 t34590)))
(.left true 4435703125000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t34571 t34589)
(.stop 23 t34571 t34590))
(.left false 937500000000000000000000000
(.stop 23 t34673 t34674)
(.right false 250000000000000000000000000
(.stop 11 t34675 t34589)
(.stop 11 t34675 t34590))))))
(.left false 875000000000000000000000000
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t34568 t34272)
(.stop 11 t34568 t34599))
(.right false 250000000000000000000000000
(.stop 11 t34569 t34272)
(.stop 11 t34569 t34599)))
(.right false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34568 t34275)
(.stop 11 t34569 t34275))
(.left true 3907812500000000000000000000
(.stop 11 t34568 t34602)
(.stop 11 t34569 t34602))))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t34570 t34272)
(.stop 11 t34570 t34599))
(.right false 250000000000000000000000000
(.stop 15 t34676 t34272)
(.left true 4435703125000000000000000000
(.stop 11 t34571 t34599)
(.stop 11 t34572 t34599))))
(.right false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34570 t34275)
(.stop 15 t34676 t34275))
(.left true 3907812500000000000000000000
(.stop 11 t34570 t34602)
(.right true 3907812500000000000000000000
(.stop 7 t34676 t34276)
(.stop 7 t34676 t34277))))))))))
(.right false 750000000000000000000000000
(.left false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t34677 t34281)
(.stop 127 t34678 t34281))
(.stop 191 t34496 t34282))
(.right false 562500000000000000000000000
(.stop 191 t34497 t34281)
(.stop 159 t34497 t34282)))
(.stop 127 t34639 t34283))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34499 t34603)
(.stop 63 t34500 t34603))
(.stop 63 t34498 t34283)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t34496 t34286)
(.stop 127 t34496 t34298))
(.right false 687500000000000000000000000
(.stop 127 t34497 t34286)
(.stop 127 t34497 t34298)))
(.stop 127 t34639 t34296))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34499 t34315)
(.stop 63 t34500 t34315))
(.stop 63 t34498 t34296))))
(.right false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t34501 t34281)
(.stop 127 t34502 t34281))
(.left false 687500000000000000000000000
(.stop 127 t34501 t34282)
(.stop 127 t34502 t34282)))
(.left true 503828125000000000000000000
(.stop 95 t34503 t34603)
(.stop 63 t34504 t34603)))
(.left true 412812500000000000000000000
(.stop 127 t34521 t34283)
(.stop 63 t34519 t34283)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 191 t34521 t34286)
(.stop 159 t34521 t34298))
(.stop 127 t34521 t34296))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t34315)
(.stop 63 t34504 t34315))
(.stop 95 t34519 t34296)))))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t34515 t34606)
(.stop 47 t34515 t34607))
(.stop 31 t34516 t34608))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t34517 t34606)
(.stop 63 t34517 t34607))
(.stop 31 t34518 t34608))))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t34640 t34311)
(.stop 47 t34641 t34311))
(.stop 23 t34642 t34312))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t34640 t34313)
(.stop 47 t34641 t34313))
(.stop 23 t34642 t34314)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t34643 t34611)
(.stop 23 t34644 t34611))
(.stop 31 t34647 t34613))))
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34524 t34608)
(.stop 23 t34524 t34614))
(.left false 625000000000000000000000000
(.stop 23 t34649 t34615)
(.right true 631250000000000000000000000
(.stop 15 t34650 t34608)
(.stop 15 t34650 t34614))))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t34651 t34615)
(.stop 23 t34652 t34615))
(.left false 625000000000000000000000000
(.stop 15 t34529 t34615)
(.right true 631250000000000000000000000
(.stop 11 t34530 t34608)
(.stop 11 t34530 t34614))))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t34642 t34316)
(.stop 23 t34647 t34316))
(.right false 625000000000000000000000000
(.stop 23 t34648 t34618)
(.stop 23 t34648 t34619)))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 15 t34648 t34320)
(.stop 15 t34648 t34321))
(.right false 625000000000000000000000000
(.stop 15 t34648 t34322)
(.stop 15 t34648 t34323))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 15 t34653 t34316)
(.stop 15 t34653 t34317))
(.left true 3907812500000000000000000000
(.stop 15 t34528 t34620)
(.left false 625000000000000000000000000
(.stop 11 t34529 t34620)
(.stop 11 t34530 t34620))))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t34653 t34318)
(.right false 625000000000000000000000000
(.stop 11 t34653 t34322)
(.stop 11 t34653 t34323)))
(.right true 3907812500000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34528 t34318)
(.stop 11 t34654 t34318))
(.left true 3907812500000000000000000000
(.stop 11 t34528 t34319)
(.stop 11 t34654 t34319)))))))
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t34531 t34281)
(.stop 127 t34532 t34281))
(.stop 159 t34556 t34282))
(.left true 503828125000000000000000000
(.stop 127 t34547 t34603)
(.stop 63 t34548 t34603)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34556 t34303)
(.stop 47 t34556 t34304))
(.stop 95 t34557 t34283)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 191 t34558 t34281)
(.stop 127 t34558 t34282))
(.left false 937500000000000000000000000
(.stop 95 t34541 t34603)
(.stop 95 t34542 t34603)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34558 t34303)
(.stop 63 t34558 t34304))
(.stop 95 t34563 t34283))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 255 t34556 t34315)
(.stop 159 t34557 t34315))
(.left true 412812500000000000000000000
(.stop 127 t34556 t34296)
(.stop 95 t34557 t34296)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t34558 t34315)
(.stop 159 t34563 t34315))
(.left true 412812500000000000000000000
(.stop 127 t34558 t34296)
(.stop 95 t34563 t34296)))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34657 t34311)
(.stop 47 t34658 t34311))
(.stop 31 t34659 t34312))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34657 t34313)
(.stop 47 t34658 t34313))
(.stop 31 t34659 t34314))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t34549 t34606)
(.stop 63 t34549 t34607))
(.stop 31 t34550 t34608))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t34553 t34606)
(.stop 95 t34553 t34607))
(.stop 47 t34554 t34608)))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t34549 t34611)
(.stop 23 t34550 t34611))
(.stop 23 t34662 t34613))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t34553 t34679)
(.stop 47 t34553 t34680))
(.stop 31 t34554 t34614)))))
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t34659 t34316)
(.left false 875000000000000000000000000
(.stop 15 t34662 t34316)
(.stop 23 t34663 t34316)))
(.left true 631250000000000000000000000
(.stop 23 t34659 t34317)
(.left false 875000000000000000000000000
(.stop 15 t34662 t34317)
(.stop 15 t34663 t34317))))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t34659 t34320)
(.stop 15 t34664 t34320))
(.left true 631250000000000000000000000
(.stop 11 t34659 t34321)
(.stop 15 t34664 t34321)))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t34659 t34322)
(.stop 11 t34664 t34322))
(.left true 631250000000000000000000000
(.stop 11 t34659 t34323)
(.stop 15 t34664 t34323))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34564 t34608)
(.stop 23 t34564 t34614))
(.right true 631250000000000000000000000
(.stop 15 t34565 t34608)
(.stop 15 t34565 t34614)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34566 t34608)
(.stop 23 t34566 t34614))
(.right true 631250000000000000000000000
(.stop 15 t34567 t34608)
(.stop 15 t34567 t34614))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t34568 t34608)
(.stop 11 t34568 t34614))
(.right true 631250000000000000000000000
(.stop 11 t34569 t34608)
(.stop 11 t34569 t34614)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t34570 t34608)
(.stop 15 t34570 t34614))
(.left true 4435703125000000000000000000
(.right true 631250000000000000000000000
(.stop 11 t34571 t34608)
(.stop 11 t34571 t34614))
(.left false 937500000000000000000000000
(.stop 11 t34673 t34615)
(.stop 15 t34675 t34615))))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t34564 t34620)
(.stop 11 t34565 t34620))
(.left true 2160312500000000000000000000
(.stop 15 t34566 t34620)
(.stop 15 t34567 t34620)))
(.left false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t34667 t34318)
(.stop 15 t34667 t34319))
(.right true 3907812500000000000000000000
(.stop 15 t34668 t34318)
(.right false 625000000000000000000000000
(.stop 11 t34668 t34322)
(.stop 11 t34668 t34323)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34568 t34620)
(.stop 15 t34569 t34620))
(.left true 3907812500000000000000000000
(.right true 2160312500000000000000000000
(.stop 11 t34570 t34316)
(.stop 11 t34570 t34317))
(.right true 2160312500000000000000000000
(.stop 11 t34676 t34316)
(.stop 11 t34676 t34317))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t34568 t34318)
(.stop 7 t34568 t34319))
(.right true 3907812500000000000000000000
(.stop 7 t34569 t34318)
(.stop 7 t34569 t34319)))
(.left true 3907812500000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t34570 t34318)
(.stop 11 t34570 t34319))
(.right true 3907812500000000000000000000
(.stop 11 t34676 t34318)
(.stop 11 t34676 t34319)))))))))
(.left false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34496 t34360)
(.stop 127 t34496 t34361))
(.stop 159 t34497 t34375))
(.stop 127 t34639 t34336))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t34499 t34375)
(.stop 63 t34500 t34375))
(.stop 95 t34498 t34336)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 255 t34521 t34375)
(.stop 127 t34521 t34336))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t34375)
(.stop 63 t34504 t34375))
(.stop 95 t34519 t34336))))
(.left false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 191 t34639 t34367)
(.stop 159 t34639 t34368))
(.stop 159 t34639 t34379))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t34499 t34376)
(.stop 63 t34500 t34376))
(.stop 95 t34498 t34379)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 159 t34521 t34376)
(.stop 127 t34521 t34379))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t34503 t34376)
(.stop 63 t34504 t34376))
(.stop 95 t34519 t34379)))))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t34515 t34621)
(.stop 63 t34515 t34622))
(.stop 47 t34516 t34623))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t34517 t34621)
(.stop 63 t34517 t34622))
(.stop 47 t34518 t34623))))
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t34640 t34371)
(.stop 47 t34641 t34371))
(.stop 31 t34642 t34372))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t34643 t34371)
(.stop 23 t34643 t34372))
(.stop 23 t34644 t34626)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t34640 t34373)
(.stop 63 t34641 t34373))
(.stop 31 t34642 t34374))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t34643 t34373)
(.stop 23 t34644 t34373))
(.stop 23 t34647 t34374)))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34524 t34621)
(.stop 23 t34524 t34626))
(.right true 631250000000000000000000000
(.stop 15 t34525 t34621)
(.stop 15 t34525 t34626)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34524 t34622)
(.stop 23 t34524 t34627))
(.right true 631250000000000000000000000
(.stop 15 t34525 t34622)
(.stop 15 t34525 t34627))))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t34651 t34628)
(.stop 15 t34652 t34628))
(.left false 625000000000000000000000000
(.stop 23 t34651 t34629)
(.right true 631250000000000000000000000
(.stop 11 t34652 t34622)
(.stop 11 t34652 t34627))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.stop 15 t34529 t34628)
(.stop 15 t34529 t34629))
(.right false 875000000000000000000000000
(.stop 23 t34530 t34628)
(.right true 631250000000000000000000000
(.stop 11 t34530 t34622)
(.stop 11 t34530 t34627)))))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t34642 t34380)
(.stop 15 t34647 t34380))
(.stop 31 t34648 t34381))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t34642 t34382)
(.stop 15 t34647 t34382))
(.left true 631250000000000000000000000
(.stop 15 t34642 t34383)
(.stop 15 t34647 t34383))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t34642 t34384)
(.stop 11 t34647 t34384))
(.right true 4435703125000000000000000000
(.stop 11 t34648 t34631)
(.stop 11 t34648 t34632)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t34642 t34386)
(.stop 15 t34647 t34386))
(.right false 937500000000000000000000000
(.right true 4435703125000000000000000000
(.stop 11 t34648 t34635)
(.stop 11 t34648 t34636))
(.right true 4435703125000000000000000000
(.stop 11 t34648 t34637)
(.stop 11 t34648 t34638))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 15 t34653 t34380)
(.stop 11 t34653 t34381))
(.right true 2160312500000000000000000000
(.stop 15 t34653 t34382)
(.stop 11 t34653 t34383)))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34528 t34630)
(.stop 23 t34654 t34630))
(.left true 3907812500000000000000000000
(.right true 2160312500000000000000000000
(.stop 11 t34528 t34382)
(.stop 7 t34528 t34383))
(.right true 2160312500000000000000000000
(.stop 11 t34654 t34382)
(.stop 11 t34654 t34383)))))
(.right false 875000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t34653 t34384)
(.stop 11 t34653 t34385))
(.right true 3907812500000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t34528 t34384)
(.stop 7 t34654 t34384))
(.left true 3907812500000000000000000000
(.stop 7 t34528 t34385)
(.stop 7 t34654 t34385))))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t34653 t34386)
(.left true 2160312500000000000000000000
(.stop 11 t34524 t34389)
(.stop 11 t34525 t34389)))
(.right true 3907812500000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t34528 t34386)
(.stop 7 t34654 t34386))
(.left true 3907812500000000000000000000
(.stop 11 t34528 t34389)
(.stop 11 t34654 t34389))))))))
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 159 t34556 t34375)
(.stop 95 t34556 t34336))
(.right true 412812500000000000000000000
(.stop 127 t34557 t34375)
(.stop 95 t34557 t34336)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t34558 t34375)
(.stop 127 t34563 t34375))
(.left true 412812500000000000000000000
(.stop 95 t34558 t34336)
(.stop 95 t34563 t34336))))
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t34556 t34376)
(.stop 95 t34556 t34379))
(.right true 412812500000000000000000000
(.stop 127 t34557 t34376)
(.stop 95 t34557 t34379)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t34558 t34376)
(.stop 95 t34558 t34379))
(.right true 412812500000000000000000000
(.stop 95 t34563 t34376)
(.stop 95 t34563 t34379)))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t34549 t34621)
(.stop 63 t34549 t34622))
(.right false 875000000000000000000000000
(.stop 31 t34550 t34621)
(.stop 31 t34550 t34622)))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t34553 t34621)
(.stop 95 t34553 t34622))
(.right false 875000000000000000000000000
(.stop 31 t34554 t34621)
(.stop 31 t34554 t34622)))))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34657 t34371)
(.stop 47 t34658 t34371))
(.stop 31 t34659 t34372))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t34657 t34373)
(.stop 63 t34658 t34373))
(.stop 47 t34659 t34374)))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t34662 t34371)
(.stop 23 t34662 t34372))
(.left true 995312500000000000000000000
(.stop 47 t34553 t34626)
(.stop 23 t34554 t34626)))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t34662 t34373)
(.stop 23 t34662 t34374))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t34553 t34373)
(.stop 23 t34554 t34373))
(.stop 23 t34663 t34374))))))
(.left true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34564 t34621)
(.stop 15 t34564 t34626))
(.right true 631250000000000000000000000
(.stop 15 t34565 t34621)
(.stop 11 t34565 t34626)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34564 t34622)
(.stop 15 t34564 t34627))
(.right true 631250000000000000000000000
(.stop 15 t34565 t34622)
(.stop 15 t34565 t34627))))
(.left true 2160312500000000000000000000
(.right false 875000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t34566 t34621)
(.stop 15 t34566 t34626))
(.right true 631250000000000000000000000
(.stop 23 t34566 t34622)
(.stop 15 t34566 t34627)))
(.right false 875000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t34567 t34621)
(.stop 15 t34567 t34626))
(.right true 631250000000000000000000000
(.stop 15 t34567 t34622)
(.stop 15 t34567 t34627)))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.right true 631250000000000000000000000
(.stop 11 t34568 t34621)
(.stop 11 t34568 t34626))
(.right true 631250000000000000000000000
(.stop 11 t34568 t34622)
(.stop 11 t34568 t34627)))
(.right false 875000000000000000000000000
(.right true 631250000000000000000000000
(.stop 11 t34569 t34621)
(.stop 11 t34569 t34626))
(.right true 631250000000000000000000000
(.stop 11 t34569 t34622)
(.stop 11 t34569 t34627))))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t34570 t34621)
(.stop 11 t34570 t34626))
(.right true 631250000000000000000000000
(.stop 15 t34570 t34622)
(.stop 15 t34570 t34627)))
(.right false 875000000000000000000000000
(.left true 4435703125000000000000000000
(.right true 631250000000000000000000000
(.stop 11 t34571 t34621)
(.stop 11 t34571 t34626))
(.right true 631250000000000000000000000
(.stop 11 t34572 t34621)
(.stop 11 t34572 t34626)))
(.right true 631250000000000000000000000
(.stop 15 t34676 t34622)
(.left true 4435703125000000000000000000
(.stop 11 t34571 t34627)
(.stop 11 t34572 t34627))))))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t34659 t34380)
(.stop 31 t34664 t34380))
(.left true 631250000000000000000000000
(.stop 15 t34659 t34381)
(.stop 23 t34664 t34381)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t34659 t34382)
(.left false 875000000000000000000000000
(.stop 15 t34662 t34382)
(.stop 15 t34663 t34382)))
(.left true 631250000000000000000000000
(.stop 15 t34659 t34383)
(.left false 875000000000000000000000000
(.stop 11 t34662 t34383)
(.stop 15 t34663 t34383)))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t34659 t34384)
(.stop 15 t34664 t34384))
(.left true 631250000000000000000000000
(.stop 11 t34659 t34385)
(.left false 875000000000000000000000000
(.stop 11 t34662 t34385)
(.stop 11 t34663 t34385))))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t34659 t34386)
(.left false 875000000000000000000000000
(.stop 11 t34662 t34386)
(.stop 11 t34663 t34386)))
(.left true 631250000000000000000000000
(.right false 937500000000000000000000000
(.stop 11 t34659 t34387)
(.stop 11 t34659 t34388))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 11 t34662 t34387)
(.stop 11 t34662 t34388))
(.right false 937500000000000000000000000
(.stop 11 t34663 t34387)
(.stop 11 t34663 t34388)))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 11 t34667 t34380)
(.stop 11 t34667 t34381))
(.left true 2160312500000000000000000000
(.stop 11 t34566 t34630)
(.stop 11 t34567 t34630)))
(.left false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 11 t34667 t34382)
(.stop 11 t34667 t34383))
(.right true 2160312500000000000000000000
(.stop 15 t34668 t34382)
(.stop 15 t34668 t34383))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34568 t34630)
(.stop 11 t34569 t34630))
(.left true 3907812500000000000000000000
(.stop 11 t34568 t34681)
(.right true 2160312500000000000000000000
(.stop 7 t34569 t34382)
(.stop 7 t34569 t34383))))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t34570 t34630)
(.right true 2160312500000000000000000000
(.stop 7 t34676 t34380)
(.stop 7 t34676 t34381)))
(.left true 3907812500000000000000000000
(.right true 2160312500000000000000000000
(.stop 7 t34570 t34382)
(.stop 7 t34570 t34383))
(.right true 2160312500000000000000000000
(.stop 7 t34676 t34382)
(.stop 7 t34676 t34383))))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t34667 t34384)
(.stop 11 t34668 t34384))
(.left false 875000000000000000000000000
(.stop 11 t34667 t34385)
(.stop 15 t34668 t34385)))
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t34667 t34386)
(.left true 2160312500000000000000000000
(.stop 7 t34566 t34386)
(.stop 7 t34567 t34386)))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 7 t34564 t34389)
(.stop 7 t34565 t34389))
(.left true 2160312500000000000000000000
(.stop 7 t34566 t34389)
(.stop 7 t34567 t34389)))))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t34568 t34384)
(.stop 7 t34569 t34384))
(.left true 3907812500000000000000000000
(.stop 7 t34568 t34385)
(.stop 7 t34569 t34385)))
(.left true 3907812500000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t34570 t34384)
(.stop 7 t34570 t34385))
(.right true 3907812500000000000000000000
(.stop 7 t34676 t34384)
(.stop 7 t34676 t34385))))
(.left false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t34568 t34386)
(.stop 7 t34569 t34386))
(.left true 3907812500000000000000000000
(.stop 7 t34568 t34389)
(.stop 7 t34569 t34389)))
(.right true 3907812500000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t34570 t34386)
(.stop 7 t34676 t34386))
(.left true 3907812500000000000000000000
(.stop 7 t34570 t34389)
(.stop 11 t34676 t34389)))))))))))))

theorem tree00_ok : Route.test 92 359 65371510652851 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R065
