import Subthree.CheckedTree
import Subthree.Sides.Part054
import Subthree.Sides.Part055
import Subthree.Sides.Part061
import Subthree.Sides.Part062
import Subthree.Sides.Part063

/-! All 894 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R010
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,10,0,-49,73085546,51429384234431⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨200,92,0,490⟩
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

def t03001 : Card gx false := ⟨Group061.side03001,Group061.side03001_sound⟩
def t01957 : Card gy true := ⟨Group054.side01957,Group054.side01957_sound⟩
def t03002 : Card gx false := ⟨Group061.side03002,Group061.side03002_sound⟩
def t03003 : Card gx false := ⟨Group061.side03003,Group061.side03003_sound⟩
def t01960 : Card gy true := ⟨Group054.side01960,Group054.side01960_sound⟩
def t01964 : Card gy true := ⟨Group054.side01964,Group054.side01964_sound⟩
def t01965 : Card gy true := ⟨Group054.side01965,Group054.side01965_sound⟩
def t01966 : Card gy true := ⟨Group054.side01966,Group054.side01966_sound⟩
def t03004 : Card gx false := ⟨Group061.side03004,Group061.side03004_sound⟩
def t03005 : Card gx false := ⟨Group061.side03005,Group061.side03005_sound⟩
def t03006 : Card gx false := ⟨Group061.side03006,Group061.side03006_sound⟩
def t03007 : Card gx false := ⟨Group061.side03007,Group061.side03007_sound⟩
def t03008 : Card gx false := ⟨Group061.side03008,Group061.side03008_sound⟩
def t03009 : Card gx false := ⟨Group061.side03009,Group061.side03009_sound⟩
def t01972 : Card gy true := ⟨Group054.side01972,Group054.side01972_sound⟩
def t01973 : Card gy true := ⟨Group055.side01973,Group055.side01973_sound⟩
def t01974 : Card gy true := ⟨Group055.side01974,Group055.side01974_sound⟩
def t03010 : Card gx false := ⟨Group061.side03010,Group061.side03010_sound⟩
def t01976 : Card gy true := ⟨Group055.side01976,Group055.side01976_sound⟩
def t03011 : Card gx false := ⟨Group061.side03011,Group061.side03011_sound⟩
def t03012 : Card gx false := ⟨Group061.side03012,Group061.side03012_sound⟩
def t01979 : Card gy true := ⟨Group055.side01979,Group055.side01979_sound⟩
def t03013 : Card gx false := ⟨Group061.side03013,Group061.side03013_sound⟩
def t01981 : Card gy true := ⟨Group055.side01981,Group055.side01981_sound⟩
def t01985 : Card gy true := ⟨Group055.side01985,Group055.side01985_sound⟩
def t01984 : Card gy true := ⟨Group055.side01984,Group055.side01984_sound⟩
def t03014 : Card gx false := ⟨Group061.side03014,Group061.side03014_sound⟩
def t03015 : Card gx false := ⟨Group061.side03015,Group061.side03015_sound⟩
def t03016 : Card gx false := ⟨Group061.side03016,Group061.side03016_sound⟩
def t01989 : Card gy true := ⟨Group055.side01989,Group055.side01989_sound⟩
def t01991 : Card gy true := ⟨Group055.side01991,Group055.side01991_sound⟩
def t03017 : Card gx false := ⟨Group061.side03017,Group061.side03017_sound⟩
def t03018 : Card gx false := ⟨Group061.side03018,Group061.side03018_sound⟩
def t03019 : Card gx false := ⟨Group061.side03019,Group061.side03019_sound⟩
def t01998 : Card gy true := ⟨Group055.side01998,Group055.side01998_sound⟩
def t03020 : Card gx false := ⟨Group061.side03020,Group061.side03020_sound⟩
def t03021 : Card gx false := ⟨Group061.side03021,Group061.side03021_sound⟩
def t03022 : Card gx false := ⟨Group061.side03022,Group061.side03022_sound⟩
def t03023 : Card gx false := ⟨Group061.side03023,Group061.side03023_sound⟩
def t03024 : Card gx false := ⟨Group061.side03024,Group061.side03024_sound⟩
def t03025 : Card gx false := ⟨Group061.side03025,Group061.side03025_sound⟩
def t01962 : Card gy true := ⟨Group054.side01962,Group054.side01962_sound⟩
def t01963 : Card gy true := ⟨Group054.side01963,Group054.side01963_sound⟩
def t03026 : Card gx false := ⟨Group061.side03026,Group061.side03026_sound⟩
def t03027 : Card gx false := ⟨Group061.side03027,Group061.side03027_sound⟩
def t03028 : Card gx false := ⟨Group061.side03028,Group061.side03028_sound⟩
def t03029 : Card gx false := ⟨Group061.side03029,Group061.side03029_sound⟩
def t01982 : Card gy true := ⟨Group055.side01982,Group055.side01982_sound⟩
def t01983 : Card gy true := ⟨Group055.side01983,Group055.side01983_sound⟩
def t03030 : Card gx false := ⟨Group061.side03030,Group061.side03030_sound⟩
def t02011 : Card gy true := ⟨Group055.side02011,Group055.side02011_sound⟩
def t02016 : Card gy true := ⟨Group055.side02016,Group055.side02016_sound⟩
def t03031 : Card gx false := ⟨Group061.side03031,Group061.side03031_sound⟩
def t03032 : Card gx false := ⟨Group061.side03032,Group061.side03032_sound⟩
def t03033 : Card gx false := ⟨Group061.side03033,Group061.side03033_sound⟩
def t02012 : Card gy true := ⟨Group055.side02012,Group055.side02012_sound⟩
def t03034 : Card gx false := ⟨Group061.side03034,Group061.side03034_sound⟩
def t03035 : Card gx false := ⟨Group061.side03035,Group061.side03035_sound⟩
def t03036 : Card gx false := ⟨Group061.side03036,Group061.side03036_sound⟩
def t03037 : Card gx false := ⟨Group061.side03037,Group061.side03037_sound⟩
def t03038 : Card gx false := ⟨Group061.side03038,Group061.side03038_sound⟩
def t03039 : Card gx false := ⟨Group061.side03039,Group061.side03039_sound⟩
def t03040 : Card gx false := ⟨Group061.side03040,Group061.side03040_sound⟩
def t03041 : Card gx false := ⟨Group061.side03041,Group061.side03041_sound⟩
def t03042 : Card gx false := ⟨Group061.side03042,Group061.side03042_sound⟩
def t03043 : Card gx false := ⟨Group061.side03043,Group061.side03043_sound⟩
def t03044 : Card gx false := ⟨Group061.side03044,Group061.side03044_sound⟩
def t03045 : Card gx false := ⟨Group061.side03045,Group061.side03045_sound⟩
def t03046 : Card gx false := ⟨Group061.side03046,Group061.side03046_sound⟩
def t03047 : Card gx false := ⟨Group061.side03047,Group061.side03047_sound⟩
def t03048 : Card gx false := ⟨Group061.side03048,Group061.side03048_sound⟩
def t03049 : Card gx false := ⟨Group061.side03049,Group061.side03049_sound⟩
def t03050 : Card gx false := ⟨Group061.side03050,Group061.side03050_sound⟩
def t03051 : Card gx false := ⟨Group061.side03051,Group061.side03051_sound⟩
def t03052 : Card gx false := ⟨Group061.side03052,Group061.side03052_sound⟩
def t03053 : Card gx false := ⟨Group061.side03053,Group061.side03053_sound⟩
def t03054 : Card gx false := ⟨Group061.side03054,Group061.side03054_sound⟩
def t03055 : Card gx false := ⟨Group061.side03055,Group061.side03055_sound⟩
def t03056 : Card gx false := ⟨Group061.side03056,Group061.side03056_sound⟩
def t03057 : Card gx false := ⟨Group061.side03057,Group061.side03057_sound⟩
def t03058 : Card gx false := ⟨Group061.side03058,Group061.side03058_sound⟩
def t03059 : Card gx false := ⟨Group061.side03059,Group061.side03059_sound⟩
def t03060 : Card gx false := ⟨Group061.side03060,Group061.side03060_sound⟩
def t03061 : Card gx false := ⟨Group061.side03061,Group061.side03061_sound⟩
def t03062 : Card gx false := ⟨Group061.side03062,Group061.side03062_sound⟩
def t03063 : Card gx false := ⟨Group061.side03063,Group061.side03063_sound⟩
def t03064 : Card gx false := ⟨Group061.side03064,Group061.side03064_sound⟩
def t03065 : Card gx false := ⟨Group061.side03065,Group061.side03065_sound⟩
def t03066 : Card gx false := ⟨Group061.side03066,Group061.side03066_sound⟩
def t03067 : Card gx false := ⟨Group061.side03067,Group061.side03067_sound⟩
def t03068 : Card gx false := ⟨Group061.side03068,Group061.side03068_sound⟩
def t03069 : Card gx false := ⟨Group061.side03069,Group061.side03069_sound⟩
def t03070 : Card gx false := ⟨Group061.side03070,Group061.side03070_sound⟩
def t03071 : Card gx false := ⟨Group061.side03071,Group061.side03071_sound⟩
def t03072 : Card gx false := ⟨Group061.side03072,Group061.side03072_sound⟩
def t03073 : Card gx false := ⟨Group061.side03073,Group061.side03073_sound⟩
def t03074 : Card gx false := ⟨Group061.side03074,Group061.side03074_sound⟩
def t03075 : Card gx false := ⟨Group061.side03075,Group061.side03075_sound⟩
def t03076 : Card gx false := ⟨Group061.side03076,Group061.side03076_sound⟩
def t03077 : Card gx false := ⟨Group061.side03077,Group061.side03077_sound⟩
def t03078 : Card gx false := ⟨Group061.side03078,Group061.side03078_sound⟩
def t03079 : Card gx false := ⟨Group061.side03079,Group061.side03079_sound⟩
def t03080 : Card gx false := ⟨Group061.side03080,Group061.side03080_sound⟩
def t03081 : Card gx false := ⟨Group061.side03081,Group061.side03081_sound⟩
def t03082 : Card gx false := ⟨Group061.side03082,Group061.side03082_sound⟩
def t03083 : Card gx false := ⟨Group061.side03083,Group061.side03083_sound⟩
def t03084 : Card gx false := ⟨Group061.side03084,Group061.side03084_sound⟩
def t03085 : Card gx false := ⟨Group061.side03085,Group061.side03085_sound⟩
def t03086 : Card gx false := ⟨Group061.side03086,Group061.side03086_sound⟩
def t03087 : Card gx false := ⟨Group061.side03087,Group061.side03087_sound⟩
def t03088 : Card gx false := ⟨Group061.side03088,Group061.side03088_sound⟩
def t03089 : Card gx false := ⟨Group061.side03089,Group061.side03089_sound⟩
def t03090 : Card gx false := ⟨Group061.side03090,Group061.side03090_sound⟩
def t03091 : Card gx false := ⟨Group061.side03091,Group061.side03091_sound⟩
def t03092 : Card gx false := ⟨Group061.side03092,Group061.side03092_sound⟩
def t03093 : Card gx false := ⟨Group061.side03093,Group061.side03093_sound⟩
def t03094 : Card gx false := ⟨Group061.side03094,Group061.side03094_sound⟩
def t03095 : Card gx false := ⟨Group061.side03095,Group061.side03095_sound⟩
def t03096 : Card gx false := ⟨Group061.side03096,Group061.side03096_sound⟩
def t03097 : Card gx false := ⟨Group061.side03097,Group061.side03097_sound⟩
def t03098 : Card gx false := ⟨Group061.side03098,Group061.side03098_sound⟩
def t03099 : Card gx false := ⟨Group061.side03099,Group061.side03099_sound⟩
def t03100 : Card gx false := ⟨Group061.side03100,Group061.side03100_sound⟩
def t03101 : Card gx false := ⟨Group061.side03101,Group061.side03101_sound⟩
def t03102 : Card gx false := ⟨Group061.side03102,Group061.side03102_sound⟩
def t03103 : Card gx false := ⟨Group061.side03103,Group061.side03103_sound⟩
def t03104 : Card gx false := ⟨Group061.side03104,Group061.side03104_sound⟩
def t03105 : Card gx false := ⟨Group061.side03105,Group061.side03105_sound⟩
def t03106 : Card gx false := ⟨Group061.side03106,Group061.side03106_sound⟩
def t03107 : Card gx false := ⟨Group061.side03107,Group061.side03107_sound⟩
def t03108 : Card gx false := ⟨Group061.side03108,Group061.side03108_sound⟩
def t03109 : Card gx false := ⟨Group061.side03109,Group061.side03109_sound⟩
def t03110 : Card gx false := ⟨Group061.side03110,Group061.side03110_sound⟩
def t03111 : Card gx false := ⟨Group061.side03111,Group061.side03111_sound⟩
def t03112 : Card gx false := ⟨Group061.side03112,Group061.side03112_sound⟩
def t03113 : Card gx false := ⟨Group061.side03113,Group061.side03113_sound⟩
def t03114 : Card gx false := ⟨Group061.side03114,Group061.side03114_sound⟩
def t03115 : Card gx false := ⟨Group061.side03115,Group061.side03115_sound⟩
def t03116 : Card gx false := ⟨Group061.side03116,Group061.side03116_sound⟩
def t03117 : Card gx false := ⟨Group061.side03117,Group061.side03117_sound⟩
def t03118 : Card gx false := ⟨Group061.side03118,Group061.side03118_sound⟩
def t03119 : Card gx false := ⟨Group061.side03119,Group061.side03119_sound⟩
def t03120 : Card gx false := ⟨Group061.side03120,Group061.side03120_sound⟩
def t03121 : Card gx false := ⟨Group061.side03121,Group061.side03121_sound⟩
def t03122 : Card gx false := ⟨Group061.side03122,Group061.side03122_sound⟩
def t03123 : Card gx false := ⟨Group061.side03123,Group061.side03123_sound⟩
def t03124 : Card gx false := ⟨Group061.side03124,Group061.side03124_sound⟩
def t03125 : Card gx false := ⟨Group061.side03125,Group061.side03125_sound⟩
def t03126 : Card gx false := ⟨Group061.side03126,Group061.side03126_sound⟩
def t03127 : Card gx false := ⟨Group061.side03127,Group061.side03127_sound⟩
def t03128 : Card gx false := ⟨Group061.side03128,Group061.side03128_sound⟩
def t03129 : Card gx false := ⟨Group061.side03129,Group061.side03129_sound⟩
def t03130 : Card gx false := ⟨Group061.side03130,Group061.side03130_sound⟩
def t03131 : Card gx false := ⟨Group061.side03131,Group061.side03131_sound⟩
def t03132 : Card gx false := ⟨Group061.side03132,Group061.side03132_sound⟩
def t03133 : Card gx false := ⟨Group061.side03133,Group061.side03133_sound⟩
def t03134 : Card gx false := ⟨Group061.side03134,Group061.side03134_sound⟩
def t03135 : Card gx false := ⟨Group061.side03135,Group061.side03135_sound⟩
def t03136 : Card gx false := ⟨Group061.side03136,Group061.side03136_sound⟩
def t03137 : Card gx false := ⟨Group061.side03137,Group061.side03137_sound⟩
def t03138 : Card gx false := ⟨Group061.side03138,Group061.side03138_sound⟩
def t03139 : Card gx false := ⟨Group061.side03139,Group061.side03139_sound⟩
def t03140 : Card gx false := ⟨Group061.side03140,Group061.side03140_sound⟩
def t03141 : Card gx false := ⟨Group061.side03141,Group061.side03141_sound⟩
def t03142 : Card gx false := ⟨Group061.side03142,Group061.side03142_sound⟩
def t03143 : Card gx false := ⟨Group061.side03143,Group061.side03143_sound⟩
def t03144 : Card gx false := ⟨Group061.side03144,Group061.side03144_sound⟩
def t03145 : Card gx false := ⟨Group061.side03145,Group061.side03145_sound⟩
def t03146 : Card gx false := ⟨Group061.side03146,Group061.side03146_sound⟩
def t03147 : Card gx false := ⟨Group061.side03147,Group061.side03147_sound⟩
def t03148 : Card gx false := ⟨Group061.side03148,Group061.side03148_sound⟩
def t03149 : Card gx false := ⟨Group061.side03149,Group061.side03149_sound⟩
def t03150 : Card gx false := ⟨Group061.side03150,Group061.side03150_sound⟩
def t03151 : Card gx false := ⟨Group061.side03151,Group061.side03151_sound⟩
def t03152 : Card gx false := ⟨Group061.side03152,Group061.side03152_sound⟩
def t03153 : Card gx false := ⟨Group061.side03153,Group061.side03153_sound⟩
def t03154 : Card gx false := ⟨Group061.side03154,Group061.side03154_sound⟩
def t03155 : Card gx false := ⟨Group061.side03155,Group061.side03155_sound⟩
def t03156 : Card gx false := ⟨Group061.side03156,Group061.side03156_sound⟩
def t03157 : Card gx false := ⟨Group061.side03157,Group061.side03157_sound⟩
def t03158 : Card gx false := ⟨Group061.side03158,Group061.side03158_sound⟩
def t03159 : Card gx false := ⟨Group061.side03159,Group061.side03159_sound⟩
def t03160 : Card gx false := ⟨Group061.side03160,Group061.side03160_sound⟩
def t03161 : Card gx false := ⟨Group061.side03161,Group061.side03161_sound⟩
def t03162 : Card gx false := ⟨Group061.side03162,Group061.side03162_sound⟩
def t03163 : Card gx false := ⟨Group061.side03163,Group061.side03163_sound⟩
def t03164 : Card gx false := ⟨Group061.side03164,Group061.side03164_sound⟩
def t03165 : Card gx false := ⟨Group061.side03165,Group061.side03165_sound⟩
def t03166 : Card gx false := ⟨Group061.side03166,Group061.side03166_sound⟩
def t03167 : Card gx false := ⟨Group061.side03167,Group061.side03167_sound⟩
def t03168 : Card gx false := ⟨Group061.side03168,Group061.side03168_sound⟩
def t03169 : Card gx false := ⟨Group061.side03169,Group061.side03169_sound⟩
def t03170 : Card gx false := ⟨Group061.side03170,Group061.side03170_sound⟩
def t03171 : Card gx false := ⟨Group061.side03171,Group061.side03171_sound⟩
def t03172 : Card gx false := ⟨Group061.side03172,Group061.side03172_sound⟩
def t03173 : Card gx false := ⟨Group061.side03173,Group061.side03173_sound⟩
def t03174 : Card gx false := ⟨Group061.side03174,Group061.side03174_sound⟩
def t03175 : Card gx false := ⟨Group061.side03175,Group061.side03175_sound⟩
def t03176 : Card gx false := ⟨Group061.side03176,Group061.side03176_sound⟩
def t03177 : Card gx false := ⟨Group061.side03177,Group061.side03177_sound⟩
def t03178 : Card gx false := ⟨Group061.side03178,Group061.side03178_sound⟩
def t03179 : Card gx false := ⟨Group061.side03179,Group061.side03179_sound⟩
def t03180 : Card gx false := ⟨Group061.side03180,Group061.side03180_sound⟩
def t03181 : Card gx false := ⟨Group061.side03181,Group061.side03181_sound⟩
def t03182 : Card gx false := ⟨Group061.side03182,Group061.side03182_sound⟩
def t03183 : Card gx false := ⟨Group061.side03183,Group061.side03183_sound⟩
def t03184 : Card gx false := ⟨Group061.side03184,Group061.side03184_sound⟩
def t03185 : Card gx false := ⟨Group061.side03185,Group061.side03185_sound⟩
def t03186 : Card gx false := ⟨Group061.side03186,Group061.side03186_sound⟩
def t03187 : Card gx false := ⟨Group061.side03187,Group061.side03187_sound⟩
def t03188 : Card gx false := ⟨Group061.side03188,Group061.side03188_sound⟩
def t03189 : Card gx false := ⟨Group061.side03189,Group061.side03189_sound⟩
def t03190 : Card gx false := ⟨Group061.side03190,Group061.side03190_sound⟩
def t03191 : Card gx false := ⟨Group061.side03191,Group061.side03191_sound⟩
def t03192 : Card gx false := ⟨Group061.side03192,Group061.side03192_sound⟩
def t03193 : Card gx false := ⟨Group061.side03193,Group061.side03193_sound⟩
def t03194 : Card gx false := ⟨Group061.side03194,Group061.side03194_sound⟩
def t03195 : Card gx false := ⟨Group061.side03195,Group061.side03195_sound⟩
def t03196 : Card gx false := ⟨Group061.side03196,Group061.side03196_sound⟩
def t03197 : Card gx false := ⟨Group061.side03197,Group061.side03197_sound⟩
def t03198 : Card gx false := ⟨Group061.side03198,Group061.side03198_sound⟩
def t03199 : Card gx false := ⟨Group061.side03199,Group061.side03199_sound⟩
def t03200 : Card gx false := ⟨Group061.side03200,Group061.side03200_sound⟩
def t03201 : Card gx false := ⟨Group061.side03201,Group061.side03201_sound⟩
def t03202 : Card gx false := ⟨Group061.side03202,Group061.side03202_sound⟩
def t03203 : Card gx false := ⟨Group061.side03203,Group061.side03203_sound⟩
def t03204 : Card gx false := ⟨Group061.side03204,Group061.side03204_sound⟩
def t03205 : Card gx false := ⟨Group061.side03205,Group061.side03205_sound⟩
def t03206 : Card gx false := ⟨Group061.side03206,Group061.side03206_sound⟩
def t03207 : Card gx false := ⟨Group061.side03207,Group061.side03207_sound⟩
def t03208 : Card gx false := ⟨Group061.side03208,Group061.side03208_sound⟩
def t03209 : Card gx false := ⟨Group061.side03209,Group061.side03209_sound⟩
def t03210 : Card gx false := ⟨Group061.side03210,Group061.side03210_sound⟩
def t03211 : Card gx false := ⟨Group061.side03211,Group061.side03211_sound⟩
def t03212 : Card gx false := ⟨Group061.side03212,Group061.side03212_sound⟩
def t03213 : Card gx false := ⟨Group061.side03213,Group061.side03213_sound⟩
def t03214 : Card gx false := ⟨Group061.side03214,Group061.side03214_sound⟩
def t03215 : Card gx false := ⟨Group061.side03215,Group061.side03215_sound⟩
def t03216 : Card gx false := ⟨Group061.side03216,Group061.side03216_sound⟩
def t03217 : Card gx false := ⟨Group061.side03217,Group061.side03217_sound⟩
def t03218 : Card gx false := ⟨Group061.side03218,Group061.side03218_sound⟩
def t03219 : Card gx false := ⟨Group061.side03219,Group061.side03219_sound⟩
def t03220 : Card gx false := ⟨Group061.side03220,Group061.side03220_sound⟩
def t03221 : Card gx false := ⟨Group061.side03221,Group061.side03221_sound⟩
def t03222 : Card gx false := ⟨Group061.side03222,Group061.side03222_sound⟩
def t03223 : Card gx false := ⟨Group061.side03223,Group061.side03223_sound⟩
def t03224 : Card gx false := ⟨Group061.side03224,Group061.side03224_sound⟩
def t03225 : Card gx false := ⟨Group061.side03225,Group061.side03225_sound⟩
def t03226 : Card gx false := ⟨Group061.side03226,Group061.side03226_sound⟩
def t03227 : Card gx false := ⟨Group061.side03227,Group061.side03227_sound⟩
def t03228 : Card gx false := ⟨Group061.side03228,Group061.side03228_sound⟩
def t03229 : Card gx false := ⟨Group061.side03229,Group061.side03229_sound⟩
def t03230 : Card gx false := ⟨Group061.side03230,Group061.side03230_sound⟩
def t03231 : Card gx false := ⟨Group061.side03231,Group061.side03231_sound⟩
def t03232 : Card gx false := ⟨Group061.side03232,Group061.side03232_sound⟩
def t03233 : Card gx false := ⟨Group061.side03233,Group061.side03233_sound⟩
def t03234 : Card gx false := ⟨Group061.side03234,Group061.side03234_sound⟩
def t03235 : Card gx false := ⟨Group061.side03235,Group061.side03235_sound⟩
def t03236 : Card gx false := ⟨Group062.side03236,Group062.side03236_sound⟩
def t03237 : Card gx false := ⟨Group062.side03237,Group062.side03237_sound⟩
def t03238 : Card gx false := ⟨Group062.side03238,Group062.side03238_sound⟩
def t03239 : Card gx false := ⟨Group062.side03239,Group062.side03239_sound⟩
def t03240 : Card gx false := ⟨Group062.side03240,Group062.side03240_sound⟩
def t03241 : Card gx false := ⟨Group062.side03241,Group062.side03241_sound⟩
def t03242 : Card gx false := ⟨Group062.side03242,Group062.side03242_sound⟩
def t03243 : Card gx false := ⟨Group062.side03243,Group062.side03243_sound⟩
def t03244 : Card gx false := ⟨Group062.side03244,Group062.side03244_sound⟩
def t03245 : Card gx false := ⟨Group062.side03245,Group062.side03245_sound⟩
def t03246 : Card gx false := ⟨Group062.side03246,Group062.side03246_sound⟩
def t03247 : Card gx false := ⟨Group062.side03247,Group062.side03247_sound⟩
def t03248 : Card gx false := ⟨Group062.side03248,Group062.side03248_sound⟩
def t03249 : Card gx false := ⟨Group062.side03249,Group062.side03249_sound⟩
def t03250 : Card gx false := ⟨Group062.side03250,Group062.side03250_sound⟩
def t03251 : Card gx false := ⟨Group062.side03251,Group062.side03251_sound⟩
def t03252 : Card gx false := ⟨Group062.side03252,Group062.side03252_sound⟩
def t03253 : Card gx false := ⟨Group062.side03253,Group062.side03253_sound⟩
def t03254 : Card gx false := ⟨Group062.side03254,Group062.side03254_sound⟩
def t03255 : Card gx false := ⟨Group062.side03255,Group062.side03255_sound⟩
def t03256 : Card gx false := ⟨Group062.side03256,Group062.side03256_sound⟩
def t03257 : Card gx false := ⟨Group062.side03257,Group062.side03257_sound⟩
def t03258 : Card gx false := ⟨Group062.side03258,Group062.side03258_sound⟩
def t03259 : Card gx false := ⟨Group062.side03259,Group062.side03259_sound⟩
def t03260 : Card gx false := ⟨Group062.side03260,Group062.side03260_sound⟩
def t03261 : Card gx false := ⟨Group062.side03261,Group062.side03261_sound⟩
def t03262 : Card gx false := ⟨Group062.side03262,Group062.side03262_sound⟩
def t03263 : Card gx false := ⟨Group062.side03263,Group062.side03263_sound⟩
def t03264 : Card gx false := ⟨Group062.side03264,Group062.side03264_sound⟩
def t03265 : Card gx false := ⟨Group062.side03265,Group062.side03265_sound⟩
def t03266 : Card gx false := ⟨Group062.side03266,Group062.side03266_sound⟩
def t03267 : Card gx false := ⟨Group062.side03267,Group062.side03267_sound⟩
def t03268 : Card gx false := ⟨Group062.side03268,Group062.side03268_sound⟩
def t03269 : Card gx false := ⟨Group062.side03269,Group062.side03269_sound⟩
def t03270 : Card gx false := ⟨Group062.side03270,Group062.side03270_sound⟩
def t03271 : Card gx false := ⟨Group062.side03271,Group062.side03271_sound⟩
def t03272 : Card gx false := ⟨Group062.side03272,Group062.side03272_sound⟩
def t03273 : Card gx false := ⟨Group062.side03273,Group062.side03273_sound⟩
def t03274 : Card gx false := ⟨Group062.side03274,Group062.side03274_sound⟩
def t03275 : Card gx false := ⟨Group062.side03275,Group062.side03275_sound⟩
def t03276 : Card gx false := ⟨Group062.side03276,Group062.side03276_sound⟩
def t03277 : Card gx false := ⟨Group062.side03277,Group062.side03277_sound⟩
def t03278 : Card gx false := ⟨Group062.side03278,Group062.side03278_sound⟩
def t03279 : Card gx false := ⟨Group062.side03279,Group062.side03279_sound⟩
def t03280 : Card gx false := ⟨Group062.side03280,Group062.side03280_sound⟩
def t03281 : Card gx false := ⟨Group062.side03281,Group062.side03281_sound⟩
def t03282 : Card gx false := ⟨Group062.side03282,Group062.side03282_sound⟩
def t03283 : Card gx false := ⟨Group062.side03283,Group062.side03283_sound⟩
def t03284 : Card gx false := ⟨Group062.side03284,Group062.side03284_sound⟩
def t03285 : Card gx false := ⟨Group062.side03285,Group062.side03285_sound⟩
def t03286 : Card gx false := ⟨Group062.side03286,Group062.side03286_sound⟩
def t03287 : Card gx false := ⟨Group062.side03287,Group062.side03287_sound⟩
def t03288 : Card gx false := ⟨Group062.side03288,Group062.side03288_sound⟩
def t03289 : Card gx false := ⟨Group062.side03289,Group062.side03289_sound⟩
def t03290 : Card gx false := ⟨Group062.side03290,Group062.side03290_sound⟩
def t03291 : Card gx false := ⟨Group062.side03291,Group062.side03291_sound⟩
def t03292 : Card gx false := ⟨Group062.side03292,Group062.side03292_sound⟩
def t03293 : Card gx false := ⟨Group062.side03293,Group062.side03293_sound⟩
def t03294 : Card gx false := ⟨Group062.side03294,Group062.side03294_sound⟩
def t03295 : Card gx false := ⟨Group062.side03295,Group062.side03295_sound⟩
def t03296 : Card gx false := ⟨Group062.side03296,Group062.side03296_sound⟩
def t03297 : Card gx false := ⟨Group062.side03297,Group062.side03297_sound⟩
def t03298 : Card gx false := ⟨Group062.side03298,Group062.side03298_sound⟩
def t03299 : Card gx false := ⟨Group062.side03299,Group062.side03299_sound⟩
def t03300 : Card gx false := ⟨Group062.side03300,Group062.side03300_sound⟩
def t03301 : Card gx false := ⟨Group062.side03301,Group062.side03301_sound⟩
def t03302 : Card gx false := ⟨Group062.side03302,Group062.side03302_sound⟩
def t03303 : Card gx false := ⟨Group062.side03303,Group062.side03303_sound⟩
def t03304 : Card gx false := ⟨Group062.side03304,Group062.side03304_sound⟩
def t03305 : Card gx false := ⟨Group062.side03305,Group062.side03305_sound⟩
def t03306 : Card gx false := ⟨Group062.side03306,Group062.side03306_sound⟩
def t03307 : Card gx false := ⟨Group062.side03307,Group062.side03307_sound⟩
def t03308 : Card gx false := ⟨Group062.side03308,Group062.side03308_sound⟩
def t03309 : Card gx false := ⟨Group062.side03309,Group062.side03309_sound⟩
def t03310 : Card gx false := ⟨Group062.side03310,Group062.side03310_sound⟩
def t03311 : Card gx false := ⟨Group062.side03311,Group062.side03311_sound⟩
def t03312 : Card gx false := ⟨Group062.side03312,Group062.side03312_sound⟩
def t03313 : Card gx false := ⟨Group062.side03313,Group062.side03313_sound⟩
def t03314 : Card gx false := ⟨Group062.side03314,Group062.side03314_sound⟩
def t03315 : Card gx false := ⟨Group062.side03315,Group062.side03315_sound⟩
def t03316 : Card gx false := ⟨Group062.side03316,Group062.side03316_sound⟩
def t03317 : Card gx false := ⟨Group062.side03317,Group062.side03317_sound⟩
def t03318 : Card gx false := ⟨Group062.side03318,Group062.side03318_sound⟩
def t03319 : Card gx false := ⟨Group062.side03319,Group062.side03319_sound⟩
def t03320 : Card gx false := ⟨Group062.side03320,Group062.side03320_sound⟩
def t03321 : Card gx false := ⟨Group062.side03321,Group062.side03321_sound⟩
def t03322 : Card gx false := ⟨Group062.side03322,Group062.side03322_sound⟩
def t03323 : Card gx false := ⟨Group062.side03323,Group062.side03323_sound⟩
def t03324 : Card gx false := ⟨Group062.side03324,Group062.side03324_sound⟩
def t03325 : Card gx false := ⟨Group062.side03325,Group062.side03325_sound⟩
def t03326 : Card gx false := ⟨Group062.side03326,Group062.side03326_sound⟩
def t03327 : Card gx false := ⟨Group062.side03327,Group062.side03327_sound⟩
def t03328 : Card gx false := ⟨Group062.side03328,Group062.side03328_sound⟩
def t03329 : Card gx false := ⟨Group062.side03329,Group062.side03329_sound⟩
def t03330 : Card gx false := ⟨Group062.side03330,Group062.side03330_sound⟩
def t03331 : Card gx false := ⟨Group062.side03331,Group062.side03331_sound⟩
def t03332 : Card gx false := ⟨Group062.side03332,Group062.side03332_sound⟩
def t03333 : Card gx false := ⟨Group062.side03333,Group062.side03333_sound⟩
def t03334 : Card gx false := ⟨Group062.side03334,Group062.side03334_sound⟩
def t03335 : Card gx false := ⟨Group062.side03335,Group062.side03335_sound⟩
def t03336 : Card gx false := ⟨Group062.side03336,Group062.side03336_sound⟩
def t03337 : Card gx false := ⟨Group062.side03337,Group062.side03337_sound⟩
def t03338 : Card gx false := ⟨Group062.side03338,Group062.side03338_sound⟩
def t03339 : Card gx false := ⟨Group062.side03339,Group062.side03339_sound⟩
def t03340 : Card gx false := ⟨Group062.side03340,Group062.side03340_sound⟩
def t03341 : Card gx false := ⟨Group062.side03341,Group062.side03341_sound⟩
def t03342 : Card gx false := ⟨Group062.side03342,Group062.side03342_sound⟩
def t03343 : Card gx false := ⟨Group062.side03343,Group062.side03343_sound⟩
def t03344 : Card gx false := ⟨Group062.side03344,Group062.side03344_sound⟩
def t03345 : Card gx false := ⟨Group062.side03345,Group062.side03345_sound⟩
def t03346 : Card gx false := ⟨Group062.side03346,Group062.side03346_sound⟩
def t03347 : Card gx false := ⟨Group062.side03347,Group062.side03347_sound⟩
def t03348 : Card gx false := ⟨Group062.side03348,Group062.side03348_sound⟩
def t03349 : Card gx false := ⟨Group062.side03349,Group062.side03349_sound⟩
def t03350 : Card gx false := ⟨Group062.side03350,Group062.side03350_sound⟩
def t03351 : Card gx false := ⟨Group062.side03351,Group062.side03351_sound⟩
def t03352 : Card gx false := ⟨Group062.side03352,Group062.side03352_sound⟩
def t03353 : Card gx false := ⟨Group062.side03353,Group062.side03353_sound⟩
def t03354 : Card gx false := ⟨Group062.side03354,Group062.side03354_sound⟩
def t03355 : Card gx false := ⟨Group062.side03355,Group062.side03355_sound⟩
def t03356 : Card gx false := ⟨Group062.side03356,Group062.side03356_sound⟩
def t03357 : Card gx false := ⟨Group062.side03357,Group062.side03357_sound⟩
def t03358 : Card gx false := ⟨Group062.side03358,Group062.side03358_sound⟩
def t03359 : Card gx false := ⟨Group062.side03359,Group062.side03359_sound⟩
def t03360 : Card gx false := ⟨Group062.side03360,Group062.side03360_sound⟩
def t03361 : Card gx false := ⟨Group062.side03361,Group062.side03361_sound⟩
def t03362 : Card gx false := ⟨Group062.side03362,Group062.side03362_sound⟩
def t03363 : Card gx false := ⟨Group062.side03363,Group062.side03363_sound⟩
def t03364 : Card gx false := ⟨Group062.side03364,Group062.side03364_sound⟩
def t03365 : Card gx false := ⟨Group062.side03365,Group062.side03365_sound⟩
def t03366 : Card gx false := ⟨Group062.side03366,Group062.side03366_sound⟩
def t03367 : Card gx false := ⟨Group062.side03367,Group062.side03367_sound⟩
def t03368 : Card gx false := ⟨Group062.side03368,Group062.side03368_sound⟩
def t03369 : Card gx false := ⟨Group062.side03369,Group062.side03369_sound⟩
def t03370 : Card gx false := ⟨Group062.side03370,Group062.side03370_sound⟩
def t03371 : Card gx false := ⟨Group062.side03371,Group062.side03371_sound⟩
def t03372 : Card gx false := ⟨Group062.side03372,Group062.side03372_sound⟩
def t03373 : Card gx false := ⟨Group062.side03373,Group062.side03373_sound⟩
def t03374 : Card gx false := ⟨Group062.side03374,Group062.side03374_sound⟩
def t03375 : Card gx false := ⟨Group062.side03375,Group062.side03375_sound⟩
def t03376 : Card gx false := ⟨Group062.side03376,Group062.side03376_sound⟩
def t03377 : Card gx false := ⟨Group062.side03377,Group062.side03377_sound⟩
def t03378 : Card gx false := ⟨Group062.side03378,Group062.side03378_sound⟩
def t03379 : Card gx false := ⟨Group062.side03379,Group062.side03379_sound⟩
def t03380 : Card gx false := ⟨Group062.side03380,Group062.side03380_sound⟩
def t03381 : Card gx false := ⟨Group062.side03381,Group062.side03381_sound⟩
def t03382 : Card gx false := ⟨Group062.side03382,Group062.side03382_sound⟩
def t03383 : Card gx false := ⟨Group062.side03383,Group062.side03383_sound⟩
def t03384 : Card gx false := ⟨Group062.side03384,Group062.side03384_sound⟩
def t03385 : Card gx false := ⟨Group062.side03385,Group062.side03385_sound⟩
def t03386 : Card gx false := ⟨Group062.side03386,Group062.side03386_sound⟩
def t03387 : Card gx false := ⟨Group062.side03387,Group062.side03387_sound⟩
def t03388 : Card gx false := ⟨Group062.side03388,Group062.side03388_sound⟩
def t03389 : Card gx false := ⟨Group062.side03389,Group062.side03389_sound⟩
def t03390 : Card gx false := ⟨Group062.side03390,Group062.side03390_sound⟩
def t03391 : Card gx false := ⟨Group062.side03391,Group062.side03391_sound⟩
def t03392 : Card gx false := ⟨Group062.side03392,Group062.side03392_sound⟩
def t03393 : Card gx false := ⟨Group062.side03393,Group062.side03393_sound⟩
def t03394 : Card gx false := ⟨Group062.side03394,Group062.side03394_sound⟩
def t03395 : Card gx false := ⟨Group062.side03395,Group062.side03395_sound⟩
def t03396 : Card gx false := ⟨Group062.side03396,Group062.side03396_sound⟩
def t03397 : Card gx false := ⟨Group062.side03397,Group062.side03397_sound⟩
def t03398 : Card gx false := ⟨Group062.side03398,Group062.side03398_sound⟩
def t03399 : Card gx false := ⟨Group062.side03399,Group062.side03399_sound⟩
def t03400 : Card gx false := ⟨Group062.side03400,Group062.side03400_sound⟩
def t03401 : Card gx false := ⟨Group062.side03401,Group062.side03401_sound⟩
def t03402 : Card gx false := ⟨Group062.side03402,Group062.side03402_sound⟩
def t03403 : Card gx false := ⟨Group062.side03403,Group062.side03403_sound⟩
def t03404 : Card gx false := ⟨Group062.side03404,Group062.side03404_sound⟩
def t03405 : Card gx false := ⟨Group062.side03405,Group062.side03405_sound⟩
def t03406 : Card gx false := ⟨Group062.side03406,Group062.side03406_sound⟩
def t03407 : Card gx false := ⟨Group062.side03407,Group062.side03407_sound⟩
def t03408 : Card gx false := ⟨Group062.side03408,Group062.side03408_sound⟩
def t03409 : Card gx false := ⟨Group062.side03409,Group062.side03409_sound⟩
def t03410 : Card gx false := ⟨Group062.side03410,Group062.side03410_sound⟩
def t03411 : Card gx false := ⟨Group062.side03411,Group062.side03411_sound⟩
def t03412 : Card gx false := ⟨Group062.side03412,Group062.side03412_sound⟩
def t03413 : Card gx false := ⟨Group062.side03413,Group062.side03413_sound⟩
def t03414 : Card gx false := ⟨Group062.side03414,Group062.side03414_sound⟩
def t03415 : Card gx false := ⟨Group062.side03415,Group062.side03415_sound⟩
def t03416 : Card gx false := ⟨Group062.side03416,Group062.side03416_sound⟩
def t03417 : Card gx false := ⟨Group062.side03417,Group062.side03417_sound⟩
def t03418 : Card gx false := ⟨Group062.side03418,Group062.side03418_sound⟩
def t03419 : Card gx false := ⟨Group062.side03419,Group062.side03419_sound⟩
def t03420 : Card gx false := ⟨Group062.side03420,Group062.side03420_sound⟩
def t03421 : Card gx false := ⟨Group062.side03421,Group062.side03421_sound⟩
def t03422 : Card gx false := ⟨Group062.side03422,Group062.side03422_sound⟩
def t03423 : Card gx false := ⟨Group062.side03423,Group062.side03423_sound⟩
def t03424 : Card gx false := ⟨Group062.side03424,Group062.side03424_sound⟩
def t03425 : Card gx false := ⟨Group062.side03425,Group062.side03425_sound⟩
def t03426 : Card gx false := ⟨Group062.side03426,Group062.side03426_sound⟩
def t03427 : Card gx false := ⟨Group062.side03427,Group062.side03427_sound⟩
def t03428 : Card gx false := ⟨Group062.side03428,Group062.side03428_sound⟩
def t03429 : Card gx false := ⟨Group062.side03429,Group062.side03429_sound⟩
def t03430 : Card gx false := ⟨Group062.side03430,Group062.side03430_sound⟩
def t03431 : Card gx false := ⟨Group062.side03431,Group062.side03431_sound⟩
def t03432 : Card gx false := ⟨Group062.side03432,Group062.side03432_sound⟩
def t03433 : Card gx false := ⟨Group062.side03433,Group062.side03433_sound⟩
def t03434 : Card gx false := ⟨Group062.side03434,Group062.side03434_sound⟩
def t03435 : Card gx false := ⟨Group062.side03435,Group062.side03435_sound⟩
def t03436 : Card gx false := ⟨Group062.side03436,Group062.side03436_sound⟩
def t03437 : Card gx false := ⟨Group062.side03437,Group062.side03437_sound⟩
def t03438 : Card gx false := ⟨Group062.side03438,Group062.side03438_sound⟩
def t03439 : Card gx false := ⟨Group062.side03439,Group062.side03439_sound⟩
def t03440 : Card gx false := ⟨Group062.side03440,Group062.side03440_sound⟩
def t03441 : Card gx false := ⟨Group062.side03441,Group062.side03441_sound⟩
def t03442 : Card gx false := ⟨Group062.side03442,Group062.side03442_sound⟩
def t03443 : Card gx false := ⟨Group062.side03443,Group062.side03443_sound⟩
def t03444 : Card gx false := ⟨Group062.side03444,Group062.side03444_sound⟩
def t03445 : Card gx false := ⟨Group062.side03445,Group062.side03445_sound⟩
def t03446 : Card gx false := ⟨Group062.side03446,Group062.side03446_sound⟩
def t03447 : Card gx false := ⟨Group062.side03447,Group062.side03447_sound⟩
def t03448 : Card gx false := ⟨Group062.side03448,Group062.side03448_sound⟩
def t03449 : Card gx false := ⟨Group062.side03449,Group062.side03449_sound⟩
def t03450 : Card gx false := ⟨Group062.side03450,Group062.side03450_sound⟩
def t03451 : Card gx false := ⟨Group062.side03451,Group062.side03451_sound⟩
def t03452 : Card gx false := ⟨Group062.side03452,Group062.side03452_sound⟩
def t03453 : Card gx false := ⟨Group062.side03453,Group062.side03453_sound⟩
def t03454 : Card gx false := ⟨Group062.side03454,Group062.side03454_sound⟩
def t03455 : Card gx false := ⟨Group062.side03455,Group062.side03455_sound⟩
def t03456 : Card gx false := ⟨Group062.side03456,Group062.side03456_sound⟩
def t03457 : Card gx false := ⟨Group062.side03457,Group062.side03457_sound⟩
def t03458 : Card gx false := ⟨Group062.side03458,Group062.side03458_sound⟩
def t03459 : Card gx false := ⟨Group062.side03459,Group062.side03459_sound⟩
def t03460 : Card gx false := ⟨Group062.side03460,Group062.side03460_sound⟩
def t03461 : Card gx false := ⟨Group062.side03461,Group062.side03461_sound⟩
def t03462 : Card gx false := ⟨Group062.side03462,Group062.side03462_sound⟩
def t03463 : Card gx false := ⟨Group063.side03463,Group063.side03463_sound⟩
def t03464 : Card gx false := ⟨Group063.side03464,Group063.side03464_sound⟩
def t03465 : Card gx false := ⟨Group063.side03465,Group063.side03465_sound⟩
def t03466 : Card gx false := ⟨Group063.side03466,Group063.side03466_sound⟩
def t03467 : Card gx false := ⟨Group063.side03467,Group063.side03467_sound⟩
def t03468 : Card gx false := ⟨Group063.side03468,Group063.side03468_sound⟩
def t03469 : Card gx false := ⟨Group063.side03469,Group063.side03469_sound⟩
def t03470 : Card gx false := ⟨Group063.side03470,Group063.side03470_sound⟩
def t03471 : Card gx false := ⟨Group063.side03471,Group063.side03471_sound⟩
def t03472 : Card gx false := ⟨Group063.side03472,Group063.side03472_sound⟩
def t03473 : Card gx false := ⟨Group063.side03473,Group063.side03473_sound⟩
def t03474 : Card gx false := ⟨Group063.side03474,Group063.side03474_sound⟩
def t03475 : Card gx false := ⟨Group063.side03475,Group063.side03475_sound⟩
def t03476 : Card gx false := ⟨Group063.side03476,Group063.side03476_sound⟩
def t03477 : Card gx false := ⟨Group063.side03477,Group063.side03477_sound⟩
def t03478 : Card gx false := ⟨Group063.side03478,Group063.side03478_sound⟩
def t03479 : Card gx false := ⟨Group063.side03479,Group063.side03479_sound⟩
def t03480 : Card gx false := ⟨Group063.side03480,Group063.side03480_sound⟩
def t03481 : Card gx false := ⟨Group063.side03481,Group063.side03481_sound⟩
def t03482 : Card gx false := ⟨Group063.side03482,Group063.side03482_sound⟩
def t03483 : Card gx false := ⟨Group063.side03483,Group063.side03483_sound⟩
def t03484 : Card gx false := ⟨Group063.side03484,Group063.side03484_sound⟩
def t03485 : Card gx false := ⟨Group063.side03485,Group063.side03485_sound⟩
def t03486 : Card gx false := ⟨Group063.side03486,Group063.side03486_sound⟩
def t03487 : Card gx false := ⟨Group063.side03487,Group063.side03487_sound⟩
def t03488 : Card gx false := ⟨Group063.side03488,Group063.side03488_sound⟩
def t03489 : Card gx false := ⟨Group063.side03489,Group063.side03489_sound⟩
def t03490 : Card gx false := ⟨Group063.side03490,Group063.side03490_sound⟩
def t03491 : Card gx false := ⟨Group063.side03491,Group063.side03491_sound⟩
def t03492 : Card gx false := ⟨Group063.side03492,Group063.side03492_sound⟩
def t03493 : Card gx false := ⟨Group063.side03493,Group063.side03493_sound⟩
def t03494 : Card gx false := ⟨Group063.side03494,Group063.side03494_sound⟩
def t03495 : Card gx false := ⟨Group063.side03495,Group063.side03495_sound⟩
def t03496 : Card gx false := ⟨Group063.side03496,Group063.side03496_sound⟩
def t03497 : Card gx false := ⟨Group063.side03497,Group063.side03497_sound⟩
def t03498 : Card gx false := ⟨Group063.side03498,Group063.side03498_sound⟩
def t03499 : Card gx false := ⟨Group063.side03499,Group063.side03499_sound⟩
def t03500 : Card gx false := ⟨Group063.side03500,Group063.side03500_sound⟩
def t03501 : Card gx false := ⟨Group063.side03501,Group063.side03501_sound⟩
def t03502 : Card gx false := ⟨Group063.side03502,Group063.side03502_sound⟩
def t03503 : Card gx false := ⟨Group063.side03503,Group063.side03503_sound⟩
def t03504 : Card gx false := ⟨Group063.side03504,Group063.side03504_sound⟩
def t03505 : Card gx false := ⟨Group063.side03505,Group063.side03505_sound⟩
def t03506 : Card gx false := ⟨Group063.side03506,Group063.side03506_sound⟩
def t03507 : Card gx false := ⟨Group063.side03507,Group063.side03507_sound⟩
def t03508 : Card gx false := ⟨Group063.side03508,Group063.side03508_sound⟩
def t03509 : Card gx false := ⟨Group063.side03509,Group063.side03509_sound⟩
def t03510 : Card gx false := ⟨Group063.side03510,Group063.side03510_sound⟩
def t03511 : Card gx false := ⟨Group063.side03511,Group063.side03511_sound⟩
def t03512 : Card gx false := ⟨Group063.side03512,Group063.side03512_sound⟩
def t03513 : Card gx false := ⟨Group063.side03513,Group063.side03513_sound⟩
def t03514 : Card gx false := ⟨Group063.side03514,Group063.side03514_sound⟩
def t03515 : Card gx false := ⟨Group063.side03515,Group063.side03515_sound⟩
def t03516 : Card gx false := ⟨Group063.side03516,Group063.side03516_sound⟩
def t03517 : Card gx false := ⟨Group063.side03517,Group063.side03517_sound⟩
def t03518 : Card gx false := ⟨Group063.side03518,Group063.side03518_sound⟩
def t03519 : Card gx false := ⟨Group063.side03519,Group063.side03519_sound⟩
def t03520 : Card gx false := ⟨Group063.side03520,Group063.side03520_sound⟩
def t03521 : Card gx false := ⟨Group063.side03521,Group063.side03521_sound⟩
def t03522 : Card gx false := ⟨Group063.side03522,Group063.side03522_sound⟩
def t03523 : Card gx false := ⟨Group063.side03523,Group063.side03523_sound⟩
def t03524 : Card gx false := ⟨Group063.side03524,Group063.side03524_sound⟩
def t03525 : Card gx false := ⟨Group063.side03525,Group063.side03525_sound⟩
def t03526 : Card gx false := ⟨Group063.side03526,Group063.side03526_sound⟩
def t03527 : Card gx false := ⟨Group063.side03527,Group063.side03527_sound⟩
def t03528 : Card gx false := ⟨Group063.side03528,Group063.side03528_sound⟩
def t03529 : Card gx false := ⟨Group063.side03529,Group063.side03529_sound⟩
def t03530 : Card gx false := ⟨Group063.side03530,Group063.side03530_sound⟩
def t03531 : Card gx false := ⟨Group063.side03531,Group063.side03531_sound⟩
def t03532 : Card gx false := ⟨Group063.side03532,Group063.side03532_sound⟩
def t03533 : Card gx false := ⟨Group063.side03533,Group063.side03533_sound⟩
def t03534 : Card gx false := ⟨Group063.side03534,Group063.side03534_sound⟩
def t03535 : Card gx false := ⟨Group063.side03535,Group063.side03535_sound⟩
def t03536 : Card gx false := ⟨Group063.side03536,Group063.side03536_sound⟩
def t03537 : Card gx false := ⟨Group063.side03537,Group063.side03537_sound⟩
def t03538 : Card gx false := ⟨Group063.side03538,Group063.side03538_sound⟩
def t03539 : Card gx false := ⟨Group063.side03539,Group063.side03539_sound⟩
def t03540 : Card gx false := ⟨Group063.side03540,Group063.side03540_sound⟩
def t03541 : Card gx false := ⟨Group063.side03541,Group063.side03541_sound⟩
def t03542 : Card gx false := ⟨Group063.side03542,Group063.side03542_sound⟩
def t03543 : Card gx false := ⟨Group063.side03543,Group063.side03543_sound⟩
def t03544 : Card gx false := ⟨Group063.side03544,Group063.side03544_sound⟩
def t03545 : Card gx false := ⟨Group063.side03545,Group063.side03545_sound⟩
def t03546 : Card gx false := ⟨Group063.side03546,Group063.side03546_sound⟩
def t03547 : Card gx false := ⟨Group063.side03547,Group063.side03547_sound⟩
def t03548 : Card gx false := ⟨Group063.side03548,Group063.side03548_sound⟩
def t03549 : Card gx false := ⟨Group063.side03549,Group063.side03549_sound⟩
def t03550 : Card gx false := ⟨Group063.side03550,Group063.side03550_sound⟩
def t03551 : Card gx false := ⟨Group063.side03551,Group063.side03551_sound⟩
def t03552 : Card gx false := ⟨Group063.side03552,Group063.side03552_sound⟩
def t03553 : Card gx false := ⟨Group063.side03553,Group063.side03553_sound⟩
def t03554 : Card gx false := ⟨Group063.side03554,Group063.side03554_sound⟩
def t03555 : Card gx false := ⟨Group063.side03555,Group063.side03555_sound⟩
def t03556 : Card gx false := ⟨Group063.side03556,Group063.side03556_sound⟩
def t03557 : Card gx false := ⟨Group063.side03557,Group063.side03557_sound⟩
def t03558 : Card gx false := ⟨Group063.side03558,Group063.side03558_sound⟩
def t03559 : Card gx false := ⟨Group063.side03559,Group063.side03559_sound⟩
def t03560 : Card gx false := ⟨Group063.side03560,Group063.side03560_sound⟩
def t03561 : Card gx false := ⟨Group063.side03561,Group063.side03561_sound⟩
def t03562 : Card gx false := ⟨Group063.side03562,Group063.side03562_sound⟩
def t03563 : Card gx false := ⟨Group063.side03563,Group063.side03563_sound⟩
def t03564 : Card gx false := ⟨Group063.side03564,Group063.side03564_sound⟩
def t03565 : Card gx false := ⟨Group063.side03565,Group063.side03565_sound⟩
def t03566 : Card gx false := ⟨Group063.side03566,Group063.side03566_sound⟩
def t03567 : Card gx false := ⟨Group063.side03567,Group063.side03567_sound⟩
def t03568 : Card gx false := ⟨Group063.side03568,Group063.side03568_sound⟩
def t03569 : Card gx false := ⟨Group063.side03569,Group063.side03569_sound⟩
def t03570 : Card gx false := ⟨Group063.side03570,Group063.side03570_sound⟩
def t03571 : Card gx false := ⟨Group063.side03571,Group063.side03571_sound⟩
def t03572 : Card gx false := ⟨Group063.side03572,Group063.side03572_sound⟩
def t03573 : Card gx false := ⟨Group063.side03573,Group063.side03573_sound⟩
def t03574 : Card gx false := ⟨Group063.side03574,Group063.side03574_sound⟩
def t03575 : Card gx false := ⟨Group063.side03575,Group063.side03575_sound⟩
def t03576 : Card gx false := ⟨Group063.side03576,Group063.side03576_sound⟩
def t03577 : Card gx false := ⟨Group063.side03577,Group063.side03577_sound⟩
def t03578 : Card gx false := ⟨Group063.side03578,Group063.side03578_sound⟩
def t03579 : Card gx false := ⟨Group063.side03579,Group063.side03579_sound⟩
def t03580 : Card gx false := ⟨Group063.side03580,Group063.side03580_sound⟩
def t03581 : Card gx false := ⟨Group063.side03581,Group063.side03581_sound⟩
def t03582 : Card gx false := ⟨Group063.side03582,Group063.side03582_sound⟩
def t03583 : Card gx false := ⟨Group063.side03583,Group063.side03583_sound⟩
def t03584 : Card gx false := ⟨Group063.side03584,Group063.side03584_sound⟩
def t03585 : Card gx false := ⟨Group063.side03585,Group063.side03585_sound⟩
def t03586 : Card gx false := ⟨Group063.side03586,Group063.side03586_sound⟩
def t03587 : Card gx false := ⟨Group063.side03587,Group063.side03587_sound⟩
def t03588 : Card gx false := ⟨Group063.side03588,Group063.side03588_sound⟩
def t03589 : Card gx false := ⟨Group063.side03589,Group063.side03589_sound⟩
def t03590 : Card gx false := ⟨Group063.side03590,Group063.side03590_sound⟩
def t03591 : Card gx false := ⟨Group063.side03591,Group063.side03591_sound⟩
def t03592 : Card gx false := ⟨Group063.side03592,Group063.side03592_sound⟩
def t03593 : Card gx false := ⟨Group063.side03593,Group063.side03593_sound⟩
def t03594 : Card gx false := ⟨Group063.side03594,Group063.side03594_sound⟩
def t03595 : Card gx false := ⟨Group063.side03595,Group063.side03595_sound⟩
def t03596 : Card gx false := ⟨Group063.side03596,Group063.side03596_sound⟩
def t03597 : Card gx false := ⟨Group063.side03597,Group063.side03597_sound⟩
def t03598 : Card gx false := ⟨Group063.side03598,Group063.side03598_sound⟩
def t03599 : Card gx false := ⟨Group063.side03599,Group063.side03599_sound⟩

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
(.stop 47 t03001 t01957)
(.left false 62500000000000000000000000
(.stop 63 t03002 t01957)
(.stop 63 t03003 t01957)))
(.left true 9765625000000000000000000
(.stop 47 t03001 t01960)
(.left false 62500000000000000000000000
(.stop 63 t03002 t01960)
(.stop 63 t03003 t01960))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03001 t01964)
(.left false 62500000000000000000000000
(.stop 63 t03002 t01964)
(.stop 63 t03003 t01964)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 47 t03001 t01965)
(.stop 47 t03001 t01966))
(.right true 23203125000000000000000000
(.stop 63 t03004 t01965)
(.stop 47 t03004 t01966)))))
(.right false 83000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t03005 t01957)
(.stop 47 t03005 t01960))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.left true 32958984375000000000000000
(.stop 47 t03006 t01957)
(.stop 47 t03007 t01957))
(.stop 47 t03008 t01960))
(.right true 6875000000000000000000000
(.stop 63 t03009 t01957)
(.stop 47 t03009 t01960))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03005 t01964)
(.left false 187500000000000000000000000
(.stop 63 t03008 t01964)
(.stop 63 t03009 t01964)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 47 t03005 t01965)
(.stop 47 t03005 t01966))
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 47 t03008 t01965)
(.stop 47 t03008 t01966))
(.right true 23203125000000000000000000
(.stop 47 t03009 t01965)
(.stop 47 t03009 t01966)))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t03001 t01972)
(.right true 23203125000000000000000000
(.stop 47 t03001 t01973)
(.stop 47 t03001 t01974)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t03010 t01976)
(.stop 47 t03011 t01976))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 47 t03012 t01972)
(.stop 47 t03012 t01979))
(.stop 47 t03013 t01976))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03001 t01981)
(.stop 63 t03001 t01985))
(.left false 62500000000000000000000000
(.stop 63 t03002 t01984)
(.left true 32958984375000000000000000
(.stop 63 t03012 t01984)
(.stop 63 t03013 t01984)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t03005 t01972)
(.right true 23203125000000000000000000
(.stop 47 t03005 t01973)
(.stop 47 t03005 t01974)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03008 t01972)
(.left true 32958984375000000000000000
(.stop 47 t03006 t01979)
(.stop 47 t03007 t01979)))
(.right true 6875000000000000000000000
(.stop 63 t03009 t01972)
(.right true 23203125000000000000000000
(.stop 63 t03009 t01973)
(.stop 47 t03009 t01974)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t03005 t01981)
(.stop 63 t03005 t01985))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t03006 t01984)
(.stop 47 t03007 t01984))
(.left true 32958984375000000000000000
(.stop 63 t03014 t01984)
(.stop 47 t03015 t01984)))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t03016 t01989)
(.stop 63 t03016 t01991))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t03017 t01989)
(.stop 47 t03018 t01989))
(.left true 152587890625000000000000000
(.stop 47 t03017 t01991)
(.stop 47 t03018 t01991))))
(.left false 125000000000000000000000000
(.stop 63 t03019 t01998)
(.left true 418701171875000000000000000
(.stop 47 t03020 t01998)
(.stop 47 t03021 t01998)))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03022 t01957)
(.left true 32958984375000000000000000
(.stop 47 t03023 t01957)
(.stop 47 t03024 t01957)))
(.right true 23203125000000000000000000
(.stop 63 t03025 t01962)
(.stop 47 t03025 t01963)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03026 t01957)
(.stop 63 t03027 t01957))
(.right true 23203125000000000000000000
(.stop 47 t03028 t01962)
(.stop 47 t03028 t01963))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03022 t01964)
(.left true 32958984375000000000000000
(.stop 47 t03023 t01964)
(.stop 47 t03024 t01964)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03022 t01965)
(.left true 32958984375000000000000000
(.stop 47 t03023 t01965)
(.stop 47 t03024 t01965)))
(.stop 47 t03025 t01966)))
(.right true 6875000000000000000000000
(.stop 63 t03028 t01964)
(.right true 23203125000000000000000000
(.stop 63 t03028 t01965)
(.stop 47 t03028 t01966)))))
(.left false 375000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03022 t01972)
(.stop 63 t03029 t01972))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03022 t01973)
(.stop 63 t03029 t01973))
(.stop 47 t03025 t01974)))
(.left true 9765625000000000000000000
(.stop 63 t03022 t01984)
(.left true 32958984375000000000000000
(.stop 63 t03023 t01984)
(.stop 63 t03024 t01984))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03028 t01972)
(.right true 23203125000000000000000000
(.stop 63 t03028 t01973)
(.stop 47 t03028 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t03028 t01981)
(.right true 23203125000000000000000000
(.stop 63 t03028 t01982)
(.stop 63 t03028 t01983))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.stop 47 t03030 t02011)
(.stop 47 t03030 t02016))
(.stop 47 t03031 t01989))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 47 t03030 t01976)
(.stop 47 t03030 t01984))
(.stop 47 t03031 t01991)))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 47 t03032 t01957)
(.stop 47 t03032 t01960))
(.stop 47 t03033 t02011))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 47 t03032 t01964)
(.stop 47 t03032 t02012))
(.stop 47 t03033 t02016)))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t03032 t01976)
(.stop 47 t03033 t01976))
(.left true 152587890625000000000000000
(.stop 47 t03032 t01984)
(.stop 47 t03033 t01984)))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t03034 t01998)
(.stop 47 t03035 t01998))
(.left true 418701171875000000000000000
(.stop 47 t03036 t01998)
(.stop 47 t03037 t01998))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t03038 t01998)
(.stop 47 t03039 t01998))
(.left true 889892578125000000000000000
(.stop 47 t03040 t01998)
(.stop 47 t03041 t01998)))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t03042 t01998)
(.stop 47 t03043 t01998))
(.left true 1413116455078125000000000000
(.stop 31 t03044 t01998)
(.stop 47 t03045 t01998)))
(.left false 125000000000000000000000000
(.left true 1856536865234375000000000000
(.left false 62500000000000000000000000
(.stop 47 t03046 t01998)
(.stop 47 t03047 t01998))
(.left false 62500000000000000000000000
(.stop 47 t03048 t01998)
(.stop 47 t03049 t01998)))
(.left true 1856536865234375000000000000
(.left false 187500000000000000000000000
(.stop 47 t03050 t01998)
(.stop 47 t03051 t01998))
(.left false 187500000000000000000000000
(.stop 47 t03052 t01998)
(.left true 1980266571044921875000000000
(.stop 31 t03053 t01998)
(.stop 31 t03054 t01998)))))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t03055 t01998)
(.stop 47 t03056 t01998))
(.left true 889892578125000000000000000
(.stop 47 t03057 t01998)
(.stop 47 t03058 t01998)))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t03059 t01998)
(.stop 47 t03060 t01998))
(.left true 1856536865234375000000000000
(.left false 312500000000000000000000000
(.stop 47 t03061 t01998)
(.stop 47 t03062 t01998))
(.left false 312500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 31 t03063 t01998)
(.stop 47 t03064 t01998))
(.left true 1980266571044921875000000000
(.stop 47 t03065 t01998)
(.stop 47 t03066 t01998)))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t03067 t01998)
(.stop 47 t03068 t01998))
(.left true 1856536865234375000000000000
(.left false 437500000000000000000000000
(.stop 47 t03069 t01998)
(.stop 47 t03070 t01998))
(.left false 437500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 47 t03071 t01998)
(.stop 63 t03072 t01998))
(.left true 1980266571044921875000000000
(.stop 47 t03073 t01998)
(.left false 468750000000000000000000000
(.stop 47 t03074 t01998)
(.stop 47 t03075 t01998)))))))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.left false 125000000000000000000000000
(.left true 2384185791015625000000000000
(.left false 62500000000000000000000000
(.stop 47 t03076 t01998)
(.stop 47 t03077 t01998))
(.left false 62500000000000000000000000
(.stop 31 t03078 t01998)
(.stop 47 t03079 t01998)))
(.left true 2384185791015625000000000000
(.left false 187500000000000000000000000
(.left true 2243976593017578125000000000
(.stop 31 t03080 t01998)
(.stop 31 t03081 t01998))
(.left true 2243976593017578125000000000
(.stop 47 t03082 t01998)
(.stop 31 t03083 t01998)))
(.left false 187500000000000000000000000
(.left true 2530117034912109375000000000
(.stop 31 t03084 t01998)
(.stop 31 t03085 t01998))
(.left true 2530117034912109375000000000
(.stop 31 t03086 t01998)
(.stop 31 t03087 t01998)))))
(.left false 125000000000000000000000000
(.left true 3003387451171875000000000000
(.left false 62500000000000000000000000
(.stop 31 t03088 t01998)
(.stop 31 t03089 t01998))
(.left false 62500000000000000000000000
(.stop 31 t03090 t01998)
(.stop 31 t03091 t01998)))
(.left true 3003387451171875000000000000
(.left false 187500000000000000000000000
(.stop 31 t03092 t01998)
(.left true 2839603424072265625000000000
(.stop 31 t03093 t01998)
(.stop 31 t03094 t01998)))
(.left false 187500000000000000000000000
(.stop 31 t03095 t01998)
(.stop 31 t03096 t01998)))))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.left true 2384185791015625000000000000
(.left false 312500000000000000000000000
(.left true 2243976593017578125000000000
(.stop 47 t03097 t01998)
(.left false 281250000000000000000000000
(.stop 31 t03098 t01998)
(.stop 31 t03099 t01998)))
(.left true 2243976593017578125000000000
(.left false 343750000000000000000000000
(.stop 47 t03100 t01998)
(.stop 47 t03101 t01998))
(.left false 343750000000000000000000000
(.stop 47 t03102 t01998)
(.stop 47 t03103 t01998))))
(.left false 312500000000000000000000000
(.left true 2530117034912109375000000000
(.left false 281250000000000000000000000
(.stop 31 t03104 t01998)
(.stop 31 t03105 t01998))
(.stop 47 t03106 t01998))
(.left true 2530117034912109375000000000
(.left false 343750000000000000000000000
(.stop 47 t03107 t01998)
(.stop 47 t03108 t01998))
(.left false 343750000000000000000000000
(.stop 31 t03109 t01998)
(.stop 47 t03110 t01998)))))
(.left true 2384185791015625000000000000
(.left false 437500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 406250000000000000000000000
(.stop 47 t03111 t01998)
(.right false 166000000000000000000000000
(.stop 47 t03112 t01989)
(.stop 47 t03112 t01991)))
(.left false 406250000000000000000000000
(.left true 2313373088836669921875000000
(.stop 47 t03113 t01998)
(.stop 47 t03114 t01998))
(.left true 2313373088836669921875000000
(.stop 47 t03115 t01998)
(.stop 47 t03116 t01998))))
(.left true 2243976593017578125000000000
(.left false 468750000000000000000000000
(.left true 2175981998443603515625000000
(.stop 47 t03117 t01998)
(.stop 47 t03118 t01998))
(.left true 2175981998443603515625000000
(.stop 47 t03119 t01998)
(.stop 47 t03120 t01998)))
(.left false 468750000000000000000000000
(.left true 2313373088836669921875000000
(.stop 63 t03121 t01998)
(.right false 166000000000000000000000000
(.stop 47 t03122 t01989)
(.stop 47 t03122 t01991)))
(.left true 2313373088836669921875000000
(.right false 166000000000000000000000000
(.stop 47 t03123 t01989)
(.stop 47 t03123 t01991))
(.right false 166000000000000000000000000
(.stop 47 t03124 t01989)
(.stop 47 t03124 t01991))))))
(.left false 437500000000000000000000000
(.left true 2530117034912109375000000000
(.left false 406250000000000000000000000
(.left true 2456429004669189453125000000
(.stop 47 t03125 t01998)
(.stop 47 t03126 t01998))
(.left true 2456429004669189453125000000
(.stop 47 t03127 t01998)
(.stop 47 t03128 t01998)))
(.left false 406250000000000000000000000
(.left true 2605264186859130859375000000
(.stop 31 t03129 t01998)
(.stop 31 t03130 t01998))
(.left true 2605264186859130859375000000
(.stop 47 t03131 t01998)
(.stop 31 t03132 t01998))))
(.left true 2530117034912109375000000000
(.left false 468750000000000000000000000
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.stop 47 t03133 t01989)
(.stop 47 t03133 t01991))
(.right false 166000000000000000000000000
(.stop 47 t03134 t01989)
(.stop 47 t03134 t01991)))
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.stop 47 t03135 t01989)
(.stop 47 t03135 t01991))
(.right false 166000000000000000000000000
(.stop 47 t03136 t01989)
(.stop 47 t03136 t01991))))
(.left false 468750000000000000000000000
(.left true 2605264186859130859375000000
(.stop 47 t03137 t01998)
(.stop 47 t03138 t01998))
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.stop 47 t03139 t01989)
(.stop 47 t03139 t01991))
(.stop 47 t03140 t01998)))))))
(.left false 375000000000000000000000000
(.left true 3003387451171875000000000000
(.left false 312500000000000000000000000
(.left true 2839603424072265625000000000
(.stop 31 t03141 t01998)
(.stop 31 t03142 t01998))
(.left true 2839603424072265625000000000
(.stop 47 t03143 t01998)
(.stop 31 t03144 t01998)))
(.left false 312500000000000000000000000
(.stop 31 t03145 t01998)
(.stop 31 t03146 t01998)))
(.left true 3003387451171875000000000000
(.left false 437500000000000000000000000
(.left true 2839603424072265625000000000
(.left false 406250000000000000000000000
(.stop 31 t03147 t01998)
(.stop 31 t03148 t01998))
(.stop 31 t03149 t01998))
(.left true 2839603424072265625000000000
(.left false 468750000000000000000000000
(.stop 47 t03150 t01998)
(.left true 2759993076324462890625000000
(.stop 47 t03151 t01998)
(.stop 31 t03152 t01998)))
(.left false 468750000000000000000000000
(.stop 31 t03153 t01998)
(.stop 31 t03154 t01998))))
(.left false 437500000000000000000000000
(.left true 3173351287841796875000000000
(.stop 31 t03155 t01998)
(.stop 23 t03156 t01998))
(.left true 3173351287841796875000000000
(.stop 31 t03157 t01998)
(.stop 23 t03158 t01998)))))))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.left false 125000000000000000000000000
(.left true 3721466064453125000000000000
(.stop 31 t03159 t01998)
(.stop 23 t03160 t01998))
(.left true 3721466064453125000000000000
(.stop 31 t03161 t01998)
(.stop 23 t03162 t01998)))
(.left false 125000000000000000000000000
(.left true 4545745849609375000000000000
(.stop 23 t03163 t01998)
(.stop 23 t03164 t01998))
(.left true 4545745849609375000000000000
(.stop 23 t03165 t01998)
(.stop 23 t03166 t01998))))
(.left true 4119873046875000000000000000
(.left false 375000000000000000000000000
(.left true 3721466064453125000000000000
(.left false 312500000000000000000000000
(.stop 23 t03167 t01998)
(.stop 23 t03168 t01998))
(.stop 23 t03169 t01998))
(.left true 3721466064453125000000000000
(.left false 437500000000000000000000000
(.stop 23 t03170 t01998)
(.stop 23 t03171 t01998))
(.left false 437500000000000000000000000
(.stop 23 t03172 t01998)
(.stop 23 t03173 t01998))))
(.left false 375000000000000000000000000
(.left true 4545745849609375000000000000
(.stop 23 t03174 t01998)
(.stop 23 t03175 t01998))
(.left true 4545745849609375000000000000
(.stop 23 t03176 t01998)
(.stop 23 t03177 t01998))))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t03178 t01957)
(.stop 63 t03179 t01957))
(.right true 23203125000000000000000000
(.stop 63 t03180 t01962)
(.stop 47 t03180 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t03180 t01964)
(.right true 23203125000000000000000000
(.stop 63 t03180 t01965)
(.stop 47 t03180 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03180 t01972)
(.right true 23203125000000000000000000
(.stop 63 t03180 t01973)
(.stop 47 t03180 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t03180 t01981)
(.right true 23203125000000000000000000
(.stop 63 t03180 t01982)
(.stop 63 t03180 t01983)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03181 t01957)
(.stop 47 t03181 t01960))
(.right true 6875000000000000000000000
(.stop 63 t03182 t01957)
(.stop 47 t03182 t01960)))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03181 t01964)
(.left true 152587890625000000000000000
(.stop 47 t03183 t02012)
(.stop 47 t03184 t02012)))
(.right true 6875000000000000000000000
(.stop 63 t03182 t01964)
(.right true 23203125000000000000000000
(.stop 47 t03182 t01965)
(.stop 47 t03182 t01966)))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t03183 t01976)
(.stop 47 t03184 t01976))
(.right true 6875000000000000000000000
(.stop 63 t03182 t01972)
(.left true 152587890625000000000000000
(.stop 47 t03185 t01979)
(.stop 47 t03186 t01979))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t03183 t01984)
(.stop 47 t03184 t01984))
(.left true 152587890625000000000000000
(.stop 47 t03185 t01984)
(.stop 47 t03186 t01984)))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t03187 t01989)
(.stop 47 t03188 t01989))
(.left true 418701171875000000000000000
(.stop 47 t03187 t01991)
(.stop 47 t03188 t01991)))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t03189 t01989)
(.stop 47 t03190 t01989))
(.left true 418701171875000000000000000
(.stop 47 t03189 t01991)
(.stop 47 t03190 t01991))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03191 t01957)
(.stop 47 t03191 t01960))
(.right true 6875000000000000000000000
(.stop 63 t03191 t01964)
(.right true 23203125000000000000000000
(.stop 47 t03191 t01965)
(.stop 47 t03191 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03191 t01972)
(.right true 23203125000000000000000000
(.stop 63 t03191 t01973)
(.stop 47 t03191 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t03191 t01981)
(.stop 63 t03191 t01985))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t03192 t01957)
(.stop 47 t03193 t01957))
(.right true 23203125000000000000000000
(.stop 63 t03194 t01962)
(.stop 47 t03194 t01963)))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t03192 t01964)
(.stop 47 t03193 t01964))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t03192 t01965)
(.stop 47 t03193 t01965))
(.stop 47 t03194 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t03194 t01972)
(.right true 23203125000000000000000000
(.stop 63 t03194 t01973)
(.stop 63 t03194 t01974)))
(.left true 152587890625000000000000000
(.stop 63 t03192 t01984)
(.stop 63 t03193 t01984))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t03195 t01957)
(.stop 47 t03195 t01960))
(.right true 6875000000000000000000000
(.stop 47 t03195 t01964)
(.stop 47 t03195 t02012)))
(.left false 875000000000000000000000000
(.stop 47 t03196 t01989)
(.stop 47 t03197 t01989)))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t03198 t01976)
(.stop 47 t03199 t01976))
(.stop 63 t03195 t01984))
(.left false 875000000000000000000000000
(.stop 47 t03196 t01991)
(.stop 47 t03197 t01991)))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t03200 t01998)
(.stop 47 t03201 t01998))
(.left true 889892578125000000000000000
(.stop 47 t03202 t01998)
(.stop 47 t03203 t01998)))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t03204 t01998)
(.stop 47 t03205 t01998))
(.left true 1856536865234375000000000000
(.left false 562500000000000000000000000
(.stop 47 t03206 t01998)
(.stop 47 t03207 t01998))
(.left false 562500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 47 t03208 t01998)
(.left false 531250000000000000000000000
(.stop 47 t03209 t01998)
(.stop 47 t03210 t01998)))
(.left true 1980266571044921875000000000
(.stop 47 t03211 t01998)
(.left false 593750000000000000000000000
(.stop 47 t03212 t01998)
(.stop 47 t03213 t01998))))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t03214 t01998)
(.stop 63 t03215 t01998))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.stop 47 t03216 t01998)
(.stop 47 t03217 t01998))
(.left false 687500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 47 t03218 t01998)
(.left false 656250000000000000000000000
(.stop 47 t03219 t01998)
(.stop 47 t03220 t01998)))
(.left true 1980266571044921875000000000
(.stop 47 t03221 t01998)
(.stop 95 t03222 t01998)))))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 562500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 531250000000000000000000000
(.left true 2175981998443603515625000000
(.stop 47 t03223 t01998)
(.stop 47 t03224 t01998))
(.left true 2175981998443603515625000000
(.stop 47 t03225 t01998)
(.stop 47 t03226 t01998)))
(.left false 531250000000000000000000000
(.left true 2313373088836669921875000000
(.right false 166000000000000000000000000
(.stop 47 t03227 t01989)
(.stop 47 t03227 t01991))
(.right false 166000000000000000000000000
(.stop 63 t03228 t01989)
(.stop 63 t03228 t01991)))
(.left true 2313373088836669921875000000
(.right false 166000000000000000000000000
(.stop 47 t03229 t01989)
(.stop 47 t03229 t01991))
(.right false 166000000000000000000000000
(.left false 546875000000000000000000000
(.stop 47 t03230 t01989)
(.stop 47 t03231 t01989))
(.left false 546875000000000000000000000
(.stop 47 t03230 t01991)
(.stop 47 t03231 t01991))))))
(.left true 2243976593017578125000000000
(.left false 593750000000000000000000000
(.left true 2175981998443603515625000000
(.stop 47 t03232 t01998)
(.stop 63 t03233 t01998))
(.left true 2175981998443603515625000000
(.stop 47 t03234 t01998)
(.stop 63 t03235 t01998)))
(.left false 593750000000000000000000000
(.left true 2313373088836669921875000000
(.right false 166000000000000000000000000
(.stop 47 t03236 t01989)
(.stop 47 t03236 t01991))
(.right false 166000000000000000000000000
(.left false 578125000000000000000000000
(.stop 47 t03237 t01989)
(.stop 47 t03238 t01989))
(.left false 578125000000000000000000000
(.stop 47 t03237 t01991)
(.stop 47 t03238 t01991))))
(.left true 2313373088836669921875000000
(.right false 166000000000000000000000000
(.stop 47 t03239 t01989)
(.stop 63 t03239 t01991))
(.right false 166000000000000000000000000
(.left false 609375000000000000000000000
(.stop 47 t03240 t01989)
(.stop 47 t03241 t01989))
(.left false 609375000000000000000000000
(.stop 47 t03240 t01991)
(.stop 63 t03241 t01991)))))))
(.left false 562500000000000000000000000
(.left true 2530117034912109375000000000
(.left false 531250000000000000000000000
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 515625000000000000000000000
(.stop 47 t03242 t01989)
(.stop 47 t03243 t01989))
(.left false 515625000000000000000000000
(.stop 47 t03242 t01991)
(.stop 47 t03243 t01991)))
(.right false 166000000000000000000000000
(.left false 515625000000000000000000000
(.stop 47 t03244 t01989)
(.stop 47 t03245 t01989))
(.left false 515625000000000000000000000
(.stop 47 t03244 t01991)
(.stop 47 t03245 t01991))))
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 546875000000000000000000000
(.stop 47 t03246 t01989)
(.stop 47 t03247 t01989))
(.left false 546875000000000000000000000
(.stop 47 t03246 t01991)
(.stop 47 t03247 t01991)))
(.right false 166000000000000000000000000
(.left false 546875000000000000000000000
(.stop 47 t03248 t01989)
(.stop 47 t03249 t01989))
(.left false 546875000000000000000000000
(.stop 47 t03248 t01991)
(.stop 47 t03249 t01991)))))
(.left false 531250000000000000000000000
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.stop 63 t03250 t01989)
(.left false 515625000000000000000000000
(.stop 47 t03251 t01991)
(.stop 47 t03252 t01991)))
(.right false 166000000000000000000000000
(.stop 47 t03253 t01989)
(.stop 47 t03253 t01991)))
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 546875000000000000000000000
(.stop 47 t03254 t01989)
(.stop 47 t03255 t01989))
(.left false 546875000000000000000000000
(.stop 47 t03254 t01991)
(.stop 47 t03255 t01991)))
(.right false 166000000000000000000000000
(.stop 47 t03256 t01989)
(.stop 63 t03256 t01991)))))
(.left true 2530117034912109375000000000
(.left false 593750000000000000000000000
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 578125000000000000000000000
(.stop 63 t03257 t01989)
(.stop 63 t03258 t01989))
(.left false 578125000000000000000000000
(.stop 63 t03257 t01991)
(.left true 2420127689838409423828125000
(.stop 47 t03259 t01991)
(.stop 47 t03260 t01991))))
(.right false 166000000000000000000000000
(.left false 578125000000000000000000000
(.stop 47 t03261 t01989)
(.stop 63 t03262 t01989))
(.left false 578125000000000000000000000
(.stop 63 t03261 t01991)
(.left true 2493091523647308349609375000
(.stop 47 t03263 t01991)
(.stop 47 t03264 t01991)))))
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 609375000000000000000000000
(.stop 95 t03265 t01989)
(.stop 95 t03266 t01989))
(.left false 609375000000000000000000000
(.left true 2420127689838409423828125000
(.stop 47 t03267 t01991)
(.stop 47 t03268 t01991))
(.left true 2420127689838409423828125000
(.stop 47 t03269 t01991)
(.stop 63 t03270 t01991))))
(.right false 166000000000000000000000000
(.left false 609375000000000000000000000
(.left true 2493091523647308349609375000
(.stop 47 t03271 t01989)
(.stop 47 t03272 t01989))
(.left true 2493091523647308349609375000
(.stop 47 t03273 t01989)
(.stop 47 t03274 t01989)))
(.left false 609375000000000000000000000
(.left true 2493091523647308349609375000
(.stop 47 t03271 t01991)
(.stop 47 t03272 t01991))
(.left true 2493091523647308349609375000
(.stop 63 t03273 t01991)
(.stop 63 t03274 t01991))))))
(.left false 593750000000000000000000000
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 578125000000000000000000000
(.stop 47 t03275 t01989)
(.stop 63 t03276 t01989))
(.left false 578125000000000000000000000
(.stop 63 t03275 t01991)
(.left true 2567507326602935791015625000
(.stop 47 t03277 t01991)
(.stop 47 t03278 t01991))))
(.right false 166000000000000000000000000
(.left false 578125000000000000000000000
(.stop 47 t03279 t01989)
(.stop 47 t03280 t01989))
(.left false 578125000000000000000000000
(.stop 47 t03279 t01991)
(.stop 47 t03280 t01991))))
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 609375000000000000000000000
(.left true 2567507326602935791015625000
(.stop 47 t03281 t01989)
(.stop 47 t03282 t01989))
(.left true 2567507326602935791015625000
(.stop 47 t03283 t01989)
(.stop 47 t03284 t01989)))
(.left false 609375000000000000000000000
(.left true 2567507326602935791015625000
(.stop 47 t03281 t01991)
(.stop 47 t03282 t01991))
(.left true 2567507326602935791015625000
(.stop 63 t03283 t01991)
(.stop 47 t03284 t01991))))
(.right false 166000000000000000000000000
(.left false 609375000000000000000000000
(.stop 47 t03285 t01989)
(.stop 47 t03286 t01989))
(.left false 609375000000000000000000000
(.stop 47 t03285 t01991)
(.stop 63 t03286 t01991))))))))
(.left true 3003387451171875000000000000
(.left false 562500000000000000000000000
(.left true 2839603424072265625000000000
(.left false 531250000000000000000000000
(.left true 2759993076324462890625000000
(.stop 47 t03287 t01998)
(.stop 31 t03288 t01998))
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.stop 47 t03289 t01989)
(.stop 47 t03289 t01991))
(.stop 47 t03290 t01998)))
(.left false 531250000000000000000000000
(.stop 31 t03291 t01998)
(.stop 47 t03292 t01998)))
(.left true 2839603424072265625000000000
(.left false 593750000000000000000000000
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.stop 47 t03293 t01989)
(.stop 47 t03293 t01991))
(.stop 47 t03294 t01998))
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.stop 47 t03295 t01989)
(.stop 63 t03295 t01991))
(.stop 47 t03296 t01998)))
(.left false 593750000000000000000000000
(.stop 47 t03297 t01998)
(.left true 2920730113983154296875000000
(.stop 47 t03298 t01998)
(.stop 31 t03299 t01998)))))
(.left false 562500000000000000000000000
(.left true 3173351287841796875000000000
(.stop 31 t03300 t01998)
(.stop 31 t03301 t01998))
(.left true 3173351287841796875000000000
(.left false 593750000000000000000000000
(.stop 31 t03302 t01998)
(.stop 31 t03303 t01998))
(.stop 31 t03304 t01998)))))
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 687500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 656250000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t03305 t01989)
(.stop 63 t03305 t01991))
(.right false 166000000000000000000000000
(.stop 63 t03306 t01989)
(.stop 63 t03306 t01991)))
(.left false 656250000000000000000000000
(.left true 2313373088836669921875000000
(.right false 166000000000000000000000000
(.stop 63 t03307 t01989)
(.stop 63 t03307 t01991))
(.right false 166000000000000000000000000
(.left false 640625000000000000000000000
(.stop 47 t03308 t01989)
(.stop 63 t03309 t01989))
(.left false 640625000000000000000000000
(.stop 63 t03308 t01991)
(.stop 63 t03309 t01991))))
(.left true 2313373088836669921875000000
(.right false 166000000000000000000000000
(.stop 63 t03310 t01989)
(.stop 63 t03310 t01991))
(.right false 166000000000000000000000000
(.left false 671875000000000000000000000
(.stop 63 t03311 t01989)
(.stop 47 t03312 t01989))
(.left false 671875000000000000000000000
(.stop 63 t03311 t01991)
(.stop 63 t03312 t01991))))))
(.left true 2243976593017578125000000000
(.left false 718750000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t03313 t01989)
(.stop 63 t03313 t01991))
(.stop 127 t03314 t01998))
(.left false 718750000000000000000000000
(.left true 2313373088836669921875000000
(.right false 166000000000000000000000000
(.stop 47 t03315 t01989)
(.stop 63 t03315 t01991))
(.right false 166000000000000000000000000
(.stop 95 t03316 t01989)
(.left false 703125000000000000000000000
(.stop 63 t03317 t01991)
(.stop 63 t03318 t01991))))
(.left true 2313373088836669921875000000
(.stop 95 t03319 t01998)
(.right false 166000000000000000000000000
(.stop 63 t03320 t01989)
(.stop 95 t03320 t01991))))))
(.left false 687500000000000000000000000
(.left true 2530117034912109375000000000
(.left false 656250000000000000000000000
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 640625000000000000000000000
(.left true 2420127689838409423828125000
(.stop 47 t03321 t01989)
(.stop 47 t03322 t01989))
(.left true 2420127689838409423828125000
(.stop 47 t03323 t01989)
(.stop 63 t03324 t01989)))
(.left false 640625000000000000000000000
(.left true 2420127689838409423828125000
(.stop 47 t03321 t01991)
(.stop 63 t03322 t01991))
(.left true 2420127689838409423828125000
(.stop 47 t03323 t01991)
(.stop 63 t03324 t01991))))
(.right false 166000000000000000000000000
(.left false 640625000000000000000000000
(.left true 2493091523647308349609375000
(.stop 63 t03325 t01989)
(.stop 63 t03326 t01989))
(.left true 2493091523647308349609375000
(.stop 63 t03327 t01989)
(.stop 63 t03328 t01989)))
(.left false 640625000000000000000000000
(.left true 2493091523647308349609375000
(.stop 63 t03325 t01991)
(.stop 63 t03326 t01991))
(.left true 2493091523647308349609375000
(.stop 63 t03327 t01991)
(.stop 63 t03328 t01991)))))
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 671875000000000000000000000
(.stop 95 t03329 t01989)
(.stop 95 t03330 t01989))
(.left false 671875000000000000000000000
(.left true 2420127689838409423828125000
(.stop 47 t03331 t01991)
(.stop 63 t03332 t01991))
(.left true 2420127689838409423828125000
(.stop 47 t03333 t01991)
(.stop 63 t03334 t01991))))
(.right false 166000000000000000000000000
(.left false 671875000000000000000000000
(.left true 2493091523647308349609375000
(.stop 63 t03335 t01989)
(.stop 63 t03336 t01989))
(.left true 2493091523647308349609375000
(.stop 63 t03337 t01989)
(.stop 63 t03338 t01989)))
(.left false 671875000000000000000000000
(.left true 2493091523647308349609375000
(.stop 63 t03335 t01991)
(.stop 63 t03336 t01991))
(.left true 2493091523647308349609375000
(.stop 63 t03337 t01991)
(.stop 63 t03338 t01991))))))
(.left false 656250000000000000000000000
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 640625000000000000000000000
(.left true 2567507326602935791015625000
(.stop 47 t03339 t01989)
(.stop 47 t03340 t01989))
(.left true 2567507326602935791015625000
(.stop 63 t03341 t01989)
(.stop 47 t03342 t01989)))
(.left false 640625000000000000000000000
(.left true 2567507326602935791015625000
(.stop 63 t03339 t01991)
(.stop 47 t03340 t01991))
(.left true 2567507326602935791015625000
(.stop 63 t03341 t01991)
(.stop 63 t03342 t01991))))
(.right false 166000000000000000000000000
(.left false 640625000000000000000000000
(.stop 63 t03343 t01989)
(.stop 63 t03344 t01989))
(.left false 640625000000000000000000000
(.stop 63 t03343 t01991)
(.left true 2643389403820037841796875000
(.stop 47 t03345 t01991)
(.stop 47 t03346 t01991)))))
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 671875000000000000000000000
(.left true 2567507326602935791015625000
(.stop 63 t03347 t01989)
(.stop 63 t03348 t01989))
(.left true 2567507326602935791015625000
(.stop 63 t03349 t01989)
(.stop 63 t03350 t01989)))
(.left false 671875000000000000000000000
(.left true 2567507326602935791015625000
(.stop 63 t03347 t01991)
(.stop 63 t03348 t01991))
(.left true 2567507326602935791015625000
(.stop 63 t03349 t01991)
(.stop 63 t03350 t01991))))
(.right false 166000000000000000000000000
(.left false 671875000000000000000000000
(.stop 95 t03351 t01989)
(.stop 95 t03352 t01989))
(.left false 671875000000000000000000000
(.left true 2643389403820037841796875000
(.stop 47 t03353 t01991)
(.stop 47 t03354 t01991))
(.left true 2643389403820037841796875000
(.stop 47 t03355 t01991)
(.stop 47 t03356 t01991)))))))
(.left true 2530117034912109375000000000
(.left false 718750000000000000000000000
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 703125000000000000000000000
(.stop 63 t03357 t01989)
(.stop 63 t03358 t01989))
(.left false 703125000000000000000000000
(.stop 95 t03357 t01991)
(.stop 63 t03358 t01991)))
(.right false 166000000000000000000000000
(.left false 703125000000000000000000000
(.left true 2493091523647308349609375000
(.stop 63 t03359 t01989)
(.stop 63 t03360 t01989))
(.left true 2493091523647308349609375000
(.stop 63 t03361 t01989)
(.stop 63 t03362 t01989)))
(.left false 703125000000000000000000000
(.left true 2493091523647308349609375000
(.stop 63 t03359 t01991)
(.stop 63 t03360 t01991))
(.left true 2493091523647308349609375000
(.stop 63 t03361 t01991)
(.stop 63 t03362 t01991)))))
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 734375000000000000000000000
(.stop 63 t03363 t01989)
(.stop 63 t03364 t01989))
(.left false 734375000000000000000000000
(.stop 63 t03363 t01991)
(.stop 63 t03364 t01991)))
(.right false 166000000000000000000000000
(.left false 734375000000000000000000000
(.stop 95 t03365 t01989)
(.stop 95 t03366 t01989))
(.left false 734375000000000000000000000
(.left true 2493091523647308349609375000
(.stop 63 t03367 t01991)
(.stop 63 t03368 t01991))
(.stop 95 t03366 t01991)))))
(.left false 718750000000000000000000000
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 703125000000000000000000000
(.left true 2567507326602935791015625000
(.stop 63 t03369 t01989)
(.stop 63 t03370 t01989))
(.left true 2567507326602935791015625000
(.stop 63 t03371 t01989)
(.stop 63 t03372 t01989)))
(.left false 703125000000000000000000000
(.left true 2567507326602935791015625000
(.stop 63 t03369 t01991)
(.stop 63 t03370 t01991))
(.left true 2567507326602935791015625000
(.stop 63 t03371 t01991)
(.stop 63 t03372 t01991))))
(.right false 166000000000000000000000000
(.left false 703125000000000000000000000
(.stop 127 t03373 t01989)
(.stop 95 t03374 t01989))
(.left false 703125000000000000000000000
(.left true 2643389403820037841796875000
(.stop 63 t03375 t01991)
(.stop 47 t03376 t01991))
(.left true 2643389403820037841796875000
(.stop 63 t03377 t01991)
(.stop 47 t03378 t01991)))))
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 734375000000000000000000000
(.stop 95 t03379 t01989)
(.stop 95 t03380 t01989))
(.left false 734375000000000000000000000
(.left true 2567507326602935791015625000
(.stop 63 t03381 t01991)
(.stop 63 t03382 t01991))
(.stop 127 t03380 t01991)))
(.right false 166000000000000000000000000
(.left false 734375000000000000000000000
(.stop 95 t03383 t01989)
(.stop 63 t03384 t01989))
(.left false 734375000000000000000000000
(.left true 2643389403820037841796875000
(.stop 63 t03385 t01991)
(.stop 47 t03386 t01991))
(.stop 95 t03384 t01991))))))))
(.left true 3003387451171875000000000000
(.left false 687500000000000000000000000
(.left true 2839603424072265625000000000
(.left false 656250000000000000000000000
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.left false 640625000000000000000000000
(.stop 47 t03387 t01989)
(.stop 47 t03388 t01989))
(.left false 640625000000000000000000000
(.stop 47 t03387 t01991)
(.stop 47 t03388 t01991)))
(.right false 166000000000000000000000000
(.stop 47 t03389 t01989)
(.stop 47 t03389 t01991)))
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.left false 671875000000000000000000000
(.stop 47 t03390 t01989)
(.stop 47 t03391 t01989))
(.left false 671875000000000000000000000
(.stop 47 t03390 t01991)
(.stop 47 t03391 t01991)))
(.left false 671875000000000000000000000
(.stop 47 t03392 t01998)
(.stop 47 t03393 t01998))))
(.left false 656250000000000000000000000
(.left true 2920730113983154296875000000
(.stop 47 t03394 t01998)
(.stop 31 t03395 t01998))
(.left true 2920730113983154296875000000
(.stop 47 t03396 t01998)
(.stop 31 t03397 t01998))))
(.left true 2839603424072265625000000000
(.left false 718750000000000000000000000
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.left false 703125000000000000000000000
(.stop 47 t03398 t01989)
(.stop 47 t03399 t01989))
(.left false 703125000000000000000000000
(.stop 47 t03398 t01991)
(.stop 47 t03399 t01991)))
(.left false 703125000000000000000000000
(.stop 47 t03400 t01998)
(.stop 47 t03401 t01998)))
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.left false 734375000000000000000000000
(.stop 47 t03402 t01989)
(.stop 47 t03403 t01989))
(.left false 734375000000000000000000000
(.stop 63 t03402 t01991)
(.stop 63 t03403 t01991)))
(.left false 734375000000000000000000000
(.stop 47 t03404 t01998)
(.stop 63 t03405 t01998))))
(.left false 718750000000000000000000000
(.left true 2920730113983154296875000000
(.stop 47 t03406 t01998)
(.stop 47 t03407 t01998))
(.left true 2920730113983154296875000000
(.stop 47 t03408 t01998)
(.stop 47 t03409 t01998)))))
(.left false 687500000000000000000000000
(.left true 3173351287841796875000000000
(.left false 656250000000000000000000000
(.stop 31 t03410 t01998)
(.stop 31 t03411 t01998))
(.stop 31 t03412 t01998))
(.left true 3173351287841796875000000000
(.left false 718750000000000000000000000
(.stop 31 t03413 t01998)
(.stop 47 t03414 t01998))
(.stop 47 t03415 t01998))))))
(.left true 4119873046875000000000000000
(.left false 625000000000000000000000000
(.left true 3721466064453125000000000000
(.left false 562500000000000000000000000
(.stop 31 t03416 t01998)
(.stop 31 t03417 t01998))
(.left false 562500000000000000000000000
(.stop 23 t03418 t01998)
(.stop 23 t03419 t01998)))
(.left true 3721466064453125000000000000
(.left false 687500000000000000000000000
(.left true 3532276153564453125000000000
(.stop 23 t03420 t01998)
(.stop 23 t03421 t01998))
(.left true 3532276153564453125000000000
(.stop 31 t03422 t01998)
(.stop 23 t03423 t01998)))
(.left false 687500000000000000000000000
(.stop 23 t03424 t01998)
(.stop 23 t03425 t01998))))
(.left false 625000000000000000000000000
(.left true 4545745849609375000000000000
(.stop 23 t03426 t01998)
(.stop 23 t03427 t01998))
(.left true 4545745849609375000000000000
(.left false 687500000000000000000000000
(.stop 23 t03428 t01998)
(.stop 23 t03429 t01998))
(.left false 687500000000000000000000000
(.stop 15 t03430 t01998)
(.stop 15 t03431 t01998)))))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t03432 t01998)
(.stop 63 t03433 t01998))
(.left true 889892578125000000000000000
(.stop 47 t03434 t01998)
(.right false 166000000000000000000000000
(.stop 47 t03435 t01989)
(.stop 47 t03435 t01991))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t03436 t01998)
(.stop 63 t03437 t01998))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.stop 47 t03438 t01998)
(.stop 47 t03439 t01998))
(.left false 812500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 47 t03440 t01998)
(.stop 63 t03441 t01998))
(.left true 1980266571044921875000000000
(.stop 47 t03442 t01998)
(.stop 63 t03443 t01998)))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t03444 t01998)
(.stop 63 t03445 t01998))
(.left true 1856536865234375000000000000
(.left false 937500000000000000000000000
(.stop 47 t03446 t01998)
(.stop 47 t03447 t01998))
(.left false 937500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 47 t03448 t01998)
(.stop 63 t03449 t01998))
(.left true 1980266571044921875000000000
(.stop 47 t03450 t01998)
(.stop 63 t03451 t01998)))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 812500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 781250000000000000000000000
(.stop 63 t03452 t01998)
(.stop 63 t03453 t01998))
(.left false 781250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2313373088836669921875000000
(.stop 47 t03454 t01989)
(.stop 63 t03455 t01989))
(.left true 2313373088836669921875000000
(.stop 47 t03454 t01991)
(.stop 63 t03455 t01991)))
(.right false 166000000000000000000000000
(.left true 2313373088836669921875000000
(.stop 47 t03456 t01989)
(.stop 63 t03457 t01989))
(.left true 2313373088836669921875000000
(.stop 47 t03456 t01991)
(.stop 63 t03457 t01991)))))
(.left true 2243976593017578125000000000
(.left false 843750000000000000000000000
(.stop 63 t03458 t01998)
(.stop 63 t03459 t01998))
(.left false 843750000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t03460 t01989)
(.stop 127 t03460 t01991))
(.right false 166000000000000000000000000
(.stop 63 t03461 t01989)
(.stop 95 t03461 t01991)))))
(.left false 812500000000000000000000000
(.left true 2530117034912109375000000000
(.left false 781250000000000000000000000
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.left false 765625000000000000000000000
(.stop 63 t03462 t01989)
(.stop 63 t03463 t01989))
(.left false 765625000000000000000000000
(.stop 63 t03462 t01991)
(.stop 63 t03463 t01991)))
(.right false 166000000000000000000000000
(.left false 765625000000000000000000000
(.stop 63 t03464 t01989)
(.stop 63 t03465 t01989))
(.left false 765625000000000000000000000
(.stop 95 t03464 t01991)
(.stop 63 t03465 t01991))))
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.stop 95 t03466 t01989)
(.stop 95 t03466 t01991))
(.right false 166000000000000000000000000
(.left false 796875000000000000000000000
(.stop 63 t03467 t01989)
(.stop 63 t03468 t01989))
(.left false 796875000000000000000000000
(.stop 63 t03467 t01991)
(.stop 63 t03468 t01991)))))
(.left false 781250000000000000000000000
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 765625000000000000000000000
(.stop 63 t03469 t01989)
(.stop 63 t03470 t01989))
(.left false 765625000000000000000000000
(.stop 95 t03469 t01991)
(.stop 63 t03470 t01991)))
(.right false 166000000000000000000000000
(.left false 765625000000000000000000000
(.stop 63 t03471 t01989)
(.stop 63 t03472 t01989))
(.left false 765625000000000000000000000
(.stop 95 t03471 t01991)
(.stop 63 t03472 t01991))))
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 796875000000000000000000000
(.stop 63 t03473 t01989)
(.stop 63 t03474 t01989))
(.left false 796875000000000000000000000
(.stop 63 t03473 t01991)
(.stop 63 t03474 t01991)))
(.right false 166000000000000000000000000
(.left false 796875000000000000000000000
(.stop 63 t03475 t01989)
(.stop 63 t03476 t01989))
(.left false 796875000000000000000000000
(.stop 63 t03475 t01991)
(.stop 63 t03476 t01991))))))
(.left true 2530117034912109375000000000
(.left false 843750000000000000000000000
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.stop 63 t03477 t01989)
(.stop 63 t03477 t01991))
(.right false 166000000000000000000000000
(.stop 127 t03478 t01989)
(.left false 828125000000000000000000000
(.stop 63 t03479 t01991)
(.stop 63 t03480 t01991))))
(.left true 2456429004669189453125000000
(.right false 166000000000000000000000000
(.stop 63 t03481 t01989)
(.stop 63 t03481 t01991))
(.right false 166000000000000000000000000
(.stop 95 t03482 t01989)
(.stop 95 t03482 t01991))))
(.left false 843750000000000000000000000
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.left false 828125000000000000000000000
(.stop 63 t03483 t01989)
(.stop 63 t03484 t01989))
(.left false 828125000000000000000000000
(.stop 63 t03483 t01991)
(.stop 63 t03484 t01991)))
(.right false 166000000000000000000000000
(.left false 828125000000000000000000000
(.stop 63 t03485 t01989)
(.stop 63 t03486 t01989))
(.left false 828125000000000000000000000
(.stop 63 t03485 t01991)
(.stop 63 t03486 t01991))))
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.stop 95 t03487 t01989)
(.left false 859375000000000000000000000
(.stop 63 t03488 t01991)
(.stop 63 t03489 t01991)))
(.right false 166000000000000000000000000
(.stop 95 t03490 t01989)
(.left false 859375000000000000000000000
(.stop 63 t03491 t01991)
(.stop 63 t03492 t01991))))))))
(.left true 3003387451171875000000000000
(.left false 812500000000000000000000000
(.left true 2839603424072265625000000000
(.left false 781250000000000000000000000
(.left true 2759993076324462890625000000
(.left false 765625000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t03493 t01989)
(.stop 63 t03493 t01991))
(.right false 166000000000000000000000000
(.stop 63 t03494 t01989)
(.stop 63 t03494 t01991)))
(.left false 765625000000000000000000000
(.stop 63 t03495 t01998)
(.stop 63 t03496 t01998)))
(.left true 2759993076324462890625000000
(.left false 796875000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t03497 t01989)
(.stop 63 t03497 t01991))
(.right false 166000000000000000000000000
(.stop 47 t03498 t01989)
(.stop 63 t03498 t01991)))
(.left false 796875000000000000000000000
(.stop 63 t03499 t01998)
(.stop 63 t03500 t01998))))
(.left false 781250000000000000000000000
(.left true 2920730113983154296875000000
(.stop 63 t03501 t01998)
(.stop 47 t03502 t01998))
(.left true 2920730113983154296875000000
(.stop 63 t03503 t01998)
(.stop 47 t03504 t01998))))
(.left true 2839603424072265625000000000
(.left false 843750000000000000000000000
(.left true 2759993076324462890625000000
(.left false 828125000000000000000000000
(.right false 166000000000000000000000000
(.stop 47 t03505 t01989)
(.stop 63 t03505 t01991))
(.right false 166000000000000000000000000
(.stop 47 t03506 t01989)
(.stop 47 t03506 t01991)))
(.left false 828125000000000000000000000
(.stop 63 t03507 t01998)
(.stop 63 t03508 t01998)))
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.stop 95 t03509 t01989)
(.left false 859375000000000000000000000
(.stop 47 t03510 t01991)
(.stop 47 t03511 t01991)))
(.left false 859375000000000000000000000
(.stop 63 t03512 t01998)
(.stop 63 t03513 t01998))))
(.left false 843750000000000000000000000
(.left true 2920730113983154296875000000
(.stop 95 t03514 t01998)
(.stop 47 t03515 t01998))
(.left true 2920730113983154296875000000
(.stop 95 t03516 t01998)
(.stop 47 t03517 t01998)))))
(.left false 812500000000000000000000000
(.left true 3173351287841796875000000000
(.left false 781250000000000000000000000
(.stop 47 t03518 t01998)
(.stop 47 t03519 t01998))
(.left false 781250000000000000000000000
(.stop 31 t03520 t01998)
(.stop 31 t03521 t01998)))
(.left true 3173351287841796875000000000
(.left false 843750000000000000000000000
(.stop 47 t03522 t01998)
(.stop 47 t03523 t01998))
(.left false 843750000000000000000000000
(.stop 31 t03524 t01998)
(.stop 31 t03525 t01998))))))
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 937500000000000000000000000
(.left true 2243976593017578125000000000
(.left false 906250000000000000000000000
(.stop 63 t03526 t01998)
(.stop 63 t03527 t01998))
(.left false 906250000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t03528 t01989)
(.stop 63 t03528 t01991))
(.right false 166000000000000000000000000
(.stop 63 t03529 t01989)
(.stop 63 t03529 t01991))))
(.left true 2243976593017578125000000000
(.left false 968750000000000000000000000
(.stop 47 t03530 t01998)
(.stop 47 t03531 t01998))
(.left false 968750000000000000000000000
(.stop 95 t03532 t01998)
(.stop 63 t03533 t01998))))
(.left false 937500000000000000000000000
(.left true 2530117034912109375000000000
(.left false 906250000000000000000000000
(.right false 166000000000000000000000000
(.left true 2456429004669189453125000000
(.stop 63 t03534 t01989)
(.stop 63 t03535 t01989))
(.left true 2456429004669189453125000000
(.stop 63 t03534 t01991)
(.stop 63 t03535 t01991)))
(.right false 166000000000000000000000000
(.left true 2456429004669189453125000000
(.stop 63 t03536 t01989)
(.stop 63 t03537 t01989))
(.left true 2456429004669189453125000000
(.stop 63 t03536 t01991)
(.stop 63 t03537 t01991))))
(.left false 906250000000000000000000000
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.stop 63 t03538 t01989)
(.stop 95 t03538 t01991))
(.right false 166000000000000000000000000
(.stop 95 t03539 t01989)
(.stop 95 t03539 t01991)))
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.stop 63 t03540 t01989)
(.stop 63 t03540 t01991))
(.right false 166000000000000000000000000
(.stop 63 t03541 t01989)
(.stop 63 t03541 t01991)))))
(.left true 2530117034912109375000000000
(.left false 968750000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t03542 t01989)
(.stop 95 t03542 t01991))
(.right false 166000000000000000000000000
(.stop 95 t03543 t01989)
(.stop 95 t03543 t01991)))
(.left false 968750000000000000000000000
(.left true 2605264186859130859375000000
(.right false 166000000000000000000000000
(.stop 63 t03544 t01989)
(.stop 63 t03544 t01991))
(.right false 166000000000000000000000000
(.stop 63 t03545 t01989)
(.stop 63 t03545 t01991)))
(.right false 166000000000000000000000000
(.left true 2605264186859130859375000000
(.stop 63 t03546 t01989)
(.stop 63 t03547 t01989))
(.left true 2605264186859130859375000000
(.stop 63 t03546 t01991)
(.stop 63 t03547 t01991)))))))
(.left false 937500000000000000000000000
(.left true 3003387451171875000000000000
(.left true 2839603424072265625000000000
(.left false 906250000000000000000000000
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.stop 63 t03548 t01989)
(.stop 95 t03548 t01991))
(.left false 890625000000000000000000000
(.stop 63 t03549 t01998)
(.stop 63 t03550 t01998)))
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.stop 63 t03551 t01989)
(.stop 63 t03551 t01991))
(.left false 921875000000000000000000000
(.stop 63 t03552 t01998)
(.stop 47 t03553 t01998))))
(.left false 906250000000000000000000000
(.left true 2920730113983154296875000000
(.stop 63 t03554 t01998)
(.stop 47 t03555 t01998))
(.left true 2920730113983154296875000000
(.stop 63 t03556 t01998)
(.stop 47 t03557 t01998))))
(.left true 3173351287841796875000000000
(.left false 906250000000000000000000000
(.stop 63 t03558 t01998)
(.stop 63 t03559 t01998))
(.left false 906250000000000000000000000
(.stop 31 t03560 t01998)
(.stop 47 t03561 t01998))))
(.left true 3003387451171875000000000000
(.left true 2839603424072265625000000000
(.left false 968750000000000000000000000
(.left true 2759993076324462890625000000
(.right false 166000000000000000000000000
(.stop 63 t03562 t01989)
(.stop 63 t03562 t01991))
(.left false 953125000000000000000000000
(.stop 47 t03563 t01998)
(.stop 47 t03564 t01998)))
(.left true 2759993076324462890625000000
(.stop 95 t03565 t01998)
(.stop 95 t03566 t01998)))
(.left false 968750000000000000000000000
(.left true 2920730113983154296875000000
(.stop 63 t03567 t01998)
(.stop 47 t03568 t01998))
(.left true 2920730113983154296875000000
(.stop 63 t03569 t01998)
(.stop 47 t03570 t01998))))
(.left true 3173351287841796875000000000
(.left false 968750000000000000000000000
(.stop 95 t03571 t01998)
(.stop 127 t03572 t01998))
(.left false 968750000000000000000000000
(.stop 47 t03573 t01998)
(.stop 47 t03574 t01998)))))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.left true 3721466064453125000000000000
(.left false 812500000000000000000000000
(.left true 3532276153564453125000000000
(.stop 31 t03575 t01998)
(.stop 23 t03576 t01998))
(.left true 3532276153564453125000000000
(.stop 31 t03577 t01998)
(.stop 31 t03578 t01998)))
(.left false 812500000000000000000000000
(.stop 31 t03579 t01998)
(.left true 3917293548583984375000000000
(.stop 23 t03580 t01998)
(.stop 23 t03581 t01998))))
(.left true 4545745849609375000000000000
(.left false 812500000000000000000000000
(.stop 23 t03582 t01998)
(.stop 23 t03583 t01998))
(.left false 812500000000000000000000000
(.stop 15 t03584 t01998)
(.stop 23 t03585 t01998))))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.left true 3721466064453125000000000000
(.left true 3532276153564453125000000000
(.stop 63 t03586 t01998)
(.stop 31 t03587 t01998))
(.left true 3917293548583984375000000000
(.stop 23 t03588 t01998)
(.stop 23 t03589 t01998)))
(.left true 3721466064453125000000000000
(.left true 3532276153564453125000000000
(.left false 968750000000000000000000000
(.stop 31 t03590 t01998)
(.stop 31 t03591 t01998))
(.stop 47 t03592 t01998))
(.left true 3917293548583984375000000000
(.stop 31 t03593 t01998)
(.stop 23 t03594 t01998))))
(.left false 937500000000000000000000000
(.left true 4545745849609375000000000000
(.stop 23 t03595 t01998)
(.stop 23 t03596 t01998))
(.left true 4545745849609375000000000000
(.left true 4329319000244140625000000000
(.stop 23 t03597 t01998)
(.stop 23 t03598 t01998))
(.stop 23 t03599 t01998))))))))))

theorem tree00_ok : Route.test 92 359 51429384234431 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R010
