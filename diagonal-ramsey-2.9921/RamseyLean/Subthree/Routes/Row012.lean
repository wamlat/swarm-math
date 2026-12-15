import Subthree.CheckedTree
import Subthree.Sides.Part067
import Subthree.Sides.Part068
import Subthree.Sides.Part069
import Subthree.Sides.Part070
import Subthree.Sides.Part071
import Subthree.Sides.Part072
import Subthree.Sides.Part073
import Subthree.Sides.Part074
import Subthree.Sides.Part075
import Subthree.Sides.Part076
import Subthree.Sides.Part077
import Subthree.Sides.Part078
import Subthree.Sides.Part079

/-! All 3906 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R012
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,14,3,0,87795122,61780329989863⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,0,0⟩
def gy : Grid := ⟨60,92,0,0⟩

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

def t04043 : Card gx false := ⟨Group067.side04043,Group067.side04043_sound⟩
def t04044 : Card gy true := ⟨Group067.side04044,Group067.side04044_sound⟩
def t04045 : Card gx false := ⟨Group067.side04045,Group067.side04045_sound⟩
def t04046 : Card gy true := ⟨Group067.side04046,Group067.side04046_sound⟩
def t04047 : Card gx false := ⟨Group067.side04047,Group067.side04047_sound⟩
def t04048 : Card gy true := ⟨Group067.side04048,Group067.side04048_sound⟩
def t04049 : Card gy true := ⟨Group067.side04049,Group067.side04049_sound⟩
def t04050 : Card gy true := ⟨Group067.side04050,Group067.side04050_sound⟩
def t04051 : Card gx false := ⟨Group067.side04051,Group067.side04051_sound⟩
def t04052 : Card gx false := ⟨Group067.side04052,Group067.side04052_sound⟩
def t04053 : Card gy true := ⟨Group067.side04053,Group067.side04053_sound⟩
def t04054 : Card gx false := ⟨Group067.side04054,Group067.side04054_sound⟩
def t04055 : Card gx false := ⟨Group067.side04055,Group067.side04055_sound⟩
def t04056 : Card gx false := ⟨Group067.side04056,Group067.side04056_sound⟩
def t04057 : Card gy true := ⟨Group067.side04057,Group067.side04057_sound⟩
def t04058 : Card gy true := ⟨Group067.side04058,Group067.side04058_sound⟩
def t04059 : Card gy true := ⟨Group067.side04059,Group067.side04059_sound⟩
def t04060 : Card gy true := ⟨Group067.side04060,Group067.side04060_sound⟩
def t04061 : Card gy true := ⟨Group067.side04061,Group067.side04061_sound⟩
def t04062 : Card gy true := ⟨Group067.side04062,Group067.side04062_sound⟩
def t04063 : Card gx false := ⟨Group067.side04063,Group067.side04063_sound⟩
def t04064 : Card gy true := ⟨Group067.side04064,Group067.side04064_sound⟩
def t04065 : Card gx false := ⟨Group067.side04065,Group067.side04065_sound⟩
def t04066 : Card gx false := ⟨Group067.side04066,Group067.side04066_sound⟩
def t04067 : Card gx false := ⟨Group067.side04067,Group067.side04067_sound⟩
def t04068 : Card gy true := ⟨Group067.side04068,Group067.side04068_sound⟩
def t04069 : Card gy true := ⟨Group067.side04069,Group067.side04069_sound⟩
def t04070 : Card gy true := ⟨Group068.side04070,Group068.side04070_sound⟩
def t04071 : Card gy true := ⟨Group068.side04071,Group068.side04071_sound⟩
def t04072 : Card gx false := ⟨Group068.side04072,Group068.side04072_sound⟩
def t04073 : Card gx false := ⟨Group068.side04073,Group068.side04073_sound⟩
def t04074 : Card gx false := ⟨Group068.side04074,Group068.side04074_sound⟩
def t04075 : Card gx false := ⟨Group068.side04075,Group068.side04075_sound⟩
def t04076 : Card gx false := ⟨Group068.side04076,Group068.side04076_sound⟩
def t04077 : Card gy true := ⟨Group068.side04077,Group068.side04077_sound⟩
def t04078 : Card gx false := ⟨Group068.side04078,Group068.side04078_sound⟩
def t04079 : Card gy true := ⟨Group068.side04079,Group068.side04079_sound⟩
def t04080 : Card gx false := ⟨Group068.side04080,Group068.side04080_sound⟩
def t04081 : Card gy true := ⟨Group068.side04081,Group068.side04081_sound⟩
def t04082 : Card gx false := ⟨Group068.side04082,Group068.side04082_sound⟩
def t04083 : Card gy true := ⟨Group068.side04083,Group068.side04083_sound⟩
def t04084 : Card gy true := ⟨Group068.side04084,Group068.side04084_sound⟩
def t04085 : Card gx false := ⟨Group068.side04085,Group068.side04085_sound⟩
def t04086 : Card gx false := ⟨Group068.side04086,Group068.side04086_sound⟩
def t04087 : Card gx false := ⟨Group068.side04087,Group068.side04087_sound⟩
def t04088 : Card gx false := ⟨Group068.side04088,Group068.side04088_sound⟩
def t04089 : Card gy true := ⟨Group068.side04089,Group068.side04089_sound⟩
def t04090 : Card gx false := ⟨Group068.side04090,Group068.side04090_sound⟩
def t04091 : Card gx false := ⟨Group068.side04091,Group068.side04091_sound⟩
def t04092 : Card gx false := ⟨Group068.side04092,Group068.side04092_sound⟩
def t04093 : Card gx false := ⟨Group068.side04093,Group068.side04093_sound⟩
def t04094 : Card gx false := ⟨Group068.side04094,Group068.side04094_sound⟩
def t04095 : Card gx false := ⟨Group068.side04095,Group068.side04095_sound⟩
def t04096 : Card gx false := ⟨Group068.side04096,Group068.side04096_sound⟩
def t04097 : Card gx false := ⟨Group068.side04097,Group068.side04097_sound⟩
def t04098 : Card gy true := ⟨Group068.side04098,Group068.side04098_sound⟩
def t04099 : Card gy true := ⟨Group068.side04099,Group068.side04099_sound⟩
def t04100 : Card gx false := ⟨Group068.side04100,Group068.side04100_sound⟩
def t04101 : Card gx false := ⟨Group068.side04101,Group068.side04101_sound⟩
def t04102 : Card gy true := ⟨Group068.side04102,Group068.side04102_sound⟩
def t04103 : Card gy true := ⟨Group068.side04103,Group068.side04103_sound⟩
def t04104 : Card gy true := ⟨Group068.side04104,Group068.side04104_sound⟩
def t04105 : Card gy true := ⟨Group068.side04105,Group068.side04105_sound⟩
def t04106 : Card gx false := ⟨Group068.side04106,Group068.side04106_sound⟩
def t04107 : Card gx false := ⟨Group068.side04107,Group068.side04107_sound⟩
def t04108 : Card gx false := ⟨Group068.side04108,Group068.side04108_sound⟩
def t04109 : Card gx false := ⟨Group068.side04109,Group068.side04109_sound⟩
def t04110 : Card gx false := ⟨Group068.side04110,Group068.side04110_sound⟩
def t04111 : Card gx false := ⟨Group068.side04111,Group068.side04111_sound⟩
def t04112 : Card gx false := ⟨Group068.side04112,Group068.side04112_sound⟩
def t04113 : Card gx false := ⟨Group068.side04113,Group068.side04113_sound⟩
def t04114 : Card gx false := ⟨Group068.side04114,Group068.side04114_sound⟩
def t04115 : Card gx false := ⟨Group068.side04115,Group068.side04115_sound⟩
def t04116 : Card gx false := ⟨Group068.side04116,Group068.side04116_sound⟩
def t04117 : Card gx false := ⟨Group068.side04117,Group068.side04117_sound⟩
def t04118 : Card gx false := ⟨Group068.side04118,Group068.side04118_sound⟩
def t04119 : Card gx false := ⟨Group068.side04119,Group068.side04119_sound⟩
def t04120 : Card gx false := ⟨Group068.side04120,Group068.side04120_sound⟩
def t04121 : Card gx false := ⟨Group068.side04121,Group068.side04121_sound⟩
def t04122 : Card gx false := ⟨Group068.side04122,Group068.side04122_sound⟩
def t04123 : Card gx false := ⟨Group068.side04123,Group068.side04123_sound⟩
def t04124 : Card gx false := ⟨Group068.side04124,Group068.side04124_sound⟩
def t04125 : Card gx false := ⟨Group068.side04125,Group068.side04125_sound⟩
def t04126 : Card gx false := ⟨Group068.side04126,Group068.side04126_sound⟩
def t04127 : Card gx false := ⟨Group068.side04127,Group068.side04127_sound⟩
def t04128 : Card gx false := ⟨Group068.side04128,Group068.side04128_sound⟩
def t04129 : Card gx false := ⟨Group068.side04129,Group068.side04129_sound⟩
def t04130 : Card gx false := ⟨Group068.side04130,Group068.side04130_sound⟩
def t04131 : Card gx false := ⟨Group068.side04131,Group068.side04131_sound⟩
def t04132 : Card gx false := ⟨Group068.side04132,Group068.side04132_sound⟩
def t04133 : Card gx false := ⟨Group068.side04133,Group068.side04133_sound⟩
def t04134 : Card gx false := ⟨Group068.side04134,Group068.side04134_sound⟩
def t04135 : Card gx false := ⟨Group068.side04135,Group068.side04135_sound⟩
def t04136 : Card gx false := ⟨Group068.side04136,Group068.side04136_sound⟩
def t04137 : Card gx false := ⟨Group068.side04137,Group068.side04137_sound⟩
def t04138 : Card gx false := ⟨Group068.side04138,Group068.side04138_sound⟩
def t04139 : Card gx false := ⟨Group068.side04139,Group068.side04139_sound⟩
def t04140 : Card gx false := ⟨Group068.side04140,Group068.side04140_sound⟩
def t04141 : Card gx false := ⟨Group068.side04141,Group068.side04141_sound⟩
def t04142 : Card gx false := ⟨Group068.side04142,Group068.side04142_sound⟩
def t04143 : Card gx false := ⟨Group068.side04143,Group068.side04143_sound⟩
def t04144 : Card gx false := ⟨Group068.side04144,Group068.side04144_sound⟩
def t04145 : Card gx false := ⟨Group068.side04145,Group068.side04145_sound⟩
def t04146 : Card gx false := ⟨Group068.side04146,Group068.side04146_sound⟩
def t04147 : Card gx false := ⟨Group068.side04147,Group068.side04147_sound⟩
def t04148 : Card gx false := ⟨Group068.side04148,Group068.side04148_sound⟩
def t04149 : Card gx false := ⟨Group068.side04149,Group068.side04149_sound⟩
def t04150 : Card gx false := ⟨Group068.side04150,Group068.side04150_sound⟩
def t04151 : Card gx false := ⟨Group068.side04151,Group068.side04151_sound⟩
def t04152 : Card gx false := ⟨Group068.side04152,Group068.side04152_sound⟩
def t04153 : Card gx false := ⟨Group068.side04153,Group068.side04153_sound⟩
def t04154 : Card gx false := ⟨Group068.side04154,Group068.side04154_sound⟩
def t04155 : Card gx false := ⟨Group068.side04155,Group068.side04155_sound⟩
def t04156 : Card gx false := ⟨Group068.side04156,Group068.side04156_sound⟩
def t04157 : Card gx false := ⟨Group068.side04157,Group068.side04157_sound⟩
def t04158 : Card gx false := ⟨Group068.side04158,Group068.side04158_sound⟩
def t04159 : Card gx false := ⟨Group068.side04159,Group068.side04159_sound⟩
def t04160 : Card gx false := ⟨Group068.side04160,Group068.side04160_sound⟩
def t04161 : Card gx false := ⟨Group068.side04161,Group068.side04161_sound⟩
def t04162 : Card gx false := ⟨Group068.side04162,Group068.side04162_sound⟩
def t04163 : Card gx false := ⟨Group068.side04163,Group068.side04163_sound⟩
def t04164 : Card gx false := ⟨Group068.side04164,Group068.side04164_sound⟩
def t04165 : Card gx false := ⟨Group068.side04165,Group068.side04165_sound⟩
def t04166 : Card gx false := ⟨Group068.side04166,Group068.side04166_sound⟩
def t04167 : Card gx false := ⟨Group068.side04167,Group068.side04167_sound⟩
def t04168 : Card gx false := ⟨Group068.side04168,Group068.side04168_sound⟩
def t04169 : Card gx false := ⟨Group068.side04169,Group068.side04169_sound⟩
def t04170 : Card gx false := ⟨Group068.side04170,Group068.side04170_sound⟩
def t04171 : Card gx false := ⟨Group068.side04171,Group068.side04171_sound⟩
def t04172 : Card gx false := ⟨Group068.side04172,Group068.side04172_sound⟩
def t04173 : Card gx false := ⟨Group068.side04173,Group068.side04173_sound⟩
def t04174 : Card gx false := ⟨Group068.side04174,Group068.side04174_sound⟩
def t04175 : Card gx false := ⟨Group068.side04175,Group068.side04175_sound⟩
def t04176 : Card gx false := ⟨Group068.side04176,Group068.side04176_sound⟩
def t04177 : Card gx false := ⟨Group068.side04177,Group068.side04177_sound⟩
def t04178 : Card gx false := ⟨Group068.side04178,Group068.side04178_sound⟩
def t04179 : Card gx false := ⟨Group068.side04179,Group068.side04179_sound⟩
def t04180 : Card gx false := ⟨Group068.side04180,Group068.side04180_sound⟩
def t04181 : Card gx false := ⟨Group068.side04181,Group068.side04181_sound⟩
def t04182 : Card gx false := ⟨Group068.side04182,Group068.side04182_sound⟩
def t04183 : Card gx false := ⟨Group068.side04183,Group068.side04183_sound⟩
def t04184 : Card gx false := ⟨Group068.side04184,Group068.side04184_sound⟩
def t04185 : Card gx false := ⟨Group069.side04185,Group069.side04185_sound⟩
def t04186 : Card gx false := ⟨Group069.side04186,Group069.side04186_sound⟩
def t04187 : Card gx false := ⟨Group069.side04187,Group069.side04187_sound⟩
def t04188 : Card gx false := ⟨Group069.side04188,Group069.side04188_sound⟩
def t04189 : Card gx false := ⟨Group069.side04189,Group069.side04189_sound⟩
def t04190 : Card gx false := ⟨Group069.side04190,Group069.side04190_sound⟩
def t04191 : Card gx false := ⟨Group069.side04191,Group069.side04191_sound⟩
def t04192 : Card gx false := ⟨Group069.side04192,Group069.side04192_sound⟩
def t04193 : Card gx false := ⟨Group069.side04193,Group069.side04193_sound⟩
def t04194 : Card gx false := ⟨Group069.side04194,Group069.side04194_sound⟩
def t04195 : Card gx false := ⟨Group069.side04195,Group069.side04195_sound⟩
def t04196 : Card gx false := ⟨Group069.side04196,Group069.side04196_sound⟩
def t04197 : Card gx false := ⟨Group069.side04197,Group069.side04197_sound⟩
def t04198 : Card gx false := ⟨Group069.side04198,Group069.side04198_sound⟩
def t04199 : Card gx false := ⟨Group069.side04199,Group069.side04199_sound⟩
def t04200 : Card gx false := ⟨Group069.side04200,Group069.side04200_sound⟩
def t04201 : Card gy true := ⟨Group069.side04201,Group069.side04201_sound⟩
def t04202 : Card gy true := ⟨Group069.side04202,Group069.side04202_sound⟩
def t04203 : Card gx false := ⟨Group069.side04203,Group069.side04203_sound⟩
def t04204 : Card gx false := ⟨Group069.side04204,Group069.side04204_sound⟩
def t04205 : Card gx false := ⟨Group069.side04205,Group069.side04205_sound⟩
def t04206 : Card gy true := ⟨Group069.side04206,Group069.side04206_sound⟩
def t04207 : Card gy true := ⟨Group069.side04207,Group069.side04207_sound⟩
def t04208 : Card gy true := ⟨Group069.side04208,Group069.side04208_sound⟩
def t04209 : Card gy true := ⟨Group069.side04209,Group069.side04209_sound⟩
def t04210 : Card gy true := ⟨Group069.side04210,Group069.side04210_sound⟩
def t04211 : Card gy true := ⟨Group069.side04211,Group069.side04211_sound⟩
def t04212 : Card gy true := ⟨Group069.side04212,Group069.side04212_sound⟩
def t04213 : Card gy true := ⟨Group069.side04213,Group069.side04213_sound⟩
def t04214 : Card gy true := ⟨Group069.side04214,Group069.side04214_sound⟩
def t04215 : Card gy true := ⟨Group069.side04215,Group069.side04215_sound⟩
def t04216 : Card gx false := ⟨Group069.side04216,Group069.side04216_sound⟩
def t04217 : Card gx false := ⟨Group069.side04217,Group069.side04217_sound⟩
def t04218 : Card gx false := ⟨Group069.side04218,Group069.side04218_sound⟩
def t04219 : Card gy true := ⟨Group069.side04219,Group069.side04219_sound⟩
def t04220 : Card gy true := ⟨Group069.side04220,Group069.side04220_sound⟩
def t04221 : Card gx false := ⟨Group069.side04221,Group069.side04221_sound⟩
def t04222 : Card gx false := ⟨Group069.side04222,Group069.side04222_sound⟩
def t04223 : Card gx false := ⟨Group069.side04223,Group069.side04223_sound⟩
def t04224 : Card gx false := ⟨Group069.side04224,Group069.side04224_sound⟩
def t04225 : Card gy true := ⟨Group069.side04225,Group069.side04225_sound⟩
def t04226 : Card gy true := ⟨Group069.side04226,Group069.side04226_sound⟩
def t04227 : Card gx false := ⟨Group069.side04227,Group069.side04227_sound⟩
def t04228 : Card gx false := ⟨Group069.side04228,Group069.side04228_sound⟩
def t04229 : Card gy true := ⟨Group069.side04229,Group069.side04229_sound⟩
def t04230 : Card gy true := ⟨Group069.side04230,Group069.side04230_sound⟩
def t04231 : Card gx false := ⟨Group069.side04231,Group069.side04231_sound⟩
def t04232 : Card gx false := ⟨Group069.side04232,Group069.side04232_sound⟩
def t04233 : Card gx false := ⟨Group069.side04233,Group069.side04233_sound⟩
def t04234 : Card gx false := ⟨Group069.side04234,Group069.side04234_sound⟩
def t04235 : Card gx false := ⟨Group069.side04235,Group069.side04235_sound⟩
def t04236 : Card gx false := ⟨Group069.side04236,Group069.side04236_sound⟩
def t04237 : Card gx false := ⟨Group069.side04237,Group069.side04237_sound⟩
def t04238 : Card gx false := ⟨Group069.side04238,Group069.side04238_sound⟩
def t04239 : Card gx false := ⟨Group069.side04239,Group069.side04239_sound⟩
def t04240 : Card gx false := ⟨Group069.side04240,Group069.side04240_sound⟩
def t04241 : Card gx false := ⟨Group069.side04241,Group069.side04241_sound⟩
def t04242 : Card gx false := ⟨Group070.side04242,Group070.side04242_sound⟩
def t04243 : Card gx false := ⟨Group070.side04243,Group070.side04243_sound⟩
def t04244 : Card gx false := ⟨Group070.side04244,Group070.side04244_sound⟩
def t04245 : Card gx false := ⟨Group070.side04245,Group070.side04245_sound⟩
def t04246 : Card gx false := ⟨Group070.side04246,Group070.side04246_sound⟩
def t04247 : Card gx false := ⟨Group070.side04247,Group070.side04247_sound⟩
def t04248 : Card gx false := ⟨Group070.side04248,Group070.side04248_sound⟩
def t04249 : Card gx false := ⟨Group070.side04249,Group070.side04249_sound⟩
def t04250 : Card gx false := ⟨Group070.side04250,Group070.side04250_sound⟩
def t04251 : Card gx false := ⟨Group070.side04251,Group070.side04251_sound⟩
def t04252 : Card gx false := ⟨Group070.side04252,Group070.side04252_sound⟩
def t04253 : Card gx false := ⟨Group070.side04253,Group070.side04253_sound⟩
def t04254 : Card gx false := ⟨Group070.side04254,Group070.side04254_sound⟩
def t04255 : Card gx false := ⟨Group070.side04255,Group070.side04255_sound⟩
def t04256 : Card gy true := ⟨Group070.side04256,Group070.side04256_sound⟩
def t04257 : Card gx false := ⟨Group070.side04257,Group070.side04257_sound⟩
def t04258 : Card gy true := ⟨Group070.side04258,Group070.side04258_sound⟩
def t04259 : Card gx false := ⟨Group070.side04259,Group070.side04259_sound⟩
def t04260 : Card gx false := ⟨Group070.side04260,Group070.side04260_sound⟩
def t04261 : Card gx false := ⟨Group070.side04261,Group070.side04261_sound⟩
def t04262 : Card gx false := ⟨Group070.side04262,Group070.side04262_sound⟩
def t04263 : Card gx false := ⟨Group070.side04263,Group070.side04263_sound⟩
def t04264 : Card gx false := ⟨Group070.side04264,Group070.side04264_sound⟩
def t04265 : Card gy true := ⟨Group070.side04265,Group070.side04265_sound⟩
def t04266 : Card gy true := ⟨Group070.side04266,Group070.side04266_sound⟩
def t04267 : Card gx false := ⟨Group070.side04267,Group070.side04267_sound⟩
def t04268 : Card gy true := ⟨Group070.side04268,Group070.side04268_sound⟩
def t04269 : Card gy true := ⟨Group070.side04269,Group070.side04269_sound⟩
def t04270 : Card gy true := ⟨Group070.side04270,Group070.side04270_sound⟩
def t04271 : Card gy true := ⟨Group070.side04271,Group070.side04271_sound⟩
def t04272 : Card gx false := ⟨Group070.side04272,Group070.side04272_sound⟩
def t04273 : Card gx false := ⟨Group070.side04273,Group070.side04273_sound⟩
def t04274 : Card gx false := ⟨Group070.side04274,Group070.side04274_sound⟩
def t04275 : Card gx false := ⟨Group070.side04275,Group070.side04275_sound⟩
def t04276 : Card gx false := ⟨Group070.side04276,Group070.side04276_sound⟩
def t04277 : Card gx false := ⟨Group070.side04277,Group070.side04277_sound⟩
def t04278 : Card gy true := ⟨Group070.side04278,Group070.side04278_sound⟩
def t04279 : Card gy true := ⟨Group070.side04279,Group070.side04279_sound⟩
def t04280 : Card gx false := ⟨Group070.side04280,Group070.side04280_sound⟩
def t04281 : Card gx false := ⟨Group070.side04281,Group070.side04281_sound⟩
def t04282 : Card gx false := ⟨Group070.side04282,Group070.side04282_sound⟩
def t04283 : Card gx false := ⟨Group070.side04283,Group070.side04283_sound⟩
def t04284 : Card gx false := ⟨Group070.side04284,Group070.side04284_sound⟩
def t04285 : Card gx false := ⟨Group070.side04285,Group070.side04285_sound⟩
def t04286 : Card gx false := ⟨Group070.side04286,Group070.side04286_sound⟩
def t04287 : Card gx false := ⟨Group070.side04287,Group070.side04287_sound⟩
def t04288 : Card gx false := ⟨Group070.side04288,Group070.side04288_sound⟩
def t04289 : Card gx false := ⟨Group070.side04289,Group070.side04289_sound⟩
def t04290 : Card gx false := ⟨Group070.side04290,Group070.side04290_sound⟩
def t04291 : Card gx false := ⟨Group070.side04291,Group070.side04291_sound⟩
def t04292 : Card gx false := ⟨Group070.side04292,Group070.side04292_sound⟩
def t04293 : Card gx false := ⟨Group070.side04293,Group070.side04293_sound⟩
def t04294 : Card gx false := ⟨Group070.side04294,Group070.side04294_sound⟩
def t04295 : Card gx false := ⟨Group070.side04295,Group070.side04295_sound⟩
def t04296 : Card gx false := ⟨Group070.side04296,Group070.side04296_sound⟩
def t04297 : Card gx false := ⟨Group071.side04297,Group071.side04297_sound⟩
def t04298 : Card gx false := ⟨Group071.side04298,Group071.side04298_sound⟩
def t04299 : Card gx false := ⟨Group071.side04299,Group071.side04299_sound⟩
def t04300 : Card gx false := ⟨Group071.side04300,Group071.side04300_sound⟩
def t04301 : Card gx false := ⟨Group071.side04301,Group071.side04301_sound⟩
def t04302 : Card gx false := ⟨Group071.side04302,Group071.side04302_sound⟩
def t04303 : Card gx false := ⟨Group071.side04303,Group071.side04303_sound⟩
def t04304 : Card gx false := ⟨Group071.side04304,Group071.side04304_sound⟩
def t04305 : Card gx false := ⟨Group071.side04305,Group071.side04305_sound⟩
def t04306 : Card gx false := ⟨Group071.side04306,Group071.side04306_sound⟩
def t04307 : Card gx false := ⟨Group071.side04307,Group071.side04307_sound⟩
def t04308 : Card gx false := ⟨Group071.side04308,Group071.side04308_sound⟩
def t04309 : Card gx false := ⟨Group071.side04309,Group071.side04309_sound⟩
def t04310 : Card gx false := ⟨Group071.side04310,Group071.side04310_sound⟩
def t04311 : Card gx false := ⟨Group071.side04311,Group071.side04311_sound⟩
def t04312 : Card gx false := ⟨Group071.side04312,Group071.side04312_sound⟩
def t04313 : Card gx false := ⟨Group071.side04313,Group071.side04313_sound⟩
def t04314 : Card gx false := ⟨Group071.side04314,Group071.side04314_sound⟩
def t04315 : Card gx false := ⟨Group071.side04315,Group071.side04315_sound⟩
def t04316 : Card gx false := ⟨Group071.side04316,Group071.side04316_sound⟩
def t04317 : Card gx false := ⟨Group071.side04317,Group071.side04317_sound⟩
def t04318 : Card gx false := ⟨Group071.side04318,Group071.side04318_sound⟩
def t04319 : Card gx false := ⟨Group071.side04319,Group071.side04319_sound⟩
def t04320 : Card gx false := ⟨Group071.side04320,Group071.side04320_sound⟩
def t04321 : Card gx false := ⟨Group071.side04321,Group071.side04321_sound⟩
def t04322 : Card gx false := ⟨Group071.side04322,Group071.side04322_sound⟩
def t04323 : Card gx false := ⟨Group071.side04323,Group071.side04323_sound⟩
def t04324 : Card gx false := ⟨Group071.side04324,Group071.side04324_sound⟩
def t04325 : Card gx false := ⟨Group071.side04325,Group071.side04325_sound⟩
def t04326 : Card gx false := ⟨Group071.side04326,Group071.side04326_sound⟩
def t04327 : Card gx false := ⟨Group071.side04327,Group071.side04327_sound⟩
def t04328 : Card gx false := ⟨Group071.side04328,Group071.side04328_sound⟩
def t04329 : Card gx false := ⟨Group071.side04329,Group071.side04329_sound⟩
def t04330 : Card gx false := ⟨Group071.side04330,Group071.side04330_sound⟩
def t04331 : Card gx false := ⟨Group071.side04331,Group071.side04331_sound⟩
def t04332 : Card gx false := ⟨Group071.side04332,Group071.side04332_sound⟩
def t04333 : Card gx false := ⟨Group071.side04333,Group071.side04333_sound⟩
def t04334 : Card gx false := ⟨Group071.side04334,Group071.side04334_sound⟩
def t04335 : Card gx false := ⟨Group071.side04335,Group071.side04335_sound⟩
def t04336 : Card gx false := ⟨Group071.side04336,Group071.side04336_sound⟩
def t04337 : Card gx false := ⟨Group071.side04337,Group071.side04337_sound⟩
def t04338 : Card gx false := ⟨Group071.side04338,Group071.side04338_sound⟩
def t04339 : Card gx false := ⟨Group071.side04339,Group071.side04339_sound⟩
def t04340 : Card gx false := ⟨Group071.side04340,Group071.side04340_sound⟩
def t04341 : Card gx false := ⟨Group071.side04341,Group071.side04341_sound⟩
def t04342 : Card gx false := ⟨Group071.side04342,Group071.side04342_sound⟩
def t04343 : Card gx false := ⟨Group071.side04343,Group071.side04343_sound⟩
def t04344 : Card gx false := ⟨Group071.side04344,Group071.side04344_sound⟩
def t04345 : Card gx false := ⟨Group071.side04345,Group071.side04345_sound⟩
def t04346 : Card gx false := ⟨Group071.side04346,Group071.side04346_sound⟩
def t04347 : Card gx false := ⟨Group071.side04347,Group071.side04347_sound⟩
def t04348 : Card gx false := ⟨Group071.side04348,Group071.side04348_sound⟩
def t04349 : Card gx false := ⟨Group071.side04349,Group071.side04349_sound⟩
def t04350 : Card gx false := ⟨Group071.side04350,Group071.side04350_sound⟩
def t04351 : Card gx false := ⟨Group071.side04351,Group071.side04351_sound⟩
def t04352 : Card gx false := ⟨Group071.side04352,Group071.side04352_sound⟩
def t04353 : Card gx false := ⟨Group071.side04353,Group071.side04353_sound⟩
def t04354 : Card gx false := ⟨Group071.side04354,Group071.side04354_sound⟩
def t04355 : Card gx false := ⟨Group071.side04355,Group071.side04355_sound⟩
def t04356 : Card gx false := ⟨Group071.side04356,Group071.side04356_sound⟩
def t04357 : Card gx false := ⟨Group071.side04357,Group071.side04357_sound⟩
def t04358 : Card gx false := ⟨Group071.side04358,Group071.side04358_sound⟩
def t04359 : Card gx false := ⟨Group071.side04359,Group071.side04359_sound⟩
def t04360 : Card gx false := ⟨Group071.side04360,Group071.side04360_sound⟩
def t04361 : Card gx false := ⟨Group071.side04361,Group071.side04361_sound⟩
def t04362 : Card gx false := ⟨Group071.side04362,Group071.side04362_sound⟩
def t04363 : Card gx false := ⟨Group071.side04363,Group071.side04363_sound⟩
def t04364 : Card gx false := ⟨Group071.side04364,Group071.side04364_sound⟩
def t04365 : Card gx false := ⟨Group071.side04365,Group071.side04365_sound⟩
def t04366 : Card gx false := ⟨Group071.side04366,Group071.side04366_sound⟩
def t04367 : Card gx false := ⟨Group071.side04367,Group071.side04367_sound⟩
def t04368 : Card gx false := ⟨Group071.side04368,Group071.side04368_sound⟩
def t04369 : Card gx false := ⟨Group071.side04369,Group071.side04369_sound⟩
def t04370 : Card gx false := ⟨Group072.side04370,Group072.side04370_sound⟩
def t04371 : Card gx false := ⟨Group072.side04371,Group072.side04371_sound⟩
def t04372 : Card gx false := ⟨Group072.side04372,Group072.side04372_sound⟩
def t04373 : Card gx false := ⟨Group072.side04373,Group072.side04373_sound⟩
def t04374 : Card gx false := ⟨Group072.side04374,Group072.side04374_sound⟩
def t04375 : Card gx false := ⟨Group072.side04375,Group072.side04375_sound⟩
def t04376 : Card gx false := ⟨Group072.side04376,Group072.side04376_sound⟩
def t04377 : Card gx false := ⟨Group072.side04377,Group072.side04377_sound⟩
def t04378 : Card gx false := ⟨Group072.side04378,Group072.side04378_sound⟩
def t04379 : Card gx false := ⟨Group072.side04379,Group072.side04379_sound⟩
def t04380 : Card gx false := ⟨Group072.side04380,Group072.side04380_sound⟩
def t04381 : Card gx false := ⟨Group072.side04381,Group072.side04381_sound⟩
def t04382 : Card gx false := ⟨Group072.side04382,Group072.side04382_sound⟩
def t04383 : Card gx false := ⟨Group072.side04383,Group072.side04383_sound⟩
def t04384 : Card gx false := ⟨Group072.side04384,Group072.side04384_sound⟩
def t04385 : Card gx false := ⟨Group072.side04385,Group072.side04385_sound⟩
def t04386 : Card gx false := ⟨Group072.side04386,Group072.side04386_sound⟩
def t04387 : Card gx false := ⟨Group072.side04387,Group072.side04387_sound⟩
def t04388 : Card gx false := ⟨Group072.side04388,Group072.side04388_sound⟩
def t04389 : Card gx false := ⟨Group072.side04389,Group072.side04389_sound⟩
def t04390 : Card gx false := ⟨Group072.side04390,Group072.side04390_sound⟩
def t04391 : Card gx false := ⟨Group072.side04391,Group072.side04391_sound⟩
def t04392 : Card gx false := ⟨Group072.side04392,Group072.side04392_sound⟩
def t04393 : Card gx false := ⟨Group072.side04393,Group072.side04393_sound⟩
def t04394 : Card gx false := ⟨Group072.side04394,Group072.side04394_sound⟩
def t04395 : Card gy true := ⟨Group072.side04395,Group072.side04395_sound⟩
def t04396 : Card gy true := ⟨Group072.side04396,Group072.side04396_sound⟩
def t04397 : Card gx false := ⟨Group072.side04397,Group072.side04397_sound⟩
def t04398 : Card gx false := ⟨Group072.side04398,Group072.side04398_sound⟩
def t04399 : Card gy true := ⟨Group072.side04399,Group072.side04399_sound⟩
def t04400 : Card gy true := ⟨Group072.side04400,Group072.side04400_sound⟩
def t04401 : Card gy true := ⟨Group072.side04401,Group072.side04401_sound⟩
def t04402 : Card gy true := ⟨Group072.side04402,Group072.side04402_sound⟩
def t04403 : Card gx false := ⟨Group072.side04403,Group072.side04403_sound⟩
def t04404 : Card gx false := ⟨Group072.side04404,Group072.side04404_sound⟩
def t04405 : Card gx false := ⟨Group072.side04405,Group072.side04405_sound⟩
def t04406 : Card gx false := ⟨Group072.side04406,Group072.side04406_sound⟩
def t04407 : Card gx false := ⟨Group072.side04407,Group072.side04407_sound⟩
def t04408 : Card gx false := ⟨Group072.side04408,Group072.side04408_sound⟩
def t04409 : Card gx false := ⟨Group073.side04409,Group073.side04409_sound⟩
def t04410 : Card gx false := ⟨Group073.side04410,Group073.side04410_sound⟩
def t04411 : Card gx false := ⟨Group073.side04411,Group073.side04411_sound⟩
def t04412 : Card gx false := ⟨Group073.side04412,Group073.side04412_sound⟩
def t04413 : Card gx false := ⟨Group073.side04413,Group073.side04413_sound⟩
def t04414 : Card gx false := ⟨Group073.side04414,Group073.side04414_sound⟩
def t04415 : Card gx false := ⟨Group073.side04415,Group073.side04415_sound⟩
def t04416 : Card gx false := ⟨Group073.side04416,Group073.side04416_sound⟩
def t04417 : Card gy true := ⟨Group073.side04417,Group073.side04417_sound⟩
def t04418 : Card gy true := ⟨Group073.side04418,Group073.side04418_sound⟩
def t04419 : Card gy true := ⟨Group073.side04419,Group073.side04419_sound⟩
def t04420 : Card gy true := ⟨Group073.side04420,Group073.side04420_sound⟩
def t04421 : Card gy true := ⟨Group073.side04421,Group073.side04421_sound⟩
def t04422 : Card gy true := ⟨Group073.side04422,Group073.side04422_sound⟩
def t04423 : Card gx false := ⟨Group073.side04423,Group073.side04423_sound⟩
def t04424 : Card gx false := ⟨Group073.side04424,Group073.side04424_sound⟩
def t04425 : Card gx false := ⟨Group073.side04425,Group073.side04425_sound⟩
def t04426 : Card gx false := ⟨Group073.side04426,Group073.side04426_sound⟩
def t04427 : Card gx false := ⟨Group073.side04427,Group073.side04427_sound⟩
def t04428 : Card gx false := ⟨Group073.side04428,Group073.side04428_sound⟩
def t04429 : Card gy true := ⟨Group073.side04429,Group073.side04429_sound⟩
def t04430 : Card gy true := ⟨Group073.side04430,Group073.side04430_sound⟩
def t04431 : Card gy true := ⟨Group073.side04431,Group073.side04431_sound⟩
def t04432 : Card gy true := ⟨Group073.side04432,Group073.side04432_sound⟩
def t04433 : Card gy true := ⟨Group073.side04433,Group073.side04433_sound⟩
def t04434 : Card gy true := ⟨Group073.side04434,Group073.side04434_sound⟩
def t04435 : Card gx false := ⟨Group073.side04435,Group073.side04435_sound⟩
def t04436 : Card gx false := ⟨Group073.side04436,Group073.side04436_sound⟩
def t04437 : Card gy true := ⟨Group073.side04437,Group073.side04437_sound⟩
def t04438 : Card gy true := ⟨Group073.side04438,Group073.side04438_sound⟩
def t04439 : Card gy true := ⟨Group073.side04439,Group073.side04439_sound⟩
def t04440 : Card gy true := ⟨Group073.side04440,Group073.side04440_sound⟩
def t04441 : Card gy true := ⟨Group073.side04441,Group073.side04441_sound⟩
def t04442 : Card gy true := ⟨Group073.side04442,Group073.side04442_sound⟩
def t04443 : Card gx false := ⟨Group073.side04443,Group073.side04443_sound⟩
def t04444 : Card gx false := ⟨Group073.side04444,Group073.side04444_sound⟩
def t04445 : Card gx false := ⟨Group073.side04445,Group073.side04445_sound⟩
def t04446 : Card gx false := ⟨Group073.side04446,Group073.side04446_sound⟩
def t04447 : Card gx false := ⟨Group073.side04447,Group073.side04447_sound⟩
def t04448 : Card gx false := ⟨Group073.side04448,Group073.side04448_sound⟩
def t04449 : Card gy true := ⟨Group073.side04449,Group073.side04449_sound⟩
def t04450 : Card gy true := ⟨Group073.side04450,Group073.side04450_sound⟩
def t04451 : Card gy true := ⟨Group074.side04451,Group074.side04451_sound⟩
def t04452 : Card gy true := ⟨Group074.side04452,Group074.side04452_sound⟩
def t04453 : Card gx false := ⟨Group074.side04453,Group074.side04453_sound⟩
def t04454 : Card gx false := ⟨Group074.side04454,Group074.side04454_sound⟩
def t04455 : Card gy true := ⟨Group074.side04455,Group074.side04455_sound⟩
def t04456 : Card gy true := ⟨Group074.side04456,Group074.side04456_sound⟩
def t04457 : Card gx false := ⟨Group074.side04457,Group074.side04457_sound⟩
def t04458 : Card gx false := ⟨Group074.side04458,Group074.side04458_sound⟩
def t04459 : Card gy true := ⟨Group074.side04459,Group074.side04459_sound⟩
def t04460 : Card gy true := ⟨Group074.side04460,Group074.side04460_sound⟩
def t04461 : Card gy true := ⟨Group074.side04461,Group074.side04461_sound⟩
def t04462 : Card gy true := ⟨Group074.side04462,Group074.side04462_sound⟩
def t04463 : Card gx false := ⟨Group074.side04463,Group074.side04463_sound⟩
def t04464 : Card gx false := ⟨Group074.side04464,Group074.side04464_sound⟩
def t04465 : Card gx false := ⟨Group074.side04465,Group074.side04465_sound⟩
def t04466 : Card gx false := ⟨Group074.side04466,Group074.side04466_sound⟩
def t04467 : Card gy true := ⟨Group074.side04467,Group074.side04467_sound⟩
def t04468 : Card gy true := ⟨Group074.side04468,Group074.side04468_sound⟩
def t04469 : Card gx false := ⟨Group074.side04469,Group074.side04469_sound⟩
def t04470 : Card gx false := ⟨Group074.side04470,Group074.side04470_sound⟩
def t04471 : Card gx false := ⟨Group074.side04471,Group074.side04471_sound⟩
def t04472 : Card gx false := ⟨Group074.side04472,Group074.side04472_sound⟩
def t04473 : Card gx false := ⟨Group074.side04473,Group074.side04473_sound⟩
def t04474 : Card gx false := ⟨Group074.side04474,Group074.side04474_sound⟩
def t04475 : Card gx false := ⟨Group074.side04475,Group074.side04475_sound⟩
def t04476 : Card gx false := ⟨Group074.side04476,Group074.side04476_sound⟩
def t04477 : Card gx false := ⟨Group074.side04477,Group074.side04477_sound⟩
def t04478 : Card gx false := ⟨Group074.side04478,Group074.side04478_sound⟩
def t04479 : Card gx false := ⟨Group074.side04479,Group074.side04479_sound⟩
def t04480 : Card gx false := ⟨Group074.side04480,Group074.side04480_sound⟩
def t04481 : Card gx false := ⟨Group074.side04481,Group074.side04481_sound⟩
def t04482 : Card gx false := ⟨Group074.side04482,Group074.side04482_sound⟩
def t04483 : Card gx false := ⟨Group074.side04483,Group074.side04483_sound⟩
def t04484 : Card gx false := ⟨Group074.side04484,Group074.side04484_sound⟩
def t04485 : Card gx false := ⟨Group074.side04485,Group074.side04485_sound⟩
def t04486 : Card gx false := ⟨Group074.side04486,Group074.side04486_sound⟩
def t04487 : Card gx false := ⟨Group074.side04487,Group074.side04487_sound⟩
def t04488 : Card gx false := ⟨Group074.side04488,Group074.side04488_sound⟩
def t04489 : Card gx false := ⟨Group074.side04489,Group074.side04489_sound⟩
def t04490 : Card gx false := ⟨Group074.side04490,Group074.side04490_sound⟩
def t04491 : Card gx false := ⟨Group074.side04491,Group074.side04491_sound⟩
def t04492 : Card gx false := ⟨Group074.side04492,Group074.side04492_sound⟩
def t04493 : Card gx false := ⟨Group074.side04493,Group074.side04493_sound⟩
def t04494 : Card gx false := ⟨Group075.side04494,Group075.side04494_sound⟩
def t04495 : Card gx false := ⟨Group075.side04495,Group075.side04495_sound⟩
def t04496 : Card gx false := ⟨Group075.side04496,Group075.side04496_sound⟩
def t04497 : Card gx false := ⟨Group075.side04497,Group075.side04497_sound⟩
def t04498 : Card gx false := ⟨Group075.side04498,Group075.side04498_sound⟩
def t04499 : Card gx false := ⟨Group075.side04499,Group075.side04499_sound⟩
def t04500 : Card gx false := ⟨Group075.side04500,Group075.side04500_sound⟩
def t04501 : Card gx false := ⟨Group075.side04501,Group075.side04501_sound⟩
def t04502 : Card gx false := ⟨Group075.side04502,Group075.side04502_sound⟩
def t04503 : Card gx false := ⟨Group075.side04503,Group075.side04503_sound⟩
def t04504 : Card gx false := ⟨Group075.side04504,Group075.side04504_sound⟩
def t04505 : Card gx false := ⟨Group075.side04505,Group075.side04505_sound⟩
def t04506 : Card gx false := ⟨Group075.side04506,Group075.side04506_sound⟩
def t04507 : Card gx false := ⟨Group075.side04507,Group075.side04507_sound⟩
def t04508 : Card gx false := ⟨Group075.side04508,Group075.side04508_sound⟩
def t04509 : Card gx false := ⟨Group075.side04509,Group075.side04509_sound⟩
def t04510 : Card gx false := ⟨Group075.side04510,Group075.side04510_sound⟩
def t04511 : Card gx false := ⟨Group075.side04511,Group075.side04511_sound⟩
def t04512 : Card gx false := ⟨Group075.side04512,Group075.side04512_sound⟩
def t04513 : Card gx false := ⟨Group075.side04513,Group075.side04513_sound⟩
def t04514 : Card gx false := ⟨Group075.side04514,Group075.side04514_sound⟩
def t04515 : Card gx false := ⟨Group075.side04515,Group075.side04515_sound⟩
def t04516 : Card gx false := ⟨Group075.side04516,Group075.side04516_sound⟩
def t04517 : Card gx false := ⟨Group075.side04517,Group075.side04517_sound⟩
def t04518 : Card gx false := ⟨Group075.side04518,Group075.side04518_sound⟩
def t04519 : Card gx false := ⟨Group075.side04519,Group075.side04519_sound⟩
def t04520 : Card gx false := ⟨Group075.side04520,Group075.side04520_sound⟩
def t04521 : Card gy true := ⟨Group075.side04521,Group075.side04521_sound⟩
def t04522 : Card gy true := ⟨Group075.side04522,Group075.side04522_sound⟩
def t04523 : Card gx false := ⟨Group075.side04523,Group075.side04523_sound⟩
def t04524 : Card gx false := ⟨Group075.side04524,Group075.side04524_sound⟩
def t04525 : Card gy true := ⟨Group075.side04525,Group075.side04525_sound⟩
def t04526 : Card gy true := ⟨Group075.side04526,Group075.side04526_sound⟩
def t04527 : Card gx false := ⟨Group075.side04527,Group075.side04527_sound⟩
def t04528 : Card gx false := ⟨Group075.side04528,Group075.side04528_sound⟩
def t04529 : Card gy true := ⟨Group075.side04529,Group075.side04529_sound⟩
def t04530 : Card gy true := ⟨Group075.side04530,Group075.side04530_sound⟩
def t04531 : Card gy true := ⟨Group075.side04531,Group075.side04531_sound⟩
def t04532 : Card gy true := ⟨Group075.side04532,Group075.side04532_sound⟩
def t04533 : Card gx false := ⟨Group075.side04533,Group075.side04533_sound⟩
def t04534 : Card gx false := ⟨Group075.side04534,Group075.side04534_sound⟩
def t04535 : Card gx false := ⟨Group075.side04535,Group075.side04535_sound⟩
def t04536 : Card gx false := ⟨Group076.side04536,Group076.side04536_sound⟩
def t04537 : Card gx false := ⟨Group076.side04537,Group076.side04537_sound⟩
def t04538 : Card gx false := ⟨Group076.side04538,Group076.side04538_sound⟩
def t04539 : Card gx false := ⟨Group076.side04539,Group076.side04539_sound⟩
def t04540 : Card gx false := ⟨Group076.side04540,Group076.side04540_sound⟩
def t04541 : Card gx false := ⟨Group076.side04541,Group076.side04541_sound⟩
def t04542 : Card gx false := ⟨Group076.side04542,Group076.side04542_sound⟩
def t04543 : Card gx false := ⟨Group076.side04543,Group076.side04543_sound⟩
def t04544 : Card gx false := ⟨Group076.side04544,Group076.side04544_sound⟩
def t04545 : Card gx false := ⟨Group076.side04545,Group076.side04545_sound⟩
def t04546 : Card gx false := ⟨Group076.side04546,Group076.side04546_sound⟩
def t04547 : Card gx false := ⟨Group076.side04547,Group076.side04547_sound⟩
def t04548 : Card gx false := ⟨Group076.side04548,Group076.side04548_sound⟩
def t04549 : Card gx false := ⟨Group076.side04549,Group076.side04549_sound⟩
def t04550 : Card gy true := ⟨Group076.side04550,Group076.side04550_sound⟩
def t04551 : Card gy true := ⟨Group076.side04551,Group076.side04551_sound⟩
def t04552 : Card gx false := ⟨Group076.side04552,Group076.side04552_sound⟩
def t04553 : Card gx false := ⟨Group076.side04553,Group076.side04553_sound⟩
def t04554 : Card gx false := ⟨Group076.side04554,Group076.side04554_sound⟩
def t04555 : Card gx false := ⟨Group076.side04555,Group076.side04555_sound⟩
def t04556 : Card gx false := ⟨Group076.side04556,Group076.side04556_sound⟩
def t04557 : Card gx false := ⟨Group076.side04557,Group076.side04557_sound⟩
def t04558 : Card gx false := ⟨Group076.side04558,Group076.side04558_sound⟩
def t04559 : Card gx false := ⟨Group076.side04559,Group076.side04559_sound⟩
def t04560 : Card gx false := ⟨Group076.side04560,Group076.side04560_sound⟩
def t04561 : Card gx false := ⟨Group076.side04561,Group076.side04561_sound⟩
def t04562 : Card gy true := ⟨Group076.side04562,Group076.side04562_sound⟩
def t04563 : Card gy true := ⟨Group076.side04563,Group076.side04563_sound⟩
def t04564 : Card gx false := ⟨Group076.side04564,Group076.side04564_sound⟩
def t04565 : Card gx false := ⟨Group076.side04565,Group076.side04565_sound⟩
def t04566 : Card gx false := ⟨Group076.side04566,Group076.side04566_sound⟩
def t04567 : Card gx false := ⟨Group076.side04567,Group076.side04567_sound⟩
def t04568 : Card gy true := ⟨Group076.side04568,Group076.side04568_sound⟩
def t04569 : Card gy true := ⟨Group076.side04569,Group076.side04569_sound⟩
def t04570 : Card gy true := ⟨Group076.side04570,Group076.side04570_sound⟩
def t04571 : Card gy true := ⟨Group076.side04571,Group076.side04571_sound⟩
def t04572 : Card gx false := ⟨Group076.side04572,Group076.side04572_sound⟩
def t04573 : Card gx false := ⟨Group077.side04573,Group077.side04573_sound⟩
def t04574 : Card gx false := ⟨Group077.side04574,Group077.side04574_sound⟩
def t04575 : Card gx false := ⟨Group077.side04575,Group077.side04575_sound⟩
def t04576 : Card gx false := ⟨Group077.side04576,Group077.side04576_sound⟩
def t04577 : Card gx false := ⟨Group077.side04577,Group077.side04577_sound⟩
def t04578 : Card gx false := ⟨Group077.side04578,Group077.side04578_sound⟩
def t04579 : Card gx false := ⟨Group077.side04579,Group077.side04579_sound⟩
def t04580 : Card gx false := ⟨Group077.side04580,Group077.side04580_sound⟩
def t04581 : Card gy true := ⟨Group077.side04581,Group077.side04581_sound⟩
def t04582 : Card gy true := ⟨Group077.side04582,Group077.side04582_sound⟩
def t04583 : Card gy true := ⟨Group077.side04583,Group077.side04583_sound⟩
def t04584 : Card gy true := ⟨Group077.side04584,Group077.side04584_sound⟩
def t04585 : Card gx false := ⟨Group077.side04585,Group077.side04585_sound⟩
def t04586 : Card gx false := ⟨Group077.side04586,Group077.side04586_sound⟩
def t04587 : Card gx false := ⟨Group077.side04587,Group077.side04587_sound⟩
def t04588 : Card gx false := ⟨Group077.side04588,Group077.side04588_sound⟩
def t04589 : Card gx false := ⟨Group077.side04589,Group077.side04589_sound⟩
def t04590 : Card gx false := ⟨Group077.side04590,Group077.side04590_sound⟩
def t04591 : Card gx false := ⟨Group077.side04591,Group077.side04591_sound⟩
def t04592 : Card gx false := ⟨Group077.side04592,Group077.side04592_sound⟩
def t04593 : Card gx false := ⟨Group077.side04593,Group077.side04593_sound⟩
def t04594 : Card gx false := ⟨Group077.side04594,Group077.side04594_sound⟩
def t04595 : Card gx false := ⟨Group077.side04595,Group077.side04595_sound⟩
def t04596 : Card gx false := ⟨Group077.side04596,Group077.side04596_sound⟩
def t04597 : Card gx false := ⟨Group077.side04597,Group077.side04597_sound⟩
def t04598 : Card gx false := ⟨Group077.side04598,Group077.side04598_sound⟩
def t04599 : Card gx false := ⟨Group077.side04599,Group077.side04599_sound⟩
def t04600 : Card gx false := ⟨Group077.side04600,Group077.side04600_sound⟩
def t04601 : Card gy true := ⟨Group077.side04601,Group077.side04601_sound⟩
def t04602 : Card gy true := ⟨Group077.side04602,Group077.side04602_sound⟩
def t04603 : Card gy true := ⟨Group077.side04603,Group077.side04603_sound⟩
def t04604 : Card gy true := ⟨Group077.side04604,Group077.side04604_sound⟩
def t04605 : Card gx false := ⟨Group077.side04605,Group077.side04605_sound⟩
def t04606 : Card gx false := ⟨Group077.side04606,Group077.side04606_sound⟩
def t04607 : Card gy true := ⟨Group077.side04607,Group077.side04607_sound⟩
def t04608 : Card gy true := ⟨Group077.side04608,Group077.side04608_sound⟩
def t04609 : Card gx false := ⟨Group077.side04609,Group077.side04609_sound⟩
def t04610 : Card gx false := ⟨Group078.side04610,Group078.side04610_sound⟩
def t04611 : Card gy true := ⟨Group078.side04611,Group078.side04611_sound⟩
def t04612 : Card gy true := ⟨Group078.side04612,Group078.side04612_sound⟩
def t04613 : Card gx false := ⟨Group078.side04613,Group078.side04613_sound⟩
def t04614 : Card gx false := ⟨Group078.side04614,Group078.side04614_sound⟩
def t04615 : Card gx false := ⟨Group078.side04615,Group078.side04615_sound⟩
def t04616 : Card gx false := ⟨Group078.side04616,Group078.side04616_sound⟩
def t04617 : Card gx false := ⟨Group078.side04617,Group078.side04617_sound⟩
def t04618 : Card gx false := ⟨Group078.side04618,Group078.side04618_sound⟩
def t04619 : Card gx false := ⟨Group078.side04619,Group078.side04619_sound⟩
def t04620 : Card gx false := ⟨Group078.side04620,Group078.side04620_sound⟩
def t04621 : Card gx false := ⟨Group078.side04621,Group078.side04621_sound⟩
def t04622 : Card gx false := ⟨Group078.side04622,Group078.side04622_sound⟩
def t04623 : Card gx false := ⟨Group078.side04623,Group078.side04623_sound⟩
def t04624 : Card gx false := ⟨Group078.side04624,Group078.side04624_sound⟩
def t04625 : Card gx false := ⟨Group078.side04625,Group078.side04625_sound⟩
def t04626 : Card gx false := ⟨Group078.side04626,Group078.side04626_sound⟩
def t04627 : Card gx false := ⟨Group078.side04627,Group078.side04627_sound⟩
def t04628 : Card gx false := ⟨Group078.side04628,Group078.side04628_sound⟩
def t04629 : Card gx false := ⟨Group078.side04629,Group078.side04629_sound⟩
def t04630 : Card gx false := ⟨Group078.side04630,Group078.side04630_sound⟩
def t04631 : Card gx false := ⟨Group078.side04631,Group078.side04631_sound⟩
def t04632 : Card gx false := ⟨Group078.side04632,Group078.side04632_sound⟩
def t04633 : Card gx false := ⟨Group078.side04633,Group078.side04633_sound⟩
def t04634 : Card gx false := ⟨Group078.side04634,Group078.side04634_sound⟩
def t04635 : Card gx false := ⟨Group078.side04635,Group078.side04635_sound⟩
def t04636 : Card gx false := ⟨Group078.side04636,Group078.side04636_sound⟩
def t04637 : Card gx false := ⟨Group078.side04637,Group078.side04637_sound⟩
def t04638 : Card gx false := ⟨Group078.side04638,Group078.side04638_sound⟩
def t04639 : Card gx false := ⟨Group078.side04639,Group078.side04639_sound⟩
def t04640 : Card gx false := ⟨Group078.side04640,Group078.side04640_sound⟩
def t04641 : Card gx false := ⟨Group078.side04641,Group078.side04641_sound⟩
def t04642 : Card gx false := ⟨Group078.side04642,Group078.side04642_sound⟩
def t04643 : Card gx false := ⟨Group078.side04643,Group078.side04643_sound⟩
def t04644 : Card gx false := ⟨Group078.side04644,Group078.side04644_sound⟩
def t04645 : Card gx false := ⟨Group078.side04645,Group078.side04645_sound⟩
def t04646 : Card gx false := ⟨Group078.side04646,Group078.side04646_sound⟩
def t04647 : Card gx false := ⟨Group078.side04647,Group078.side04647_sound⟩
def t04648 : Card gx false := ⟨Group078.side04648,Group078.side04648_sound⟩
def t04649 : Card gx false := ⟨Group079.side04649,Group079.side04649_sound⟩
def t04650 : Card gx false := ⟨Group079.side04650,Group079.side04650_sound⟩
def t04651 : Card gx false := ⟨Group079.side04651,Group079.side04651_sound⟩
def t04652 : Card gx false := ⟨Group079.side04652,Group079.side04652_sound⟩
def t04653 : Card gx false := ⟨Group079.side04653,Group079.side04653_sound⟩
def t04654 : Card gx false := ⟨Group079.side04654,Group079.side04654_sound⟩
def t04655 : Card gx false := ⟨Group079.side04655,Group079.side04655_sound⟩
def t04656 : Card gx false := ⟨Group079.side04656,Group079.side04656_sound⟩
def t04657 : Card gx false := ⟨Group079.side04657,Group079.side04657_sound⟩
def t04658 : Card gx false := ⟨Group079.side04658,Group079.side04658_sound⟩
def t04659 : Card gx false := ⟨Group079.side04659,Group079.side04659_sound⟩
def t04660 : Card gx false := ⟨Group079.side04660,Group079.side04660_sound⟩
def t04661 : Card gx false := ⟨Group079.side04661,Group079.side04661_sound⟩
def t04662 : Card gx false := ⟨Group079.side04662,Group079.side04662_sound⟩
def t04663 : Card gx false := ⟨Group079.side04663,Group079.side04663_sound⟩
def t04664 : Card gx false := ⟨Group079.side04664,Group079.side04664_sound⟩
def t04665 : Card gx false := ⟨Group079.side04665,Group079.side04665_sound⟩
def t04666 : Card gx false := ⟨Group079.side04666,Group079.side04666_sound⟩
def t04667 : Card gx false := ⟨Group079.side04667,Group079.side04667_sound⟩
def t04668 : Card gx false := ⟨Group079.side04668,Group079.side04668_sound⟩
def t04669 : Card gx false := ⟨Group079.side04669,Group079.side04669_sound⟩
def t04670 : Card gx false := ⟨Group079.side04670,Group079.side04670_sound⟩
def t04671 : Card gx false := ⟨Group079.side04671,Group079.side04671_sound⟩
def t04672 : Card gx false := ⟨Group079.side04672,Group079.side04672_sound⟩
def t04673 : Card gx false := ⟨Group079.side04673,Group079.side04673_sound⟩
def t04674 : Card gx false := ⟨Group079.side04674,Group079.side04674_sound⟩
def t04675 : Card gx false := ⟨Group079.side04675,Group079.side04675_sound⟩
def t04676 : Card gx false := ⟨Group079.side04676,Group079.side04676_sound⟩
def t04677 : Card gx false := ⟨Group079.side04677,Group079.side04677_sound⟩
def t04678 : Card gx false := ⟨Group079.side04678,Group079.side04678_sound⟩
def t04679 : Card gx false := ⟨Group079.side04679,Group079.side04679_sound⟩
def t04680 : Card gx false := ⟨Group079.side04680,Group079.side04680_sound⟩
def t04681 : Card gx false := ⟨Group079.side04681,Group079.side04681_sound⟩
def t04682 : Card gx false := ⟨Group079.side04682,Group079.side04682_sound⟩
def t04683 : Card gx false := ⟨Group079.side04683,Group079.side04683_sound⟩
def t04684 : Card gx false := ⟨Group079.side04684,Group079.side04684_sound⟩
def t04685 : Card gx false := ⟨Group079.side04685,Group079.side04685_sound⟩
def t04686 : Card gx false := ⟨Group079.side04686,Group079.side04686_sound⟩
def t04687 : Card gx false := ⟨Group079.side04687,Group079.side04687_sound⟩
def t04688 : Card gx false := ⟨Group079.side04688,Group079.side04688_sound⟩
def t04689 : Card gx false := ⟨Group079.side04689,Group079.side04689_sound⟩
def t04690 : Card gx false := ⟨Group079.side04690,Group079.side04690_sound⟩
def t04691 : Card gx false := ⟨Group079.side04691,Group079.side04691_sound⟩
def t04692 : Card gx false := ⟨Group079.side04692,Group079.side04692_sound⟩
def t04693 : Card gx false := ⟨Group079.side04693,Group079.side04693_sound⟩
def t04694 : Card gx false := ⟨Group079.side04694,Group079.side04694_sound⟩
def t04695 : Card gx false := ⟨Group079.side04695,Group079.side04695_sound⟩
def t04696 : Card gx false := ⟨Group079.side04696,Group079.side04696_sound⟩
def t04697 : Card gx false := ⟨Group079.side04697,Group079.side04697_sound⟩
def t04698 : Card gx false := ⟨Group079.side04698,Group079.side04698_sound⟩
def t04699 : Card gx false := ⟨Group079.side04699,Group079.side04699_sound⟩
def t04700 : Card gx false := ⟨Group079.side04700,Group079.side04700_sound⟩
def t04701 : Card gx false := ⟨Group079.side04701,Group079.side04701_sound⟩
def t04702 : Card gx false := ⟨Group079.side04702,Group079.side04702_sound⟩
def t04703 : Card gx false := ⟨Group079.side04703,Group079.side04703_sound⟩
def t04704 : Card gx false := ⟨Group079.side04704,Group079.side04704_sound⟩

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
(.stop 63 t04043 t04044)
(.stop 95 t04045 t04044))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04043 t04046)
(.stop 95 t04045 t04046))
(.stop 95 t04047 t04048)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04043 t04049)
(.stop 95 t04045 t04049))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04043 t04050)
(.left false 62500000000000000000000000
(.stop 95 t04051 t04050)
(.stop 95 t04052 t04050)))
(.left true 9765625000000000000000000
(.stop 95 t04043 t04053)
(.left false 62500000000000000000000000
(.stop 95 t04051 t04053)
(.stop 95 t04052 t04053))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04054 t04044)
(.left false 187500000000000000000000000
(.stop 95 t04055 t04044)
(.stop 95 t04056 t04044)))
(.left true 9765625000000000000000000
(.stop 95 t04054 t04057)
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04055 t04046)
(.stop 95 t04055 t04048))
(.right true 23203125000000000000000000
(.stop 95 t04056 t04046)
(.stop 95 t04056 t04048)))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04054 t04049)
(.left false 187500000000000000000000000
(.stop 95 t04055 t04049)
(.stop 95 t04056 t04049)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 63 t04054 t04050)
(.stop 95 t04054 t04053))
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04055 t04050)
(.right false 124500000000000000000000000
(.stop 95 t04055 t04058)
(.stop 95 t04055 t04059)))
(.right true 23203125000000000000000000
(.stop 95 t04056 t04050)
(.stop 95 t04056 t04053)))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04043 t04060)
(.right true 23203125000000000000000000
(.stop 63 t04043 t04061)
(.stop 95 t04043 t04062)))
(.left false 62500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04051 t04060)
(.left true 32958984375000000000000000
(.stop 95 t04063 t04064)
(.stop 95 t04065 t04064)))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04066 t04060)
(.right true 23203125000000000000000000
(.stop 63 t04066 t04061)
(.stop 95 t04066 t04062)))
(.stop 95 t04067 t04068))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04043 t04069)
(.stop 95 t04043 t04070))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t04063 t04071)
(.stop 95 t04065 t04071))
(.left true 32958984375000000000000000
(.stop 95 t04066 t04071)
(.stop 95 t04067 t04071)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04054 t04060)
(.right true 23203125000000000000000000
(.stop 63 t04054 t04061)
(.stop 95 t04054 t04062)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04055 t04060)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04072 t04061)
(.stop 95 t04072 t04062))
(.stop 95 t04073 t04064)))
(.right true 6875000000000000000000000
(.stop 95 t04056 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04056 t04061)
(.left true 32958984375000000000000000
(.stop 95 t04074 t04062)
(.stop 95 t04075 t04062))))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04054 t04069)
(.stop 95 t04054 t04070))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t04072 t04071)
(.stop 95 t04073 t04071))
(.left true 32958984375000000000000000
(.stop 95 t04074 t04071)
(.stop 95 t04075 t04071)))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04076 t04077)
(.stop 95 t04078 t04077))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 95 t04076 t04068)
(.stop 95 t04076 t04071))
(.stop 95 t04078 t04079)))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t04080 t04081)
(.right true 6875000000000000000000000
(.stop 63 t04082 t04044)
(.stop 95 t04082 t04057)))
(.left false 187500000000000000000000000
(.stop 95 t04080 t04083)
(.right true 6875000000000000000000000
(.stop 63 t04082 t04049)
(.stop 95 t04082 t04084))))
(.left false 187500000000000000000000000
(.stop 95 t04085 t04077)
(.right false 83000000000000000000000000
(.stop 95 t04086 t04081)
(.stop 95 t04086 t04083))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t04080 t04068)
(.stop 95 t04082 t04068))
(.left false 187500000000000000000000000
(.stop 95 t04080 t04071)
(.stop 95 t04082 t04071)))
(.left false 187500000000000000000000000
(.stop 95 t04085 t04079)
(.right false 249000000000000000000000000
(.stop 95 t04086 t04068)
(.stop 95 t04086 t04071))))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t04087 t04077)
(.stop 95 t04087 t04079))
(.stop 63 t04088 t04089))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t04090 t04077)
(.stop 95 t04091 t04077))
(.left false 187500000000000000000000000
(.stop 95 t04090 t04079)
(.stop 127 t04091 t04079)))
(.left false 187500000000000000000000000
(.stop 63 t04092 t04089)
(.right false 166000000000000000000000000
(.stop 63 t04093 t04077)
(.stop 95 t04093 t04079)))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04094 t04044)
(.stop 95 t04095 t04044))
(.right true 23203125000000000000000000
(.stop 95 t04096 t04046)
(.stop 95 t04096 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04097 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04097 t04046)
(.stop 95 t04097 t04048))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04094 t04049)
(.stop 95 t04095 t04049))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04094 t04050)
(.right false 124500000000000000000000000
(.stop 95 t04095 t04098)
(.stop 95 t04095 t04099)))
(.right false 124500000000000000000000000
(.stop 95 t04096 t04058)
(.stop 95 t04096 t04059))))
(.right true 6875000000000000000000000
(.stop 95 t04097 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04097 t04050)
(.right false 124500000000000000000000000
(.stop 95 t04097 t04058)
(.stop 95 t04097 t04059))))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04096 t04060)
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t04094 t04061)
(.stop 95 t04095 t04061))
(.left true 9765625000000000000000000
(.stop 95 t04094 t04062)
(.left true 32958984375000000000000000
(.stop 95 t04100 t04062)
(.stop 95 t04101 t04062)))))
(.right true 6875000000000000000000000
(.stop 95 t04097 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04097 t04061)
(.right false 207500000000000000000000000
(.stop 95 t04097 t04102)
(.stop 95 t04097 t04103)))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t04094 t04071)
(.right true 6875000000000000000000000
(.stop 95 t04095 t04069)
(.left true 32958984375000000000000000
(.stop 95 t04100 t04070)
(.right true 23203125000000000000000000
(.stop 95 t04101 t04104)
(.stop 95 t04101 t04105)))))
(.right true 6875000000000000000000000
(.stop 95 t04097 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04097 t04104)
(.stop 95 t04097 t04105))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04106 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04106 t04046)
(.stop 95 t04106 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04106 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04106 t04050)
(.stop 95 t04106 t04053))))
(.left false 312500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04107 t04044)
(.stop 95 t04107 t04057))
(.right true 6875000000000000000000000
(.stop 63 t04107 t04049)
(.stop 95 t04107 t04084)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04108 t04044)
(.stop 127 t04108 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04108 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04108 t04050)
(.stop 95 t04108 t04053))))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t04109 t04060)
(.stop 95 t04109 t04064))
(.right true 6875000000000000000000000
(.stop 95 t04110 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04110 t04061)
(.stop 95 t04110 t04062))))
(.left false 312500000000000000000000000
(.stop 95 t04109 t04071)
(.stop 127 t04110 t04071)))
(.left false 312500000000000000000000000
(.right false 249000000000000000000000000
(.stop 127 t04107 t04068)
(.stop 95 t04107 t04071))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04108 t04060)
(.left true 203094482421875000000000000
(.stop 95 t04111 t04064)
(.stop 95 t04112 t04064)))
(.stop 127 t04108 t04071)))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04113 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04113 t04046)
(.stop 95 t04113 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04114 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04114 t04046)
(.stop 95 t04114 t04048))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04113 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04113 t04050)
(.stop 95 t04113 t04053)))
(.right true 6875000000000000000000000
(.stop 95 t04114 t04049)
(.right true 23203125000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t04115 t04050)
(.stop 95 t04116 t04050))
(.right false 124500000000000000000000000
(.stop 95 t04114 t04058)
(.stop 127 t04114 t04059))))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04113 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04113 t04061)
(.stop 95 t04113 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04114 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04114 t04061)
(.left true 203094482421875000000000000
(.stop 95 t04115 t04062)
(.stop 95 t04116 t04062)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04113 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04113 t04104)
(.stop 95 t04113 t04105)))
(.left true 203094482421875000000000000
(.stop 127 t04115 t04071)
(.left false 437500000000000000000000000
(.stop 95 t04117 t04071)
(.stop 95 t04118 t04071)))))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04119 t04077)
(.stop 95 t04120 t04077))
(.right false 83000000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04121 t04081)
(.stop 95 t04122 t04081))
(.left true 335235595703125000000000000
(.stop 95 t04121 t04083)
(.stop 95 t04122 t04083))))
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04119 t04079)
(.stop 95 t04120 t04079))
(.right false 249000000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04121 t04068)
(.stop 95 t04122 t04068))
(.left true 335235595703125000000000000
(.stop 95 t04121 t04071)
(.stop 95 t04122 t04071)))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t04123 t04077)
(.left true 514984130859375000000000000
(.stop 95 t04124 t04079)
(.stop 63 t04125 t04079)))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t04126 t04077)
(.stop 63 t04127 t04077))
(.left true 514984130859375000000000000
(.stop 95 t04126 t04079)
(.stop 95 t04127 t04079)))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04128 t04081)
(.stop 95 t04129 t04081))
(.right true 6875000000000000000000000
(.stop 95 t04130 t04044)
(.left true 335235595703125000000000000
(.stop 95 t04131 t04057)
(.stop 127 t04132 t04057))))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04128 t04083)
(.stop 127 t04129 t04083))
(.right true 6875000000000000000000000
(.stop 95 t04130 t04049)
(.left true 335235595703125000000000000
(.stop 127 t04131 t04084)
(.right true 23203125000000000000000000
(.stop 95 t04132 t04050)
(.stop 95 t04132 t04053))))))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04128 t04068)
(.stop 95 t04129 t04068))
(.left true 335235595703125000000000000
(.stop 127 t04131 t04068)
(.right true 6875000000000000000000000
(.stop 95 t04132 t04060)
(.stop 127 t04132 t04064))))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04128 t04071)
(.stop 95 t04129 t04071))
(.left true 335235595703125000000000000
(.stop 127 t04131 t04071)
(.stop 127 t04132 t04071)))))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.stop 95 t04133 t04081)
(.stop 127 t04133 t04083))
(.stop 127 t04134 t04077))
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04135 t04044)
(.stop 127 t04135 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04135 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04135 t04050)
(.stop 95 t04135 t04053))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04136 t04044)
(.stop 127 t04136 t04057))
(.right true 6875000000000000000000000
(.stop 95 t04136 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04136 t04050)
(.stop 95 t04136 t04053))))))
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.stop 127 t04133 t04068)
(.stop 95 t04133 t04071))
(.right false 249000000000000000000000000
(.stop 95 t04134 t04068)
(.stop 95 t04134 t04071)))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04135 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04135 t04061)
(.stop 127 t04135 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04135 t04069)
(.stop 159 t04135 t04070)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04136 t04060)
(.left true 568218231201171875000000000
(.stop 127 t04137 t04064)
(.stop 95 t04138 t04064)))
(.left true 568218231201171875000000000
(.stop 127 t04137 t04071)
(.stop 127 t04138 t04071)))))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.stop 63 t04139 t04089)
(.stop 47 t04140 t04089))
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.stop 63 t04141 t04089)
(.stop 47 t04142 t04089))
(.stop 47 t04143 t04089)))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.stop 31 t04144 t04089)
(.stop 31 t04145 t04089))
(.stop 31 t04146 t04089)))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t04147 t04089)
(.stop 47 t04148 t04089))
(.left true 749664306640625000000000000
(.stop 95 t04149 t04089)
(.stop 63 t04150 t04089)))
(.left true 1046600341796875000000000000
(.stop 47 t04151 t04089)
(.stop 47 t04152 t04089)))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.stop 95 t04153 t04077)
(.stop 95 t04153 t04079))
(.stop 95 t04154 t04089))
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.stop 95 t04155 t04081)
(.stop 127 t04155 t04083))
(.stop 95 t04156 t04077))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.stop 127 t04155 t04068)
(.stop 127 t04155 t04071))
(.stop 127 t04156 t04079))))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.stop 47 t04157 t04089)
(.stop 63 t04158 t04089))
(.stop 47 t04159 t04089))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.stop 47 t04160 t04089)
(.stop 31 t04161 t04089))
(.left true 1624755859375000000000000000
(.stop 47 t04162 t04089)
(.stop 31 t04163 t04089)))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t04164 t04089)
(.stop 23 t04165 t04089))
(.left true 2681884765625000000000000000
(.stop 31 t04166 t04089)
(.stop 23 t04167 t04089)))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t04168 t04089)
(.stop 15 t04169 t04089))
(.left true 4119873046875000000000000000
(.stop 23 t04170 t04089)
(.stop 15 t04171 t04089))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04172 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04172 t04046)
(.stop 95 t04172 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04172 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04172 t04050)
(.right false 124500000000000000000000000
(.stop 95 t04172 t04058)
(.stop 95 t04172 t04059)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04172 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04172 t04061)
(.right false 207500000000000000000000000
(.stop 95 t04172 t04102)
(.stop 95 t04172 t04103))))
(.right true 6875000000000000000000000
(.stop 95 t04172 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04172 t04104)
(.stop 95 t04172 t04105)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04173 t04044)
(.stop 95 t04174 t04044))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04173 t04046)
(.stop 95 t04173 t04048))
(.right true 23203125000000000000000000
(.stop 95 t04174 t04046)
(.stop 127 t04174 t04048))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04175 t04044)
(.stop 95 t04176 t04044))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04175 t04046)
(.stop 95 t04176 t04046))
(.left true 152587890625000000000000000
(.stop 95 t04175 t04048)
(.stop 127 t04176 t04048)))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04173 t04049)
(.stop 95 t04174 t04049))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04173 t04050)
(.right false 124500000000000000000000000
(.stop 95 t04174 t04098)
(.stop 95 t04174 t04099)))
(.left true 152587890625000000000000000
(.stop 95 t04173 t04053)
(.right false 124500000000000000000000000
(.stop 127 t04174 t04058)
(.stop 127 t04174 t04059)))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04175 t04049)
(.stop 95 t04176 t04049))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04175 t04050)
(.right false 124500000000000000000000000
(.stop 95 t04176 t04098)
(.stop 95 t04176 t04099)))
(.right false 124500000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04175 t04058)
(.stop 127 t04176 t04058))
(.left true 152587890625000000000000000
(.stop 95 t04175 t04059)
(.stop 127 t04176 t04059)))))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04173 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04173 t04061)
(.stop 95 t04173 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04174 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04174 t04061)
(.left true 203094482421875000000000000
(.stop 95 t04177 t04062)
(.stop 95 t04178 t04062)))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04175 t04060)
(.stop 95 t04176 t04060))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04175 t04061)
(.stop 95 t04175 t04062))
(.right true 23203125000000000000000000
(.stop 95 t04176 t04061)
(.right false 207500000000000000000000000
(.stop 127 t04176 t04102)
(.stop 127 t04176 t04103))))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04173 t04069)
(.stop 127 t04173 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04174 t04069)
(.left true 203094482421875000000000000
(.stop 127 t04177 t04070)
(.stop 127 t04178 t04070))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04175 t04069)
(.stop 127 t04175 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04176 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04176 t04104)
(.stop 127 t04176 t04105)))))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04179 t04044)
(.stop 95 t04180 t04044))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04179 t04046)
(.stop 95 t04180 t04046))
(.left true 335235595703125000000000000
(.stop 95 t04179 t04048)
(.stop 127 t04180 t04048))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04179 t04049)
(.stop 95 t04180 t04049))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04179 t04050)
(.stop 127 t04180 t04050))
(.left true 335235595703125000000000000
(.stop 127 t04179 t04053)
(.right false 124500000000000000000000000
(.stop 127 t04180 t04058)
(.stop 127 t04180 t04059))))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 159 t04181 t04044)
(.left false 562500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04182 t04046)
(.stop 127 t04182 t04048))
(.right true 23203125000000000000000000
(.stop 127 t04183 t04046)
(.stop 159 t04183 t04048))))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04184 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04184 t04046)
(.stop 127 t04184 t04048)))
(.right true 6875000000000000000000000
(.stop 127 t04185 t04044)
(.right true 23203125000000000000000000
(.stop 127 t04185 t04046)
(.left true 568218231201171875000000000
(.stop 127 t04186 t04048)
(.stop 127 t04187 t04048))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 159 t04181 t04049)
(.right true 23203125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t04182 t04050)
(.stop 127 t04183 t04050))
(.left false 562500000000000000000000000
(.stop 191 t04182 t04053)
(.right false 124500000000000000000000000
(.stop 127 t04183 t04058)
(.stop 159 t04183 t04059)))))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04184 t04049)
(.right true 23203125000000000000000000
(.stop 127 t04184 t04050)
(.left true 568218231201171875000000000
(.stop 127 t04188 t04053)
(.stop 127 t04189 t04053))))
(.right true 6875000000000000000000000
(.stop 127 t04185 t04049)
(.right true 23203125000000000000000000
(.stop 159 t04185 t04050)
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04186 t04058)
(.stop 127 t04187 t04058))
(.left true 568218231201171875000000000
(.stop 127 t04186 t04059)
(.stop 159 t04187 t04059)))))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04179 t04060)
(.stop 95 t04180 t04060))
(.left true 335235595703125000000000000
(.right true 23203125000000000000000000
(.stop 95 t04179 t04061)
(.stop 127 t04179 t04062))
(.right true 23203125000000000000000000
(.stop 127 t04180 t04061)
(.left false 562500000000000000000000000
(.stop 127 t04190 t04062)
(.stop 127 t04191 t04062)))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t04179 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04179 t04104)
(.stop 127 t04179 t04105)))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04190 t04069)
(.stop 127 t04190 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04191 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04191 t04104)
(.stop 127 t04191 t04105))))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04182 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04182 t04061)
(.stop 159 t04182 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04183 t04060)
(.right true 23203125000000000000000000
(.stop 127 t04183 t04061)
(.right false 207500000000000000000000000
(.stop 159 t04183 t04102)
(.stop 159 t04183 t04103)))))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04184 t04060)
(.right true 23203125000000000000000000
(.stop 127 t04184 t04061)
(.left true 568218231201171875000000000
(.stop 127 t04188 t04062)
(.stop 127 t04189 t04062))))
(.right true 6875000000000000000000000
(.stop 127 t04185 t04060)
(.right true 23203125000000000000000000
(.stop 159 t04185 t04061)
(.left true 568218231201171875000000000
(.right false 207500000000000000000000000
(.stop 127 t04186 t04102)
(.stop 159 t04186 t04103))
(.right false 207500000000000000000000000
(.stop 159 t04187 t04102)
(.stop 191 t04187 t04103)))))))
(.left true 514984130859375000000000000
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04182 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04182 t04104)
(.stop 159 t04182 t04105)))
(.right true 6875000000000000000000000
(.stop 95 t04183 t04069)
(.right true 23203125000000000000000000
(.stop 127 t04183 t04104)
(.stop 255 t04183 t04105))))
(.left false 562500000000000000000000000
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 95 t04188 t04069)
(.stop 159 t04188 t04070))
(.right true 6875000000000000000000000
(.stop 95 t04189 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04189 t04104)
(.stop 127 t04189 t04105))))
(.right true 6875000000000000000000000
(.stop 127 t04185 t04069)
(.left true 568218231201171875000000000
(.right true 23203125000000000000000000
(.stop 95 t04186 t04104)
(.stop 159 t04186 t04105))
(.right true 23203125000000000000000000
(.stop 127 t04187 t04104)
(.left false 593750000000000000000000000
(.stop 159 t04192 t04105)
(.stop 191 t04193 t04105))))))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04194 t04044)
(.stop 127 t04195 t04044))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04194 t04046)
(.stop 127 t04195 t04046))
(.left true 335235595703125000000000000
(.stop 127 t04194 t04048)
(.stop 255 t04195 t04048))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04194 t04049)
(.stop 127 t04195 t04049))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04194 t04050)
(.right false 124500000000000000000000000
(.stop 127 t04195 t04098)
(.stop 127 t04195 t04099)))
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t04194 t04058)
(.stop 159 t04195 t04058))
(.left true 335235595703125000000000000
(.stop 127 t04194 t04059)
(.stop 159 t04195 t04059))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 687500000000000000000000000
(.stop 127 t04196 t04044)
(.stop 127 t04197 t04044))
(.left false 687500000000000000000000000
(.stop 159 t04198 t04044)
(.left true 568218231201171875000000000
(.stop 127 t04199 t04044)
(.stop 159 t04200 t04044))))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t04196 t04046)
(.stop 127 t04197 t04046))
(.left false 687500000000000000000000000
(.right false 41500000000000000000000000
(.stop 127 t04196 t04201)
(.stop 159 t04196 t04202))
(.right false 41500000000000000000000000
(.stop 159 t04197 t04201)
(.stop 159 t04197 t04202))))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04203 t04046)
(.stop 127 t04204 t04046))
(.right false 41500000000000000000000000
(.stop 191 t04205 t04206)
(.left true 568218231201171875000000000
(.stop 127 t04199 t04207)
(.stop 159 t04200 t04207))))
(.left false 687500000000000000000000000
(.right false 41500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04203 t04201)
(.stop 159 t04204 t04201))
(.left true 568218231201171875000000000
(.stop 127 t04203 t04202)
(.stop 319 t04204 t04202)))
(.right false 41500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04199 t04201)
(.right true 36845703125000000000000000
(.stop 127 t04200 t04208)
(.stop 127 t04200 t04209)))
(.right true 36845703125000000000000000
(.stop 159 t04205 t04210)
(.left true 568218231201171875000000000
(.stop 127 t04199 t04211)
(.stop 159 t04200 t04211))))))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 687500000000000000000000000
(.stop 127 t04196 t04049)
(.stop 127 t04197 t04049))
(.left false 687500000000000000000000000
(.stop 159 t04198 t04049)
(.left true 568218231201171875000000000
(.stop 127 t04199 t04049)
(.stop 159 t04200 t04049))))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t04196 t04050)
(.right false 124500000000000000000000000
(.stop 127 t04197 t04098)
(.stop 127 t04197 t04099)))
(.right false 124500000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t04196 t04058)
(.right true 36845703125000000000000000
(.stop 127 t04197 t04212)
(.stop 127 t04197 t04213)))
(.left false 687500000000000000000000000
(.stop 191 t04196 t04059)
(.right true 36845703125000000000000000
(.stop 127 t04197 t04214)
(.stop 127 t04197 t04215)))))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.right false 124500000000000000000000000
(.stop 191 t04198 t04098)
(.stop 191 t04198 t04099))
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04199 t04098)
(.stop 159 t04200 t04098))
(.left true 568218231201171875000000000
(.stop 127 t04199 t04099)
(.stop 159 t04200 t04099))))
(.left false 687500000000000000000000000
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04203 t04058)
(.right true 36845703125000000000000000
(.stop 127 t04204 t04212)
(.stop 127 t04204 t04213)))
(.left true 568218231201171875000000000
(.stop 159 t04203 t04059)
(.right true 36845703125000000000000000
(.stop 127 t04204 t04214)
(.stop 159 t04204 t04215))))
(.right false 124500000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04205 t04212)
(.left true 568218231201171875000000000
(.stop 127 t04199 t04213)
(.stop 159 t04200 t04213)))
(.left true 568218231201171875000000000
(.stop 255 t04199 t04059)
(.right true 36845703125000000000000000
(.stop 159 t04200 t04214)
(.stop 191 t04200 t04215))))))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04194 t04060)
(.stop 127 t04195 t04060))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04194 t04061)
(.stop 127 t04195 t04061))
(.left true 335235595703125000000000000
(.stop 127 t04194 t04062)
(.right false 207500000000000000000000000
(.stop 191 t04195 t04102)
(.stop 191 t04195 t04103)))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t04194 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04194 t04104)
(.stop 127 t04194 t04105)))
(.right true 6875000000000000000000000
(.stop 127 t04195 t04069)
(.right true 23203125000000000000000000
(.stop 127 t04195 t04104)
(.left false 687500000000000000000000000
(.stop 127 t04216 t04105)
(.stop 127 t04217 t04105))))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 191 t04218 t04060)
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t04196 t04061)
(.stop 159 t04197 t04061))
(.left false 687500000000000000000000000
(.right false 207500000000000000000000000
(.stop 191 t04196 t04102)
(.stop 191 t04196 t04103))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04197 t04219)
(.stop 159 t04197 t04220))
(.left true 465183258056640625000000000
(.stop 127 t04221 t04103)
(.stop 159 t04222 t04103))))))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t04198 t04060)
(.stop 191 t04205 t04060))
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04203 t04061)
(.stop 159 t04204 t04061))
(.left true 568218231201171875000000000
(.right false 207500000000000000000000000
(.stop 191 t04203 t04102)
(.stop 191 t04203 t04103))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04204 t04219)
(.stop 191 t04204 t04220))
(.left false 656250000000000000000000000
(.stop 191 t04223 t04103)
(.stop 255 t04224 t04103)))))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04199 t04061)
(.stop 159 t04200 t04061))
(.right false 207500000000000000000000000
(.left true 568218231201171875000000000
(.stop 255 t04199 t04102)
(.right true 36845703125000000000000000
(.stop 159 t04200 t04219)
(.stop 255 t04200 t04220)))
(.left true 568218231201171875000000000
(.stop 255 t04199 t04103)
(.right true 36845703125000000000000000
(.stop 159 t04200 t04225)
(.stop 255 t04200 t04226))))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 191 t04218 t04069)
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t04196 t04104)
(.left true 465183258056640625000000000
(.stop 127 t04227 t04105)
(.stop 159 t04228 t04105)))
(.right true 23203125000000000000000000
(.stop 159 t04197 t04104)
(.left true 465183258056640625000000000
(.stop 127 t04221 t04105)
(.stop 191 t04222 t04105)))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04198 t04069)
(.right true 23203125000000000000000000
(.stop 255 t04198 t04104)
(.left true 568218231201171875000000000
(.stop 255 t04203 t04105)
(.left false 656250000000000000000000000
(.stop 319 t04223 t04105)
(.right true 36845703125000000000000000
(.stop 159 t04224 t04229)
(.stop 191 t04224 t04230))))))
(.right true 6875000000000000000000000
(.stop 191 t04205 t04069)
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04199 t04104)
(.stop 159 t04200 t04104))
(.left true 568218231201171875000000000
(.right true 36845703125000000000000000
(.stop 159 t04199 t04229)
(.stop 191 t04199 t04230))
(.right true 36845703125000000000000000
(.stop 191 t04200 t04229)
(.left false 718750000000000000000000000
(.stop 255 t04231 t04230)
(.stop 319 t04232 t04230))))))))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04233 t04044)
(.right true 23203125000000000000000000
(.stop 95 t04233 t04046)
(.stop 95 t04233 t04048)))
(.right true 6875000000000000000000000
(.stop 95 t04233 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04233 t04050)
(.stop 95 t04233 t04053))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04233 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04233 t04061)
(.stop 95 t04233 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04233 t04069)
(.stop 127 t04233 t04070))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04234 t04044)
(.left false 875000000000000000000000000
(.stop 95 t04235 t04044)
(.stop 95 t04236 t04044)))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04234 t04046)
(.left false 875000000000000000000000000
(.stop 95 t04235 t04046)
(.stop 95 t04236 t04046)))
(.left false 875000000000000000000000000
(.right false 41500000000000000000000000
(.stop 127 t04237 t04201)
(.stop 127 t04237 t04202))
(.stop 159 t04238 t04048))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04234 t04049)
(.left false 875000000000000000000000000
(.stop 95 t04235 t04049)
(.stop 95 t04236 t04049)))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04234 t04050)
(.right false 124500000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t04235 t04098)
(.stop 95 t04236 t04098))
(.left false 875000000000000000000000000
(.stop 95 t04235 t04099)
(.stop 95 t04236 t04099))))
(.right false 124500000000000000000000000
(.left false 875000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04239 t04058)
(.stop 95 t04235 t04058))
(.stop 127 t04238 t04058))
(.left true 152587890625000000000000000
(.stop 95 t04234 t04059)
(.left false 875000000000000000000000000
(.stop 127 t04235 t04059)
(.stop 95 t04236 t04059)))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04234 t04060)
(.stop 127 t04240 t04060))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t04234 t04061)
(.left false 875000000000000000000000000
(.stop 95 t04235 t04061)
(.stop 95 t04236 t04061)))
(.left true 152587890625000000000000000
(.stop 127 t04234 t04062)
(.left false 875000000000000000000000000
(.right false 207500000000000000000000000
(.stop 127 t04235 t04102)
(.stop 127 t04235 t04103))
(.stop 127 t04236 t04062)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04234 t04069)
(.right true 23203125000000000000000000
(.stop 95 t04234 t04104)
(.stop 95 t04234 t04105)))
(.right true 6875000000000000000000000
(.stop 127 t04240 t04069)
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t04235 t04104)
(.stop 127 t04235 t04105))
(.right true 23203125000000000000000000
(.stop 95 t04236 t04104)
(.stop 127 t04236 t04105)))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04241 t04044)
(.stop 127 t04242 t04044))
(.left true 335235595703125000000000000
(.stop 95 t04243 t04044)
(.stop 127 t04244 t04044)))
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04241 t04046)
(.stop 127 t04242 t04046))
(.right false 41500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04241 t04201)
(.stop 127 t04242 t04201))
(.left true 335235595703125000000000000
(.stop 95 t04241 t04202)
(.stop 127 t04242 t04202))))
(.right true 23203125000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t04245 t04206)
(.left true 335235595703125000000000000
(.stop 95 t04243 t04207)
(.stop 127 t04244 t04207)))
(.right false 41500000000000000000000000
(.stop 191 t04245 t04201)
(.right true 36845703125000000000000000
(.stop 127 t04245 t04210)
(.stop 127 t04245 t04211))))))
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04241 t04049)
(.stop 127 t04242 t04049))
(.left true 335235595703125000000000000
(.stop 95 t04243 t04049)
(.stop 127 t04244 t04049)))
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04241 t04098)
(.stop 127 t04242 t04098))
(.left true 335235595703125000000000000
(.stop 95 t04241 t04099)
(.stop 127 t04242 t04099)))
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t04241 t04058)
(.stop 159 t04242 t04058))
(.left true 335235595703125000000000000
(.stop 127 t04241 t04059)
(.stop 159 t04242 t04059))))
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04243 t04098)
(.stop 127 t04244 t04098))
(.left true 335235595703125000000000000
(.stop 95 t04243 t04099)
(.stop 127 t04244 t04099)))
(.right false 124500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04245 t04212)
(.stop 127 t04245 t04213))
(.left true 335235595703125000000000000
(.stop 127 t04243 t04059)
(.stop 159 t04244 t04059)))))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 812500000000000000000000000
(.stop 159 t04246 t04044)
(.stop 159 t04247 t04044))
(.left false 812500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04248 t04044)
(.stop 159 t04249 t04044))
(.left true 568218231201171875000000000
(.stop 159 t04250 t04044)
(.stop 191 t04251 t04044))))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 41500000000000000000000000
(.stop 191 t04252 t04206)
(.left false 812500000000000000000000000
(.stop 127 t04246 t04207)
(.stop 159 t04247 t04207)))
(.left false 812500000000000000000000000
(.right false 41500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04248 t04206)
(.stop 159 t04249 t04206))
(.left true 568218231201171875000000000
(.stop 127 t04248 t04207)
(.stop 159 t04249 t04207)))
(.right false 41500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04250 t04206)
(.stop 159 t04251 t04206))
(.left true 568218231201171875000000000
(.stop 159 t04250 t04207)
(.stop 191 t04251 t04207)))))
(.left true 514984130859375000000000000
(.right false 41500000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t04246 t04201)
(.stop 159 t04247 t04201))
(.left false 812500000000000000000000000
(.stop 191 t04246 t04202)
(.stop 191 t04247 t04202)))
(.left false 812500000000000000000000000
(.right false 41500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04248 t04201)
(.right true 36845703125000000000000000
(.stop 127 t04249 t04208)
(.stop 127 t04249 t04209)))
(.right true 36845703125000000000000000
(.stop 191 t04253 t04210)
(.left true 568218231201171875000000000
(.stop 127 t04248 t04211)
(.stop 159 t04249 t04211))))
(.right false 41500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04254 t04208)
(.left true 568218231201171875000000000
(.stop 127 t04250 t04209)
(.stop 159 t04251 t04209)))
(.right true 36845703125000000000000000
(.stop 191 t04254 t04210)
(.left true 568218231201171875000000000
(.stop 127 t04250 t04211)
(.stop 159 t04251 t04211))))))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 812500000000000000000000000
(.stop 159 t04246 t04049)
(.stop 159 t04247 t04049))
(.left false 812500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04248 t04049)
(.stop 159 t04249 t04049))
(.left true 568218231201171875000000000
(.stop 159 t04250 t04049)
(.stop 191 t04251 t04049))))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t04246 t04098)
(.stop 159 t04247 t04098))
(.left false 812500000000000000000000000
(.stop 159 t04246 t04099)
(.stop 159 t04247 t04099)))
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04248 t04098)
(.stop 191 t04249 t04098))
(.left true 568218231201171875000000000
(.stop 159 t04248 t04099)
(.stop 191 t04249 t04099)))
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04250 t04098)
(.stop 191 t04251 t04098))
(.left true 568218231201171875000000000
(.stop 159 t04250 t04099)
(.stop 191 t04251 t04099)))))
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.left false 812500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04246 t04212)
(.stop 127 t04246 t04213))
(.right true 36845703125000000000000000
(.stop 127 t04247 t04212)
(.stop 127 t04247 t04213)))
(.left false 812500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04246 t04214)
(.stop 127 t04246 t04215))
(.right true 36845703125000000000000000
(.stop 127 t04247 t04214)
(.stop 127 t04247 t04215))))
(.right false 124500000000000000000000000
(.left false 812500000000000000000000000
(.right true 36845703125000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04248 t04212)
(.stop 159 t04249 t04212))
(.left true 568218231201171875000000000
(.stop 127 t04248 t04213)
(.stop 255 t04249 t04213)))
(.right true 36845703125000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04250 t04212)
(.stop 159 t04251 t04212))
(.left true 568218231201171875000000000
(.stop 127 t04250 t04213)
(.stop 255 t04251 t04213))))
(.left false 812500000000000000000000000
(.right true 36845703125000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04248 t04214)
(.stop 159 t04249 t04214))
(.left true 568218231201171875000000000
(.stop 159 t04248 t04215)
(.stop 255 t04249 t04215)))
(.right true 36845703125000000000000000
(.left true 568218231201171875000000000
(.stop 127 t04250 t04214)
(.stop 159 t04251 t04214))
(.left true 568218231201171875000000000
(.stop 159 t04250 t04215)
(.stop 255 t04251 t04215)))))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.right false 41500000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t04255 t04256)
(.stop 159 t04257 t04256))
(.left false 937500000000000000000000000
(.stop 159 t04255 t04258)
(.stop 159 t04257 t04258)))
(.left false 937500000000000000000000000
(.right false 41500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04259 t04256)
(.stop 191 t04260 t04256))
(.left true 568218231201171875000000000
(.stop 159 t04259 t04258)
(.stop 191 t04260 t04258)))
(.right false 41500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04261 t04256)
(.stop 191 t04262 t04256))
(.left true 568218231201171875000000000
(.stop 159 t04261 t04258)
(.stop 191 t04262 t04258)))))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 41500000000000000000000000
(.stop 191 t04263 t04206)
(.left false 937500000000000000000000000
(.stop 159 t04255 t04207)
(.stop 127 t04257 t04207)))
(.left false 937500000000000000000000000
(.right false 41500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04259 t04206)
(.stop 191 t04260 t04206))
(.right true 13427734375000000000000000
(.stop 191 t04264 t04265)
(.stop 191 t04264 t04266)))
(.right false 41500000000000000000000000
(.right true 13427734375000000000000000
(.stop 191 t04267 t04268)
(.stop 159 t04267 t04269))
(.right true 13427734375000000000000000
(.stop 191 t04267 t04265)
(.stop 191 t04267 t04266)))))
(.left true 514984130859375000000000000
(.right false 41500000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t04255 t04201)
(.stop 127 t04257 t04201))
(.left false 937500000000000000000000000
(.stop 159 t04255 t04202)
(.stop 159 t04257 t04202)))
(.left false 937500000000000000000000000
(.right false 41500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04264 t04208)
(.left true 568218231201171875000000000
(.stop 127 t04259 t04209)
(.stop 159 t04260 t04209)))
(.right true 36845703125000000000000000
(.stop 191 t04264 t04210)
(.left true 568218231201171875000000000
(.stop 127 t04259 t04211)
(.stop 159 t04260 t04211))))
(.right false 41500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04267 t04208)
(.stop 159 t04267 t04209))
(.right true 36845703125000000000000000
(.stop 159 t04267 t04210)
(.stop 255 t04267 t04211)))))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 937500000000000000000000000
(.stop 159 t04255 t04049)
(.stop 159 t04257 t04049))
(.left false 937500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04259 t04049)
(.stop 191 t04260 t04049))
(.left true 568218231201171875000000000
(.stop 159 t04261 t04049)
(.stop 191 t04262 t04049))))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t04255 t04098)
(.stop 159 t04257 t04098))
(.left false 937500000000000000000000000
(.stop 159 t04255 t04099)
(.stop 159 t04257 t04099)))
(.right false 124500000000000000000000000
(.left false 937500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04259 t04098)
(.stop 255 t04260 t04098))
(.right true 13427734375000000000000000
(.stop 255 t04267 t04270)
(.stop 191 t04267 t04271)))
(.left false 937500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04259 t04099)
(.stop 191 t04260 t04099))
(.left true 568218231201171875000000000
(.stop 159 t04261 t04099)
(.stop 191 t04262 t04099)))))
(.right false 124500000000000000000000000
(.left true 514984130859375000000000000
(.right true 36845703125000000000000000
(.stop 159 t04263 t04212)
(.stop 191 t04263 t04213))
(.left false 937500000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04264 t04212)
(.left true 568218231201171875000000000
(.stop 127 t04259 t04213)
(.stop 191 t04260 t04213)))
(.right true 36845703125000000000000000
(.stop 191 t04267 t04212)
(.left true 568218231201171875000000000
(.stop 127 t04261 t04213)
(.stop 159 t04262 t04213)))))
(.left true 514984130859375000000000000
(.right true 36845703125000000000000000
(.stop 159 t04263 t04214)
(.stop 191 t04263 t04215))
(.left false 937500000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04264 t04214)
(.left true 568218231201171875000000000
(.stop 127 t04259 t04215)
(.stop 191 t04260 t04215)))
(.right true 36845703125000000000000000
(.stop 255 t04267 t04214)
(.left true 568218231201171875000000000
(.stop 127 t04261 t04215)
(.stop 159 t04262 t04215)))))))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04241 t04060)
(.stop 127 t04242 t04060))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04241 t04061)
(.stop 127 t04242 t04061))
(.left true 335235595703125000000000000
(.stop 127 t04241 t04062)
(.right false 207500000000000000000000000
(.stop 159 t04242 t04102)
(.stop 159 t04242 t04103)))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04243 t04060)
(.stop 127 t04244 t04060))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04243 t04061)
(.stop 127 t04244 t04061))
(.right false 207500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t04243 t04102)
(.stop 159 t04244 t04102))
(.left true 335235595703125000000000000
(.stop 127 t04243 t04103)
(.stop 159 t04244 t04103))))))
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04241 t04069)
(.stop 127 t04242 t04069))
(.left true 335235595703125000000000000
(.right true 23203125000000000000000000
(.stop 95 t04241 t04104)
(.stop 127 t04241 t04105))
(.right true 23203125000000000000000000
(.stop 127 t04242 t04104)
(.left false 812500000000000000000000000
(.stop 127 t04272 t04105)
(.stop 127 t04273 t04105)))))
(.right true 6875000000000000000000000
(.stop 255 t04245 t04069)
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t04243 t04104)
(.stop 127 t04244 t04104))
(.left true 335235595703125000000000000
(.stop 127 t04243 t04105)
(.stop 159 t04244 t04105))))))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 255 t04252 t04060)
(.left false 812500000000000000000000000
(.stop 255 t04253 t04060)
(.left true 568218231201171875000000000
(.stop 159 t04250 t04060)
(.stop 191 t04251 t04060))))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t04246 t04061)
(.stop 191 t04247 t04061))
(.right false 207500000000000000000000000
(.left false 812500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04246 t04219)
(.stop 159 t04246 t04220))
(.right true 36845703125000000000000000
(.stop 127 t04247 t04219)
(.stop 159 t04247 t04220)))
(.left false 812500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04246 t04225)
(.stop 159 t04246 t04226))
(.stop 255 t04247 t04103))))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04248 t04061)
(.stop 191 t04249 t04061))
(.left true 568218231201171875000000000
(.stop 159 t04250 t04061)
(.stop 255 t04251 t04061)))
(.left false 812500000000000000000000000
(.right false 207500000000000000000000000
(.left true 568218231201171875000000000
(.right true 36845703125000000000000000
(.stop 127 t04248 t04219)
(.stop 159 t04248 t04220))
(.right true 36845703125000000000000000
(.stop 191 t04249 t04219)
(.stop 319 t04249 t04220)))
(.left true 568218231201171875000000000
(.stop 319 t04248 t04103)
(.right true 36845703125000000000000000
(.stop 191 t04249 t04225)
(.stop 319 t04249 t04226))))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04250 t04219)
(.stop 191 t04251 t04219))
(.left true 568218231201171875000000000
(.stop 159 t04250 t04220)
(.stop 255 t04251 t04220)))
(.left true 568218231201171875000000000
(.stop 255 t04250 t04103)
(.right true 36845703125000000000000000
(.stop 191 t04251 t04225)
(.stop 319 t04251 t04226))))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 255 t04252 t04069)
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t04246 t04104)
(.stop 159 t04247 t04104))
(.left false 812500000000000000000000000
(.left true 465183258056640625000000000
(.stop 159 t04274 t04105)
(.stop 191 t04275 t04105))
(.right true 36845703125000000000000000
(.stop 159 t04247 t04229)
(.stop 191 t04247 t04230)))))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t04253 t04069)
(.stop 319 t04254 t04069))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04248 t04104)
(.stop 191 t04249 t04104))
(.left true 568218231201171875000000000
(.right true 36845703125000000000000000
(.stop 159 t04248 t04229)
(.stop 255 t04248 t04230))
(.right true 36845703125000000000000000
(.stop 255 t04249 t04229)
(.left false 781250000000000000000000000
(.stop 319 t04276 t04230)
(.stop 359 t04277 t04230)))))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04250 t04104)
(.stop 255 t04251 t04104))
(.left true 568218231201171875000000000
(.right true 36845703125000000000000000
(.stop 159 t04250 t04229)
(.stop 255 t04250 t04230))
(.right true 36845703125000000000000000
(.stop 255 t04251 t04229)
(.right false 290500000000000000000000000
(.stop 319 t04251 t04278)
(.stop 319 t04251 t04279)))))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 255 t04263 t04060)
(.left false 937500000000000000000000000
(.stop 359 t04264 t04060)
(.stop 319 t04267 t04060)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.left false 937500000000000000000000000
(.stop 159 t04255 t04061)
(.stop 159 t04257 t04061))
(.left false 937500000000000000000000000
(.left true 568218231201171875000000000
(.stop 191 t04259 t04061)
(.stop 319 t04260 t04061))
(.left true 568218231201171875000000000
(.stop 191 t04261 t04061)
(.stop 255 t04262 t04061))))
(.left true 514984130859375000000000000
(.right false 207500000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t04255 t04102)
(.stop 159 t04257 t04102))
(.left false 937500000000000000000000000
(.stop 191 t04255 t04103)
(.stop 159 t04257 t04103)))
(.left false 937500000000000000000000000
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04264 t04219)
(.left true 568218231201171875000000000
(.stop 159 t04259 t04220)
(.stop 255 t04260 t04220)))
(.right true 36845703125000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04259 t04225)
(.stop 191 t04260 t04225))
(.left true 568218231201171875000000000
(.stop 159 t04259 t04226)
(.stop 255 t04260 t04226))))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04267 t04219)
(.left true 568218231201171875000000000
(.stop 127 t04261 t04220)
(.stop 191 t04262 t04220)))
(.right true 36845703125000000000000000
(.stop 255 t04267 t04225)
(.left true 568218231201171875000000000
(.stop 127 t04261 t04226)
(.stop 191 t04262 t04226))))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 255 t04263 t04069)
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t04255 t04104)
(.stop 159 t04257 t04104))
(.left false 937500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04255 t04229)
(.stop 159 t04255 t04230))
(.right true 36845703125000000000000000
(.stop 159 t04257 t04229)
(.stop 159 t04257 t04230)))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 319 t04264 t04069)
(.stop 255 t04267 t04069))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04259 t04104)
(.stop 255 t04260 t04104))
(.left true 568218231201171875000000000
(.stop 159 t04261 t04104)
(.stop 255 t04262 t04104)))
(.left false 937500000000000000000000000
(.left true 568218231201171875000000000
(.right true 36845703125000000000000000
(.stop 159 t04259 t04229)
(.stop 191 t04259 t04230))
(.right true 36845703125000000000000000
(.stop 255 t04260 t04229)
(.right false 290500000000000000000000000
(.stop 255 t04260 t04278)
(.stop 255 t04260 t04279))))
(.right true 36845703125000000000000000
(.left true 568218231201171875000000000
(.stop 159 t04261 t04229)
(.stop 255 t04262 t04229))
(.left true 568218231201171875000000000
(.stop 159 t04261 t04230)
(.stop 319 t04262 t04230))))))))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t04280 t04044)
(.left true 685443878173828125000000000
(.stop 127 t04281 t04057)
(.stop 95 t04282 t04057)))
(.right true 6875000000000000000000000
(.stop 95 t04280 t04049)
(.right true 23203125000000000000000000
(.stop 95 t04280 t04050)
(.stop 159 t04280 t04053))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04283 t04044)
(.right true 23203125000000000000000000
(.stop 159 t04283 t04046)
(.left true 685443878173828125000000000
(.stop 127 t04284 t04048)
(.stop 127 t04285 t04048))))
(.right true 6875000000000000000000000
(.stop 159 t04283 t04049)
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t04284 t04050)
(.stop 127 t04285 t04050))
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 127 t04284 t04058)
(.stop 159 t04284 t04059))
(.right false 124500000000000000000000000
(.stop 127 t04285 t04058)
(.stop 127 t04285 t04059)))))))
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.stop 127 t04286 t04081)
(.left true 817775726318359375000000000
(.stop 95 t04287 t04083)
(.stop 95 t04288 t04083)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t04289 t04044)
(.left true 817775726318359375000000000
(.stop 159 t04290 t04057)
(.stop 95 t04291 t04057)))
(.right true 6875000000000000000000000
(.stop 127 t04289 t04049)
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 95 t04290 t04050)
(.stop 127 t04290 t04053))
(.stop 95 t04291 t04084))))))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 95 t04281 t04060)
(.right true 23203125000000000000000000
(.stop 95 t04281 t04061)
(.stop 127 t04281 t04062)))
(.right true 6875000000000000000000000
(.stop 95 t04282 t04060)
(.stop 127 t04282 t04064)))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 95 t04281 t04069)
(.stop 191 t04281 t04070))
(.stop 159 t04282 t04071)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t04283 t04060)
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.stop 127 t04284 t04061)
(.left false 593750000000000000000000000
(.stop 127 t04292 t04062)
(.right false 207500000000000000000000000
(.stop 127 t04293 t04102)
(.stop 159 t04293 t04103))))
(.right true 23203125000000000000000000
(.stop 127 t04285 t04061)
(.left false 593750000000000000000000000
(.stop 127 t04294 t04062)
(.stop 159 t04295 t04062)))))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 127 t04284 t04069)
(.right true 23203125000000000000000000
(.stop 127 t04284 t04104)
(.left false 593750000000000000000000000
(.stop 127 t04292 t04105)
(.stop 191 t04293 t04105))))
(.right true 6875000000000000000000000
(.stop 127 t04285 t04069)
(.right true 23203125000000000000000000
(.stop 127 t04285 t04104)
(.left false 593750000000000000000000000
(.stop 127 t04294 t04105)
(.stop 159 t04295 t04105)))))))
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t04287 t04068)
(.stop 95 t04288 t04068))
(.left true 817775726318359375000000000
(.stop 127 t04287 t04071)
(.stop 95 t04288 t04071)))
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 95 t04290 t04060)
(.right true 23203125000000000000000000
(.stop 127 t04290 t04061)
(.stop 159 t04290 t04062)))
(.stop 127 t04291 t04068))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 95 t04290 t04069)
(.left false 593750000000000000000000000
(.stop 127 t04296 t04070)
(.stop 159 t04297 t04070)))
(.stop 127 t04291 t04071))))))
(.left true 1046600341796875000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t04298 t04077)
(.stop 95 t04298 t04079))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t04299 t04077)
(.stop 63 t04300 t04077))
(.right false 249000000000000000000000000
(.stop 127 t04301 t04068)
(.stop 127 t04301 t04071))))
(.left false 562500000000000000000000000
(.stop 47 t04302 t04089)
(.stop 95 t04303 t04089))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t04304 t04044)
(.stop 159 t04305 t04044))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t04304 t04046)
(.stop 159 t04305 t04046))
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.stop 191 t04304 t04201)
(.right true 36845703125000000000000000
(.stop 127 t04304 t04210)
(.stop 127 t04304 t04211)))
(.right false 41500000000000000000000000
(.stop 159 t04305 t04201)
(.left false 656250000000000000000000000
(.stop 127 t04306 t04202)
(.stop 127 t04307 t04202))))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t04308 t04044)
(.left false 718750000000000000000000000
(.stop 159 t04309 t04044)
(.stop 191 t04310 t04044)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.stop 159 t04308 t04206)
(.stop 191 t04308 t04207))
(.right false 41500000000000000000000000
(.stop 319 t04311 t04206)
(.left false 718750000000000000000000000
(.stop 159 t04309 t04207)
(.stop 191 t04310 t04207))))
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04308 t04208)
(.stop 191 t04308 t04209))
(.right true 36845703125000000000000000
(.stop 159 t04308 t04210)
(.left false 718750000000000000000000000
(.stop 127 t04312 t04211)
(.stop 159 t04313 t04211))))
(.right false 41500000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04309 t04201)
(.stop 255 t04310 t04201))
(.right true 36845703125000000000000000
(.stop 191 t04311 t04210)
(.left false 718750000000000000000000000
(.stop 127 t04309 t04211)
(.stop 159 t04310 t04211))))))))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t04304 t04049)
(.stop 159 t04305 t04049))
(.left true 685443878173828125000000000
(.stop 159 t04308 t04049)
(.left false 718750000000000000000000000
(.stop 159 t04309 t04049)
(.stop 191 t04310 t04049))))
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t04304 t04050)
(.right false 124500000000000000000000000
(.stop 159 t04305 t04098)
(.stop 159 t04305 t04099)))
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 127 t04304 t04212)
(.stop 159 t04304 t04213))
(.left false 656250000000000000000000000
(.stop 127 t04306 t04058)
(.stop 159 t04307 t04058)))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 159 t04304 t04214)
(.stop 255 t04304 t04215))
(.left false 656250000000000000000000000
(.stop 159 t04306 t04059)
(.stop 191 t04307 t04059)))))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 191 t04308 t04098)
(.stop 191 t04308 t04099))
(.right false 124500000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04309 t04098)
(.stop 191 t04310 t04098))
(.left false 718750000000000000000000000
(.stop 159 t04309 t04099)
(.stop 191 t04310 t04099))))
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 191 t04308 t04212)
(.left false 718750000000000000000000000
(.stop 159 t04312 t04213)
(.stop 191 t04313 t04213)))
(.right true 36845703125000000000000000
(.left false 718750000000000000000000000
(.stop 127 t04309 t04212)
(.stop 159 t04310 t04212))
(.left false 718750000000000000000000000
(.stop 159 t04309 t04213)
(.stop 191 t04310 t04213))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 191 t04308 t04214)
(.left false 718750000000000000000000000
(.stop 191 t04312 t04215)
(.stop 255 t04313 t04215)))
(.right true 36845703125000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04309 t04214)
(.stop 159 t04310 t04214))
(.left false 718750000000000000000000000
(.stop 159 t04309 t04215)
(.stop 255 t04310 t04215)))))))))
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t04314 t04044)
(.stop 127 t04315 t04044))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 127 t04314 t04046)
(.left false 656250000000000000000000000
(.stop 95 t04316 t04048)
(.stop 127 t04317 t04048)))
(.right true 23203125000000000000000000
(.stop 127 t04315 t04046)
(.stop 127 t04315 t04048))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t04314 t04049)
(.stop 127 t04315 t04049))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t04314 t04050)
(.stop 127 t04315 t04050))
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t04316 t04058)
(.stop 127 t04317 t04058))
(.left false 656250000000000000000000000
(.stop 127 t04316 t04059)
(.stop 159 t04317 t04059)))
(.stop 159 t04315 t04053)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 159 t04318 t04044)
(.stop 191 t04319 t04044))
(.left false 718750000000000000000000000
(.stop 127 t04320 t04044)
(.stop 159 t04321 t04044)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 159 t04318 t04046)
(.stop 255 t04319 t04046))
(.left false 718750000000000000000000000
(.stop 127 t04320 t04046)
(.stop 159 t04321 t04046)))
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t04318 t04201)
(.stop 159 t04319 t04201))
(.left false 718750000000000000000000000
(.stop 159 t04318 t04202)
(.right true 36845703125000000000000000
(.stop 127 t04319 t04210)
(.stop 127 t04319 t04211))))
(.left false 718750000000000000000000000
(.stop 127 t04320 t04048)
(.stop 159 t04321 t04048)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 159 t04318 t04049)
(.stop 255 t04319 t04049))
(.left false 718750000000000000000000000
(.stop 127 t04320 t04049)
(.stop 159 t04321 t04049)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04318 t04098)
(.stop 191 t04319 t04098))
(.left false 718750000000000000000000000
(.stop 159 t04318 t04099)
(.stop 191 t04319 t04099)))
(.left false 718750000000000000000000000
(.stop 127 t04320 t04050)
(.right false 124500000000000000000000000
(.stop 159 t04321 t04098)
(.stop 159 t04321 t04099))))
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 718750000000000000000000000
(.stop 319 t04318 t04058)
(.right true 36845703125000000000000000
(.stop 159 t04319 t04212)
(.stop 159 t04319 t04213)))
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04318 t04214)
(.stop 159 t04318 t04215))
(.right true 36845703125000000000000000
(.stop 159 t04319 t04214)
(.stop 191 t04319 t04215))))
(.right false 124500000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t04320 t04058)
(.stop 127 t04321 t04058))
(.left false 718750000000000000000000000
(.stop 127 t04320 t04059)
(.stop 159 t04321 t04059)))))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t04304 t04060)
(.stop 159 t04305 t04060))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t04304 t04061)
(.stop 191 t04305 t04061))
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t04322 t04102)
(.right true 36845703125000000000000000
(.stop 127 t04323 t04219)
(.stop 159 t04323 t04220)))
(.left false 656250000000000000000000000
(.stop 191 t04322 t04103)
(.right true 36845703125000000000000000
(.stop 159 t04323 t04225)
(.stop 191 t04323 t04226))))
(.right false 207500000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t04306 t04102)
(.stop 255 t04307 t04102))
(.left false 656250000000000000000000000
(.stop 159 t04306 t04103)
(.stop 319 t04307 t04103))))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t04308 t04060)
(.stop 255 t04311 t04060))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 718750000000000000000000000
(.stop 159 t04312 t04061)
(.stop 191 t04313 t04061))
(.left false 718750000000000000000000000
(.stop 191 t04309 t04061)
(.stop 319 t04310 t04061)))
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04308 t04219)
(.left false 718750000000000000000000000
(.stop 255 t04312 t04220)
(.stop 319 t04313 t04220)))
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04312 t04225)
(.stop 255 t04312 t04226))
(.right true 36845703125000000000000000
(.stop 191 t04313 t04225)
(.left true 654757022857666015625000000
(.stop 191 t04324 t04226)
(.stop 255 t04325 t04226)))))
(.right false 207500000000000000000000000
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04309 t04219)
(.stop 191 t04309 t04220))
(.right true 36845703125000000000000000
(.stop 191 t04310 t04219)
(.left true 717074871063232421875000000
(.stop 191 t04326 t04220)
(.stop 191 t04327 t04220))))
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04309 t04225)
(.stop 255 t04309 t04226))
(.right true 36845703125000000000000000
(.stop 191 t04310 t04225)
(.left true 717074871063232421875000000
(.stop 255 t04326 t04226)
(.stop 255 t04327 t04226)))))))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t04304 t04069)
(.stop 159 t04305 t04069))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.stop 159 t04304 t04104)
(.left false 656250000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04322 t04229)
(.stop 255 t04322 t04230))
(.right true 36845703125000000000000000
(.stop 159 t04323 t04229)
(.right false 290500000000000000000000000
(.stop 191 t04323 t04278)
(.stop 255 t04323 t04279)))))
(.right true 23203125000000000000000000
(.stop 191 t04305 t04104)
(.left false 656250000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04306 t04229)
(.stop 191 t04306 t04230))
(.right true 36845703125000000000000000
(.stop 159 t04307 t04229)
(.stop 319 t04307 t04230))))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t04308 t04069)
(.stop 255 t04311 t04069))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.stop 255 t04308 t04104)
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04312 t04229)
(.right false 290500000000000000000000000
(.stop 319 t04312 t04278)
(.stop 319 t04312 t04279)))
(.right true 36845703125000000000000000
(.stop 191 t04313 t04229)
(.right false 290500000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t04324 t04278)
(.stop 255 t04325 t04278))
(.left true 654757022857666015625000000
(.stop 191 t04324 t04279)
(.stop 255 t04325 t04279))))))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t04309 t04104)
(.stop 255 t04310 t04104))
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04309 t04229)
(.left true 717074871063232421875000000
(.right false 290500000000000000000000000
(.stop 191 t04328 t04278)
(.stop 255 t04328 t04279))
(.right false 290500000000000000000000000
(.stop 191 t04329 t04278)
(.stop 191 t04329 t04279))))
(.right true 36845703125000000000000000
(.stop 319 t04310 t04229)
(.right false 290500000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04326 t04278)
(.stop 255 t04327 t04278))
(.left true 717074871063232421875000000
(.stop 319 t04326 t04279)
(.stop 319 t04327 t04279))))))))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t04314 t04060)
(.stop 127 t04315 t04060))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 159 t04314 t04061)
(.left false 656250000000000000000000000
(.stop 159 t04316 t04062)
(.right false 207500000000000000000000000
(.stop 159 t04317 t04102)
(.stop 191 t04317 t04103))))
(.right true 23203125000000000000000000
(.stop 127 t04315 t04061)
(.left false 656250000000000000000000000
(.stop 95 t04330 t04062)
(.stop 127 t04331 t04062)))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 159 t04314 t04069)
(.right true 23203125000000000000000000
(.stop 159 t04314 t04104)
(.left false 656250000000000000000000000
(.stop 159 t04316 t04105)
(.left true 783226490020751953125000000
(.stop 255 t04332 t04105)
(.stop 159 t04333 t04105)))))
(.right true 6875000000000000000000000
(.stop 127 t04315 t04069)
(.left false 656250000000000000000000000
(.stop 127 t04330 t04070)
(.stop 191 t04331 t04070)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 159 t04318 t04060)
(.stop 191 t04319 t04060))
(.left false 718750000000000000000000000
(.stop 127 t04320 t04060)
(.stop 159 t04321 t04060)))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04318 t04061)
(.stop 255 t04319 t04061))
(.right false 207500000000000000000000000
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04318 t04219)
(.stop 159 t04318 t04220))
(.right true 36845703125000000000000000
(.stop 159 t04319 t04219)
(.stop 319 t04319 t04220)))
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04318 t04225)
(.stop 191 t04318 t04226))
(.right true 36845703125000000000000000
(.stop 191 t04319 t04225)
(.left true 783226490020751953125000000
(.stop 191 t04334 t04226)
(.stop 159 t04335 t04226))))))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04320 t04061)
(.stop 191 t04321 t04061))
(.left false 718750000000000000000000000
(.stop 191 t04320 t04062)
(.right false 207500000000000000000000000
(.stop 159 t04321 t04102)
(.stop 191 t04321 t04103))))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04318 t04069)
(.stop 191 t04319 t04069))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04318 t04104)
(.stop 255 t04319 t04104))
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04318 t04229)
(.left true 783226490020751953125000000
(.stop 255 t04336 t04230)
(.stop 159 t04337 t04230)))
(.right true 36845703125000000000000000
(.stop 255 t04319 t04229)
(.left true 783226490020751953125000000
(.right false 290500000000000000000000000
(.stop 255 t04334 t04278)
(.stop 255 t04334 t04279))
(.stop 319 t04335 t04230))))))
(.right true 6875000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t04320 t04069)
(.stop 159 t04321 t04069))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t04320 t04104)
(.stop 191 t04321 t04104))
(.left false 718750000000000000000000000
(.stop 191 t04320 t04105)
(.left true 853326320648193359375000000
(.stop 255 t04338 t04105)
(.stop 159 t04339 t04105))))))))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t04340 t04044)
(.stop 127 t04340 t04057))
(.stop 95 t04341 t04081))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t04340 t04049)
(.stop 191 t04340 t04084))
(.stop 95 t04341 t04083)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 718750000000000000000000000
(.stop 127 t04342 t04044)
(.stop 159 t04343 t04044))
(.stop 127 t04344 t04044))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t04342 t04046)
(.stop 127 t04343 t04046))
(.stop 127 t04345 t04048))
(.stop 191 t04344 t04057)))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 718750000000000000000000000
(.stop 127 t04342 t04049)
(.stop 159 t04343 t04049))
(.stop 127 t04344 t04049))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t04342 t04050)
(.stop 127 t04343 t04050))
(.left false 718750000000000000000000000
(.stop 95 t04342 t04053)
(.stop 127 t04343 t04053)))
(.right true 23203125000000000000000000
(.stop 127 t04344 t04050)
(.stop 95 t04344 t04053))))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t04340 t04060)
(.stop 127 t04340 t04064))
(.stop 95 t04341 t04068))
(.left true 966129302978515625000000000
(.stop 127 t04340 t04071)
(.stop 95 t04341 t04071)))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 255 t04345 t04060)
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t04342 t04061)
(.stop 127 t04343 t04061))
(.left false 718750000000000000000000000
(.stop 127 t04342 t04062)
(.stop 127 t04343 t04062))))
(.right true 6875000000000000000000000
(.stop 127 t04344 t04060)
(.stop 191 t04344 t04064)))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 255 t04345 t04069)
(.left false 718750000000000000000000000
(.stop 127 t04342 t04070)
(.stop 255 t04343 t04070)))
(.left false 718750000000000000000000000
(.stop 95 t04346 t04071)
(.stop 127 t04347 t04071))))))
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t04348 t04077)
(.stop 95 t04348 t04079))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 191 t04349 t04077)
(.stop 63 t04350 t04077))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t04349 t04068)
(.stop 63 t04350 t04068))
(.stop 159 t04351 t04071)))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t04352 t04089)
(.stop 47 t04353 t04089))
(.stop 31 t04354 t04089))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.stop 47 t04355 t04089)
(.stop 63 t04356 t04089))
(.stop 47 t04357 t04089))
(.stop 47 t04358 t04089))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t04359 t04089)
(.stop 23 t04360 t04089))
(.left true 2681884765625000000000000000
(.stop 23 t04361 t04089)
(.stop 23 t04362 t04089)))
(.left false 625000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t04363 t04089)
(.stop 15 t04364 t04089))
(.left true 4119873046875000000000000000
(.stop 15 t04365 t04089)
(.stop 15 t04366 t04089)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.stop 191 t04367 t04256)
(.stop 191 t04367 t04258))
(.left false 781250000000000000000000000
(.stop 255 t04368 t04044)
(.right false 41500000000000000000000000
(.stop 255 t04369 t04256)
(.stop 255 t04369 t04258))))
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.stop 255 t04370 t04256)
(.stop 255 t04370 t04258))
(.right false 41500000000000000000000000
(.left false 843750000000000000000000000
(.stop 319 t04371 t04256)
(.left true 717074871063232421875000000
(.stop 191 t04372 t04256)
(.stop 255 t04373 t04256)))
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04374 t04258)
(.stop 255 t04375 t04258))
(.left true 717074871063232421875000000
(.stop 191 t04372 t04258)
(.stop 255 t04373 t04258))))))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.stop 255 t04367 t04206)
(.right true 13427734375000000000000000
(.stop 159 t04367 t04265)
(.stop 159 t04367 t04266)))
(.right false 41500000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t04368 t04206)
(.stop 255 t04369 t04206))
(.left false 781250000000000000000000000
(.right true 13427734375000000000000000
(.stop 159 t04368 t04265)
(.stop 159 t04368 t04266))
(.right true 13427734375000000000000000
(.stop 191 t04369 t04265)
(.stop 191 t04369 t04266)))))
(.right false 41500000000000000000000000
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 191 t04370 t04268)
(.stop 159 t04370 t04269))
(.left false 843750000000000000000000000
(.right true 13427734375000000000000000
(.stop 191 t04371 t04268)
(.stop 159 t04371 t04269))
(.right true 13427734375000000000000000
(.stop 191 t04376 t04268)
(.stop 191 t04376 t04269))))
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 191 t04370 t04265)
(.stop 191 t04370 t04266))
(.right true 13427734375000000000000000
(.left false 843750000000000000000000000
(.stop 191 t04371 t04265)
(.stop 255 t04376 t04265))
(.left false 843750000000000000000000000
(.stop 191 t04371 t04266)
(.stop 255 t04376 t04266))))))
(.left false 812500000000000000000000000
(.right false 41500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 159 t04367 t04208)
(.left false 781250000000000000000000000
(.stop 159 t04377 t04209)
(.stop 159 t04378 t04209)))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04368 t04208)
(.stop 159 t04368 t04209))
(.right true 36845703125000000000000000
(.stop 159 t04369 t04208)
(.stop 191 t04369 t04209))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 191 t04367 t04210)
(.left false 781250000000000000000000000
(.stop 159 t04377 t04211)
(.stop 191 t04378 t04211)))
(.right true 36845703125000000000000000
(.left false 781250000000000000000000000
(.stop 159 t04368 t04210)
(.stop 191 t04369 t04210))
(.left false 781250000000000000000000000
(.stop 191 t04368 t04211)
(.left true 717074871063232421875000000
(.stop 159 t04379 t04211)
(.stop 159 t04380 t04211))))))
(.right false 41500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 159 t04370 t04208)
(.left false 843750000000000000000000000
(.stop 159 t04381 t04209)
(.stop 159 t04382 t04209)))
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 159 t04371 t04208)
(.stop 159 t04376 t04208))
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.stop 159 t04374 t04209)
(.stop 159 t04375 t04209))
(.left true 717074871063232421875000000
(.stop 159 t04372 t04209)
(.stop 159 t04373 t04209)))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 191 t04370 t04210)
(.left false 843750000000000000000000000
(.stop 255 t04381 t04211)
(.stop 255 t04382 t04211)))
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 191 t04371 t04210)
(.stop 255 t04376 t04210))
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04374 t04211)
(.stop 191 t04375 t04211))
(.left true 717074871063232421875000000
(.stop 191 t04372 t04211)
(.stop 255 t04373 t04211)))))))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.right false 41500000000000000000000000
(.stop 255 t04383 t04256)
(.stop 255 t04383 t04258))
(.right false 41500000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04384 t04256)
(.stop 255 t04385 t04256))
(.left true 783226490020751953125000000
(.stop 255 t04384 t04258)
(.stop 255 t04385 t04258))))
(.left false 781250000000000000000000000
(.left true 853326320648193359375000000
(.stop 191 t04386 t04044)
(.stop 191 t04387 t04044))
(.left true 853326320648193359375000000
(.right false 41500000000000000000000000
(.stop 255 t04388 t04256)
(.stop 255 t04388 t04258))
(.stop 319 t04389 t04044))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t04383 t04206)
(.right true 13427734375000000000000000
(.stop 255 t04390 t04268)
(.stop 159 t04390 t04269)))
(.left false 781250000000000000000000000
(.right true 13427734375000000000000000
(.stop 191 t04383 t04265)
(.stop 159 t04383 t04266))
(.right true 13427734375000000000000000
(.stop 255 t04390 t04265)
(.stop 191 t04390 t04266))))
(.left false 781250000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t04391 t04206)
(.stop 191 t04391 t04207))
(.right false 41500000000000000000000000
(.stop 255 t04392 t04206)
(.right true 13427734375000000000000000
(.stop 255 t04392 t04265)
(.stop 191 t04392 t04266)))))
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t04383 t04208)
(.stop 127 t04383 t04209))
(.right true 36845703125000000000000000
(.stop 159 t04390 t04208)
(.stop 159 t04390 t04209)))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04383 t04210)
(.stop 159 t04383 t04211))
(.right true 36845703125000000000000000
(.stop 159 t04390 t04210)
(.left true 783226490020751953125000000
(.stop 159 t04384 t04211)
(.stop 159 t04385 t04211)))))
(.left false 781250000000000000000000000
(.right false 41500000000000000000000000
(.stop 127 t04391 t04201)
(.stop 159 t04391 t04202))
(.right false 41500000000000000000000000
(.stop 159 t04392 t04201)
(.right true 36845703125000000000000000
(.stop 159 t04392 t04210)
(.stop 127 t04392 t04211)))))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 843750000000000000000000000
(.right false 41500000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04393 t04256)
(.stop 319 t04394 t04256))
(.left true 783226490020751953125000000
(.stop 255 t04393 t04258)
(.right true 859375000000000000000000
(.stop 255 t04394 t04395)
(.stop 255 t04394 t04396))))
(.right false 41500000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04397 t04256)
(.right true 859375000000000000000000
(.stop 255 t04398 t04399)
(.stop 319 t04398 t04400)))
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04397 t04395)
(.stop 255 t04397 t04396))
(.right true 859375000000000000000000
(.stop 255 t04398 t04395)
(.right false 62250000000000000000000000
(.stop 319 t04398 t04401)
(.stop 319 t04398 t04402))))))
(.left false 843750000000000000000000000
(.right false 41500000000000000000000000
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.stop 255 t04403 t04399)
(.stop 319 t04403 t04400))
(.left false 828125000000000000000000000
(.stop 255 t04404 t04256)
(.stop 255 t04405 t04256)))
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.stop 255 t04403 t04395)
(.stop 319 t04403 t04396))
(.left false 828125000000000000000000000
(.stop 255 t04404 t04258)
(.stop 255 t04405 t04258))))
(.right false 41500000000000000000000000
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.stop 319 t04406 t04399)
(.left false 859375000000000000000000000
(.stop 255 t04407 t04400)
(.stop 319 t04408 t04400)))
(.left false 859375000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t04409 t04399)
(.stop 255 t04409 t04400))
(.right true 859375000000000000000000
(.stop 319 t04410 t04399)
(.stop 319 t04410 t04400))))
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.stop 319 t04406 t04395)
(.right false 62250000000000000000000000
(.stop 359 t04406 t04401)
(.stop 359 t04406 t04402)))
(.right true 859375000000000000000000
(.stop 319 t04411 t04395)
(.left false 859375000000000000000000000
(.stop 255 t04409 t04396)
(.right false 62250000000000000000000000
(.stop 319 t04410 t04401)
(.stop 319 t04410 t04402))))))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 843750000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t04412 t04268)
(.stop 191 t04412 t04269))
(.right true 13427734375000000000000000
(.stop 319 t04413 t04268)
(.stop 255 t04413 t04269)))
(.left false 843750000000000000000000000
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04393 t04265)
(.stop 255 t04394 t04265))
(.stop 319 t04412 t04266))
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04397 t04265)
(.stop 255 t04398 t04265))
(.left true 783226490020751953125000000
(.stop 191 t04397 t04266)
(.stop 191 t04398 t04266)))))
(.right false 41500000000000000000000000
(.left false 843750000000000000000000000
(.left true 853326320648193359375000000
(.stop 319 t04403 t04206)
(.stop 255 t04414 t04206))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04406 t04268)
(.stop 255 t04411 t04268))
(.stop 191 t04415 t04269)))
(.left false 843750000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04403 t04265)
(.stop 191 t04414 t04265))
(.stop 255 t04416 t04266))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04406 t04265)
(.stop 255 t04411 t04265))
(.left true 853326320648193359375000000
(.stop 191 t04406 t04266)
(.stop 191 t04411 t04266))))))
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04412 t04208)
(.left true 783226490020751953125000000
(.stop 159 t04393 t04209)
(.stop 159 t04394 t04209)))
(.right true 36845703125000000000000000
(.stop 191 t04413 t04208)
(.left true 783226490020751953125000000
(.stop 159 t04397 t04209)
(.stop 159 t04398 t04209))))
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 191 t04412 t04210)
(.stop 319 t04413 t04210))
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04393 t04211)
(.stop 159 t04394 t04211))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04211)
(.stop 191 t04398 t04211)))))
(.right false 41500000000000000000000000
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04416 t04208)
(.stop 127 t04416 t04209))
(.right true 36845703125000000000000000
(.stop 159 t04415 t04208)
(.stop 159 t04415 t04209)))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04416 t04210)
(.stop 159 t04416 t04211))
(.right true 36845703125000000000000000
(.stop 255 t04415 t04210)
(.stop 191 t04415 t04211)))))))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.stop 255 t04367 t04049)
(.left false 781250000000000000000000000
(.stop 255 t04368 t04049)
(.right false 124500000000000000000000000
(.stop 255 t04369 t04417)
(.stop 255 t04369 t04418))))
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 255 t04370 t04417)
(.stop 255 t04370 t04418))
(.left false 843750000000000000000000000
(.right false 124500000000000000000000000
(.stop 255 t04371 t04417)
(.stop 255 t04371 t04418))
(.right false 124500000000000000000000000
(.stop 319 t04376 t04417)
(.stop 319 t04376 t04418)))))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 191 t04367 t04270)
(.stop 191 t04367 t04271))
(.left false 781250000000000000000000000
(.right true 13427734375000000000000000
(.stop 191 t04368 t04270)
(.stop 191 t04368 t04271))
(.right true 13427734375000000000000000
(.stop 191 t04369 t04270)
(.stop 191 t04369 t04271))))
(.left true 685443878173828125000000000
(.stop 319 t04367 t04099)
(.left false 781250000000000000000000000
(.stop 255 t04368 t04099)
(.right true 13427734375000000000000000
(.stop 255 t04369 t04419)
(.stop 255 t04369 t04420)))))
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 255 t04370 t04270)
(.stop 255 t04370 t04271))
(.right true 13427734375000000000000000
(.left false 843750000000000000000000000
(.stop 255 t04371 t04270)
(.stop 255 t04376 t04270))
(.left false 843750000000000000000000000
(.stop 255 t04371 t04271)
(.stop 255 t04376 t04271))))
(.left true 685443878173828125000000000
(.left false 843750000000000000000000000
(.stop 255 t04381 t04099)
(.stop 255 t04382 t04099))
(.left false 843750000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t04371 t04419)
(.stop 255 t04371 t04420))
(.right true 13427734375000000000000000
(.stop 255 t04376 t04419)
(.stop 255 t04376 t04420))))))
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 255 t04367 t04212)
(.left false 781250000000000000000000000
(.right false 103750000000000000000000000
(.stop 159 t04377 t04421)
(.stop 191 t04377 t04422))
(.right false 103750000000000000000000000
(.stop 191 t04378 t04421)
(.stop 191 t04378 t04422))))
(.right true 36845703125000000000000000
(.left false 781250000000000000000000000
(.stop 191 t04368 t04212)
(.stop 255 t04369 t04212))
(.left false 781250000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04423 t04213)
(.stop 191 t04424 t04213))
(.right false 103750000000000000000000000
(.stop 255 t04369 t04421)
(.left true 717074871063232421875000000
(.stop 191 t04379 t04422)
(.stop 191 t04380 t04422))))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 255 t04367 t04214)
(.left false 781250000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t04425 t04215)
(.stop 191 t04426 t04215))
(.left true 654757022857666015625000000
(.stop 191 t04427 t04215)
(.stop 255 t04428 t04215))))
(.right true 36845703125000000000000000
(.left false 781250000000000000000000000
(.stop 255 t04368 t04214)
(.stop 255 t04369 t04214))
(.left false 781250000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04423 t04215)
(.stop 255 t04424 t04215))
(.left true 717074871063232421875000000
(.stop 359 t04379 t04215)
(.right true 45318603515625000000000000
(.stop 191 t04380 t04429)
(.stop 191 t04380 t04430)))))))
(.right false 124500000000000000000000000
(.right true 36845703125000000000000000
(.left true 685443878173828125000000000
(.left false 843750000000000000000000000
(.stop 191 t04381 t04212)
(.stop 191 t04382 t04212))
(.left false 843750000000000000000000000
(.right false 103750000000000000000000000
(.stop 191 t04371 t04431)
(.stop 191 t04371 t04432))
(.right false 103750000000000000000000000
(.stop 191 t04376 t04431)
(.stop 255 t04376 t04432))))
(.left true 685443878173828125000000000
(.left false 843750000000000000000000000
(.right false 103750000000000000000000000
(.stop 191 t04381 t04421)
(.stop 191 t04381 t04422))
(.right false 103750000000000000000000000
(.stop 191 t04382 t04421)
(.stop 191 t04382 t04422)))
(.left false 843750000000000000000000000
(.right false 103750000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04374 t04421)
(.stop 191 t04375 t04421))
(.left true 717074871063232421875000000
(.stop 191 t04374 t04422)
(.stop 191 t04375 t04422)))
(.right false 103750000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04372 t04421)
(.stop 191 t04373 t04421))
(.left true 717074871063232421875000000
(.stop 191 t04372 t04422)
(.stop 255 t04373 t04422))))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 191 t04381 t04214)
(.stop 191 t04382 t04214))
(.left false 843750000000000000000000000
(.right false 145250000000000000000000000
(.stop 255 t04381 t04433)
(.stop 255 t04381 t04434))
(.right false 145250000000000000000000000
(.stop 255 t04382 t04433)
(.stop 255 t04382 t04434))))
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 319 t04371 t04214)
(.left true 717074871063232421875000000
(.stop 191 t04372 t04214)
(.stop 255 t04373 t04214)))
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 191 t04374 t04429)
(.stop 191 t04374 t04430))
(.right true 45318603515625000000000000
(.stop 191 t04375 t04429)
(.stop 255 t04375 t04430)))
(.left true 717074871063232421875000000
(.right false 145250000000000000000000000
(.stop 255 t04372 t04433)
(.stop 255 t04372 t04434))
(.right true 45318603515625000000000000
(.stop 191 t04373 t04429)
(.stop 255 t04373 t04430))))))))))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04435 t04049)
(.stop 255 t04436 t04049))
(.left true 783226490020751953125000000
(.stop 255 t04384 t04049)
(.stop 319 t04385 t04049)))
(.left false 781250000000000000000000000
(.stop 319 t04391 t04049)
(.left true 853326320648193359375000000
(.right false 124500000000000000000000000
(.stop 255 t04388 t04417)
(.stop 255 t04388 t04418))
(.stop 255 t04389 t04049))))
(.left true 817775726318359375000000000
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.right false 124500000000000000000000000
(.stop 255 t04393 t04417)
(.stop 255 t04393 t04418))
(.right false 124500000000000000000000000
(.stop 319 t04394 t04417)
(.stop 255 t04394 t04418)))
(.right false 124500000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04397 t04417)
(.stop 359 t04398 t04417))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04418)
(.stop 319 t04398 t04418))))
(.left false 843750000000000000000000000
(.left true 853326320648193359375000000
(.right false 124500000000000000000000000
(.stop 319 t04403 t04417)
(.stop 319 t04403 t04418))
(.right false 124500000000000000000000000
(.stop 319 t04414 t04417)
(.stop 319 t04414 t04418)))
(.left true 853326320648193359375000000
(.right false 124500000000000000000000000
(.left false 859375000000000000000000000
(.stop 319 t04407 t04417)
(.stop 319 t04408 t04417))
(.stop 359 t04406 t04418))
(.right false 124500000000000000000000000
(.left false 859375000000000000000000000
(.stop 319 t04409 t04417)
(.stop 319 t04410 t04417))
(.left false 859375000000000000000000000
(.stop 255 t04409 t04418)
(.stop 319 t04410 t04418)))))))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 781250000000000000000000000
(.right true 13427734375000000000000000
(.stop 191 t04383 t04270)
(.stop 191 t04383 t04271))
(.right true 13427734375000000000000000
(.stop 255 t04390 t04270)
(.stop 255 t04390 t04271)))
(.left false 781250000000000000000000000
(.stop 319 t04383 t04099)
(.left true 783226490020751953125000000
(.stop 255 t04384 t04099)
(.stop 255 t04385 t04099))))
(.right false 124500000000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t04391 t04098)
(.left true 853326320648193359375000000
(.stop 255 t04388 t04098)
(.stop 255 t04389 t04098)))
(.left false 781250000000000000000000000
(.stop 255 t04391 t04099)
(.left true 853326320648193359375000000
(.stop 255 t04388 t04099)
(.stop 255 t04389 t04099)))))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 781250000000000000000000000
(.stop 159 t04383 t04212)
(.stop 191 t04390 t04212))
(.left false 781250000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t04435 t04213)
(.stop 159 t04436 t04213))
(.left true 783226490020751953125000000
(.stop 255 t04384 t04213)
(.stop 159 t04385 t04213))))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04391 t04212)
(.stop 127 t04391 t04213))
(.right true 36845703125000000000000000
(.stop 191 t04392 t04212)
(.stop 159 t04392 t04213))))
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04383 t04214)
(.left true 783226490020751953125000000
(.stop 191 t04435 t04215)
(.stop 159 t04436 t04215)))
(.right true 36845703125000000000000000
(.stop 255 t04390 t04214)
(.left true 783226490020751953125000000
(.stop 319 t04384 t04215)
(.stop 191 t04385 t04215))))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04391 t04214)
(.stop 159 t04391 t04215))
(.right true 36845703125000000000000000
(.stop 191 t04392 t04214)
(.stop 191 t04392 t04215))))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 843750000000000000000000000
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04393 t04270)
(.stop 255 t04394 t04270))
(.left true 783226490020751953125000000
(.stop 191 t04393 t04271)
(.stop 191 t04394 t04271)))
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04397 t04270)
(.stop 255 t04398 t04270))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04271)
(.stop 255 t04398 t04271))))
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04393 t04099)
(.right true 13427734375000000000000000
(.stop 255 t04394 t04419)
(.stop 255 t04394 t04420)))
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04397 t04419)
(.stop 255 t04398 t04419))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04420)
(.stop 255 t04398 t04420)))))
(.right false 124500000000000000000000000
(.left false 843750000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04403 t04270)
(.stop 255 t04414 t04270))
(.stop 319 t04416 t04271))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04406 t04270)
(.stop 255 t04411 t04270))
(.left true 853326320648193359375000000
(.stop 255 t04406 t04271)
(.stop 255 t04411 t04271))))
(.left false 843750000000000000000000000
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 255 t04403 t04419)
(.stop 255 t04403 t04420))
(.stop 319 t04414 t04099))
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 255 t04406 t04419)
(.stop 255 t04406 t04420))
(.right true 13427734375000000000000000
(.stop 255 t04411 t04419)
(.stop 255 t04411 t04420))))))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04393 t04212)
(.stop 191 t04394 t04212))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04212)
(.stop 191 t04398 t04212)))
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.right false 103750000000000000000000000
(.stop 191 t04393 t04421)
(.stop 191 t04393 t04422))
(.stop 255 t04394 t04213))
(.left true 783226490020751953125000000
(.right false 103750000000000000000000000
(.stop 191 t04397 t04421)
(.stop 191 t04397 t04422))
(.right false 103750000000000000000000000
(.stop 159 t04398 t04421)
(.stop 191 t04398 t04422)))))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04416 t04212)
(.stop 191 t04416 t04213))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 191 t04406 t04212)
(.stop 159 t04411 t04212))
(.left true 853326320648193359375000000
(.stop 159 t04406 t04213)
(.stop 159 t04411 t04213)))))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04393 t04214)
(.stop 191 t04394 t04214))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04214)
(.stop 255 t04398 t04214)))
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 191 t04393 t04429)
(.stop 191 t04393 t04430))
(.stop 255 t04394 t04215))
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 191 t04397 t04429)
(.stop 255 t04397 t04430))
(.right true 45318603515625000000000000
(.stop 191 t04398 t04429)
(.stop 191 t04398 t04430)))))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04416 t04214)
(.stop 255 t04416 t04215))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 191 t04406 t04214)
(.stop 191 t04411 t04214))
(.left true 853326320648193359375000000
(.stop 191 t04406 t04215)
(.stop 159 t04411 t04215)))))))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t04367 t04060)
(.left false 781250000000000000000000000
(.stop 255 t04368 t04060)
(.stop 255 t04369 t04060)))
(.left true 685443878173828125000000000
(.stop 255 t04370 t04060)
(.left false 843750000000000000000000000
(.stop 255 t04371 t04060)
(.stop 319 t04376 t04060))))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 781250000000000000000000000
(.stop 255 t04377 t04061)
(.stop 319 t04378 t04061))
(.left false 781250000000000000000000000
(.right false 207500000000000000000000000
(.stop 255 t04368 t04437)
(.stop 255 t04368 t04438))
(.right false 207500000000000000000000000
(.stop 319 t04369 t04437)
(.stop 319 t04369 t04438))))
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04367 t04219)
(.left false 781250000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t04425 t04220)
(.stop 255 t04426 t04220))
(.left true 654757022857666015625000000
(.stop 191 t04427 t04220)
(.stop 255 t04428 t04220))))
(.right true 36845703125000000000000000
(.stop 319 t04367 t04225)
(.left false 781250000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t04425 t04226)
(.stop 255 t04426 t04226))
(.left true 654757022857666015625000000
(.stop 191 t04427 t04226)
(.stop 255 t04428 t04226)))))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.left false 781250000000000000000000000
(.stop 255 t04368 t04219)
(.stop 319 t04369 t04219))
(.left false 781250000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04423 t04220)
(.stop 255 t04424 t04220))
(.left true 717074871063232421875000000
(.stop 359 t04379 t04220)
(.right true 45318603515625000000000000
(.stop 191 t04380 t04439)
(.stop 255 t04380 t04440)))))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04368 t04225)
(.left true 717074871063232421875000000
(.stop 319 t04423 t04226)
(.stop 319 t04424 t04226)))
(.right true 36845703125000000000000000
(.stop 319 t04369 t04225)
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 191 t04379 t04441)
(.stop 255 t04379 t04442))
(.right true 45318603515625000000000000
(.stop 191 t04380 t04441)
(.stop 255 t04380 t04442))))))))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t04381 t04437)
(.stop 255 t04382 t04437))
(.left false 843750000000000000000000000
(.stop 255 t04381 t04438)
(.stop 255 t04382 t04438)))
(.left false 843750000000000000000000000
(.right false 207500000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04374 t04437)
(.stop 255 t04375 t04437))
(.left true 717074871063232421875000000
(.stop 255 t04374 t04438)
(.stop 255 t04375 t04438)))
(.right false 207500000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04372 t04437)
(.stop 319 t04373 t04437))
(.left true 717074871063232421875000000
(.stop 255 t04372 t04438)
(.stop 255 t04373 t04438)))))
(.right false 207500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 191 t04381 t04219)
(.stop 191 t04382 t04219))
(.left false 843750000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t04443 t04220)
(.stop 255 t04444 t04220))
(.left true 654757022857666015625000000
(.stop 191 t04445 t04220)
(.stop 255 t04446 t04220))))
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 359 t04371 t04219)
(.left true 717074871063232421875000000
(.stop 191 t04372 t04219)
(.stop 255 t04373 t04219)))
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 191 t04374 t04439)
(.stop 255 t04374 t04440))
(.right true 45318603515625000000000000
(.stop 191 t04375 t04439)
(.stop 255 t04375 t04440)))
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 191 t04372 t04439)
(.stop 255 t04372 t04440))
(.right true 45318603515625000000000000
(.stop 255 t04373 t04439)
(.stop 255 t04373 t04440))))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 255 t04381 t04225)
(.stop 255 t04382 t04225))
(.left false 843750000000000000000000000
(.left true 654757022857666015625000000
(.stop 255 t04443 t04226)
(.stop 255 t04444 t04226))
(.left true 654757022857666015625000000
(.stop 191 t04445 t04226)
(.stop 255 t04446 t04226))))
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04374 t04225)
(.stop 255 t04375 t04225))
(.left true 717074871063232421875000000
(.stop 255 t04372 t04225)
(.stop 255 t04373 t04225)))
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 191 t04374 t04441)
(.stop 255 t04374 t04442))
(.right true 45318603515625000000000000
(.stop 255 t04375 t04441)
(.stop 319 t04375 t04442)))
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 191 t04372 t04441)
(.stop 255 t04372 t04442))
(.right true 45318603515625000000000000
(.stop 255 t04373 t04441)
(.stop 319 t04373 t04442))))))))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.stop 255 t04383 t04060)
(.left true 783226490020751953125000000
(.stop 255 t04384 t04060)
(.stop 255 t04385 t04060)))
(.left false 781250000000000000000000000
(.stop 255 t04391 t04060)
(.left true 853326320648193359375000000
(.stop 255 t04388 t04060)
(.stop 255 t04389 t04060))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04435 t04061)
(.stop 255 t04436 t04061))
(.left true 783226490020751953125000000
(.right false 207500000000000000000000000
(.stop 255 t04384 t04437)
(.stop 255 t04384 t04438))
(.right false 207500000000000000000000000
(.stop 255 t04385 t04437)
(.stop 255 t04385 t04438))))
(.left false 781250000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04386 t04061)
(.stop 191 t04387 t04061))
(.left true 853326320648193359375000000
(.right false 207500000000000000000000000
(.stop 255 t04388 t04437)
(.stop 255 t04388 t04438))
(.stop 319 t04389 t04061))))
(.left true 817775726318359375000000000
(.right false 207500000000000000000000000
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04383 t04219)
(.left true 783226490020751953125000000
(.stop 255 t04435 t04220)
(.stop 191 t04436 t04220)))
(.right true 36845703125000000000000000
(.stop 255 t04390 t04219)
(.left true 783226490020751953125000000
(.stop 359 t04384 t04220)
(.stop 255 t04385 t04220))))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04383 t04225)
(.left true 783226490020751953125000000
(.stop 319 t04435 t04226)
(.stop 191 t04436 t04226)))
(.right true 36845703125000000000000000
(.stop 319 t04390 t04225)
(.left true 783226490020751953125000000
(.left false 796875000000000000000000000
(.stop 255 t04447 t04226)
(.stop 255 t04448 t04226))
(.stop 255 t04385 t04226)))))
(.right false 207500000000000000000000000
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04391 t04219)
(.stop 159 t04391 t04220))
(.right true 36845703125000000000000000
(.stop 255 t04392 t04219)
(.stop 255 t04392 t04220)))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04391 t04225)
(.stop 191 t04391 t04226))
(.right true 36845703125000000000000000
(.stop 255 t04392 t04225)
(.stop 255 t04392 t04226)))))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04393 t04060)
(.stop 319 t04394 t04060))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04060)
(.stop 319 t04398 t04060)))
(.left false 843750000000000000000000000
(.left true 853326320648193359375000000
(.stop 319 t04403 t04060)
(.stop 319 t04414 t04060))
(.left true 853326320648193359375000000
(.left false 859375000000000000000000000
(.stop 319 t04407 t04060)
(.stop 319 t04408 t04060))
(.left false 859375000000000000000000000
(.stop 319 t04409 t04060)
(.stop 319 t04410 t04060)))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 843750000000000000000000000
(.right false 207500000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04393 t04437)
(.stop 319 t04394 t04437))
(.left true 783226490020751953125000000
(.stop 319 t04393 t04438)
(.stop 319 t04394 t04438)))
(.right false 207500000000000000000000000
(.left true 783226490020751953125000000
(.stop 359 t04397 t04437)
(.right true 13427734375000000000000000
(.stop 255 t04398 t04449)
(.stop 255 t04398 t04450)))
(.left true 783226490020751953125000000
(.stop 319 t04397 t04438)
(.stop 359 t04398 t04438))))
(.left false 843750000000000000000000000
(.left true 853326320648193359375000000
(.right false 207500000000000000000000000
(.stop 319 t04403 t04437)
(.stop 319 t04403 t04438))
(.right false 207500000000000000000000000
(.stop 255 t04414 t04437)
(.stop 255 t04414 t04438)))
(.left true 853326320648193359375000000
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.stop 319 t04406 t04449)
(.stop 255 t04406 t04450))
(.right true 13427734375000000000000000
(.stop 319 t04406 t04451)
(.stop 255 t04406 t04452)))
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t04411 t04449)
(.stop 255 t04411 t04450))
(.stop 319 t04411 t04438)))))
(.left true 817775726318359375000000000
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04393 t04219)
(.stop 255 t04394 t04219))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04219)
(.stop 255 t04398 t04219)))
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 191 t04393 t04439)
(.stop 255 t04393 t04440))
(.stop 319 t04394 t04220))
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 255 t04397 t04439)
(.stop 255 t04397 t04440))
(.right true 45318603515625000000000000
(.stop 191 t04398 t04439)
(.stop 255 t04398 t04440)))))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04393 t04225)
(.stop 255 t04394 t04225))
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 255 t04393 t04441)
(.stop 255 t04393 t04442))
(.stop 319 t04394 t04226)))
(.right true 36845703125000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04397 t04225)
(.stop 255 t04398 t04225))
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 255 t04397 t04441)
(.stop 255 t04397 t04442))
(.right true 45318603515625000000000000
(.stop 255 t04398 t04441)
(.stop 255 t04398 t04442))))))
(.right false 207500000000000000000000000
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04416 t04219)
(.stop 359 t04416 t04220))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04406 t04219)
(.stop 191 t04411 t04219))
(.left true 853326320648193359375000000
(.stop 191 t04406 t04220)
(.stop 159 t04411 t04220))))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 359 t04416 t04225)
(.left true 853326320648193359375000000
(.stop 191 t04403 t04226)
(.stop 159 t04414 t04226)))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04406 t04225)
(.stop 255 t04411 t04225))
(.left true 853326320648193359375000000
(.stop 255 t04406 t04226)
(.stop 191 t04411 t04226))))))))))
(.left true 749664306640625000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t04367 t04069)
(.left false 781250000000000000000000000
(.stop 191 t04368 t04069)
(.stop 255 t04369 t04069)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 359 t04367 t04104)
(.left false 781250000000000000000000000
(.stop 319 t04368 t04104)
(.left true 717074871063232421875000000
(.stop 255 t04379 t04104)
(.stop 255 t04380 t04104))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.left false 781250000000000000000000000
(.stop 255 t04377 t04229)
(.stop 255 t04378 t04229))
(.left false 781250000000000000000000000
(.right false 290500000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t04425 t04278)
(.stop 255 t04426 t04278))
(.left true 654757022857666015625000000
(.stop 255 t04425 t04279)
(.stop 319 t04426 t04279)))
(.right false 290500000000000000000000000
(.left true 654757022857666015625000000
(.stop 255 t04427 t04278)
(.stop 319 t04428 t04278))
(.left true 654757022857666015625000000
(.stop 255 t04427 t04279)
(.stop 319 t04428 t04279)))))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04423 t04229)
(.stop 255 t04424 t04229))
(.right false 290500000000000000000000000
(.left true 717074871063232421875000000
(.stop 319 t04423 t04278)
(.left false 765625000000000000000000000
(.stop 255 t04453 t04278)
(.stop 319 t04454 t04278)))
(.left true 717074871063232421875000000
(.stop 359 t04423 t04279)
(.left false 765625000000000000000000000
(.stop 255 t04453 t04279)
(.stop 319 t04454 t04279)))))
(.right true 36845703125000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04379 t04229)
(.stop 319 t04380 t04229))
(.right false 290500000000000000000000000
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 191 t04379 t04455)
(.stop 319 t04379 t04456))
(.left false 796875000000000000000000000
(.stop 319 t04457 t04278)
(.stop 319 t04458 t04278)))
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 255 t04379 t04459)
(.stop 319 t04379 t04460))
(.left false 796875000000000000000000000
(.stop 319 t04457 t04279)
(.stop 359 t04458 t04279)))))))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 255 t04370 t04069)
(.left false 843750000000000000000000000
(.stop 255 t04371 t04069)
(.stop 319 t04376 t04069)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 843750000000000000000000000
(.stop 255 t04381 t04104)
(.stop 255 t04382 t04104))
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04374 t04104)
(.stop 319 t04375 t04104))
(.left true 717074871063232421875000000
(.stop 255 t04372 t04104)
(.stop 319 t04373 t04104))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.stop 319 t04381 t04229)
(.stop 319 t04382 t04229))
(.left false 843750000000000000000000000
(.right false 290500000000000000000000000
(.left true 654757022857666015625000000
(.stop 255 t04443 t04278)
(.stop 255 t04444 t04278))
(.left true 654757022857666015625000000
(.stop 255 t04443 t04279)
(.stop 319 t04444 t04279)))
(.right false 290500000000000000000000000
(.left true 654757022857666015625000000
(.stop 255 t04445 t04278)
(.stop 255 t04446 t04278))
(.left true 654757022857666015625000000
(.stop 255 t04445 t04279)
(.stop 255 t04446 t04279)))))
(.right true 36845703125000000000000000
(.left false 843750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04374 t04229)
(.stop 359 t04375 t04229))
(.left true 717074871063232421875000000
(.stop 319 t04372 t04229)
(.right false 290500000000000000000000000
(.stop 255 t04373 t04461)
(.stop 255 t04373 t04462))))
(.left false 843750000000000000000000000
(.right false 290500000000000000000000000
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 255 t04374 t04455)
(.stop 319 t04374 t04456))
(.right true 45318603515625000000000000
(.stop 255 t04375 t04455)
(.stop 319 t04375 t04456)))
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 255 t04374 t04459)
(.stop 319 t04374 t04460))
(.left false 828125000000000000000000000
(.stop 359 t04463 t04279)
(.stop 359 t04464 t04279))))
(.right false 290500000000000000000000000
(.left true 717074871063232421875000000
(.right true 45318603515625000000000000
(.stop 255 t04372 t04455)
(.stop 255 t04372 t04456))
(.right true 45318603515625000000000000
(.stop 255 t04373 t04455)
(.stop 319 t04373 t04456)))
(.left true 717074871063232421875000000
(.stop 359 t04372 t04279)
(.right true 45318603515625000000000000
(.stop 255 t04373 t04459)
(.stop 359 t04373 t04460))))))))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.stop 255 t04383 t04069)
(.stop 359 t04390 t04069))
(.left false 781250000000000000000000000
(.stop 255 t04391 t04069)
(.stop 319 t04392 t04069)))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04435 t04104)
(.stop 255 t04436 t04104))
(.left true 783226490020751953125000000
(.stop 319 t04384 t04104)
(.stop 319 t04385 t04104)))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04435 t04229)
(.stop 255 t04436 t04229))
(.left true 783226490020751953125000000
(.right false 290500000000000000000000000
(.stop 319 t04435 t04278)
(.left false 765625000000000000000000000
(.stop 255 t04465 t04279)
(.stop 319 t04466 t04279)))
(.right false 290500000000000000000000000
(.stop 255 t04436 t04278)
(.stop 255 t04436 t04279))))
(.right true 36845703125000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04384 t04229)
(.stop 319 t04385 t04229))
(.left true 783226490020751953125000000
(.right false 290500000000000000000000000
(.left false 796875000000000000000000000
(.stop 319 t04447 t04278)
(.stop 319 t04448 t04278))
(.left false 796875000000000000000000000
(.stop 319 t04447 t04279)
(.stop 319 t04448 t04279)))
(.right false 290500000000000000000000000
(.stop 319 t04385 t04278)
(.stop 319 t04385 t04279))))))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t04391 t04104)
(.left true 853326320648193359375000000
(.stop 255 t04388 t04104)
(.stop 255 t04389 t04104)))
(.left false 781250000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04391 t04229)
(.left true 853326320648193359375000000
(.stop 255 t04386 t04230)
(.stop 159 t04387 t04230)))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04388 t04229)
(.stop 191 t04389 t04229))
(.left true 853326320648193359375000000
(.right false 290500000000000000000000000
(.stop 191 t04388 t04278)
(.stop 255 t04388 t04279))
(.stop 191 t04389 t04230)))))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04393 t04069)
(.stop 255 t04394 t04069))
(.left true 783226490020751953125000000
(.stop 255 t04397 t04069)
(.stop 319 t04398 t04069)))
(.left false 843750000000000000000000000
(.left true 853326320648193359375000000
(.stop 319 t04403 t04069)
(.stop 319 t04414 t04069))
(.left true 853326320648193359375000000
(.stop 359 t04406 t04069)
(.stop 359 t04411 t04069))))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.left true 783226490020751953125000000
(.stop 359 t04393 t04104)
(.right true 13427734375000000000000000
(.stop 255 t04394 t04467)
(.stop 319 t04394 t04468)))
(.left true 783226490020751953125000000
(.right true 13427734375000000000000000
(.stop 255 t04397 t04467)
(.stop 319 t04397 t04468))
(.right true 13427734375000000000000000
(.stop 319 t04398 t04467)
(.stop 319 t04398 t04468))))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.left true 783226490020751953125000000
(.right false 290500000000000000000000000
(.stop 255 t04393 t04461)
(.stop 255 t04393 t04462))
(.stop 359 t04394 t04229))
(.right false 290500000000000000000000000
(.left true 783226490020751953125000000
(.left false 828125000000000000000000000
(.stop 319 t04469 t04278)
(.stop 319 t04470 t04278))
(.stop 359 t04394 t04278))
(.left true 783226490020751953125000000
(.left false 828125000000000000000000000
(.stop 319 t04469 t04279)
(.stop 319 t04470 t04279))
(.left false 828125000000000000000000000
(.stop 319 t04471 t04279)
(.stop 319 t04472 t04279)))))
(.right true 36845703125000000000000000
(.left true 783226490020751953125000000
(.right false 290500000000000000000000000
(.stop 319 t04397 t04461)
(.stop 319 t04397 t04462))
(.right false 290500000000000000000000000
(.stop 255 t04398 t04461)
(.stop 319 t04398 t04462)))
(.right false 290500000000000000000000000
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 255 t04397 t04455)
(.stop 319 t04397 t04456))
(.left false 859375000000000000000000000
(.stop 319 t04473 t04278)
(.stop 319 t04474 t04278)))
(.left true 783226490020751953125000000
(.left false 859375000000000000000000000
(.stop 319 t04475 t04279)
(.stop 319 t04476 t04279))
(.left false 859375000000000000000000000
(.stop 319 t04473 t04279)
(.stop 319 t04474 t04279)))))))
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.left true 853326320648193359375000000
(.stop 359 t04403 t04104)
(.stop 319 t04414 t04104))
(.left true 853326320648193359375000000
(.left false 859375000000000000000000000
(.stop 319 t04407 t04104)
(.stop 359 t04408 t04104))
(.left false 859375000000000000000000000
(.stop 319 t04409 t04104)
(.stop 319 t04410 t04104))))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 319 t04403 t04229)
(.stop 255 t04414 t04229))
(.left true 853326320648193359375000000
(.right false 290500000000000000000000000
(.stop 255 t04403 t04278)
(.stop 255 t04403 t04279))
(.stop 255 t04414 t04230)))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.right false 290500000000000000000000000
(.stop 255 t04406 t04461)
(.stop 255 t04406 t04462))
(.stop 319 t04411 t04229))
(.left true 853326320648193359375000000
(.right false 290500000000000000000000000
(.stop 255 t04406 t04278)
(.stop 319 t04406 t04279))
(.stop 319 t04411 t04230)))))))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.stop 191 t04477 t04044)
(.left true 927488803863525390625000000
(.stop 255 t04478 t04044)
(.stop 191 t04479 t04044)))
(.left false 781250000000000000000000000
(.stop 127 t04480 t04044)
(.stop 159 t04481 t04044)))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t04477 t04046)
(.right false 41500000000000000000000000
(.stop 191 t04482 t04206)
(.stop 255 t04482 t04207)))
(.left false 781250000000000000000000000
(.stop 127 t04477 t04048)
(.stop 191 t04482 t04048)))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t04480 t04046)
(.stop 127 t04481 t04046))
(.stop 127 t04483 t04048))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.stop 191 t04477 t04049)
(.left true 927488803863525390625000000
(.stop 255 t04478 t04049)
(.stop 191 t04479 t04049)))
(.left false 781250000000000000000000000
(.stop 127 t04480 t04049)
(.stop 159 t04481 t04049)))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t04477 t04098)
(.stop 159 t04477 t04099))
(.right false 124500000000000000000000000
(.stop 319 t04482 t04098)
(.stop 255 t04482 t04099)))
(.left false 781250000000000000000000000
(.stop 127 t04480 t04050)
(.stop 127 t04481 t04050)))
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t04477 t04058)
(.stop 159 t04482 t04058))
(.left false 781250000000000000000000000
(.stop 127 t04477 t04059)
(.stop 159 t04482 t04059)))
(.stop 159 t04483 t04053)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.left true 927488803863525390625000000
(.right false 41500000000000000000000000
(.stop 319 t04484 t04256)
(.stop 319 t04484 t04258))
(.stop 255 t04485 t04044))
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.left false 859375000000000000000000000
(.stop 255 t04486 t04256)
(.right true 859375000000000000000000
(.stop 255 t04487 t04399)
(.stop 255 t04487 t04400)))
(.left false 859375000000000000000000000
(.stop 255 t04488 t04256)
(.stop 255 t04489 t04256)))
(.left true 927488803863525390625000000
(.left false 859375000000000000000000000
(.stop 255 t04486 t04258)
(.right true 859375000000000000000000
(.stop 255 t04487 t04395)
(.stop 319 t04487 t04396)))
(.left false 859375000000000000000000000
(.stop 255 t04488 t04258)
(.stop 255 t04489 t04258)))))
(.left false 843750000000000000000000000
(.stop 255 t04490 t04044)
(.left true 1005828380584716796875000000
(.stop 255 t04491 t04044)
(.stop 159 t04492 t04044))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.stop 191 t04484 t04206)
(.stop 159 t04485 t04206))
(.left true 927488803863525390625000000
(.stop 255 t04484 t04207)
(.stop 159 t04485 t04207)))
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.stop 319 t04493 t04206)
(.stop 191 t04494 t04206))
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04493 t04265)
(.stop 191 t04494 t04265))
(.stop 255 t04495 t04266))))
(.left false 843750000000000000000000000
(.stop 159 t04490 t04046)
(.right false 41500000000000000000000000
(.stop 159 t04496 t04206)
(.stop 191 t04496 t04207))))
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t04497 t04201)
(.stop 191 t04497 t04202))
(.right false 41500000000000000000000000
(.stop 191 t04495 t04201)
(.right true 36845703125000000000000000
(.stop 159 t04495 t04210)
(.stop 127 t04495 t04211))))
(.left false 843750000000000000000000000
(.stop 127 t04490 t04048)
(.stop 127 t04496 t04048)))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.left true 927488803863525390625000000
(.right false 124500000000000000000000000
(.stop 255 t04484 t04417)
(.stop 255 t04484 t04418))
(.stop 255 t04485 t04049))
(.left true 927488803863525390625000000
(.right false 124500000000000000000000000
(.left false 859375000000000000000000000
(.stop 255 t04486 t04417)
(.stop 319 t04487 t04417))
(.stop 359 t04493 t04418))
(.right false 124500000000000000000000000
(.stop 319 t04494 t04417)
(.stop 255 t04494 t04418))))
(.left false 843750000000000000000000000
(.stop 255 t04490 t04049)
(.left true 1005828380584716796875000000
(.stop 255 t04491 t04049)
(.stop 159 t04492 t04049))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 843750000000000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04484 t04098)
(.stop 191 t04485 t04098))
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 255 t04493 t04270)
(.stop 191 t04493 t04271))
(.stop 255 t04494 t04098)))
(.left false 843750000000000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04484 t04099)
(.stop 191 t04485 t04099))
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 255 t04493 t04419)
(.stop 191 t04493 t04420))
(.stop 255 t04494 t04099))))
(.left false 843750000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t04490 t04098)
(.stop 159 t04490 t04099))
(.right false 124500000000000000000000000
(.stop 255 t04496 t04098)
(.stop 191 t04496 t04099))))
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04497 t04212)
(.stop 127 t04497 t04213))
(.right true 36845703125000000000000000
(.stop 159 t04495 t04212)
(.stop 127 t04495 t04213)))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04497 t04214)
(.stop 127 t04497 t04215))
(.right true 36845703125000000000000000
(.stop 191 t04495 t04214)
(.stop 159 t04495 t04215))))
(.right false 124500000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t04490 t04058)
(.stop 127 t04496 t04058))
(.left false 843750000000000000000000000
(.stop 127 t04490 t04059)
(.stop 127 t04496 t04059))))))))
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t04498 t04044)
(.stop 127 t04498 t04057))
(.stop 95 t04499 t04081))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t04498 t04049)
(.stop 127 t04498 t04084))
(.stop 95 t04499 t04083)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 191 t04500 t04044)
(.stop 95 t04501 t04044))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.stop 127 t04500 t04046)
(.stop 95 t04500 t04048))
(.stop 95 t04501 t04057)))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 191 t04500 t04049)
(.stop 95 t04501 t04049))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.stop 159 t04500 t04050)
(.stop 95 t04500 t04053))
(.stop 95 t04501 t04084))))))
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.stop 191 t04477 t04060)
(.stop 319 t04482 t04060))
(.left false 781250000000000000000000000
(.stop 127 t04480 t04060)
(.stop 159 t04481 t04060)))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t04477 t04061)
(.left true 927488803863525390625000000
(.stop 255 t04478 t04061)
(.stop 159 t04479 t04061)))
(.left false 781250000000000000000000000
(.stop 255 t04477 t04062)
(.right false 207500000000000000000000000
(.stop 159 t04482 t04102)
(.stop 191 t04482 t04103))))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t04480 t04061)
(.stop 127 t04481 t04061))
(.stop 159 t04483 t04062))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t04477 t04069)
(.stop 319 t04482 t04069))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t04477 t04104)
(.stop 319 t04482 t04104))
(.left false 781250000000000000000000000
(.stop 159 t04477 t04105)
(.left true 927488803863525390625000000
(.stop 191 t04478 t04105)
(.stop 127 t04479 t04105)))))
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t04480 t04069)
(.stop 159 t04481 t04069))
(.left false 781250000000000000000000000
(.stop 127 t04480 t04070)
(.stop 255 t04481 t04070)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.left true 927488803863525390625000000
(.stop 319 t04484 t04060)
(.stop 255 t04485 t04060))
(.left true 927488803863525390625000000
(.left false 859375000000000000000000000
(.stop 255 t04486 t04060)
(.stop 319 t04487 t04060))
(.stop 319 t04494 t04060)))
(.left false 843750000000000000000000000
(.stop 191 t04490 t04060)
(.stop 319 t04496 t04060)))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.left true 927488803863525390625000000
(.right false 207500000000000000000000000
(.stop 255 t04484 t04437)
(.stop 255 t04484 t04438))
(.stop 255 t04485 t04061))
(.left true 927488803863525390625000000
(.right false 207500000000000000000000000
(.stop 319 t04493 t04437)
(.stop 319 t04493 t04438))
(.right false 207500000000000000000000000
(.stop 255 t04494 t04437)
(.stop 255 t04494 t04438))))
(.left false 843750000000000000000000000
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04497 t04219)
(.stop 159 t04497 t04220))
(.stop 359 t04497 t04103))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04495 t04219)
(.stop 159 t04495 t04220))
(.right true 36845703125000000000000000
(.stop 255 t04495 t04225)
(.stop 159 t04495 t04226)))))
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t04490 t04061)
(.stop 319 t04496 t04061))
(.left false 843750000000000000000000000
(.stop 127 t04490 t04062)
(.stop 159 t04496 t04062)))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04484 t04069)
(.stop 255 t04485 t04069))
(.left true 927488803863525390625000000
(.stop 319 t04493 t04069)
(.stop 255 t04494 t04069)))
(.right true 23203125000000000000000000
(.left false 843750000000000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04484 t04104)
(.stop 191 t04485 t04104))
(.left true 927488803863525390625000000
(.left false 859375000000000000000000000
(.stop 255 t04486 t04104)
(.stop 319 t04487 t04104))
(.stop 255 t04494 t04104)))
(.left false 843750000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04497 t04229)
(.stop 191 t04497 t04230))
(.right true 36845703125000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04493 t04229)
(.stop 159 t04494 t04229))
(.stop 255 t04495 t04230)))))
(.right true 6875000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t04490 t04069)
(.stop 319 t04496 t04069))
(.left false 843750000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t04490 t04104)
(.stop 127 t04490 t04105))
(.right true 23203125000000000000000000
(.stop 255 t04496 t04104)
(.stop 159 t04496 t04105)))))))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t04498 t04060)
(.stop 127 t04498 t04064))
(.stop 95 t04499 t04068))
(.left true 1131420135498046875000000000
(.stop 159 t04498 t04071)
(.stop 95 t04499 t04071)))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 191 t04500 t04060)
(.right true 23203125000000000000000000
(.stop 159 t04500 t04061)
(.stop 127 t04500 t04062)))
(.stop 127 t04501 t04068))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 191 t04500 t04069)
(.left false 843750000000000000000000000
(.stop 127 t04502 t04070)
(.stop 127 t04503 t04070)))
(.stop 127 t04501 t04071)))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t04504 t04256)
(.stop 255 t04505 t04256))
(.left false 906250000000000000000000000
(.stop 191 t04504 t04258)
(.stop 255 t04505 t04258)))
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04506 t04256)
(.stop 255 t04507 t04256))
(.left true 717074871063232421875000000
(.stop 255 t04508 t04256)
(.stop 255 t04509 t04256)))
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04506 t04258)
(.stop 255 t04507 t04258))
(.left true 717074871063232421875000000
(.stop 255 t04508 t04258)
(.stop 255 t04509 t04258)))))
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t04510 t04256)
(.stop 255 t04511 t04256))
(.left false 968750000000000000000000000
(.stop 255 t04510 t04258)
(.stop 255 t04511 t04258)))
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t04512 t04399)
(.left true 717074871063232421875000000
(.stop 191 t04513 t04400)
(.stop 255 t04514 t04400)))
(.right true 859375000000000000000000
(.stop 255 t04515 t04399)
(.stop 319 t04515 t04400)))
(.left false 968750000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t04512 t04395)
(.left true 717074871063232421875000000
(.stop 191 t04513 t04396)
(.stop 255 t04514 t04396)))
(.right true 859375000000000000000000
(.stop 255 t04515 t04395)
(.right false 62250000000000000000000000
(.stop 319 t04515 t04401)
(.stop 319 t04515 t04402)))))))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 41500000000000000000000000
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 191 t04516 t04268)
(.stop 159 t04516 t04269))
(.right true 13427734375000000000000000
(.left false 906250000000000000000000000
(.stop 191 t04517 t04268)
(.stop 191 t04518 t04268))
(.left false 906250000000000000000000000
(.stop 191 t04517 t04269)
(.stop 191 t04518 t04269))))
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 191 t04516 t04265)
(.stop 191 t04516 t04266))
(.right true 13427734375000000000000000
(.left false 906250000000000000000000000
(.stop 255 t04517 t04265)
(.stop 255 t04518 t04265))
(.left false 906250000000000000000000000
(.stop 255 t04517 t04266)
(.stop 255 t04518 t04266)))))
(.right false 41500000000000000000000000
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 191 t04519 t04268)
(.stop 159 t04519 t04269))
(.right true 13427734375000000000000000
(.stop 359 t04520 t04268)
(.stop 319 t04520 t04269)))
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 191 t04519 t04265)
(.stop 191 t04519 t04266))
(.right true 13427734375000000000000000
(.left false 968750000000000000000000000
(.stop 255 t04512 t04265)
(.stop 255 t04515 t04265))
(.left false 968750000000000000000000000
(.stop 255 t04512 t04266)
(.stop 191 t04515 t04266))))))
(.left false 937500000000000000000000000
(.right false 41500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 159 t04516 t04208)
(.left false 906250000000000000000000000
(.stop 159 t04504 t04209)
(.stop 159 t04505 t04209)))
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.stop 191 t04517 t04208)
(.stop 191 t04518 t04208))
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 159 t04506 t04209)
(.stop 159 t04507 t04209))
(.left true 717074871063232421875000000
(.stop 159 t04508 t04209)
(.stop 159 t04509 t04209)))))
(.right true 36845703125000000000000000
(.left true 685443878173828125000000000
(.stop 191 t04516 t04210)
(.left false 906250000000000000000000000
(.stop 255 t04517 t04210)
(.stop 255 t04518 t04210)))
(.left true 685443878173828125000000000
(.left false 906250000000000000000000000
(.stop 191 t04504 t04211)
(.stop 191 t04505 t04211))
(.left false 906250000000000000000000000
(.right false 62250000000000000000000000
(.left true 717074871063232421875000000
(.stop 159 t04506 t04521)
(.stop 159 t04507 t04521))
(.left true 717074871063232421875000000
(.stop 159 t04506 t04522)
(.stop 191 t04507 t04522)))
(.right false 62250000000000000000000000
(.stop 191 t04518 t04521)
(.stop 255 t04518 t04522))))))
(.right false 41500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 159 t04519 t04208)
(.left false 968750000000000000000000000
(.stop 159 t04510 t04209)
(.stop 159 t04511 t04209)))
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.stop 159 t04512 t04208)
(.stop 159 t04515 t04208))
(.left false 968750000000000000000000000
(.stop 319 t04512 t04209)
(.stop 159 t04515 t04209))))
(.right true 36845703125000000000000000
(.left true 685443878173828125000000000
(.stop 191 t04519 t04210)
(.left false 968750000000000000000000000
(.stop 191 t04512 t04210)
(.stop 191 t04515 t04210)))
(.left true 685443878173828125000000000
(.left false 968750000000000000000000000
(.stop 159 t04510 t04211)
(.stop 159 t04511 t04211))
(.left false 968750000000000000000000000
(.right false 62250000000000000000000000
(.stop 191 t04512 t04521)
(.stop 191 t04512 t04522))
(.stop 255 t04515 t04211))))))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04523 t04399)
(.stop 319 t04523 t04400))
(.right true 859375000000000000000000
(.stop 319 t04524 t04399)
(.right false 20750000000000000000000000
(.stop 319 t04524 t04525)
(.stop 319 t04524 t04526))))
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04527 t04399)
(.stop 319 t04527 t04400))
(.right true 859375000000000000000000
(.stop 319 t04528 t04399)
(.right false 20750000000000000000000000
(.stop 359 t04528 t04525)
(.right true 2900390625000000000000000
(.stop 319 t04528 t04529)
(.stop 255 t04528 t04530))))))
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04523 t04395)
(.stop 319 t04523 t04396))
(.right true 859375000000000000000000
(.stop 319 t04524 t04395)
(.right false 62250000000000000000000000
(.stop 319 t04524 t04401)
(.stop 319 t04524 t04402))))
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04527 t04395)
(.right false 62250000000000000000000000
(.stop 319 t04527 t04401)
(.stop 319 t04527 t04402)))
(.right true 859375000000000000000000
(.stop 319 t04528 t04395)
(.right false 62250000000000000000000000
(.right true 2900390625000000000000000
(.stop 319 t04528 t04531)
(.stop 255 t04528 t04532))
(.stop 359 t04528 t04402))))))
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.stop 359 t04533 t04399)
(.right false 20750000000000000000000000
(.left false 890625000000000000000000000
(.stop 319 t04534 t04525)
(.stop 319 t04535 t04525))
(.left false 890625000000000000000000000
(.stop 319 t04534 t04526)
(.stop 319 t04535 t04526))))
(.right true 859375000000000000000000
(.left false 890625000000000000000000000
(.stop 319 t04536 t04399)
(.stop 319 t04537 t04399))
(.left false 890625000000000000000000000
(.right false 20750000000000000000000000
(.stop 319 t04536 t04525)
(.stop 319 t04536 t04526))
(.right false 20750000000000000000000000
(.stop 319 t04537 t04525)
(.stop 319 t04537 t04526)))))
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.stop 359 t04533 t04395)
(.right false 62250000000000000000000000
(.left false 890625000000000000000000000
(.stop 319 t04534 t04401)
(.stop 319 t04535 t04401))
(.left false 890625000000000000000000000
(.stop 319 t04534 t04402)
(.stop 319 t04535 t04402))))
(.right true 859375000000000000000000
(.left false 890625000000000000000000000
(.stop 319 t04536 t04395)
(.stop 319 t04537 t04395))
(.right false 62250000000000000000000000
(.left false 890625000000000000000000000
(.stop 319 t04536 t04401)
(.stop 319 t04537 t04401))
(.left false 890625000000000000000000000
(.stop 319 t04536 t04402)
(.stop 319 t04537 t04402))))))
(.right false 41500000000000000000000000
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04538 t04399)
(.stop 319 t04539 t04399))
(.right false 20750000000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04538 t04525)
(.stop 359 t04539 t04525))
(.right true 2900390625000000000000000
(.stop 359 t04540 t04529)
(.stop 319 t04540 t04530))))
(.right true 859375000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04541 t04399)
(.stop 359 t04542 t04399))
(.right false 20750000000000000000000000
(.left false 921875000000000000000000000
(.stop 359 t04541 t04525)
(.stop 359 t04542 t04525))
(.left false 921875000000000000000000000
(.stop 359 t04541 t04526)
(.right true 2900390625000000000000000
(.stop 319 t04542 t04529)
(.stop 255 t04542 t04530))))))
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04538 t04395)
(.stop 319 t04539 t04395))
(.right false 62250000000000000000000000
(.left false 921875000000000000000000000
(.stop 359 t04538 t04401)
(.stop 359 t04539 t04401))
(.left false 921875000000000000000000000
(.stop 359 t04538 t04402)
(.stop 359 t04539 t04402))))
(.right true 859375000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04541 t04395)
(.stop 359 t04542 t04395))
(.right false 62250000000000000000000000
(.left false 921875000000000000000000000
(.stop 359 t04541 t04401)
(.right true 2900390625000000000000000
(.stop 319 t04542 t04531)
(.stop 255 t04542 t04532)))
(.left false 921875000000000000000000000
(.stop 359 t04541 t04402)
(.stop 359 t04542 t04402))))))))
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04543 t04399)
(.stop 319 t04543 t04400))
(.right true 859375000000000000000000
(.stop 319 t04544 t04399)
(.right false 20750000000000000000000000
(.stop 359 t04544 t04525)
(.right true 2900390625000000000000000
(.stop 319 t04544 t04529)
(.stop 255 t04544 t04530)))))
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04545 t04399)
(.stop 319 t04545 t04400))
(.right true 859375000000000000000000
(.stop 319 t04546 t04399)
(.right false 20750000000000000000000000
(.stop 319 t04546 t04525)
(.stop 359 t04546 t04526)))))
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04543 t04395)
(.right false 62250000000000000000000000
(.stop 319 t04543 t04401)
(.stop 319 t04543 t04402)))
(.right true 859375000000000000000000
(.stop 319 t04544 t04395)
(.right false 62250000000000000000000000
(.right true 2900390625000000000000000
(.stop 319 t04544 t04531)
(.stop 255 t04544 t04532))
(.stop 359 t04544 t04402))))
(.left true 783226490020751953125000000
(.right true 859375000000000000000000
(.stop 255 t04545 t04395)
(.right false 62250000000000000000000000
(.stop 255 t04545 t04401)
(.stop 255 t04545 t04402)))
(.right true 859375000000000000000000
(.stop 319 t04546 t04395)
(.right false 62250000000000000000000000
(.stop 359 t04546 t04401)
(.stop 319 t04546 t04402))))))
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t04547 t04399)
(.stop 319 t04548 t04399))
(.right false 20750000000000000000000000
(.right true 2900390625000000000000000
(.stop 359 t04549 t04550)
(.stop 319 t04549 t04551))
(.right true 2900390625000000000000000
(.stop 359 t04549 t04529)
(.stop 319 t04549 t04530))))
(.right true 859375000000000000000000
(.left false 953125000000000000000000000
(.stop 359 t04552 t04399)
(.stop 359 t04553 t04399))
(.right false 20750000000000000000000000
(.left false 953125000000000000000000000
(.right true 2900390625000000000000000
(.stop 319 t04552 t04550)
(.stop 255 t04552 t04551))
(.right true 2900390625000000000000000
(.stop 319 t04553 t04550)
(.stop 255 t04553 t04551)))
(.left false 953125000000000000000000000
(.right true 2900390625000000000000000
(.stop 319 t04552 t04529)
(.stop 255 t04552 t04530))
(.right true 2900390625000000000000000
(.stop 319 t04553 t04529)
(.stop 255 t04553 t04530))))))
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04554 t04399)
(.stop 319 t04555 t04399))
(.right false 20750000000000000000000000
(.right true 2900390625000000000000000
(.stop 319 t04556 t04550)
(.stop 255 t04556 t04551))
(.right true 2900390625000000000000000
(.stop 359 t04556 t04529)
(.stop 319 t04556 t04530))))
(.right true 859375000000000000000000
(.left false 984375000000000000000000000
(.stop 359 t04557 t04399)
(.stop 359 t04558 t04399))
(.right false 20750000000000000000000000
(.left false 984375000000000000000000000
(.stop 359 t04557 t04525)
(.stop 359 t04558 t04525))
(.right true 2900390625000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04557 t04529)
(.stop 319 t04558 t04529))
(.stop 319 t04559 t04530))))))
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t04547 t04395)
(.stop 319 t04548 t04395))
(.right false 62250000000000000000000000
(.left false 953125000000000000000000000
(.stop 359 t04547 t04401)
(.stop 359 t04548 t04401))
(.left false 953125000000000000000000000
(.stop 359 t04547 t04402)
(.stop 359 t04548 t04402))))
(.right true 859375000000000000000000
(.left false 953125000000000000000000000
(.stop 359 t04552 t04395)
(.stop 359 t04553 t04395))
(.right false 62250000000000000000000000
(.left false 953125000000000000000000000
(.right true 2900390625000000000000000
(.stop 319 t04552 t04531)
(.stop 255 t04552 t04532))
(.right true 2900390625000000000000000
(.stop 319 t04553 t04531)
(.stop 319 t04553 t04532)))
(.left false 953125000000000000000000000
(.stop 359 t04552 t04402)
(.stop 359 t04553 t04402)))))
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04554 t04395)
(.stop 319 t04555 t04395))
(.right false 62250000000000000000000000
(.right true 2900390625000000000000000
(.stop 359 t04556 t04531)
(.stop 319 t04556 t04532))
(.left false 984375000000000000000000000
(.stop 359 t04554 t04402)
(.stop 319 t04555 t04402))))
(.right true 859375000000000000000000
(.left false 984375000000000000000000000
(.stop 359 t04557 t04395)
(.stop 359 t04558 t04395))
(.right false 62250000000000000000000000
(.left false 984375000000000000000000000
(.right true 2900390625000000000000000
(.stop 319 t04557 t04531)
(.stop 255 t04557 t04532))
(.right true 2900390625000000000000000
(.stop 319 t04558 t04531)
(.stop 255 t04558 t04532)))
(.left false 984375000000000000000000000
(.stop 359 t04557 t04402)
(.stop 359 t04558 t04402)))))))))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04523 t04268)
(.stop 255 t04524 t04268))
(.stop 255 t04560 t04269))
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04527 t04268)
(.stop 255 t04528 t04268))
(.stop 255 t04561 t04269)))
(.right true 13427734375000000000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04523 t04265)
(.stop 255 t04524 t04265))
(.left true 783226490020751953125000000
(.stop 255 t04527 t04265)
(.stop 319 t04528 t04265)))
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04523 t04266)
(.stop 255 t04524 t04266))
(.right false 62250000000000000000000000
(.stop 255 t04561 t04562)
(.stop 319 t04561 t04563)))))
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04533 t04268)
(.stop 255 t04564 t04268))
(.stop 255 t04565 t04269))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04540 t04268)
(.stop 255 t04566 t04268))
(.stop 255 t04567 t04269)))
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 359 t04533 t04265)
(.stop 319 t04564 t04265))
(.left true 853326320648193359375000000
(.stop 255 t04533 t04266)
(.stop 255 t04564 t04266)))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.right false 62250000000000000000000000
(.stop 255 t04540 t04568)
(.stop 255 t04540 t04569))
(.right false 62250000000000000000000000
(.stop 255 t04566 t04568)
(.stop 255 t04566 t04569)))
(.left true 853326320648193359375000000
(.stop 255 t04540 t04266)
(.stop 255 t04566 t04266))))))
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04560 t04208)
(.left true 783226490020751953125000000
(.stop 159 t04523 t04209)
(.stop 159 t04524 t04209)))
(.right true 36845703125000000000000000
(.stop 191 t04561 t04208)
(.left true 783226490020751953125000000
(.stop 159 t04527 t04209)
(.stop 159 t04528 t04209))))
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04523 t04210)
(.stop 191 t04524 t04210))
(.right false 62250000000000000000000000
(.stop 191 t04561 t04570)
(.stop 255 t04561 t04571)))
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04523 t04211)
(.stop 191 t04524 t04211))
(.left true 783226490020751953125000000
(.stop 255 t04527 t04211)
(.stop 191 t04528 t04211)))))
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04565 t04208)
(.stop 159 t04565 t04209))
(.right true 36845703125000000000000000
(.stop 191 t04567 t04208)
(.stop 159 t04567 t04209)))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04565 t04210)
(.stop 191 t04565 t04211))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 191 t04540 t04210)
(.stop 159 t04566 t04210))
(.stop 255 t04567 t04211))))))
(.right true 23203125000000000000000000
(.right false 41500000000000000000000000
(.left true 817775726318359375000000000
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.stop 359 t04572 t04268)
(.stop 255 t04572 t04269))
(.right true 13427734375000000000000000
(.stop 319 t04573 t04268)
(.stop 255 t04573 t04269)))
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04549 t04268)
(.stop 255 t04574 t04268))
(.stop 319 t04575 t04269))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04556 t04268)
(.stop 255 t04559 t04268))
(.stop 255 t04576 t04269))))
(.left true 817775726318359375000000000
(.right true 13427734375000000000000000
(.left false 968750000000000000000000000
(.right false 62250000000000000000000000
(.stop 319 t04572 t04568)
(.stop 359 t04572 t04569))
(.right false 62250000000000000000000000
(.stop 319 t04573 t04568)
(.stop 319 t04573 t04569)))
(.left false 968750000000000000000000000
(.right false 62250000000000000000000000
(.stop 255 t04572 t04562)
(.stop 255 t04572 t04563))
(.right false 62250000000000000000000000
(.stop 255 t04573 t04562)
(.stop 255 t04573 t04563))))
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.right false 62250000000000000000000000
(.stop 255 t04549 t04568)
(.stop 255 t04549 t04569))
(.right false 62250000000000000000000000
(.stop 255 t04574 t04568)
(.stop 319 t04574 t04569)))
(.left true 853326320648193359375000000
(.stop 255 t04549 t04266)
(.stop 255 t04574 t04266)))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.right false 62250000000000000000000000
(.stop 255 t04556 t04568)
(.stop 255 t04556 t04569))
(.right false 62250000000000000000000000
(.stop 255 t04559 t04568)
(.stop 255 t04559 t04569)))
(.right false 62250000000000000000000000
(.stop 255 t04576 t04562)
(.stop 319 t04576 t04563))))))
(.right false 41500000000000000000000000
(.left true 817775726318359375000000000
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04572 t04208)
(.stop 255 t04572 t04209))
(.right true 36845703125000000000000000
(.stop 191 t04573 t04208)
(.stop 159 t04573 t04209)))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04575 t04208)
(.stop 159 t04575 t04209))
(.right true 36845703125000000000000000
(.stop 191 t04576 t04208)
(.stop 159 t04576 t04209))))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.right false 62250000000000000000000000
(.stop 191 t04572 t04570)
(.stop 191 t04572 t04571))
(.stop 319 t04573 t04210))
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04543 t04211)
(.stop 191 t04544 t04211))
(.stop 255 t04573 t04211)))
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.stop 319 t04575 t04210)
(.stop 255 t04576 t04210))
(.left false 968750000000000000000000000
(.stop 255 t04575 t04211)
(.stop 191 t04576 t04211)))))))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 319 t04516 t04417)
(.stop 255 t04516 t04418))
(.left false 906250000000000000000000000
(.right false 124500000000000000000000000
(.stop 359 t04517 t04417)
(.stop 319 t04517 t04418))
(.right false 124500000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04508 t04417)
(.stop 255 t04509 t04417))
(.stop 319 t04518 t04418))))
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 319 t04519 t04417)
(.stop 255 t04519 t04418))
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.stop 359 t04512 t04417)
(.stop 319 t04515 t04417))
(.left false 968750000000000000000000000
(.stop 319 t04512 t04418)
(.stop 319 t04515 t04418)))))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 255 t04516 t04270)
(.stop 255 t04516 t04271))
(.right true 13427734375000000000000000
(.left false 906250000000000000000000000
(.stop 255 t04517 t04270)
(.stop 255 t04518 t04270))
(.left false 906250000000000000000000000
(.stop 319 t04517 t04271)
(.stop 255 t04518 t04271))))
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 255 t04516 t04419)
(.stop 255 t04516 t04420))
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t04517 t04419)
(.stop 319 t04517 t04420))
(.right true 13427734375000000000000000
(.stop 255 t04518 t04419)
(.stop 255 t04518 t04420)))))
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 255 t04519 t04270)
(.stop 255 t04519 t04271))
(.right true 13427734375000000000000000
(.left false 968750000000000000000000000
(.stop 255 t04512 t04270)
(.stop 255 t04515 t04270))
(.left false 968750000000000000000000000
(.stop 255 t04512 t04271)
(.stop 255 t04515 t04271))))
(.left true 685443878173828125000000000
(.right true 13427734375000000000000000
(.stop 255 t04519 t04419)
(.stop 255 t04519 t04420))
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t04512 t04419)
(.stop 255 t04512 t04420))
(.right true 13427734375000000000000000
(.stop 255 t04515 t04419)
(.stop 255 t04515 t04420))))))
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.right true 36845703125000000000000000
(.left true 685443878173828125000000000
(.left false 906250000000000000000000000
(.stop 191 t04504 t04212)
(.stop 191 t04505 t04212))
(.left false 906250000000000000000000000
(.right false 103750000000000000000000000
(.stop 191 t04517 t04431)
(.stop 255 t04517 t04432))
(.right false 103750000000000000000000000
(.stop 191 t04518 t04431)
(.stop 255 t04518 t04432))))
(.left true 685443878173828125000000000
(.left false 906250000000000000000000000
(.right false 103750000000000000000000000
(.stop 191 t04504 t04421)
(.stop 191 t04504 t04422))
(.stop 255 t04505 t04213))
(.left false 906250000000000000000000000
(.right false 103750000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04506 t04421)
(.stop 191 t04507 t04421))
(.left true 717074871063232421875000000
(.stop 191 t04506 t04422)
(.stop 255 t04507 t04422)))
(.right false 103750000000000000000000000
(.stop 255 t04518 t04421)
(.stop 319 t04518 t04422)))))
(.right true 36845703125000000000000000
(.left true 685443878173828125000000000
(.stop 319 t04516 t04214)
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04506 t04214)
(.stop 255 t04507 t04214))
(.left true 717074871063232421875000000
(.stop 191 t04508 t04214)
(.stop 255 t04509 t04214))))
(.left true 685443878173828125000000000
(.left false 906250000000000000000000000
(.right false 145250000000000000000000000
(.stop 191 t04504 t04433)
(.stop 255 t04504 t04434))
(.stop 255 t04505 t04215))
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.right false 145250000000000000000000000
(.stop 191 t04506 t04433)
(.stop 255 t04506 t04434))
(.right false 145250000000000000000000000
(.stop 255 t04507 t04433)
(.stop 255 t04507 t04434)))
(.right false 145250000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04508 t04433)
(.stop 255 t04509 t04433))
(.left true 717074871063232421875000000
(.stop 191 t04508 t04434)
(.stop 255 t04509 t04434)))))))
(.right false 124500000000000000000000000
(.right true 36845703125000000000000000
(.left true 685443878173828125000000000
(.stop 255 t04519 t04212)
(.left false 968750000000000000000000000
(.stop 359 t04512 t04212)
(.stop 255 t04515 t04212)))
(.left true 685443878173828125000000000
(.left false 968750000000000000000000000
(.stop 191 t04510 t04213)
(.stop 159 t04511 t04213))
(.left false 968750000000000000000000000
(.right false 103750000000000000000000000
(.stop 191 t04512 t04421)
(.stop 255 t04512 t04422))
(.right false 103750000000000000000000000
(.stop 191 t04515 t04421)
(.stop 191 t04515 t04422)))))
(.right true 36845703125000000000000000
(.left true 685443878173828125000000000
(.stop 255 t04519 t04214)
(.left false 968750000000000000000000000
(.stop 255 t04512 t04214)
(.stop 255 t04515 t04214)))
(.left true 685443878173828125000000000
(.left false 968750000000000000000000000
(.stop 191 t04510 t04215)
(.stop 191 t04511 t04215))
(.left false 968750000000000000000000000
(.right false 145250000000000000000000000
(.stop 255 t04512 t04433)
(.stop 255 t04512 t04434))
(.right false 145250000000000000000000000
(.stop 191 t04515 t04433)
(.stop 255 t04515 t04434)))))))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 817775726318359375000000000
(.left false 906250000000000000000000000
(.right false 124500000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04523 t04417)
(.left false 890625000000000000000000000
(.stop 319 t04577 t04417)
(.stop 319 t04578 t04417)))
(.left true 783226490020751953125000000
(.stop 319 t04523 t04418)
(.stop 359 t04524 t04418)))
(.right false 124500000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04527 t04417)
(.left false 921875000000000000000000000
(.stop 359 t04579 t04417)
(.stop 359 t04580 t04417)))
(.left true 783226490020751953125000000
(.stop 319 t04527 t04418)
(.stop 359 t04528 t04418))))
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.right false 124500000000000000000000000
(.left false 890625000000000000000000000
(.stop 359 t04534 t04417)
(.right true 859375000000000000000000
(.stop 319 t04535 t04581)
(.stop 359 t04535 t04582)))
(.left false 890625000000000000000000000
(.stop 319 t04534 t04418)
(.stop 359 t04535 t04418)))
(.right false 124500000000000000000000000
(.left false 890625000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04536 t04581)
(.stop 319 t04536 t04582))
(.right true 859375000000000000000000
(.stop 319 t04537 t04581)
(.stop 359 t04537 t04582)))
(.left false 890625000000000000000000000
(.stop 319 t04536 t04418)
(.stop 359 t04537 t04418))))
(.right false 124500000000000000000000000
(.left true 853326320648193359375000000
(.left false 921875000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04538 t04581)
(.stop 359 t04538 t04582))
(.right true 859375000000000000000000
(.stop 319 t04539 t04581)
(.right true 2900390625000000000000000
(.stop 319 t04539 t04583)
(.stop 319 t04539 t04584))))
(.left false 921875000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04541 t04581)
(.left true 871481597423553466796875000
(.stop 319 t04585 t04582)
(.stop 319 t04586 t04582)))
(.right true 859375000000000000000000
(.stop 359 t04542 t04581)
(.left true 871481597423553466796875000
(.stop 359 t04587 t04582)
(.stop 359 t04588 t04582)))))
(.left true 853326320648193359375000000
(.left false 921875000000000000000000000
(.stop 359 t04538 t04418)
(.stop 359 t04539 t04418))
(.left false 921875000000000000000000000
(.left true 871481597423553466796875000
(.stop 319 t04585 t04418)
(.stop 319 t04586 t04418))
(.left true 871481597423553466796875000
(.stop 359 t04587 t04418)
(.stop 359 t04588 t04418)))))))
(.left true 817775726318359375000000000
(.left false 968750000000000000000000000
(.right false 124500000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04543 t04417)
(.right true 859375000000000000000000
(.stop 319 t04544 t04581)
(.left false 953125000000000000000000000
(.stop 319 t04589 t04582)
(.stop 319 t04590 t04582))))
(.left true 783226490020751953125000000
(.stop 319 t04543 t04418)
(.stop 359 t04544 t04418)))
(.right false 124500000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04545 t04417)
(.right true 859375000000000000000000
(.stop 319 t04546 t04581)
(.left false 984375000000000000000000000
(.stop 319 t04591 t04582)
(.stop 319 t04592 t04582))))
(.left true 783226490020751953125000000
(.stop 319 t04545 t04418)
(.stop 359 t04546 t04418))))
(.left false 968750000000000000000000000
(.right false 124500000000000000000000000
(.left true 853326320648193359375000000
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04547 t04581)
(.right true 2900390625000000000000000
(.stop 319 t04547 t04583)
(.stop 319 t04547 t04584)))
(.right true 859375000000000000000000
(.stop 319 t04548 t04581)
(.right true 2900390625000000000000000
(.stop 319 t04548 t04583)
(.stop 319 t04548 t04584))))
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 359 t04552 t04581)
(.left true 871481597423553466796875000
(.stop 359 t04593 t04582)
(.stop 359 t04594 t04582)))
(.right true 859375000000000000000000
(.stop 359 t04553 t04581)
(.right true 2900390625000000000000000
(.stop 359 t04553 t04583)
(.stop 319 t04553 t04584)))))
(.left true 853326320648193359375000000
(.left false 953125000000000000000000000
(.stop 359 t04547 t04418)
(.stop 359 t04548 t04418))
(.left false 953125000000000000000000000
(.left true 871481597423553466796875000
(.stop 359 t04593 t04418)
(.stop 359 t04594 t04418))
(.left true 871481597423553466796875000
(.stop 359 t04595 t04418)
(.stop 359 t04596 t04418)))))
(.right false 124500000000000000000000000
(.left true 853326320648193359375000000
(.right true 859375000000000000000000
(.stop 359 t04556 t04581)
(.left false 984375000000000000000000000
(.stop 359 t04554 t04582)
(.stop 359 t04555 t04582)))
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 359 t04557 t04581)
(.right true 2900390625000000000000000
(.stop 359 t04557 t04583)
(.stop 319 t04557 t04584)))
(.right true 859375000000000000000000
(.stop 359 t04558 t04581)
(.right true 2900390625000000000000000
(.stop 319 t04558 t04583)
(.stop 319 t04558 t04584)))))
(.left true 853326320648193359375000000
(.left false 984375000000000000000000000
(.stop 359 t04554 t04418)
(.stop 359 t04555 t04418))
(.left false 984375000000000000000000000
(.left true 871481597423553466796875000
(.stop 359 t04597 t04418)
(.stop 359 t04598 t04418))
(.left true 871481597423553466796875000
(.stop 319 t04599 t04418)
(.stop 359 t04600 t04418))))))))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04523 t04270)
(.stop 319 t04524 t04270))
(.left true 783226490020751953125000000
(.stop 255 t04523 t04271)
(.stop 319 t04524 t04271)))
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04527 t04270)
(.stop 319 t04528 t04270))
(.left true 783226490020751953125000000
(.stop 255 t04527 t04271)
(.stop 319 t04528 t04271))))
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 359 t04533 t04270)
(.stop 319 t04564 t04270))
(.left true 853326320648193359375000000
(.stop 255 t04533 t04271)
(.stop 255 t04564 t04271)))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.left false 921875000000000000000000000
(.stop 319 t04538 t04270)
(.stop 319 t04539 t04270))
(.left false 921875000000000000000000000
(.stop 255 t04541 t04270)
(.stop 319 t04542 t04270)))
(.left true 853326320648193359375000000
(.right false 103750000000000000000000000
(.stop 255 t04540 t04601)
(.stop 255 t04540 t04602))
(.stop 319 t04566 t04271)))))
(.left true 817775726318359375000000000
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04523 t04419)
(.stop 319 t04524 t04419))
(.left true 783226490020751953125000000
(.stop 255 t04523 t04420)
(.stop 255 t04524 t04420)))
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04527 t04419)
(.stop 319 t04528 t04419))
(.left true 783226490020751953125000000
(.stop 255 t04527 t04420)
(.stop 319 t04528 t04420))))
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 319 t04533 t04419)
(.stop 255 t04533 t04420))
(.right true 13427734375000000000000000
(.stop 319 t04564 t04419)
(.stop 255 t04564 t04420)))
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 359 t04540 t04419)
(.stop 319 t04540 t04420))
(.right true 13427734375000000000000000
(.stop 359 t04566 t04419)
(.stop 319 t04566 t04420))))))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.right true 13427734375000000000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04543 t04270)
(.stop 319 t04544 t04270))
(.left true 783226490020751953125000000
(.stop 255 t04545 t04270)
(.stop 319 t04546 t04270)))
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04543 t04271)
(.stop 319 t04544 t04271))
(.right false 103750000000000000000000000
(.stop 255 t04573 t04601)
(.stop 319 t04573 t04602))))
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.right false 103750000000000000000000000
(.stop 319 t04549 t04603)
(.stop 319 t04549 t04604))
(.left false 953125000000000000000000000
(.stop 319 t04552 t04270)
(.stop 319 t04553 t04270)))
(.left true 853326320648193359375000000
(.right false 103750000000000000000000000
(.stop 255 t04549 t04601)
(.stop 255 t04549 t04602))
(.stop 319 t04574 t04271)))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.right false 103750000000000000000000000
(.stop 319 t04556 t04603)
(.stop 319 t04556 t04604))
(.left false 984375000000000000000000000
(.stop 319 t04557 t04270)
(.stop 319 t04558 t04270)))
(.left true 853326320648193359375000000
(.stop 319 t04556 t04271)
(.stop 319 t04559 t04271)))))
(.left true 817775726318359375000000000
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04543 t04419)
(.stop 319 t04544 t04419))
(.left true 783226490020751953125000000
(.stop 255 t04543 t04420)
(.stop 319 t04544 t04420)))
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04545 t04419)
(.stop 319 t04546 t04419))
(.left true 783226490020751953125000000
(.stop 255 t04545 t04420)
(.stop 255 t04546 t04420))))
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 359 t04549 t04419)
(.stop 359 t04574 t04419))
(.left true 853326320648193359375000000
(.stop 319 t04549 t04420)
(.stop 319 t04574 t04420)))
(.right true 13427734375000000000000000
(.left true 853326320648193359375000000
(.stop 319 t04556 t04419)
(.stop 359 t04559 t04419))
(.left true 853326320648193359375000000
(.stop 319 t04556 t04420)
(.stop 319 t04559 t04420)))))))
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.right false 103750000000000000000000000
(.stop 255 t04560 t04431)
(.stop 255 t04560 t04432))
(.right false 103750000000000000000000000
(.stop 255 t04561 t04431)
(.stop 255 t04561 t04432)))
(.left false 906250000000000000000000000
(.right false 103750000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t04523 t04421)
(.stop 191 t04524 t04421))
(.left true 783226490020751953125000000
(.stop 191 t04523 t04422)
(.stop 191 t04524 t04422)))
(.right false 103750000000000000000000000
(.stop 255 t04561 t04421)
(.stop 255 t04561 t04422))))
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04533 t04212)
(.stop 191 t04564 t04212))
(.left true 853326320648193359375000000
(.stop 255 t04540 t04212)
(.stop 191 t04566 t04212)))
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.stop 191 t04533 t04213)
(.stop 159 t04564 t04213))
(.left true 853326320648193359375000000
(.stop 191 t04540 t04213)
(.stop 159 t04566 t04213)))))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04523 t04214)
(.stop 255 t04524 t04214))
(.left true 783226490020751953125000000
(.stop 255 t04527 t04214)
(.stop 255 t04528 t04214)))
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.right false 145250000000000000000000000
(.stop 255 t04523 t04433)
(.stop 255 t04523 t04434))
(.right true 45318603515625000000000000
(.stop 191 t04524 t04429)
(.stop 191 t04524 t04430)))
(.left true 783226490020751953125000000
(.right false 145250000000000000000000000
(.stop 255 t04527 t04433)
(.stop 255 t04527 t04434))
(.right false 145250000000000000000000000
(.stop 191 t04528 t04433)
(.stop 255 t04528 t04434)))))
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04533 t04214)
(.stop 191 t04564 t04214))
(.left true 853326320648193359375000000
(.stop 255 t04540 t04214)
(.stop 255 t04566 t04214)))
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04533 t04215)
(.stop 159 t04564 t04215))
(.left true 853326320648193359375000000
(.stop 255 t04540 t04215)
(.stop 191 t04566 t04215))))))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.right false 103750000000000000000000000
(.stop 255 t04572 t04431)
(.stop 255 t04572 t04432))
(.right false 103750000000000000000000000
(.stop 255 t04573 t04431)
(.stop 255 t04573 t04432)))
(.left false 968750000000000000000000000
(.right false 103750000000000000000000000
(.stop 191 t04572 t04421)
(.stop 255 t04572 t04422))
(.right false 103750000000000000000000000
(.stop 191 t04573 t04421)
(.stop 191 t04573 t04422))))
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.right false 103750000000000000000000000
(.stop 255 t04575 t04431)
(.stop 255 t04575 t04432))
(.right false 103750000000000000000000000
(.stop 191 t04576 t04431)
(.stop 255 t04576 t04432)))
(.left false 968750000000000000000000000
(.right false 103750000000000000000000000
(.stop 191 t04575 t04421)
(.stop 191 t04575 t04422))
(.right false 103750000000000000000000000
(.stop 159 t04576 t04421)
(.stop 191 t04576 t04422)))))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04543 t04214)
(.stop 255 t04544 t04214))
(.left true 783226490020751953125000000
(.stop 255 t04545 t04214)
(.stop 255 t04546 t04214)))
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04543 t04215)
(.stop 255 t04544 t04215))
(.left true 783226490020751953125000000
(.stop 255 t04545 t04215)
(.stop 255 t04546 t04215))))
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04549 t04214)
(.stop 255 t04574 t04214))
(.left true 853326320648193359375000000
(.stop 255 t04556 t04214)
(.stop 255 t04559 t04214)))
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04549 t04215)
(.stop 191 t04574 t04215))
(.stop 319 t04576 t04215))))))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 685443878173828125000000000
(.stop 319 t04516 t04060)
(.left false 906250000000000000000000000
(.stop 319 t04517 t04060)
(.stop 319 t04518 t04060)))
(.left true 685443878173828125000000000
(.stop 319 t04519 t04060)
(.left false 968750000000000000000000000
(.stop 319 t04512 t04060)
(.stop 319 t04515 t04060))))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t04504 t04437)
(.stop 255 t04505 t04437))
(.left false 906250000000000000000000000
(.stop 255 t04504 t04438)
(.stop 255 t04505 t04438)))
(.left false 906250000000000000000000000
(.right false 207500000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04506 t04437)
(.stop 319 t04507 t04437))
(.left true 717074871063232421875000000
(.stop 255 t04506 t04438)
(.stop 319 t04507 t04438)))
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.stop 319 t04518 t04449)
(.stop 319 t04518 t04450))
(.left true 717074871063232421875000000
(.stop 255 t04508 t04438)
(.stop 319 t04509 t04438)))))
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t04510 t04437)
(.stop 255 t04511 t04437))
(.stop 319 t04519 t04438))
(.right false 207500000000000000000000000
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t04512 t04449)
(.stop 255 t04512 t04450))
(.right true 13427734375000000000000000
(.stop 255 t04515 t04449)
(.stop 255 t04515 t04450)))
(.left false 968750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04513 t04438)
(.stop 319 t04514 t04438))
(.stop 359 t04515 t04438)))))
(.left false 937500000000000000000000000
(.right false 207500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 319 t04516 t04219)
(.left false 906250000000000000000000000
(.stop 319 t04504 t04220)
(.stop 255 t04505 t04220)))
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 191 t04506 t04219)
(.stop 255 t04507 t04219))
(.stop 359 t04518 t04219))
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 319 t04506 t04220)
(.right true 45318603515625000000000000
(.stop 255 t04507 t04439)
(.stop 255 t04507 t04440)))
(.left true 717074871063232421875000000
(.stop 255 t04508 t04220)
(.right true 45318603515625000000000000
(.stop 191 t04509 t04439)
(.stop 255 t04509 t04440))))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 359 t04516 t04225)
(.left false 906250000000000000000000000
(.stop 319 t04504 t04226)
(.stop 255 t04505 t04226)))
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04506 t04225)
(.stop 255 t04507 t04225))
(.stop 359 t04518 t04225))
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 319 t04506 t04226)
(.right true 45318603515625000000000000
(.stop 255 t04507 t04441)
(.stop 255 t04507 t04442)))
(.left true 717074871063232421875000000
(.stop 255 t04508 t04226)
(.stop 359 t04509 t04226))))))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.left true 685443878173828125000000000
(.stop 255 t04519 t04219)
(.left false 968750000000000000000000000
(.stop 319 t04512 t04219)
(.stop 255 t04515 t04219)))
(.left true 685443878173828125000000000
(.left false 968750000000000000000000000
(.stop 255 t04510 t04220)
(.stop 191 t04511 t04220))
(.left false 968750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04513 t04220)
(.stop 255 t04514 t04220))
(.stop 319 t04515 t04220))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 255 t04519 t04225)
(.left false 968750000000000000000000000
(.stop 255 t04510 t04226)
(.stop 191 t04511 t04226)))
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.stop 319 t04512 t04225)
(.stop 255 t04515 t04225))
(.left false 968750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04513 t04226)
(.stop 255 t04514 t04226))
(.stop 319 t04515 t04226))))))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04523 t04060)
(.left false 890625000000000000000000000
(.stop 319 t04577 t04060)
(.stop 319 t04578 t04060)))
(.left true 783226490020751953125000000
(.stop 319 t04527 t04060)
(.left false 921875000000000000000000000
(.stop 319 t04579 t04060)
(.stop 319 t04580 t04060))))
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.left false 890625000000000000000000000
(.stop 359 t04534 t04060)
(.stop 359 t04535 t04060))
(.left false 890625000000000000000000000
(.stop 359 t04536 t04060)
(.left true 871481597423553466796875000
(.stop 319 t04605 t04060)
(.stop 319 t04606 t04060))))
(.left true 853326320648193359375000000
(.left false 921875000000000000000000000
(.right false 207500000000000000000000000
(.stop 359 t04538 t04607)
(.stop 359 t04538 t04608))
(.right false 207500000000000000000000000
(.stop 359 t04539 t04607)
(.stop 359 t04539 t04608)))
(.left false 921875000000000000000000000
(.left true 871481597423553466796875000
(.stop 359 t04585 t04060)
(.stop 359 t04586 t04060))
(.right false 207500000000000000000000000
(.stop 359 t04542 t04607)
(.stop 359 t04542 t04608))))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 906250000000000000000000000
(.right false 207500000000000000000000000
(.left true 783226490020751953125000000
(.right true 13427734375000000000000000
(.stop 255 t04523 t04449)
(.stop 255 t04523 t04450))
(.right true 13427734375000000000000000
(.stop 319 t04524 t04449)
(.stop 319 t04524 t04450)))
(.left true 783226490020751953125000000
(.stop 359 t04523 t04438)
(.right true 13427734375000000000000000
(.stop 319 t04524 t04451)
(.stop 319 t04524 t04452))))
(.right false 207500000000000000000000000
(.left true 783226490020751953125000000
(.right true 13427734375000000000000000
(.stop 255 t04527 t04449)
(.stop 255 t04527 t04450))
(.right true 13427734375000000000000000
(.stop 319 t04528 t04449)
(.stop 319 t04528 t04450)))
(.left true 783226490020751953125000000
(.stop 359 t04527 t04438)
(.right true 13427734375000000000000000
(.stop 319 t04528 t04451)
(.stop 319 t04528 t04452)))))
(.left false 906250000000000000000000000
(.right false 207500000000000000000000000
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 319 t04533 t04449)
(.stop 319 t04533 t04450))
(.right true 13427734375000000000000000
(.stop 319 t04564 t04449)
(.stop 255 t04564 t04450)))
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 319 t04533 t04451)
(.stop 319 t04533 t04452))
(.right true 13427734375000000000000000
(.stop 319 t04564 t04451)
(.stop 255 t04564 t04452))))
(.right false 207500000000000000000000000
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 359 t04540 t04449)
(.stop 319 t04540 t04450))
(.right true 13427734375000000000000000
(.stop 359 t04566 t04449)
(.stop 319 t04566 t04450)))
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 359 t04540 t04451)
(.stop 319 t04540 t04452))
(.right true 13427734375000000000000000
(.stop 359 t04566 t04451)
(.stop 319 t04566 t04452))))))
(.left true 817775726318359375000000000
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04523 t04219)
(.stop 255 t04524 t04219))
(.left true 783226490020751953125000000
(.stop 255 t04527 t04219)
(.stop 319 t04528 t04219)))
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 255 t04523 t04439)
(.stop 255 t04523 t04440))
(.right true 45318603515625000000000000
(.stop 255 t04524 t04439)
(.stop 255 t04524 t04440)))
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 255 t04527 t04439)
(.stop 255 t04527 t04440))
(.stop 319 t04528 t04220))))
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04523 t04225)
(.stop 319 t04524 t04225))
(.left true 783226490020751953125000000
(.stop 319 t04527 t04225)
(.stop 319 t04528 t04225)))
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 255 t04523 t04441)
(.stop 255 t04523 t04442))
(.right true 45318603515625000000000000
(.stop 255 t04524 t04441)
(.stop 255 t04524 t04442)))
(.left true 783226490020751953125000000
(.stop 359 t04527 t04226)
(.stop 319 t04528 t04226)))))
(.right false 207500000000000000000000000
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04533 t04219)
(.stop 255 t04564 t04219))
(.left true 853326320648193359375000000
(.stop 255 t04533 t04220)
(.stop 191 t04564 t04220)))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04540 t04219)
(.stop 255 t04566 t04219))
(.left true 853326320648193359375000000
(.stop 255 t04540 t04220)
(.stop 191 t04566 t04220))))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04533 t04225)
(.stop 255 t04564 t04225))
(.left true 853326320648193359375000000
(.stop 255 t04533 t04226)
(.stop 191 t04564 t04226)))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04540 t04225)
(.stop 255 t04566 t04225))
(.left true 853326320648193359375000000
(.stop 255 t04540 t04226)
(.stop 191 t04566 t04226))))))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04543 t04060)
(.left false 953125000000000000000000000
(.stop 319 t04589 t04060)
(.stop 319 t04590 t04060)))
(.left true 783226490020751953125000000
(.stop 319 t04545 t04060)
(.left false 984375000000000000000000000
(.stop 319 t04591 t04060)
(.stop 319 t04592 t04060))))
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.left false 953125000000000000000000000
(.right false 207500000000000000000000000
(.stop 359 t04547 t04607)
(.stop 359 t04547 t04608))
(.right false 207500000000000000000000000
(.stop 359 t04548 t04607)
(.stop 359 t04548 t04608)))
(.left false 953125000000000000000000000
(.right false 207500000000000000000000000
(.left true 871481597423553466796875000
(.stop 319 t04593 t04607)
(.stop 319 t04594 t04607))
(.stop 359 t04552 t04608))
(.right false 207500000000000000000000000
(.stop 359 t04553 t04607)
(.stop 359 t04553 t04608))))
(.left true 853326320648193359375000000
(.left false 984375000000000000000000000
(.right false 207500000000000000000000000
(.stop 359 t04554 t04607)
(.stop 319 t04554 t04608))
(.stop 359 t04555 t04060))
(.left false 984375000000000000000000000
(.right false 207500000000000000000000000
(.stop 359 t04557 t04607)
(.stop 359 t04557 t04608))
(.right false 207500000000000000000000000
(.stop 359 t04558 t04607)
(.stop 359 t04558 t04608))))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 968750000000000000000000000
(.right false 207500000000000000000000000
(.left true 783226490020751953125000000
(.right true 13427734375000000000000000
(.stop 255 t04543 t04449)
(.stop 255 t04543 t04450))
(.right true 13427734375000000000000000
(.stop 319 t04544 t04449)
(.stop 319 t04544 t04450)))
(.left true 783226490020751953125000000
(.stop 319 t04543 t04438)
(.right true 13427734375000000000000000
(.stop 319 t04544 t04451)
(.stop 319 t04544 t04452))))
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04545 t04449)
(.stop 319 t04546 t04449))
(.left true 783226490020751953125000000
(.stop 255 t04545 t04450)
(.stop 255 t04546 t04450)))
(.left true 783226490020751953125000000
(.stop 319 t04545 t04438)
(.right true 13427734375000000000000000
(.stop 319 t04546 t04451)
(.stop 319 t04546 t04452)))))
(.left false 968750000000000000000000000
(.right false 207500000000000000000000000
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 359 t04549 t04449)
(.stop 319 t04549 t04450))
(.right true 13427734375000000000000000
(.stop 359 t04574 t04449)
(.stop 319 t04574 t04450)))
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 359 t04549 t04451)
(.stop 319 t04549 t04452))
(.right true 13427734375000000000000000
(.stop 359 t04574 t04451)
(.stop 319 t04574 t04452))))
(.right false 207500000000000000000000000
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 319 t04556 t04449)
(.stop 319 t04556 t04450))
(.right true 13427734375000000000000000
(.stop 359 t04559 t04449)
(.stop 319 t04559 t04450)))
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 359 t04556 t04451)
(.stop 319 t04556 t04452))
(.right true 13427734375000000000000000
(.stop 359 t04559 t04451)
(.stop 319 t04559 t04452))))))
(.right false 207500000000000000000000000
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04543 t04219)
(.stop 255 t04544 t04219))
(.left true 783226490020751953125000000
(.stop 255 t04545 t04219)
(.stop 255 t04546 t04219)))
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04543 t04220)
(.stop 255 t04544 t04220))
(.left true 783226490020751953125000000
(.stop 255 t04545 t04220)
(.stop 255 t04546 t04220))))
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04549 t04219)
(.stop 255 t04574 t04219))
(.left true 853326320648193359375000000
(.stop 255 t04556 t04219)
(.stop 255 t04559 t04219)))
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04549 t04220)
(.stop 191 t04574 t04220))
(.stop 319 t04576 t04220))))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t04543 t04225)
(.stop 319 t04544 t04225))
(.left true 783226490020751953125000000
(.stop 255 t04545 t04225)
(.stop 255 t04546 t04225)))
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04543 t04226)
(.stop 255 t04544 t04226))
(.stop 359 t04573 t04226)))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 319 t04549 t04225)
(.stop 255 t04574 t04225))
(.left true 853326320648193359375000000
(.stop 255 t04549 t04226)
(.stop 191 t04574 t04226)))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04556 t04225)
(.stop 255 t04559 t04225))
(.stop 319 t04576 t04226)))))))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 685443878173828125000000000
(.stop 255 t04516 t04069)
(.left false 906250000000000000000000000
(.stop 319 t04517 t04069)
(.stop 319 t04518 t04069)))
(.left true 685443878173828125000000000
(.stop 255 t04519 t04069)
(.left false 968750000000000000000000000
(.stop 319 t04512 t04069)
(.stop 319 t04515 t04069))))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 906250000000000000000000000
(.stop 255 t04504 t04104)
(.stop 255 t04505 t04104))
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04506 t04104)
(.stop 319 t04507 t04104))
(.left true 717074871063232421875000000
(.stop 255 t04508 t04104)
(.stop 319 t04509 t04104))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.stop 319 t04504 t04229)
(.stop 255 t04505 t04229))
(.left false 906250000000000000000000000
(.right false 290500000000000000000000000
(.stop 319 t04504 t04278)
(.stop 319 t04504 t04279))
(.right false 290500000000000000000000000
(.stop 255 t04505 t04278)
(.stop 255 t04505 t04279))))
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 717074871063232421875000000
(.stop 319 t04506 t04229)
(.right false 290500000000000000000000000
(.stop 255 t04507 t04461)
(.stop 255 t04507 t04462)))
(.left true 717074871063232421875000000
(.stop 255 t04508 t04229)
(.stop 359 t04509 t04229)))
(.left false 906250000000000000000000000
(.right false 290500000000000000000000000
(.left true 717074871063232421875000000
(.stop 319 t04506 t04278)
(.right true 45318603515625000000000000
(.stop 255 t04507 t04455)
(.stop 319 t04507 t04456)))
(.left true 717074871063232421875000000
(.stop 319 t04506 t04279)
(.right true 45318603515625000000000000
(.stop 255 t04507 t04459)
(.stop 319 t04507 t04460))))
(.right false 290500000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04508 t04278)
(.stop 359 t04509 t04278))
(.left true 717074871063232421875000000
(.stop 255 t04508 t04279)
(.stop 319 t04509 t04279)))))))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 968750000000000000000000000
(.stop 255 t04510 t04104)
(.stop 255 t04511 t04104))
(.left false 968750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04513 t04104)
(.stop 319 t04514 t04104))
(.left true 717074871063232421875000000
(.stop 255 t04609 t04104)
(.stop 319 t04610 t04104))))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.stop 255 t04510 t04229)
(.stop 255 t04511 t04229))
(.right false 290500000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t04510 t04278)
(.stop 255 t04511 t04278))
(.left false 968750000000000000000000000
(.stop 255 t04510 t04279)
(.stop 255 t04511 t04279))))
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.right false 290500000000000000000000000
(.stop 319 t04512 t04461)
(.stop 319 t04512 t04462))
(.right false 290500000000000000000000000
(.stop 255 t04515 t04461)
(.stop 319 t04515 t04462)))
(.left false 968750000000000000000000000
(.right false 290500000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t04513 t04278)
(.stop 255 t04514 t04278))
(.left true 717074871063232421875000000
(.stop 255 t04513 t04279)
(.stop 255 t04514 t04279)))
(.right false 290500000000000000000000000
(.stop 319 t04515 t04278)
(.stop 319 t04515 t04279))))))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04523 t04069)
(.stop 359 t04524 t04069))
(.left true 783226490020751953125000000
(.stop 319 t04527 t04069)
(.stop 359 t04528 t04069)))
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.left false 890625000000000000000000000
(.stop 319 t04534 t04069)
(.stop 319 t04535 t04069))
(.left false 890625000000000000000000000
(.stop 319 t04536 t04069)
(.stop 359 t04537 t04069)))
(.left true 853326320648193359375000000
(.left false 921875000000000000000000000
(.stop 359 t04538 t04069)
(.stop 359 t04539 t04069))
(.left false 921875000000000000000000000
(.stop 359 t04541 t04069)
(.stop 359 t04542 t04069)))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.right true 13427734375000000000000000
(.stop 319 t04523 t04467)
(.stop 319 t04523 t04468))
(.right true 13427734375000000000000000
(.stop 319 t04524 t04467)
(.right false 290500000000000000000000000
(.stop 319 t04524 t04611)
(.stop 319 t04524 t04612))))
(.left true 783226490020751953125000000
(.right true 13427734375000000000000000
(.stop 319 t04527 t04467)
(.stop 319 t04527 t04468))
(.right true 13427734375000000000000000
(.stop 359 t04528 t04467)
(.right false 290500000000000000000000000
(.stop 319 t04528 t04611)
(.stop 319 t04528 t04612)))))
(.left false 906250000000000000000000000
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.stop 359 t04533 t04467)
(.left false 890625000000000000000000000
(.stop 319 t04534 t04468)
(.stop 319 t04535 t04468)))
(.left false 890625000000000000000000000
(.stop 359 t04536 t04104)
(.right true 13427734375000000000000000
(.stop 319 t04537 t04467)
(.stop 255 t04537 t04468))))
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04538 t04467)
(.stop 319 t04539 t04467))
(.left false 921875000000000000000000000
(.stop 319 t04538 t04468)
(.stop 319 t04539 t04468)))
(.right true 13427734375000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04541 t04467)
(.stop 319 t04542 t04467))
(.left false 921875000000000000000000000
(.stop 319 t04541 t04468)
(.stop 319 t04542 t04468))))))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 906250000000000000000000000
(.left true 783226490020751953125000000
(.right false 290500000000000000000000000
(.stop 319 t04523 t04461)
(.stop 319 t04523 t04462))
(.right false 290500000000000000000000000
(.stop 319 t04524 t04461)
(.stop 319 t04524 t04462)))
(.left true 783226490020751953125000000
(.right false 290500000000000000000000000
(.stop 319 t04527 t04461)
(.stop 319 t04527 t04462))
(.right false 290500000000000000000000000
(.stop 319 t04528 t04461)
(.stop 319 t04528 t04462))))
(.left false 906250000000000000000000000
(.right false 290500000000000000000000000
(.left true 783226490020751953125000000
(.right true 45318603515625000000000000
(.stop 255 t04523 t04455)
(.stop 319 t04523 t04456))
(.left false 890625000000000000000000000
(.stop 319 t04577 t04278)
(.stop 255 t04578 t04278)))
(.left true 783226490020751953125000000
(.left false 890625000000000000000000000
(.stop 319 t04613 t04279)
(.stop 319 t04614 t04279))
(.left false 890625000000000000000000000
(.stop 319 t04577 t04279)
(.stop 319 t04578 t04279))))
(.right false 290500000000000000000000000
(.left true 783226490020751953125000000
(.stop 359 t04527 t04278)
(.stop 319 t04528 t04278))
(.left true 783226490020751953125000000
(.stop 359 t04527 t04279)
(.stop 319 t04528 t04279)))))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.right false 290500000000000000000000000
(.stop 319 t04533 t04461)
(.stop 319 t04533 t04462))
(.stop 359 t04564 t04229))
(.right false 290500000000000000000000000
(.left true 853326320648193359375000000
(.stop 319 t04533 t04278)
(.stop 191 t04564 t04278))
(.left true 853326320648193359375000000
(.stop 319 t04533 t04279)
(.stop 255 t04564 t04279))))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.right false 290500000000000000000000000
(.stop 319 t04540 t04461)
(.stop 319 t04540 t04462))
(.right false 290500000000000000000000000
(.stop 255 t04566 t04461)
(.stop 255 t04566 t04462)))
(.right false 290500000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04540 t04278)
(.stop 255 t04566 t04278))
(.left true 853326320648193359375000000
(.stop 319 t04540 t04279)
(.stop 255 t04566 t04279))))))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04543 t04069)
(.stop 359 t04544 t04069))
(.left true 783226490020751953125000000
(.stop 319 t04545 t04069)
(.stop 319 t04546 t04069)))
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.left false 953125000000000000000000000
(.stop 359 t04547 t04069)
(.stop 359 t04548 t04069))
(.left false 953125000000000000000000000
(.left true 871481597423553466796875000
(.stop 319 t04593 t04069)
(.stop 319 t04594 t04069))
(.left true 871481597423553466796875000
(.stop 319 t04595 t04069)
(.stop 359 t04596 t04069))))
(.left true 853326320648193359375000000
(.left false 984375000000000000000000000
(.stop 359 t04554 t04069)
(.stop 319 t04555 t04069))
(.left false 984375000000000000000000000
(.stop 359 t04557 t04069)
(.stop 359 t04558 t04069)))))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.right true 13427734375000000000000000
(.stop 319 t04543 t04467)
(.stop 319 t04543 t04468))
(.right true 13427734375000000000000000
(.stop 319 t04544 t04467)
(.stop 359 t04544 t04468)))
(.left true 783226490020751953125000000
(.stop 359 t04545 t04104)
(.right true 13427734375000000000000000
(.stop 319 t04546 t04467)
(.stop 319 t04546 t04468))))
(.left false 968750000000000000000000000
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.left false 953125000000000000000000000
(.stop 319 t04547 t04467)
(.stop 319 t04548 t04467))
(.left false 953125000000000000000000000
(.stop 319 t04547 t04468)
(.stop 319 t04548 t04468)))
(.right true 13427734375000000000000000
(.left false 953125000000000000000000000
(.stop 319 t04552 t04467)
(.stop 319 t04553 t04467))
(.left false 953125000000000000000000000
(.stop 319 t04552 t04468)
(.stop 319 t04553 t04468))))
(.left true 853326320648193359375000000
(.right true 13427734375000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04554 t04467)
(.stop 319 t04555 t04467))
(.right false 290500000000000000000000000
(.stop 319 t04556 t04611)
(.stop 319 t04556 t04612)))
(.right true 13427734375000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04557 t04467)
(.stop 319 t04558 t04467))
(.left false 984375000000000000000000000
(.stop 319 t04557 t04468)
(.stop 319 t04558 t04468))))))
(.left true 817775726318359375000000000
(.right true 36845703125000000000000000
(.left false 968750000000000000000000000
(.left true 783226490020751953125000000
(.right false 290500000000000000000000000
(.stop 255 t04543 t04461)
(.stop 319 t04543 t04462))
(.right false 290500000000000000000000000
(.stop 319 t04544 t04461)
(.stop 319 t04544 t04462)))
(.left true 783226490020751953125000000
(.stop 319 t04545 t04229)
(.stop 359 t04546 t04229)))
(.left false 968750000000000000000000000
(.right false 290500000000000000000000000
(.left true 783226490020751953125000000
(.stop 319 t04543 t04278)
(.stop 255 t04544 t04278))
(.left true 783226490020751953125000000
(.stop 319 t04543 t04279)
(.stop 319 t04544 t04279)))
(.right false 290500000000000000000000000
(.stop 359 t04573 t04278)
(.stop 359 t04573 t04279))))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.right false 290500000000000000000000000
(.stop 319 t04549 t04461)
(.stop 319 t04549 t04462))
(.right false 290500000000000000000000000
(.stop 255 t04574 t04461)
(.stop 255 t04574 t04462)))
(.right false 290500000000000000000000000
(.left true 853326320648193359375000000
(.stop 255 t04549 t04278)
(.stop 255 t04574 t04278))
(.left true 853326320648193359375000000
(.stop 255 t04549 t04279)
(.stop 255 t04574 t04279))))
(.right true 36845703125000000000000000
(.left true 853326320648193359375000000
(.right false 290500000000000000000000000
(.stop 255 t04556 t04461)
(.stop 319 t04556 t04462))
(.stop 359 t04559 t04229))
(.right false 290500000000000000000000000
(.stop 319 t04576 t04278)
(.stop 319 t04576 t04279)))))))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.left false 890625000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04615 t04399)
(.stop 319 t04615 t04400))
(.right true 859375000000000000000000
(.stop 319 t04616 t04399)
(.stop 359 t04616 t04400)))
(.left false 890625000000000000000000000
(.stop 319 t04617 t04256)
(.right true 859375000000000000000000
(.stop 255 t04618 t04399)
(.stop 255 t04618 t04400))))
(.left true 927488803863525390625000000
(.right true 859375000000000000000000
(.stop 359 t04619 t04395)
(.left false 890625000000000000000000000
(.right false 62250000000000000000000000
(.stop 255 t04615 t04401)
(.stop 255 t04615 t04402))
(.right false 62250000000000000000000000
(.stop 319 t04616 t04401)
(.stop 319 t04616 t04402))))
(.left false 890625000000000000000000000
(.stop 319 t04617 t04258)
(.right true 859375000000000000000000
(.stop 255 t04618 t04395)
(.stop 255 t04618 t04396)))))
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.right true 859375000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04620 t04399)
(.stop 319 t04621 t04399))
(.left false 921875000000000000000000000
(.right false 20750000000000000000000000
(.stop 319 t04620 t04525)
(.stop 319 t04620 t04526))
(.right false 20750000000000000000000000
(.stop 319 t04621 t04525)
(.stop 359 t04621 t04526))))
(.left false 921875000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t04622 t04399)
(.stop 319 t04622 t04400))
(.right true 859375000000000000000000
(.stop 319 t04623 t04399)
(.stop 319 t04623 t04400))))
(.left true 927488803863525390625000000
(.right true 859375000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04620 t04395)
(.stop 319 t04621 t04395))
(.left false 921875000000000000000000000
(.right false 62250000000000000000000000
(.stop 319 t04620 t04401)
(.stop 319 t04620 t04402))
(.right false 62250000000000000000000000
(.stop 359 t04621 t04401)
(.stop 319 t04621 t04402))))
(.left false 921875000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t04622 t04395)
(.stop 319 t04622 t04396))
(.right true 859375000000000000000000
(.stop 319 t04623 t04395)
(.right false 62250000000000000000000000
(.stop 319 t04623 t04401)
(.stop 319 t04623 t04402)))))))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.right false 41500000000000000000000000
(.stop 255 t04624 t04256)
(.stop 255 t04624 t04258))
(.stop 191 t04625 t04044))
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.left false 921875000000000000000000000
(.stop 255 t04626 t04256)
(.stop 255 t04627 t04256))
(.stop 191 t04628 t04256))
(.left true 1005828380584716796875000000
(.left false 921875000000000000000000000
(.stop 255 t04626 t04258)
(.stop 255 t04627 t04258))
(.stop 191 t04628 t04258)))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 41500000000000000000000000
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 255 t04619 t04268)
(.stop 159 t04619 t04269))
(.stop 255 t04629 t04206))
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04630 t04268)
(.stop 255 t04631 t04268))
(.stop 255 t04632 t04269)))
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04619 t04265)
(.stop 255 t04629 t04265))
(.left true 927488803863525390625000000
(.stop 191 t04619 t04266)
(.stop 159 t04629 t04266)))
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.right false 62250000000000000000000000
(.stop 255 t04630 t04568)
(.stop 255 t04630 t04569))
(.stop 255 t04631 t04265))
(.left true 927488803863525390625000000
(.stop 255 t04630 t04266)
(.stop 159 t04631 t04266)))))
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.stop 255 t04633 t04206)
(.left true 1005828380584716796875000000
(.stop 191 t04624 t04207)
(.stop 127 t04625 t04207)))
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t04634 t04206)
(.stop 159 t04628 t04206))
(.right true 13427734375000000000000000
(.stop 255 t04635 t04265)
(.stop 159 t04635 t04266)))))
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.right false 41500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04636 t04208)
(.stop 127 t04636 t04209))
(.right true 36845703125000000000000000
(.stop 159 t04636 t04210)
(.stop 127 t04636 t04211)))
(.right false 41500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04632 t04208)
(.stop 127 t04632 t04209))
(.right true 36845703125000000000000000
(.stop 191 t04632 t04210)
(.stop 127 t04632 t04211))))
(.left false 906250000000000000000000000
(.stop 159 t04633 t04048)
(.stop 191 t04635 t04048)))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.right true 859375000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t04637 t04399)
(.stop 319 t04638 t04399))
(.left false 953125000000000000000000000
(.right false 20750000000000000000000000
(.stop 319 t04637 t04525)
(.stop 359 t04637 t04526))
(.right false 20750000000000000000000000
(.stop 319 t04638 t04525)
(.stop 359 t04638 t04526))))
(.right true 859375000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t04639 t04399)
(.stop 319 t04640 t04399))
(.left false 953125000000000000000000000
(.right false 20750000000000000000000000
(.stop 319 t04639 t04525)
(.stop 319 t04639 t04526))
(.right false 20750000000000000000000000
(.stop 319 t04640 t04525)
(.stop 319 t04640 t04526)))))
(.left true 927488803863525390625000000
(.right true 859375000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t04637 t04395)
(.stop 319 t04638 t04395))
(.right false 62250000000000000000000000
(.left false 953125000000000000000000000
(.stop 359 t04637 t04401)
(.stop 359 t04638 t04401))
(.left false 953125000000000000000000000
(.stop 359 t04637 t04402)
(.stop 359 t04638 t04402))))
(.right true 859375000000000000000000
(.left false 953125000000000000000000000
(.stop 319 t04639 t04395)
(.stop 319 t04640 t04395))
(.left false 953125000000000000000000000
(.right false 62250000000000000000000000
(.stop 319 t04639 t04401)
(.stop 319 t04639 t04402))
(.right false 62250000000000000000000000
(.stop 319 t04640 t04401)
(.stop 319 t04640 t04402))))))
(.right false 41500000000000000000000000
(.left true 927488803863525390625000000
(.right true 859375000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04641 t04399)
(.stop 319 t04642 t04399))
(.right false 20750000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04641 t04525)
(.stop 319 t04642 t04525))
(.left false 984375000000000000000000000
(.stop 359 t04641 t04526)
(.stop 359 t04642 t04526))))
(.right true 859375000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04643 t04399)
(.stop 319 t04644 t04399))
(.left false 984375000000000000000000000
(.right false 20750000000000000000000000
(.stop 319 t04643 t04525)
(.stop 319 t04643 t04526))
(.right false 20750000000000000000000000
(.stop 319 t04644 t04525)
(.stop 319 t04644 t04526)))))
(.left true 927488803863525390625000000
(.right true 859375000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04641 t04395)
(.stop 319 t04642 t04395))
(.right false 62250000000000000000000000
(.left false 984375000000000000000000000
(.stop 359 t04641 t04401)
(.stop 359 t04642 t04401))
(.left false 984375000000000000000000000
(.stop 359 t04641 t04402)
(.stop 359 t04642 t04402))))
(.right true 859375000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04643 t04395)
(.stop 319 t04644 t04395))
(.right false 62250000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04643 t04401)
(.stop 319 t04644 t04401))
(.left false 984375000000000000000000000
(.stop 319 t04643 t04402)
(.stop 319 t04644 t04402)))))))
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.left false 953125000000000000000000000
(.stop 255 t04645 t04256)
(.stop 319 t04646 t04256))
(.stop 255 t04647 t04256))
(.left true 1005828380584716796875000000
(.left false 953125000000000000000000000
(.stop 255 t04645 t04258)
(.stop 319 t04646 t04258))
(.stop 255 t04647 t04258)))
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 255 t04648 t04399)
(.stop 255 t04648 t04400))
(.right true 859375000000000000000000
(.stop 255 t04649 t04399)
(.stop 255 t04649 t04400)))
(.stop 255 t04650 t04256))
(.left true 1005828380584716796875000000
(.right true 859375000000000000000000
(.stop 319 t04651 t04395)
(.left false 984375000000000000000000000
(.stop 255 t04648 t04396)
(.stop 255 t04649 t04396)))
(.stop 255 t04650 t04258)))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04652 t04268)
(.stop 255 t04653 t04268))
(.stop 255 t04654 t04269))
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04655 t04268)
(.stop 255 t04656 t04268))
(.stop 255 t04657 t04269)))
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.right false 62250000000000000000000000
(.stop 255 t04652 t04568)
(.stop 255 t04652 t04569))
(.stop 255 t04653 t04265))
(.left true 927488803863525390625000000
(.stop 255 t04652 t04266)
(.stop 191 t04653 t04266)))
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.right false 62250000000000000000000000
(.stop 255 t04655 t04568)
(.stop 255 t04655 t04569))
(.stop 255 t04656 t04265))
(.left true 927488803863525390625000000
(.stop 255 t04655 t04266)
(.stop 191 t04656 t04266)))))
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t04658 t04206)
(.stop 159 t04647 t04206))
(.right true 13427734375000000000000000
(.stop 255 t04659 t04265)
(.stop 159 t04659 t04266)))
(.right false 41500000000000000000000000
(.right true 13427734375000000000000000
(.stop 255 t04660 t04268)
(.stop 159 t04660 t04269))
(.right true 13427734375000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t04651 t04265)
(.stop 159 t04650 t04265))
(.stop 191 t04660 t04266)))))
(.left true 966129302978515625000000000
(.right false 41500000000000000000000000
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t04654 t04208)
(.stop 127 t04654 t04209))
(.right true 36845703125000000000000000
(.stop 159 t04657 t04208)
(.stop 127 t04657 t04209)))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04654 t04210)
(.stop 159 t04654 t04211))
(.right true 36845703125000000000000000
(.stop 191 t04657 t04210)
(.stop 159 t04657 t04211))))
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.stop 127 t04659 t04201)
(.stop 159 t04659 t04202))
(.right false 41500000000000000000000000
(.stop 159 t04660 t04201)
(.stop 159 t04660 t04202)))))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.right false 124500000000000000000000000
(.left false 890625000000000000000000000
(.stop 319 t04615 t04417)
(.stop 359 t04616 t04417))
(.left false 890625000000000000000000000
(.stop 319 t04615 t04418)
(.stop 319 t04616 t04418)))
(.right false 124500000000000000000000000
(.left false 890625000000000000000000000
(.stop 255 t04617 t04417)
(.stop 319 t04618 t04417))
(.stop 359 t04629 t04418)))
(.left true 927488803863525390625000000
(.right false 124500000000000000000000000
(.left false 921875000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04620 t04581)
(.stop 359 t04620 t04582))
(.right true 859375000000000000000000
(.stop 319 t04621 t04581)
(.stop 359 t04621 t04582)))
(.left false 921875000000000000000000000
(.stop 359 t04620 t04418)
(.stop 359 t04621 t04418)))
(.right false 124500000000000000000000000
(.left false 921875000000000000000000000
(.stop 319 t04622 t04417)
(.stop 359 t04623 t04417))
(.left false 921875000000000000000000000
(.stop 319 t04622 t04418)
(.stop 319 t04623 t04418)))))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.right false 124500000000000000000000000
(.stop 255 t04624 t04417)
(.stop 255 t04624 t04418))
(.stop 191 t04625 t04049))
(.left true 1005828380584716796875000000
(.right false 124500000000000000000000000
(.stop 319 t04634 t04417)
(.stop 319 t04634 t04418))
(.stop 255 t04628 t04049))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 906250000000000000000000000
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04619 t04270)
(.stop 255 t04629 t04270))
(.left true 927488803863525390625000000
(.stop 255 t04619 t04271)
(.stop 159 t04629 t04271)))
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.stop 359 t04630 t04270)
(.stop 255 t04631 t04270))
(.left true 927488803863525390625000000
(.stop 255 t04630 t04271)
(.stop 191 t04631 t04271))))
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 255 t04619 t04419)
(.stop 255 t04619 t04420))
(.stop 319 t04629 t04099))
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 319 t04630 t04419)
(.stop 255 t04630 t04420))
(.right true 13427734375000000000000000
(.stop 255 t04631 t04419)
(.stop 191 t04631 t04420)))))
(.right false 124500000000000000000000000
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 191 t04624 t04098)
(.stop 127 t04625 t04098))
(.left true 1005828380584716796875000000
(.stop 255 t04634 t04098)
(.stop 159 t04628 t04098)))
(.left false 906250000000000000000000000
(.stop 319 t04633 t04099)
(.left true 1005828380584716796875000000
(.stop 255 t04634 t04099)
(.stop 159 t04628 t04099)))))
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04636 t04212)
(.stop 159 t04636 t04213))
(.right true 36845703125000000000000000
(.stop 255 t04632 t04212)
(.stop 159 t04632 t04213)))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04636 t04214)
(.stop 159 t04636 t04215))
(.right true 36845703125000000000000000
(.stop 255 t04632 t04214)
(.stop 159 t04632 t04215))))
(.right false 124500000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t04633 t04058)
(.stop 159 t04635 t04058))
(.left false 906250000000000000000000000
(.stop 159 t04633 t04059)
(.stop 159 t04635 t04059))))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.left true 927488803863525390625000000
(.right false 124500000000000000000000000
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04637 t04581)
(.left true 908561050891876220703125000
(.stop 359 t04661 t04582)
(.stop 319 t04662 t04582)))
(.right true 859375000000000000000000
(.stop 319 t04638 t04581)
(.left true 908561050891876220703125000
(.stop 359 t04663 t04582)
(.stop 319 t04664 t04582))))
(.left false 953125000000000000000000000
(.stop 359 t04637 t04418)
(.stop 359 t04638 t04418)))
(.right false 124500000000000000000000000
(.left false 953125000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04639 t04581)
(.stop 319 t04639 t04582))
(.right true 859375000000000000000000
(.stop 319 t04640 t04581)
(.stop 359 t04640 t04582)))
(.left false 953125000000000000000000000
(.stop 319 t04639 t04418)
(.stop 319 t04640 t04418))))
(.right false 124500000000000000000000000
(.left true 927488803863525390625000000
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04641 t04581)
(.left true 908561050891876220703125000
(.stop 359 t04665 t04582)
(.stop 319 t04666 t04582)))
(.right true 859375000000000000000000
(.stop 319 t04642 t04581)
(.right true 2900390625000000000000000
(.stop 319 t04642 t04583)
(.stop 319 t04642 t04584))))
(.left false 984375000000000000000000000
(.right true 859375000000000000000000
(.stop 319 t04643 t04581)
(.stop 359 t04643 t04582))
(.right true 859375000000000000000000
(.stop 319 t04644 t04581)
(.stop 359 t04644 t04582))))
(.left true 927488803863525390625000000
(.left false 984375000000000000000000000
(.stop 359 t04641 t04418)
(.stop 359 t04642 t04418))
(.left false 984375000000000000000000000
(.stop 359 t04643 t04418)
(.stop 359 t04644 t04418)))))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.right false 124500000000000000000000000
(.stop 359 t04658 t04417)
(.stop 319 t04658 t04418))
(.stop 255 t04647 t04049))
(.left true 1005828380584716796875000000
(.right false 124500000000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t04648 t04417)
(.stop 319 t04649 t04417))
(.stop 359 t04651 t04418))
(.right false 124500000000000000000000000
(.stop 255 t04650 t04417)
(.stop 255 t04650 t04418)))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.left false 953125000000000000000000000
(.stop 255 t04637 t04270)
(.stop 255 t04638 t04270))
(.stop 319 t04653 t04270))
(.left true 927488803863525390625000000
(.stop 255 t04652 t04271)
(.stop 255 t04653 t04271)))
(.right true 13427734375000000000000000
(.left true 927488803863525390625000000
(.stop 359 t04655 t04270)
(.stop 319 t04656 t04270))
(.left true 927488803863525390625000000
(.stop 255 t04655 t04271)
(.stop 255 t04656 t04271))))
(.left false 968750000000000000000000000
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 359 t04652 t04419)
(.stop 255 t04652 t04420))
(.right true 13427734375000000000000000
(.stop 319 t04653 t04419)
(.stop 255 t04653 t04420)))
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 319 t04655 t04419)
(.stop 255 t04655 t04420))
(.right true 13427734375000000000000000
(.stop 319 t04656 t04419)
(.stop 255 t04656 t04420)))))
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.right true 13427734375000000000000000
(.stop 255 t04658 t04270)
(.stop 159 t04658 t04271))
(.stop 159 t04647 t04098))
(.right true 13427734375000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t04651 t04270)
(.stop 159 t04650 t04270))
(.stop 255 t04660 t04271)))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t04658 t04099)
(.stop 159 t04647 t04099))
(.left true 1005828380584716796875000000
(.stop 319 t04651 t04099)
(.stop 191 t04650 t04099)))))
(.right false 124500000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.left true 927488803863525390625000000
(.stop 191 t04652 t04212)
(.stop 159 t04653 t04212))
(.stop 159 t04654 t04213))
(.right true 36845703125000000000000000
(.stop 359 t04657 t04212)
(.stop 159 t04657 t04213)))
(.left false 968750000000000000000000000
(.stop 159 t04659 t04058)
(.stop 255 t04660 t04058)))
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04654 t04214)
(.stop 191 t04654 t04215))
(.right true 36845703125000000000000000
(.stop 319 t04657 t04214)
(.stop 191 t04657 t04215)))
(.left false 968750000000000000000000000
(.stop 191 t04659 t04059)
(.stop 255 t04660 t04059))))))))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.stop 159 t04667 t04044)
(.stop 191 t04668 t04044))
(.stop 127 t04669 t04044))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t04667 t04046)
(.stop 127 t04668 t04046))
(.stop 127 t04670 t04048))
(.stop 127 t04669 t04057)))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.stop 159 t04667 t04049)
(.stop 191 t04668 t04049))
(.stop 127 t04669 t04049))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t04667 t04050)
(.stop 159 t04668 t04050))
(.stop 127 t04670 t04053))
(.stop 191 t04669 t04084))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 191 t04671 t04044)
(.left true 1088459491729736328125000000
(.stop 191 t04672 t04044)
(.stop 127 t04673 t04044)))
(.stop 159 t04674 t04044))
(.right true 23203125000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 159 t04671 t04046)
(.stop 159 t04675 t04046))
(.stop 127 t04674 t04046))
(.left true 1131420135498046875000000000
(.stop 159 t04676 t04048)
(.stop 95 t04674 t04048))))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 191 t04671 t04049)
(.stop 255 t04675 t04049))
(.stop 159 t04674 t04049))
(.right true 23203125000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 255 t04671 t04050)
(.right false 124500000000000000000000000
(.stop 159 t04675 t04098)
(.stop 159 t04675 t04099)))
(.stop 127 t04674 t04050))
(.left true 1131420135498046875000000000
(.right false 124500000000000000000000000
(.stop 127 t04676 t04058)
(.stop 159 t04676 t04059))
(.stop 95 t04674 t04053)))))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.left false 890625000000000000000000000
(.stop 319 t04615 t04060)
(.stop 359 t04616 t04060))
(.left false 890625000000000000000000000
(.stop 255 t04617 t04060)
(.stop 319 t04618 t04060)))
(.left true 927488803863525390625000000
(.left false 921875000000000000000000000
(.left true 908561050891876220703125000
(.stop 319 t04677 t04060)
(.stop 319 t04678 t04060))
(.left true 908561050891876220703125000
(.stop 359 t04679 t04060)
(.stop 319 t04680 t04060)))
(.left false 921875000000000000000000000
(.stop 319 t04622 t04060)
(.stop 319 t04623 t04060))))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t04624 t04060)
(.stop 191 t04625 t04060))
(.left true 1005828380584716796875000000
(.stop 319 t04634 t04060)
(.stop 191 t04628 t04060))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.stop 319 t04619 t04449)
(.stop 255 t04619 t04450))
(.left false 890625000000000000000000000
(.stop 255 t04615 t04438)
(.stop 319 t04616 t04438)))
(.right false 207500000000000000000000000
(.stop 255 t04629 t04437)
(.stop 255 t04629 t04438)))
(.left true 927488803863525390625000000
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.stop 319 t04630 t04449)
(.stop 255 t04630 t04450))
(.right true 13427734375000000000000000
(.stop 319 t04630 t04451)
(.stop 255 t04630 t04452)))
(.right false 207500000000000000000000000
(.stop 359 t04631 t04437)
(.stop 319 t04631 t04438))))
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t04624 t04061)
(.stop 159 t04625 t04061))
(.left true 1005828380584716796875000000
(.right false 207500000000000000000000000
(.stop 255 t04634 t04437)
(.stop 255 t04634 t04438))
(.stop 191 t04628 t04061))))
(.left true 966129302978515625000000000
(.right false 207500000000000000000000000
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04636 t04219)
(.stop 159 t04636 t04220))
(.right true 36845703125000000000000000
(.stop 319 t04632 t04219)
(.stop 191 t04632 t04220)))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.stop 255 t04636 t04225)
(.stop 191 t04636 t04226))
(.right true 36845703125000000000000000
(.stop 319 t04632 t04225)
(.stop 191 t04632 t04226))))
(.left false 906250000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t04633 t04102)
(.stop 159 t04633 t04103))
(.right false 207500000000000000000000000
(.stop 159 t04635 t04102)
(.stop 159 t04635 t04103))))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.left true 927488803863525390625000000
(.left false 953125000000000000000000000
(.left true 908561050891876220703125000
(.stop 359 t04661 t04060)
(.stop 359 t04662 t04060))
(.left true 908561050891876220703125000
(.stop 359 t04663 t04060)
(.stop 359 t04664 t04060)))
(.left false 953125000000000000000000000
(.stop 359 t04639 t04060)
(.stop 359 t04640 t04060)))
(.left true 927488803863525390625000000
(.left false 984375000000000000000000000
(.right false 207500000000000000000000000
(.stop 359 t04641 t04607)
(.stop 359 t04641 t04608))
(.right false 207500000000000000000000000
(.stop 359 t04642 t04607)
(.stop 359 t04642 t04608)))
(.left false 984375000000000000000000000
(.stop 359 t04643 t04060)
(.stop 359 t04644 t04060))))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 319 t04658 t04060)
(.stop 255 t04647 t04060))
(.left true 1005828380584716796875000000
(.left false 984375000000000000000000000
(.stop 319 t04648 t04060)
(.stop 319 t04649 t04060))
(.stop 255 t04650 t04060))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.left true 927488803863525390625000000
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.stop 359 t04652 t04449)
(.stop 255 t04652 t04450))
(.right true 13427734375000000000000000
(.stop 359 t04652 t04451)
(.stop 319 t04652 t04452)))
(.right false 207500000000000000000000000
(.right true 13427734375000000000000000
(.stop 319 t04653 t04449)
(.stop 255 t04653 t04450))
(.left false 953125000000000000000000000
(.stop 255 t04639 t04438)
(.stop 255 t04640 t04438))))
(.right false 207500000000000000000000000
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 319 t04655 t04449)
(.stop 255 t04655 t04450))
(.right true 13427734375000000000000000
(.stop 319 t04656 t04449)
(.stop 255 t04656 t04450)))
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 359 t04655 t04451)
(.stop 319 t04655 t04452))
(.right true 13427734375000000000000000
(.stop 319 t04656 t04451)
(.stop 255 t04656 t04452)))))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.right false 207500000000000000000000000
(.stop 255 t04658 t04437)
(.stop 255 t04658 t04438))
(.stop 255 t04647 t04061))
(.left true 1005828380584716796875000000
(.right false 207500000000000000000000000
(.stop 255 t04651 t04437)
(.stop 255 t04651 t04438))
(.stop 255 t04650 t04061))))
(.left true 966129302978515625000000000
(.right false 207500000000000000000000000
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04654 t04219)
(.stop 191 t04654 t04220))
(.right true 36845703125000000000000000
(.stop 319 t04657 t04219)
(.stop 191 t04657 t04220)))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 319 t04654 t04225)
(.stop 191 t04654 t04226))
(.right true 36845703125000000000000000
(.stop 319 t04657 t04225)
(.stop 191 t04657 t04226))))
(.left false 968750000000000000000000000
(.right false 207500000000000000000000000
(.stop 191 t04659 t04102)
(.stop 191 t04659 t04103))
(.right false 207500000000000000000000000
(.stop 255 t04660 t04102)
(.stop 255 t04660 t04103)))))))
(.left false 937500000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.left false 890625000000000000000000000
(.stop 319 t04615 t04069)
(.stop 319 t04616 t04069))
(.stop 319 t04629 t04069))
(.left true 927488803863525390625000000
(.left false 921875000000000000000000000
(.stop 319 t04620 t04069)
(.stop 359 t04621 t04069))
(.left false 921875000000000000000000000
(.stop 319 t04622 t04069)
(.stop 319 t04623 t04069))))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.left true 927488803863525390625000000
(.left false 890625000000000000000000000
(.stop 319 t04615 t04104)
(.stop 359 t04616 t04104))
(.stop 319 t04629 t04104))
(.left true 927488803863525390625000000
(.left false 921875000000000000000000000
(.right true 13427734375000000000000000
(.stop 319 t04620 t04467)
(.stop 255 t04620 t04468))
(.right true 13427734375000000000000000
(.stop 319 t04621 t04467)
(.stop 255 t04621 t04468)))
(.left false 921875000000000000000000000
(.stop 255 t04622 t04104)
(.stop 319 t04623 t04104))))
(.left false 906250000000000000000000000
(.right true 36845703125000000000000000
(.left true 927488803863525390625000000
(.stop 255 t04619 t04229)
(.stop 191 t04629 t04229))
(.stop 319 t04636 t04230))
(.right true 36845703125000000000000000
(.left true 927488803863525390625000000
(.stop 319 t04630 t04229)
(.stop 191 t04631 t04229))
(.left true 927488803863525390625000000
(.stop 255 t04630 t04230)
(.stop 159 t04631 t04230))))))
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t04624 t04069)
(.stop 191 t04625 t04069))
(.left true 1005828380584716796875000000
(.stop 255 t04634 t04069)
(.stop 191 t04628 t04069)))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 319 t04633 t04104)
(.left true 1005828380584716796875000000
(.stop 255 t04634 t04104)
(.stop 159 t04628 t04104)))
(.left false 906250000000000000000000000
(.stop 191 t04633 t04105)
(.stop 255 t04635 t04105)))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 968750000000000000000000000
(.left true 927488803863525390625000000
(.left false 953125000000000000000000000
(.stop 359 t04637 t04069)
(.stop 359 t04638 t04069))
(.left false 953125000000000000000000000
(.stop 319 t04639 t04069)
(.stop 319 t04640 t04069)))
(.left true 927488803863525390625000000
(.left false 984375000000000000000000000
(.stop 359 t04641 t04069)
(.stop 359 t04642 t04069))
(.left false 984375000000000000000000000
(.stop 319 t04643 t04069)
(.stop 319 t04644 t04069))))
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 319 t04658 t04069)
(.stop 255 t04647 t04069))
(.left true 1005828380584716796875000000
(.stop 319 t04651 t04069)
(.stop 255 t04650 t04069))))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 927488803863525390625000000
(.left false 953125000000000000000000000
(.right true 13427734375000000000000000
(.stop 319 t04637 t04467)
(.stop 255 t04637 t04468))
(.right true 13427734375000000000000000
(.stop 319 t04638 t04467)
(.stop 255 t04638 t04468)))
(.left false 953125000000000000000000000
(.stop 319 t04639 t04104)
(.stop 319 t04640 t04104)))
(.left true 927488803863525390625000000
(.right true 13427734375000000000000000
(.stop 359 t04655 t04467)
(.stop 359 t04655 t04468))
(.left false 984375000000000000000000000
(.stop 359 t04643 t04104)
(.stop 359 t04644 t04104))))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.left true 927488803863525390625000000
(.stop 319 t04652 t04229)
(.stop 255 t04653 t04229))
(.left true 927488803863525390625000000
(.stop 255 t04652 t04230)
(.stop 159 t04653 t04230)))
(.right true 36845703125000000000000000
(.left true 927488803863525390625000000
(.stop 319 t04655 t04229)
(.stop 255 t04656 t04229))
(.left true 927488803863525390625000000
(.stop 255 t04655 t04230)
(.stop 191 t04656 t04230)))))
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 1005828380584716796875000000
(.stop 255 t04658 t04104)
(.stop 191 t04647 t04104))
(.left true 1005828380584716796875000000
(.stop 319 t04651 t04104)
(.stop 255 t04650 t04104)))
(.left false 968750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t04659 t04229)
(.stop 159 t04659 t04230))
(.right true 36845703125000000000000000
(.stop 255 t04660 t04229)
(.stop 159 t04660 t04230))))))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t04667 t04060)
(.stop 159 t04668 t04060))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t04667 t04061)
(.stop 159 t04668 t04061))
(.stop 127 t04670 t04062)))
(.right true 6875000000000000000000000
(.stop 127 t04669 t04060)
(.stop 127 t04669 t04064)))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t04667 t04069)
(.stop 159 t04668 t04069))
(.left false 906250000000000000000000000
(.stop 159 t04667 t04070)
(.right true 23203125000000000000000000
(.stop 127 t04668 t04104)
(.stop 127 t04668 t04105))))
(.stop 159 t04669 t04071)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 191 t04671 t04060)
(.stop 255 t04675 t04060))
(.stop 159 t04674 t04060))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t04671 t04061)
(.stop 191 t04675 t04061))
(.left false 968750000000000000000000000
(.stop 127 t04671 t04062)
(.stop 127 t04675 t04062)))
(.right true 23203125000000000000000000
(.stop 127 t04674 t04061)
(.stop 95 t04674 t04062))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t04671 t04069)
(.stop 255 t04675 t04069))
(.left false 968750000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t04671 t04104)
(.stop 127 t04671 t04105))
(.right true 23203125000000000000000000
(.stop 159 t04675 t04104)
(.stop 127 t04675 t04105))))
(.left false 968750000000000000000000000
(.stop 127 t04681 t04071)
(.stop 127 t04682 t04071)))))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t04683 t04077)
(.stop 63 t04683 t04079))
(.right false 166000000000000000000000000
(.stop 95 t04684 t04077)
(.stop 95 t04684 t04079)))
(.stop 95 t04685 t04089))
(.left true 1856536865234375000000000000
(.stop 47 t04686 t04089)
(.stop 31 t04687 t04089)))
(.left true 1624755859375000000000000000
(.left false 937500000000000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t04688 t04081)
(.stop 63 t04689 t04081))
(.left true 1314563751220703125000000000
(.stop 95 t04688 t04083)
(.stop 63 t04689 t04083)))
(.right false 249000000000000000000000000
(.stop 127 t04690 t04068)
(.stop 127 t04690 t04071)))
(.stop 47 t04691 t04089))
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 127 t04692 t04081)
(.stop 63 t04693 t04081))
(.left true 1314563751220703125000000000
(.stop 127 t04692 t04083)
(.stop 63 t04693 t04083)))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 127 t04692 t04068)
(.stop 63 t04693 t04068))
(.left true 1314563751220703125000000000
(.stop 95 t04692 t04071)
(.stop 63 t04693 t04071))))
(.stop 63 t04694 t04089)))
(.left false 937500000000000000000000000
(.stop 47 t04695 t04089)
(.stop 47 t04696 t04089)))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t04697 t04089)
(.stop 23 t04698 t04089))
(.left true 2681884765625000000000000000
(.stop 31 t04699 t04089)
(.stop 23 t04700 t04089)))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t04701 t04089)
(.stop 15 t04702 t04089))
(.left true 4119873046875000000000000000
(.stop 23 t04703 t04089)
(.stop 23 t04704 t04089))))))))

theorem tree00_ok : Route.test 92 359 61780329989863 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R012
